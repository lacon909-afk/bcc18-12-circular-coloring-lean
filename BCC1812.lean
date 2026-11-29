import Mathlib.Combinatorics.SimpleGraph.ConcreteColorings
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An explicit counterexample to Bojan Mohar's problem BCC18.12. -/

namespace MoharBCC1812

open SimpleGraph Polynomial Set

noncomputable section

abbrev C₅ : SimpleGraph (Fin 5) := cycleGraph 5

/-- A circle of circumference `r` is represented by `[0,r)`. Adjacent points
have both arc lengths at least `1`. -/
def CircularColorable {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∃ c : V → ℝ, (∀ v, c v ∈ Ico 0 r) ∧
    ∀ v w, G.Adj v w → 1 ≤ |c v - c w| ∧ |c v - c w| ≤ r - 1

/-- The shortest circular distance is the minimum of the two arc lengths. -/
theorem circularColorable_iff_shorter_arc {V : Type*} (G : SimpleGraph V) (r : ℝ) :
    CircularColorable G r ↔ ∃ c : V → ℝ, (∀ v, c v ∈ Ico 0 r) ∧
      ∀ v w, G.Adj v w → 1 ≤ min |c v - c w| (r - |c v - c w|) := by
  simp only [CircularColorable, le_min_iff]
  constructor
  · rintro ⟨c, hRange, hEdge⟩
    refine ⟨c, hRange, fun v w hw => ?_⟩
    obtain ⟨hLower, hUpper⟩ := hEdge v w hw
    exact ⟨hLower, by linarith⟩
  · rintro ⟨c, hRange, hEdge⟩
    refine ⟨c, hRange, fun v w hw => ?_⟩
    obtain ⟨hLower, hOtherArc⟩ := hEdge v w hw
    exact ⟨hLower, by linarith⟩

def circularChromaticNumber {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r | CircularColorable G r}

private theorem abs_bounds_cases {x r : ℝ} (h : 1 ≤ |x| ∧ |x| ≤ r - 1) :
    (1 ≤ x ∧ x ≤ r - 1) ∨ (1 ≤ -x ∧ -x ≤ r - 1) := by
  rcases le_total 0 x with hx | hx
  · exact Or.inl (by simpa [abs_of_nonneg hx] using h)
  · exact Or.inr (by simpa [abs_of_nonpos hx] using h)

theorem five_halves_le_of_circularColorable {r : ℝ} (h : CircularColorable C₅ r) :
    5 / 2 ≤ r := by
  obtain ⟨c, _, hc⟩ := h
  have h01 := abs_bounds_cases (hc 0 1 (by decide))
  have h12 := abs_bounds_cases (hc 1 2 (by decide))
  have h23 := abs_bounds_cases (hc 2 3 (by decide))
  have h34 := abs_bounds_cases (hc 3 4 (by decide))
  have h40 := abs_bounds_cases (hc 4 0 (by decide))
  rcases h01 with ⟨h01l, h01u⟩ | ⟨h01l, h01u⟩ <;>
    rcases h12 with ⟨h12l, h12u⟩ | ⟨h12l, h12u⟩ <;>
    rcases h23 with ⟨h23l, h23u⟩ | ⟨h23l, h23u⟩ <;>
    rcases h34 with ⟨h34l, h34u⟩ | ⟨h34l, h34u⟩ <;>
    rcases h40 with ⟨h40l, h40u⟩ | ⟨h40l, h40u⟩ <;> linarith

private def fiveHalvesColor : Fin 5 → ℚ := ![0, 1, 2, 1 / 2, 3 / 2]

theorem circularColorable_five_halves : CircularColorable C₅ (5 / 2) := by
  refine ⟨fun v => (fiveHalvesColor v : ℝ), ?_, ?_⟩
  · intro v
    fin_cases v <;> norm_num [fiveHalvesColor]
  · intro v w h
    fin_cases v <;> fin_cases w <;>
      first
      | exact False.elim ((show ¬ C₅.Adj _ _ by decide) h)
      | norm_num [fiveHalvesColor] <;>
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] <;> norm_num

theorem circularChromaticNumber_eq : circularChromaticNumber C₅ = 5 / 2 := by
  have hBound : (5 / 2 : ℝ) ∈ lowerBounds {r | CircularColorable C₅ r} :=
    fun _ hr => five_halves_le_of_circularColorable hr
  have hNonempty : {r | CircularColorable C₅ r}.Nonempty := ⟨_, circularColorable_five_halves⟩
  exact le_antisymm (csInf_le ⟨_, hBound⟩ circularColorable_five_halves)
    (le_csInf hNonempty fun _ hr => five_halves_le_of_circularColorable hr)

theorem chromaticNumber_eq : C₅.chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)

/-- The polynomial `(X - 1)^5 - (X - 1)` over the reals. -/
def cyclePolynomial : ℝ[X] := (X - 1) ^ 5 - (X - 1)

private theorem polynomial_eval (x : ℝ) :
    cyclePolynomial.eval x = (x - 1) ^ 5 - (x - 1) := by
  simp [cyclePolynomial]

private def CycleEdgeProper {q : ℕ} (f : Fin 5 → Fin q) : Prop :=
  ∀ i, f i ≠ f (i + 1)

private instance {q : ℕ} (f : Fin 5 → Fin q) : Decidable (CycleEdgeProper f) :=
  inferInstanceAs (Decidable (∀ i : Fin 5, f i ≠ f (i + 1)))

private def coloringEquiv (q : ℕ) :
    C₅.Coloring (Fin q) ≃ {f : Fin 5 → Fin q // CycleEdgeProper f} where
  toFun c := ⟨c, fun i => c.valid ((show ∀ i : Fin 5, C₅.Adj i (i + 1) by decide) i)⟩
  invFun f := .mk f.val fun {i j} hij => by
    have h : j = i + 1 ∨ i = j + 1 :=
      (show ∀ i j : Fin 5, C₅.Adj i j → j = i + 1 ∨ i = j + 1 by decide) i j hij
    rcases h with h | h
    · rw [h]
      exact f.property i
    · rw [h]
      exact (f.property j).symm
  left_inv c := by ext; rfl
  right_inv f := by rfl

private def properCount (q : ℕ) : ℕ :=
  Fintype.card {f : Fin 5 → Fin q // CycleEdgeProper f}

private def values : Fin 6 → ℕ := ![0, 0, 0, 30, 240, 1020]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
private theorem properCount_at (q : Fin 6) : properCount q.val = values q := by
  fin_cases q <;> decide

private theorem polynomial_at (q : Fin 6) : cyclePolynomial.eval (q.val : ℝ) = (values q : ℝ) := by
  rw [polynomial_eval]
  fin_cases q <;> norm_num [values]

/-- The interpolation characterization of the chromatic polynomial: a
polynomial of degree at most the number of vertices, with the proper-coloring
counts at the consecutive integers from zero to that number. -/
def IsChromaticPolynomial {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ Fintype.card V ∧
    ∀ q : ℕ, q ≤ Fintype.card V →
      p.eval (q : ℝ) = (Fintype.card (G.Coloring (Fin q)) : ℝ)

private theorem cyclePolynomial_degree : cyclePolynomial.natDegree ≤ 5 := by
  have h : (X - 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le (X : ℝ[X]) 1).trans (by simp)
  unfold cyclePolynomial
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_pow]
  omega

theorem cyclePolynomial_isChromatic : IsChromaticPolynomial C₅ cyclePolynomial := by
  refine ⟨by simpa using cyclePolynomial_degree, ?_⟩
  intro q hq
  have hq' : q ≤ 5 := by simpa using hq
  let i : Fin 6 := ⟨q, by omega⟩
  rw [Fintype.card_congr (coloringEquiv q)]
  change cyclePolynomial.eval (i.val : ℝ) = (properCount i.val : ℝ)
  rw [properCount_at i, polynomial_at i]

theorem cyclePolynomial_unique (p : ℝ[X]) (hp : IsChromaticPolynomial C₅ p) :
    p = cyclePolynomial := by
  apply sub_eq_zero.mp
  have hdegree : (p - cyclePolynomial).natDegree ≤ 5 :=
    natDegree_sub_le_of_le (by simpa using hp.1) cyclePolynomial_degree
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - cyclePolynomial)
    (f := fun i : Fin 6 => (i.val : ℝ))
  · intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  · intro i
    have hi : i.val ≤ Fintype.card (Fin 5) := by simp; omega
    rw [eval_sub, hp.2 i.val hi, cyclePolynomial_isChromatic.2 i.val hi, sub_self]
  · simpa using (show (p - cyclePolynomial).natDegree < 6 by omega)

private theorem eval_lt_eval {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    cyclePolynomial.eval x < cyclePolynomial.eval y := by
  simp only [polynomial_eval]
  let a := x - 1
  let b := y - 1
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : 1 ≤ b := ha.trans hab.le
  change a ^ 5 - a < b ^ 5 - b
  have hfactor : b ^ 5 - b - (a ^ 5 - a) =
      (b - a) * ((b ^ 4 - 1) + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) := by ring
  have hb4 : 1 ≤ b ^ 4 := one_le_pow₀ hb
  have h₀ : 0 ≤ b ^ 4 - 1 := sub_nonneg.mpr hb4
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb₀ : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have h₁ : 0 < b ^ 3 * a := mul_pos (pow_pos hb₀ _) ha₀
  have h₂ : 0 < b ^ 2 * a ^ 2 := mul_pos (pow_pos hb₀ _) (pow_pos ha₀ _)
  have h₃ : 0 < b * a ^ 3 := mul_pos hb₀ (pow_pos ha₀ _)
  have h₄ : 0 < a ^ 4 := pow_pos ha₀ _
  have hPos : 0 < b ^ 5 - b - (a ^ 5 - a) := by
    rw [hfactor]
    exact mul_pos (sub_pos.mpr hab) (by linarith)
  exact sub_pos.mp hPos

private theorem root_between : ∃ z : ℝ, z ∈ Icc 2 (5 / 2) ∧ cyclePolynomial.eval z = 6 := by
  have hf : Continuous (fun x : ℝ => (x - 1) ^ 5 - (x - 1)) := by fun_prop
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc (show (2 : ℝ) ≤ 5 / 2 by norm_num)
    hf.continuousOn (show (6 : ℝ) ∈ Icc ((2 - 1) ^ 5 - (2 - 1))
      (((5 / 2 : ℝ) - 1) ^ 5 - ((5 / 2 : ℝ) - 1)) by norm_num)
  exact ⟨z, hz, by simpa only [polynomial_eval] using hz'⟩

theorem exists_largest_root_below_circular :
    ∃ z : ℝ, IsGreatest {x : ℝ | x ≤ 3 ∧ cyclePolynomial.eval x = 6} z ∧
      z < circularChromaticNumber C₅ := by
  obtain ⟨z, hz, hroot⟩ := root_between
  have hzlt : z < 5 / 2 := by
    refine lt_of_le_of_ne hz.2 ?_
    intro he
    rw [he, polynomial_eval] at hroot
    norm_num at hroot
  refine ⟨z, ⟨⟨hz.2.trans (by norm_num), hroot⟩, ?_⟩, ?_⟩
  · intro x hx
    by_contra! hzx
    have hlt := eval_lt_eval hz.1 hzx
    rw [hroot, hx.2] at hlt
    exact (lt_irrefl _ hlt)
  · rwa [circularChromaticNumber_eq]

/-- Mohar's claim, with the chromatic polynomial characterized by interpolation
and the ordinary chromatic number restricted to finite graphs. -/
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (p : ℝ[X]) (k : ℕ) (z : ℝ),
    G.chromaticNumber = k → IsChromaticPolynomial G p →
    IsGreatest {x : ℝ | x ≤ k ∧ p.eval x = k.factorial} z →
    circularChromaticNumber G ≤ z

theorem not_conjecture : ¬ Conjecture := by
  intro hc
  obtain ⟨z, hroot, hlt⟩ := exists_largest_root_below_circular
  have h := hc (Fin 5) C₅ cyclePolynomial 3 z chromaticNumber_eq cyclePolynomial_isChromatic
  apply (not_le_of_gt hlt)
  apply h
  simpa using hroot

end

end MoharBCC1812

#print axioms MoharBCC1812.not_conjecture
#print axioms MoharBCC1812.cyclePolynomial_unique
