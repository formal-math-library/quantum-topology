/-
Exponentials of contractions keep the symmetry in the letters of composite fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.States
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exact

/-!
# Symmetry in the letters along a reduction

Second derivatives in the residual coordinates and substitutions of these coordinates do not touch
composite fields.  So contractions of a series symmetric in the letters of composite fields, the
limits of their restrictions along a reduction, and the primitive of a difference of two of these
limits are symmetric in the letters as well.

## Main results

* `QuantisationTheory.BVBFV.isWordSymmetric_of_eventually_contractionExp`
* `QuantisationTheory.BVBFV.isWordSymmetric_of_eventuallyAgree_primitiveTerm`
-/

open scoped Manifold ContDiff Classical
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W W' : ResidualSpace P}

/-- Combinations of functionals symmetric in the letters are symmetric in the letters. -/
theorem isWordSymmetric_sum_smul {κ : Type*} {s : Finset κ} (t : κ → StateRing)
    {F : κ → List (W.gaugeData.variables ι).Point → StateRing}
    (hF : ∀ j ∈ s, IsWordSymmetric W.gaugeData (F j)) :
    IsWordSymmetric W.gaugeData (∑ j ∈ s, t j • F j) := by
  intro pre post inA u v a b q α
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [hF j hj pre post inA u v a b q α, mul_left_comm]

/-- A series agreeing, coefficient by coefficient, with functionals symmetric in the letters is
symmetric in the letters. -/
theorem isWordSymmetric_of_eventually {ξ : List (W.gaugeData.variables ι).Point → StateRing}
    {T : ℕ → List (W.gaugeData.variables ι).Point → StateRing}
    (h : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (ξ l) = PowerSeries.coeff K (T N l))
    (hT : ∀ N, IsWordSymmetric W.gaugeData (T N)) : IsWordSymmetric W.gaugeData ξ := by
  intro pre post inA u v a b q α
  refine PowerSeries.ext fun K => ?_
  obtain ⟨N, h₁, h₂⟩ := ((h _ K).and
    ((Set.finite_Iic K).eventually_all.2 fun j _ => h _ j)).exists
  rw [h₁, hT N pre post inA u v a b q α]
  exact ((show AgreeUpTo K _ _ from fun j hj => (h₂ j hj).symm).mul_left _) K le_rfl

variable [Fintype ι]

/-- A second derivative in the residual coordinates keeps the symmetry in the letters. -/
theorem isWordSymmetric_secondOrder (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    {F : List (W.gaugeData.variables ι).Point → StateRing} (hF : IsWordSymmetric W.gaugeData F) :
    IsWordSymmetric W.gaugeData (secondOrder c F) := by
  intro pre post inA u v a b q α
  simp only [secondOrder, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [mul_smul_comm]
  exact congrArg (c y z • ·) (hF (coordinatePoint W y :: coordinatePoint W z :: pre) post inA u v
    a b q α)

/-- A substitution of residual coordinates keeps the symmetry in the letters. -/
theorem isWordSymmetric_comap_substitutionMap (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)
    {F : List (W.gaugeData.variables ι).Point → StateRing} (hF : IsWordSymmetric W.gaugeData F) :
    IsWordSymmetric W'.gaugeData (comap (substitutionMap M) F) := by
  intro pre post inA u v a b q α
  induction pre generalizing F with
  | nil =>
    set s := koszulSign StateRing (if inA then (n : ℤ) - 1 else 1)
      (if inA then (n : ℤ) - 1 else 1)
    set A : (W.gaugeData.variables ι).Point :=
      ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ with hA
    set B : (W.gaugeData.variables ι).Point :=
      ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ with hB
    have hins : insertion A F = s • insertion B F := funext fun l => hF [] l inA u v a b q α
    rw [List.nil_append, List.nil_append, comap_cons, comap_cons]
    show comap _ (insertion A F) post + 0 = s * (comap _ (insertion B F) post + 0)
    rw [add_zero, add_zero, hins, comap_smul]
    rfl
  | cons z pre ih =>
    simp only [List.cons_append, comap_cons]
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun y _ =>
      ih fun s t => hF (y :: s) t)

/-- A scaled contraction keeps the symmetry in the letters. -/
theorem isWordSymmetric_scaledContraction
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    {F : List (W.gaugeData.variables ι).Point → StateRing} (hF : IsWordSymmetric W.gaugeData F) :
    IsWordSymmetric W.gaugeData (scaledContraction c F) := by
  intro pre post inA u v a b q α
  simp only [scaledContraction, Pi.smul_apply, smul_eq_mul]
  rw [isWordSymmetric_secondOrder c hF pre post inA u v a b q α, mul_left_comm]

/-- Iterated contractions keep the symmetry in the letters. -/
theorem isWordSymmetric_iterate_scaledContraction
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    {F : List (W.gaugeData.variables ι).Point → StateRing} (hF : IsWordSymmetric W.gaugeData F)
    (j : ℕ) : IsWordSymmetric W.gaugeData ((scaledContraction c)^[j] F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact isWordSymmetric_scaledContraction c ih

/-- The exponentials of a contraction keep the symmetry in the letters. -/
theorem isWordSymmetric_contractionExp (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    {X : List (W.gaugeData.variables ι).Point → StateRing} (hX : IsWordSymmetric W.gaugeData X)
    (N : ℕ) : IsWordSymmetric W.gaugeData (contractionExp c N X) :=
  isWordSymmetric_sum_smul _ fun j _ => isWordSymmetric_iterate_scaledContraction c hX j

/-- The sums of contractions keep the symmetry in the letters. -/
theorem isWordSymmetric_contractionSum (c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    {X : List (W.gaugeData.variables ι).Point → StateRing} (hX : IsWordSymmetric W.gaugeData X)
    (j : ℕ) : IsWordSymmetric W.gaugeData (contractionSum c₁ c₀ j X) := by
  induction j with
  | zero => exact hX
  | succ j ih =>
    intro pre post inA u v a b q α
    simp only [contractionSum_succ, Pi.add_apply, mul_add]
    rw [isWordSymmetric_iterate_scaledContraction c₀ hX (j + 1) pre post inA u v a b q α,
      isWordSymmetric_scaledContraction c₁ ih pre post inA u v a b q α]

variable [DecidableEq ι] {M : Bool → W'.Res → W.Res → ℝ}
  {X : List (W.gaugeData.variables ι).Point → StateRing}

/-- **A series with the values of a fibre integral along a reduction of a series symmetric in the
letters is symmetric in the letters.** -/
theorem isWordSymmetric_of_eventually_contractionExp
    {c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
    {Ψ : List (W'.gaugeData.variables ι).Point → StateRing}
    (hX : IsWordSymmetric W.gaugeData X)
    (he : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp c N X)) l)) :
    IsWordSymmetric W'.gaugeData Ψ :=
  isWordSymmetric_of_eventually he fun N => isWordSymmetric_mul_exp W'
    (isWordSymmetric_comap_substitutionMap _ (isWordSymmetric_contractionExp c hX N))

/-- **The primitive of a difference of two fibre integrals of a series symmetric in the letters is
symmetric in the letters.** -/
theorem isWordSymmetric_of_eventuallyAgree_primitiveTerm
    {c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
    {ξ : List (W'.gaugeData.variables ι).Point → StateRing}
    (hX : IsWordSymmetric W.gaugeData X)
    (hξ : EventuallyAgree variableWeight (fun _ => ξ) (primitiveTerm W W' M c₁ c₀ X)) :
    IsWordSymmetric W'.gaugeData ξ := by
  refine isWordSymmetric_of_eventually (fun l K => hξ.apply l K) fun N => ?_
  intro pre post inA u v a b q α
  have hmean : IsWordSymmetric W.gaugeData (contractionMean c₁ c₀ (N + 1) X) :=
    isWordSymmetric_sum_smul _ fun j _ => isWordSymmetric_contractionSum c₁ c₀ hX j
  simp only [primitiveTerm, Pi.smul_apply, smul_eq_mul]
  rw [isWordSymmetric_mul_exp W' (isWordSymmetric_comap_substitutionMap (componentMatrix ι M)
    (isWordSymmetric_secondOrder _ hmean)) pre post inA u v a b q α, mul_left_comm]

end QuantisationTheory.BVBFV
