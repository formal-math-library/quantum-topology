/-
The integral over a product under the exchange of the factors.
-/
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Exchange of the factors under the integral

* `Manifold.integral_pullback_prod_swap`: over a product of compact manifolds without boundary
  of one dimension `d` the integral of the pull-back by the exchange of the factors is
  `(-1) ^ d` times the integral.
* `Manifold.pullback_prod_swap_externalWedge`: the exchange takes an external product to the
  external product in the other order, with the sign of the degrees.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]

open LocalCohomology in
omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- The exchange of the factors on an external product. -/
theorem pullback_prod_swap_externalWedge {p q : ℕ}
    (α : (y : Y) → TangentSpace J y [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    pullback (I.prod J) (J.prod I) (Prod.swap : X × Y → Y × X) (externalWedge α β) =
      (-1 : ℝ) ^ (p * q) • castForm (Nat.add_comm q p) (externalWedge β α) := by
  have hs : MDifferentiable (I.prod J) (J.prod I) (Prod.swap : X × Y → Y × X) :=
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  rw [externalWedge, WedgeAlgebra.pullback_wedgeForms, ← pullback_comp mdifferentiable_fst hs,
    ← pullback_comp mdifferentiable_snd hs]
  exact wedgeForms_comm _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ E G'}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold J' ∞ Z]
  [T2Space X] [CompactSpace X] [T2Space Z] [CompactSpace Z]

/-- **The integral under the exchange of the factors**, for factors with one model vector
space. -/
theorem integral_pullback_prod_swap (oX : Orientation I X) (oZ : Orientation J' Z)
    (hI : Set.range I = Set.univ) (hJ : Set.range J' = Set.univ) {k : ℕ}
    {α : (z : Z × X) → TangentSpace (J'.prod I) z [⋀^Fin k]→L[ℝ] ℝ}
    (hα : IsSmoothForm (J'.prod I) α) :
    integral (I.prod J') (oX.prod oZ)
        (pullback (I.prod J') (J'.prod I) (Prod.swap : X × Z → Z × X) α) =
      (-1 : ℝ) ^ (finrank ℝ E) * integral (J'.prod I) (oZ.prod oX) α := by
  let Φ : (X × Z) ≃ₘ^∞⟮I.prod J', J'.prod I⟯ (Z × X) := Diffeomorph.prodComm I J' X Z ∞
  have hr : Set.range (I.prod J') = Set.univ := by
    rw [modelWithCorners_prod_coe, Set.range_prodMap, hI, hJ, Set.univ_prod_univ]
  rcases Nat.even_or_odd (finrank ℝ E) with h | h
  · rw [h.neg_one_pow, one_mul]
    exact integral_pullback_of_preserves hr Φ (o := oX.prod oZ) (o' := oZ.prod oX)
      (Orientation.preserves_prod_swap_of_even oX oZ (h.mul_right _)) hα
  · rw [h.neg_one_pow, neg_one_mul, ← integral_orientation_neg]
    exact integral_pullback_of_preserves hr Φ (o := oX.prod oZ) (o' := -oZ.prod oX)
      (Orientation.reverses_prod_swap_of_odd oX oZ (h.mul h)) hα

end Manifold
