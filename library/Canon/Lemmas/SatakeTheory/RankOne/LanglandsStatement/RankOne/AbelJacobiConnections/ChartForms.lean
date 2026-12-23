import Canon.Lemmas.ClassicalLanglands.VectorField.Frame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.TopForm.Frame

/-!
# Forms on a chart

On an affine open with coordinates the linear forms on vector fields with values in functions are
the differentials.

## Main results

* `ClassicalLanglands.existsUnique_differential_of_linear`: forms on a chart are differentials.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

variable {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
  (c : CoordinateSystem k Γ(X.left, W) (Fin n))

set_option maxHeartbeats 1000000 in
/-- The coordinate vector fields pair with differentials by the coordinates. -/
theorem liftKaehlerDifferential_coordinateField (i : Fin n) (w : Ω[Γ(X.left, W)⁄k]) :
    (vectorFieldDerivation (coordinateField hW c le_rfl i)).liftKaehlerDifferential w =
      c.basis.repr w i := by
  have h : vectorFieldDerivation (coordinateField hW c le_rfl i) = c.deriv i :=
    Derivation.ext fun a => by
      have e := vectorFieldApply_coordinateField hW c le_rfl i a
      rw [restrictSections_self, restrictSections_self] at e
      exact e
  rw [h]
  exact LinearMap.congr_fun (Derivation.liftKaehlerDifferential_unique _
    (c.basis.coord i) (Derivation.ext fun a => by
      simp [Derivation.liftKaehlerDifferential_comp_D, c.deriv_apply])) w

include hW c in
set_option maxHeartbeats 1000000 in
/-- **On a chart the linear forms on vector fields are the differentials.** -/
theorem existsUnique_differential_of_linear
    (ω : vectorFields X W →ₗ[Γ(X.left, W)] Γ(X.left, W)) :
    ∃! w : Ω[Γ(X.left, W)⁄k],
      ∀ P, (vectorFieldDerivation P).liftKaehlerDifferential w = ω P := by
  refine ⟨∑ i, ω (coordinateField hW c le_rfl i) • c.basis i, fun P => ?_, fun w hw => ?_⟩
  · conv_rhs => rw [eq_sum_coordinateField hW c le_rfl P, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, c.basis_apply,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, smul_eq_mul, mul_comm]
    exact congrArg (· * _) (congrArg _ (restrictSections_self X W _).symm)
  · refine (c.basis.sum_repr w).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← hw, liftKaehlerDifferential_coordinateField]

end SatakeTheory.RankOne.ClassicalLanglands

end
