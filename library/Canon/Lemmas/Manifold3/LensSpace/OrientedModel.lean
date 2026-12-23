/-
Oriented lens spaces exist.
-/
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Manifold3.OrientedLensSpace

/-!
# Existence of the oriented lens spaces

For `q` coprime to `p ≥ 1` the quotient of the sphere of `ℂ²` by the action of the `p`-th roots of
unity is a smooth manifold, which the projection of the sphere orients.

## Main results

* `Manifold3.exists_isOrientedLensSpace`: the oriented lens space `L(p, q)` exists.
-/

open scoped Manifold ContDiff

namespace Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- For `q` coprime to `p ≥ 1` the oriented lens space `L(p, q)` exists. -/
theorem exists_isOrientedLensSpace {p : ℕ} (hp : 0 < p) {q : ℤ} (hpq : IsCoprime (p : ℤ) q) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o : Manifold.Orientation (𝓡 3) N),
      IsOrientedLensSpace p q o := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp q hpq
  have h : @IsLensSpaceProjection _ _ _ _ _ (𝓡 3) (LensSpace p q) _ cs hM p q
      (LensSpace.mk p q) := ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, ho⟩ := h.exists_orientation
  refine ⟨LensSpace p q, inferInstance, cs, hM, o, hp, LensSpace.mk p q ∘ coordSphere.symm, ?_, ho⟩
  have e : (LensSpace.mk p q ∘ coordSphere.symm) ∘ complexCoordinates = LensSpace.mk p q :=
    funext fun x => congrArg (LensSpace.mk p q)
      ((congrArg coordSphere.symm (Subtype.ext rfl)).trans (coordSphere.toEquiv.symm_apply_apply x))
  rwa [e]

end Manifold3
