/-
Dehn surgery and homeomorphisms of the exterior.
-/
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnFilling

/-!
# Dehn surgery and homeomorphisms of the exterior

* `Manifold3.IsDehnSurgery.of_exterior_homeomorph`: a homeomorphism of the exterior of a link
  which preserves the boundary tori of a tube and carries the surgery curves of one family of
  coefficients onto those of another family identifies the results of the two surgeries.

This is how the twist of the exterior of the unknot shows that all the surgeries on the unknot
with coefficients `1/q` give the 3-sphere.
-/

open scoped Manifold
open Set Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- A homeomorphism of the exterior of a link which preserves each boundary torus of a tube changes
the coefficients of a Dehn surgery as it moves the surgery curves: if it carries the curves of
slopes `p i / q i` to the curves of slopes `p' i / q' i`, then the surgeries with these two
families of coefficients give the same spaces. -/
theorem IsDehnSurgery.of_exterior_homeomorph {T : Knot.Tube L} {p q p' q' : Fin n → ℤ}
    {W : Type*} [TopologicalSpace W] (h : IsDehnSurgery T p q W) (e : T.exterior ≃ₜ T.exterior)
    (he : ∀ i (x : T.exterior), (e x : M) ∈ T.boundaryTorus i ↔ (x : M) ∈ T.boundaryTorus i)
    (hc : ∀ i u, (e ⟨tubeCurve T i (p i) (q i) u, tubeCurve_mem_exterior T i (p i) (q i) u⟩ : M) =
      tubeCurve T i (p' i) (q' i) u) :
    IsDehnSurgery T p' q' W := by
  rw [isDehnSurgery_iff] at h ⊢
  have h' := IsDehnFilling.of_homeomorph e h
  have hT : (fun i => e '' (Subtype.val ⁻¹' T.boundaryTorus i)) =
      fun i => Subtype.val ⁻¹' T.boundaryTorus i := by
    funext i
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (he i y).2 hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have := he i (e.symm x)
      rw [e.apply_symm_apply] at this
      exact this.1 hx
  have hcurve : (fun i u => e ⟨tubeCurve T i (p i) (q i) u,
      tubeCurve_mem_exterior T i (p i) (q i) u⟩) =
      fun i u => (⟨tubeCurve T i (p' i) (q' i) u,
        tubeCurve_mem_exterior T i (p' i) (q' i) u⟩ : T.exterior) := by
    funext i u
    exact Subtype.ext (hc i u)
  rwa [hT, hcurve] at h'

end Manifold3
