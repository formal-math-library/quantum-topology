import Canon.Other.Proofs.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoefficientSlope
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.OpenGluingDehn
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.OrientedTubeRestrict

/-!
# Smooth rational surgery is rational surgery

Cut along the tori of radius one, the open gluing is a Dehn filling of the exterior along the
slope of `p μ + q λ`.

## Main results

* `Canon.IsSmoothRationalSurgery.isRationalSurgery`
-/

noncomputable section

open Topology Set
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) N} {K : Set SphereThree} {p q : ℤ}
  {τ : Circle × ℂ → SphereThree} {σ : Circle × ℂ → N} {ψ : SphereThree → N}

/-- The coefficient of a smooth surgery is given by coprime numbers. -/
theorem IsRationalSurgeryGluing.isCoprime (h : IsRationalSurgeryGluing o K p q τ σ ψ) :
    IsCoprime p q := by
  obtain ⟨e, f, hef, -⟩ := h.gluing
  exact ⟨e, -f, by linear_combination hef⟩

/-- Smooth surgery with coefficient `p / q` is surgery with that coefficient. -/
theorem IsSmoothRationalSurgery.isRationalSurgery [T2Space N]
    (h : IsSmoothRationalSurgery o K p q) :
    IsRationalSurgery K
      (if q = 0 then (OnePoint.infty : OnePoint ℚ) else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) N := by
  obtain ⟨τ, σ, ψ, h⟩ := h
  have hpq := h.isCoprime
  obtain ⟨e, f, hef, hglue⟩ := h.gluing
  have hτ : IsOrientedTube (ManifoldOrientation.sphere 3) K τ := h.tube.elim fun hτ _ => hτ
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  refine ⟨fun x => τ (x.1, x.2), hτ.isOrientationPreservingTube_restrict,
    h.tube.isSeifertFramed_restrict.1, h.tube.isSeifertFramed_restrict.2, ?_⟩
  rw [Slope.ofRat_ite_eq_ofCoprime hpq]
  refine isDehnSurgery_of_openGluing hτ.isOpenEmbedding hτ.range_core h.newTube_isOpenEmbedding
    h.contMDiffOn.continuousOn h.injOn h.image_compl
    (linearGluing p q e (-f) (by linear_combination hef)) (fun t r hr => ?_)
    (isRepresentedBy_linearGluing _ hpq)
  rw [hglue t.1 t.2 r hr]
  simp [linearGluing]

end Canon

end
