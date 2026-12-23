import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SeparatingSurface

/-!
# The embedded sphere on a separating surface

A separating surface which is a piecewise-affine sphere is carried to an embedded piecewise-linear
sphere of the manifold.
-/

open Set Topology
open scoped Manifold

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X → M}
  {K : Geometry.SimplicialComplex ℝ E} {ρ : E → M} {P : E → ℝ} {S : Set E} {h : X → ℝ}

/-- The surface lies in the polyhedron. -/
theorem IsSeparatingSurface.subset_space (hS : IsSeparatingSurface p K ρ P S h) : S ⊆ K.space := by
  obtain ⟨U, -, rfl⟩ := hS.exists_isOpen
  exact fun y hy ↦ hy.2.1

/-- A piecewise-affine sphere on a separating surface gives an embedded piecewise-linear sphere
of the manifold with the same image. -/
theorem IsSeparatingSurface.exists_embedded_sphere [IsPLManifold (𝓡∂ 3) M]
    (hS : IsSeparatingSurface p K ρ P S h) {j : (Fin 3 → ℝ) → E}
    (hj : IsPiecewiseAffineBijOn j (plSphere 2) S) :
    IsPLEmbeddingOn (𝓡∂ 3) (ρ ∘ j) (plSphere 2) ∧
      ∃ g : C(plSphere 2, M), (∀ t : plSphere 2, g t = (ρ ∘ j) t) ∧ Function.Injective g ∧
        range g = ρ '' S := by
  have hm : MapsTo j (plSphere 2) K.space := hj.bijOn.mapsTo.mono_right hS.subset_space
  have hpl : IsPLMapOn (𝓡∂ 3) (ρ ∘ j) (plSphere 2) :=
    hS.isPLMapOn.comp hj.isPiecewiseAffineOn hm
  have hinj : InjOn (ρ ∘ j) (plSphere 2) := hS.injOn.comp hj.bijOn.injOn hm
  have : CompactSpace (plSphere 2) := isCompact_iff_compactSpace.1 (isCompact_plSphere 2)
  have hc := continuousOn_iff_continuous_domRestrict.1 hpl.1
  refine ⟨⟨hpl, (hc.isClosedEmbedding hinj.injective).isEmbedding⟩,
    ⟨⟨_, hc⟩, fun t ↦ rfl, hinj.injective, ?_⟩⟩
  show range ((plSphere 2).domRestrict (ρ ∘ j)) = _
  rw [range_domRestrict, image_comp, hj.bijOn.image_eq]

end Canon.SphereTheorem
