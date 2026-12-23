/-
Geometrically atoroidal 3-manifolds in the proof of the uniqueness of torus decompositions.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Links3.Proofs.Manifold3.ParallelTori
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Manifold3.TorusDecomposition.Proofs.ProductSide
import Canon.Published3.Manifold3.GeometricallyAtoroidal

/-!
# Geometrically atoroidal 3-manifolds

The proof of the uniqueness of torus decompositions asks that every inner torus be parallel to a
component of the boundary, and the published notion that it be parallel into the boundary.  On
3-manifolds these are the same.
-/

open Set Topology

namespace Published3.Links.GeometricallyAtoroidal

open NormalSurfaces.TorusUniqueness

/-- For 3-manifolds the two notions of a geometrically atoroidal manifold agree: the far end of a
product region between an inner torus and the boundary is a component of the boundary. -/
theorem isGeomAtoroidal_iff {X : Type*} [TopologicalSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) :
    IsGeomAtoroidal X ↔ IsGeometricallyAtoroidal X := by
  have := hX.t2Space
  have hF : ∀ c : (Circle × Circle) × ℝ → X, c '' {p | p.2 = 0} = range fun p => c (p, 0) := by
    intro c
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, rfl, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p, 0), rfl, rfl⟩
  have hint : ∀ c : (Circle × Circle) × ℝ → X, IsOpenEmbedding c →
      range c ⊆ Canon.manifoldInterior 3 X := fun c hc => by
    rw [← image_univ]
    exact (NormalSurfaces.TorusFamily.isOpen_image_and_subset_interior_torusLine hX.toOther
      isOpen_univ hc.continuous.continuousOn hc.injective.injOn).2
  constructor
  · intro h c hc hi
    obtain ⟨x, hx, W, hW⟩ := h _ ⟨⟨c, hc, hint c hc, (hF c).symm⟩, hi⟩
    obtain ⟨-, Φ, hΦ, h0, h1, -⟩ := (ParallelTori.isParallelBy_iff _ _ _).1 hW
    refine ⟨Φ, hΦ, h0, fun s => ?_, fun s hs => ?_⟩
    · rw [hX.boundary_eq_other]
      exact connectedComponentIn_subset _ _ (h1.subset ⟨s, rfl⟩)
    · rw [hX.boundary_eq_other] at hs
      obtain ⟨p, -, hp⟩ := s.2
      exact absurd (hint c hc ⟨p, hp⟩) hs
  · rintro h _ ⟨⟨c, hc, -, rfl⟩, hi⟩
    rw [← hF] at hi
    obtain ⟨Φ, hΦ, h0, h1, -⟩ := h c hc hi
    rw [← hF]
    have hc0 : IsEmbedding fun p => c (p, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    let e : ↥(c '' {p | p.2 = 0}) ≃ₜ Circle × Circle :=
      ((Homeomorph.setCongr (hF c)).trans hc0.toHomeomorph.symm)
    have hinj : Function.Injective fun p => Φ (e.symm p, 1) := fun p q hpq =>
      e.symm.injective (Prod.ext_iff.1 (hΦ.injective hpq)).1
    obtain ⟨x, hx, hrange⟩ := Manifold3.exists_eq_component_of_torus
      (hΦ.continuous.comp (e.symm.continuous.prodMk continuous_const)) hinj
      (range_subset_iff.2 fun p => h1 _)
    rw [hX.boundary_eq_other] at hx hrange
    exact ⟨x, hx, range Φ, (ParallelTori.isParallelBy_iff _ _ _).2 ⟨⟨e⟩, Φ, hΦ, h0,
      (e.symm.surjective.range_comp fun s => Φ (s, 1)).symm.trans hrange, rfl⟩⟩

end Published3.Links.GeometricallyAtoroidal
