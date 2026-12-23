/-
The decorated surfaces of a marked surface for two choices of framing vectors.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HandleTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Union

/-!
# The framing vectors of a decorated surface

A marked surface has a ray at each of its points, and the decorated surface
`FarTopology.ConformalBlocks.SurfaceDecoration.decorate` takes a vector on each of these rays.  The
choice does not matter: between the decorated surfaces for two choices there are cylinders of the
identity, and every graph functor takes them to isomorphisms inverse to each other.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.SurfaceDecoration

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : MarkedSurface} (δ δ' : SurfaceDecoration S) (col : S.points → C) (kept : Set S.points)

/-- The marked points for two choices of framing vectors have the same rays. -/
theorem sameRays_marks_decorate :
    SameRays (δ.decorate col kept).marks (δ'.decorate col kept).marks := by
  have h := sameRays_decorate (δ := δ) (δ₂ := δ') (col := col) (col₂ := col) (K := kept)
    (K₂ := kept) ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩ (fun _ => rfl)
    fun _ => Iff.rfl
  exact (congrArg (SameRays · _)
    ((image_congr fun p _ => MarkedPoint.map_refl p).trans (image_id' _))).mp h

/-- Between the decorated surfaces for two choices of framing vectors there is a cylinder of the
identity. -/
theorem exists_isMappingCylinder_decorate :
    ∃ U : DecoratedCobordism (δ.decorate col kept) (δ'.decorate col kept),
      U.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  exists_cylinder_of_preserves (S := δ.decorate col kept) (T := δ'.decorate col kept) _
    (Manifold.Orientation.Preserves.id _) (sameRays_marks_decorate δ δ' col kept).map_refl

variable {δ δ' col kept} {k : Type} [Field k] {obj : DecoratedSurface C → ModuleCat.{0} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} k) ≅ obj DecoratedSurface.empty}

/-- **The framing vectors do not matter.**  Every graph functor takes the cylinders of the identity
between the decorated surfaces for two choices of framing vectors to inverse maps. -/
theorem map_comp_map_decorate (hZ : IsGraphFunctor obj map μ ε)
    {U : DecoratedCobordism (δ.decorate col kept) (δ'.decorate col kept)}
    {U' : DecoratedCobordism (δ'.decorate col kept) (δ.decorate col kept)}
    (hU : U.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (hU' : U'.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    map U ≫ map U' = 𝟙 (obj (δ.decorate col kept)) := by
  obtain ⟨I, hI, e⟩ := comp_of_sameRays (S := δ'.decorate col kept) (T := δ.decorate col kept)
    (Manifold.Orientation.Preserves.id _) (comap_map_refl _)
    (sameRays_marks_decorate δ' δ col kept).map_refl hZ ⟨U, hU, rfl⟩ ⟨U', hU', rfl⟩
  exact e.symm.trans (hZ.map_id _ I hI)

end FarTopology.ConformalBlocks.SurfaceDecoration

end
