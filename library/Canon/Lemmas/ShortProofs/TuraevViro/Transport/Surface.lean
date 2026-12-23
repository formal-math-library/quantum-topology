/-
A triangulated surface carried along an isomorphism of bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Copy
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# Triangulated surfaces under isomorphisms of bordisms

An isomorphism of surfaces that respects the collars carries a triangulation with marked points
to one of the other surface, on the same complex with the same positive orderings and discs, so
the two have the same space of states.

## Main definitions

* `ShortProofs.TuraevViroExtended.transportSurface`: the carried triangulation.
* `ShortProofs.TuraevViroExtended.transportEquiv`: the identification of the spaces of states.
-/

open scoped Manifold ContDiff
open BordismB

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat TuraevViro

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S U : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}

/-- An isomorphism of bordisms preserves the orientations, both as they are or both reversed. -/
theorem preserves_orientBy_surface (q : CollarDiffeo S U) :
    (orientBy reversed S.orientation).Preserves (orientBy reversed U.orientation)
      q.toDiffeomorph := by
  cases reversed
  · exact q.preserves
  · exact preserves_orientBy q.preserves

variable (T : SurfaceTriangulation reversed S p) (q : CollarDiffeo S U)

/-- The carried triangulation has the positive orderings of the given one. -/
theorem positiveOrderings_eq :
    {s : Fin 3 → Fin T.triangulation.numVertices |
        T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} =
      {s | (T.triangulation.mapHomeomorph q.toDiffeomorph.toHomeomorph).IsPositiveOrdering
        (orientBy reversed U.orientation) s} :=
  Set.ext fun s => (isPositiveOrderingOver_mapHomeomorph_iff T.triangulation
    q.toDiffeomorph.toHomeomorph q.toDiffeomorph (preserves_orientBy_surface q) (fun _ => rfl)
    s).symm

/-- The triangulation of `U` carried from that of `S` by the isomorphism `q`: the same complex,
marked vertices and discs. -/
def transportSurface : SurfaceTriangulation reversed U p where
  triangulation := T.triangulation.mapHomeomorph q.toDiffeomorph.toHomeomorph
  smooth := isSmoothlyOrientable_mapHomeomorph T.triangulation q.toDiffeomorph.toHomeomorph
    q.toDiffeomorph (preserves_orientBy_surface q) (fun _ => rfl) T.smooth
  marked := T.marked
  simplex_marked j := by
    obtain ⟨ε, hε, h⟩ := q.outCollar
    calc (T.triangulation.mapHomeomorph q.toDiffeomorph.toHomeomorph).simplex {T.marked j}
        = q.toDiffeomorph '' T.triangulation.simplex {T.marked j} :=
          (Set.image_image q.toDiffeomorph T.triangulation.toHomeomorph _).symm
      _ = {q.toDiffeomorph (S.outCollar (⟨0, le_rfl⟩, p j))} := by
          rw [T.simplex_marked j, Set.image_singleton]
      _ = {U.outCollar (⟨0, le_rfl⟩, p j)} := by rw [h (⟨0, le_rfl⟩, p j) hε]
  closure := copyClosure (positiveOrderings_eq T q) T.closure

/-- The homeomorphism of the carried triangulation is that of the given one followed by the
isomorphism. -/
theorem transportSurface_toHomeomorph
    (x : ↥(⋃ s ∈ T.triangulation.faces, AbstractSimplicialComplex.closedFace s)) :
    (transportSurface T q).triangulation.toHomeomorph x =
      q.toDiffeomorph (T.triangulation.toHomeomorph x) :=
  rfl

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)

/-- The space of states of a triangulation is that of the carried one. -/
def transportEquiv : T.closure.space k Y ≃ₗ[k] (transportSurface T q).closure.space k Y :=
  copyEquiv k (positiveOrderings_eq T q) T.closure Y

set_option maxHeartbeats 1000000 in
-- comparing the cell decompositions of the two triangulations unfolds both
/-- The identification commutes with the operators of the cylinder. -/
theorem transportEquiv_projector
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (x : T.closure.space k Y) :
    transportEquiv T q k Y (T.closure.projector k Y r x) =
      (transportSurface T q).closure.projector k Y r (transportEquiv T q k Y x) :=
  copyEquiv_projector k (positiveOrderings_eq T q) T.closure Y r x

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The identification commutes with the maps of colours. -/
theorem transportEquiv_colourMap {Y' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j)
    (x : T.closure.space k Y) :
    transportEquiv T q k Y' (T.closure.colourMap k g x) =
      (transportSurface T q).closure.colourMap k g (transportEquiv T q k Y x) :=
  copyEquiv_colourMap k (positiveOrderings_eq T q) T.closure g x

end ShortProofs.TuraevViroExtended
