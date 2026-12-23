/-
The triangulated cylinder which the operator of the cylinder absorbs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.CylinderTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.StateSum

/-!
# A triangulated identity class absorbed by the operator of the cylinder

Over a triangulation without chords the collapsed staircase triangulates a representative of the
identity class of the surface, and the operator of the cylinder absorbs its state sum as soon as
the layer of every vertex off the discs acts as the operator of that vertex.

## Main results

* `ShortProofs.TuraevViroExtended.exists_absorbed_cylinder`
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory BordismB TensorCat _root_.TuraevViro

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} [Fintype ι] {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} (T : SurfaceTriangulation reversed S p)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **The operator of the cylinder absorbs a triangulated identity class**, if the layers of the
staircase act as the operators of their vertices. -/
theorem exists_absorbed_cylinder (hD₀ : D.1 ≠ 0) (hT : T.IsChordFree)
    (hpush : ∀ (Y : ι → Center C) (a : Fin T.triangulation.numVertices)
      (he : DiscsIn T.closure (Finset.univ.erase a)),
      (stairEnds T.closure he).stateSum k (stairSigns _
          T.triangulation.complex.toPreAbstractSimplicialComplex
          {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}) Y ⟨r.1, r.2.1⟩ D =
        surfaceVertexOperator k T.closure Y ⟨r.1, r.2.1⟩ a) :
    ∃ (W : TwoBordism S S) (K : CobordismTriangulation W T T),
      TwoBordism.Class.mk W = TwoBordism.Class.id S ∧ ∀ Y : ι → Center C,
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩ := by
  obtain ⟨h, R, hs, ht, hsp, htp⟩ := exists_cylinderTriangulation T hT
  refine ⟨_, ⟨TriangulationB.ofHomeomorph _ h, R, hsp, htp⟩, rfl, fun Y => ?_⟩
  -- the sides of a disc are alike at both ends, so they lie on the collapsed vertices
  have hc : DiscsIn T.closure (circleVertices T) := fun j d hd => by
    have hd' := List.map_inj_left.1 (R.disc_sides j) d hd
    rw [hs, ht, Prod.mk.injEq] at hd'
    exact ⟨(mem_of_bottomCopy_eq_topCopy hd'.1).2, (mem_of_bottomCopy_eq_topCopy hd'.2).2⟩
  exact projector_comp_map_stair k Y D (categoryDim_ne_zero k D.2 hD₀) r hc R hs ht
    (hpush Y)

end ShortProofs.TuraevViroExtended

end
