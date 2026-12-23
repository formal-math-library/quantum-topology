/-
The cell decomposition of a triangulated cobordism.
-/
import Canon.Lemmas.TuraevViro.Simplicial.Cobordism
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.Manifold

/-!
# The cell decomposition of a triangulated cobordism

A triangulated cobordism between two surfaces without discs is a combinatorial cobordism: the
tetrahedra are its 3-cells, and the two triangulated surfaces are its boundary.

## Main definitions

* `TuraevViro.RelativeComplex.manifold`: the combinatorial 3-manifold.
* `TuraevViro.RelativeComplex.toCobordism`: the combinatorial cobordism.
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.RelativeComplex

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q)

/-- The next side of a face starts where the side ends. -/
private theorem next_side {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) (d : D) :
    M.face ((M.rot⁻¹ * M.flip) d) = M.face d ∧ M.vert ((M.rot⁻¹ * M.flip) d) = M.vert (M.flip d) :=
  ⟨((M.face_eq_iff _ _).2 ⟨1, rfl⟩).symm, (M.vert_eq_iff _ _).2 ⟨1, by simp⟩⟩

/-- The combinatorial 3-manifold of a triangulated cobordism. -/
noncomputable abbrev manifold : CombinatorialThreeManifold :=
  cellManifold (twiceLinkEulerChar_cellGluing W.isOrientation W.isManifold)

variable [IsEmpty ι]

/-- The free side on which a dart of one of the surfaces lies. -/
noncomputable def side : K.Dart ⊕ K'.Dart ≃
    {x : Σ p, W.manifold.Dart p // ¬ W.manifold.toCellGluing.IsInterior x} :=
  Equiv.ofBijective (fun d => ⟨W.dartSide d, fun h =>
      (W.isSideOf_dartSide d).not_areGlued ((isInterior_iff W.isOrientation).1 h)⟩)
    ⟨fun d d' h => (W.isSideOf_dartSide d).dart_eq
      (congrArg (W.IsSideOf d') (congrArg Subtype.val h) ▸ W.isSideOf_dartSide d'), fun x => by
      obtain ⟨d, hd⟩ := W.exists_dart fun h => x.2 ((isInterior_iff W.isOrientation).2 h)
      exact ⟨d, Subtype.ext hd.eq_dartSide⟩⟩

/-- **The cell decomposition of a triangulated cobordism** without discs. -/
noncomputable def toCobordism : CombinatorialCobordism S.toMap S'.toMap where
  manifold := W.manifold
  side := W.side
  step_inl d := dartSide_eq_nextSide
    (congrArg (fun f => (Sum.inl (Equiv.sumEmpty _ ι f) : K.OrdTriangle ⊕ K'.OrdTriangle))
      (next_side S.toMap.mirror d).1) (congrArg W.source (next_side S.toMap.mirror d).2)
  step_inr d := dartSide_eq_nextSide
    (congrArg (fun f => (Sum.inr (Equiv.sumEmpty _ ι f) : K.OrdTriangle ⊕ K'.OrdTriangle))
      (next_side S'.toMap d).1) (congrArg W.target (next_side S'.toMap d).2)
  flip_class x := by
    let y := W.dartSide (Sum.map S.toMap.flip S'.toMap.flip x)
    let z : L.Side := ⟨(W.dartSide x).1, (cellSphere Q (W.dartSide x).1).flip (W.dartSide x).2⟩
    have hs : W.dartEnds (Sum.map S.toMap.flip S'.toMap.flip x) = (W.dartEnds x).swap := by
      obtain x | x := x <;> rfl
    have hy := (W.isSideOf_dartSide (Sum.map S.toMap.flip S'.toMap.flip x)).1
    rw [hs, ← (W.isSideOf_dartSide x).1] at hy
    have hf := sideVertices_flip Q (W.dartSide x)
    have h1 : sideVertices Q y 1 = sideVertices Q z 1 :=
      (congrArg Prod.fst hy).trans (congrFun hf 1).symm
    have h2 : sideVertices Q y 2 = sideVertices Q z 2 :=
      (congrArg Prod.snd hy).trans (congrFun hf 2).symm
    have hz : {sideVertices Q y 1, sideVertices Q y 2} ⊆ z.1.verts := by
      rw [h1, h2]
      exact ends_subset_verts z
    exact Quot.eqvGen_exact (mk_sameDirection_eq W.isOrientation h1 h2 <|
      (hasConnectedLink W.isOrientation.2.2.2.1 W.isManifold (ends_mem_faces y)).2 _ _
        (ends_subset_verts y) hz)

end TuraevViro.RelativeComplex
