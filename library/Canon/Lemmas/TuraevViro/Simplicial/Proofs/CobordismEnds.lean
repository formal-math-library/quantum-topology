/-
The ends of the cell decomposition of a triangulated cobordism.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.LabelHom
import Canon.Lemmas.TuraevViro.Simplicial.EndCorners
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.Cobordism

/-!
# The ends of the cell decomposition of a triangulated cobordism

The edges of a triangulated cobordism have the direction of their vertices, and every triangle has a
first side.  On the two surfaces these choices are the ones of the triangulated surfaces.

## Main definitions

* `TuraevViro.RelativeComplex.edgeEquiv`: the edges of the cell decomposition are those of the
  complex.

## Main results

* `TuraevViro.RelativeComplex.restricts_toCobordism`: the choices restrict to those on the surfaces.
* `TuraevViro.RelativeComplex.edgeEquiv_source`, `edgeEquiv_target`: the edges of the surfaces.
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.RelativeComplex

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q) [IsEmpty ι]

/-- A dart has the direction of its side. -/
theorem snd_lt_fst_dartSide_iff (d : K.Dart ⊕ K'.Dart) :
    (W.dartSide d).2.snd < (W.dartSide d).2.fst ↔ (W.dartEnds d).2 < (W.dartEnds d).1 := by
  rw [← (W.isSideOf_dartSide d).1]
  exact (StrictMono.lt_iff_lt (f := (W.dartSide d).1.toFun)
    fun _ _ h => (W.dartSide d).1.toFun_lt_toFun h).symm

/-- The triangle of the side of a dart. -/
theorem triangle_dartSide (d : K.Dart ⊕ K'.Dart) :
    (W.dartSide d).1.triangle ((cellSphere Q (W.dartSide d).1).face (W.dartSide d).2) =
      W.endTriangle (dartTriangle S S' d) :=
  OrdTriangle.verts_injective
    ((verts_triangle_face W.isOrientation _).trans (W.isSideOf_dartSide d).2)

/-- The first sides of the triangles of the two surfaces. -/
theorem firstSide_eq_dartSide {d : K.Dart ⊕ K'.Dart}
    (h : (W.dartEnds d).1 = W.corner (W.endTriangle (dartTriangle S S' d))) :
    W.manifold.firstSide (cellFirstSides _ W.corner_mem)
      (W.manifold.toCellGluing.faceOf (W.dartSide d)) = W.dartSide d := by
  exact congrArg (Sigma.mk (W.dartSide d).1) <| cornerBase_eq (P := Q) W.corner_mem <|
    (congrArg Prod.fst (W.isSideOf_dartSide d).1).trans
      (h.trans (congrArg W.corner (W.triangle_dartSide d).symm))

/-- The first side of a face on a part of the boundary. -/
theorem _root_.TuraevViro.BoundaryPiece.base_eq {M : CombinatorialThreeManifold}
    {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F} (R : BoundaryPiece M N)
    (b : M.FirstSides) {d : D}
    (h : M.firstSide b (M.toCellGluing.faceOf (R.side d).1) = (R.side d).1) :
    (R.base b).1 (N.face d) = d := by
  refine R.injective (Subtype.ext ((R.exists_base b _).choose_spec.2.trans (Eq.trans ?_ h)))
  rw [R.face_apply]

omit [IsEmpty ι] in
/-- The first side of a triangle of a surface starts at its first vertex if the triangle is
positive, and else at its last one. -/
theorem fst_base_inl {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {R : Set (Fin 3 → Fin p)}
    {u : ι → Fin p} (T : DiscClosure A R u) (t : A.OrdTriangle) :
    (![t.1.1, t.1.2.1, t.1.2.2] ∈ R → (T.base.1 (.inl t)).1.1 = t.1.1) ∧
      (![t.1.1, t.1.2.1, t.1.2.2] ∉ R → (T.base.1 (.inl t)).1.1 = t.1.2.2) := by
  classical
  have h : T.base.1 (.inl t) = t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ R)) 0 := by
    simp only [DiscClosure.base, Sum.elim_inl]
  exact ⟨fun ht => by rw [h, decide_eq_true ht]; rfl, fun ht => by rw [h, decide_eq_false ht]; rfl⟩

/-- The edges of the two surfaces have the direction of those of the cobordism. -/
theorem restricts_toCobordism : W.toCobordism.Restricts (cellOrientation _)
    (cellFirstSides _ W.corner_mem) S.orientation S.base S'.orientation S'.base where
  sourceOrientation_eq := Subtype.ext <| funext fun d => decide_eq_decide.2 <|
    (W.snd_lt_fst_dartSide_iff (.inl d)).trans W.source_strictMono.lt_iff_lt
  sourceBase_eq := by
    refine Subtype.ext (funext fun f => ?_)
    obtain t | j := f
    · have hf : S.toMap.mirror.face (S.rot (S.base.1 (.inl t))) = .inl t :=
        ((S.toMap.face_eq_iff _ _).2 ⟨1, S.rot.symm_apply_apply _⟩).trans
          (S.base.2 (.inl t))
      have hs : (S.rot (S.base.1 (.inl t))).1.1 = (S.base.1 (.inl t)).1.1 :=
        (S.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 .rfl)
      refine (congrArg (S.rot⁻¹ ·) (Eq.trans (congrArg _ hf.symm) (W.toCobordism.source.base_eq _
        (W.firstSide_eq_dartSide (d := .inl (S.rot (S.base.1 (.inl t)))) ?_)))).trans (by simp)
      have hd : dartTriangle S S' (.inl (S.rot (S.base.1 (.inl t)))) = .inl t :=
        congrArg (fun f => Sum.inl (Equiv.sumEmpty _ ι f)) hf
      rw [hd]
      by_cases h : W.IsPositive (.inl t)
      · exact (congrArg W.source (hs.trans ((fst_base_inl S t).1 h))).trans
          (W.corner_endTriangle h).symm
      · exact (congrArg W.source (hs.trans ((fst_base_inl S t).2 h))).trans
          (W.corner_endTriangle_of_not h).symm
    · exact isEmptyElim j
  targetOrientation_eq := Subtype.ext <| funext fun d => decide_eq_decide.2 <|
    (W.snd_lt_fst_dartSide_iff (.inr d)).trans W.target_strictMono.lt_iff_lt
  targetBase_eq := by
    refine Subtype.ext (funext fun f => ?_)
    obtain t | j := f
    · have ht := S'.base.2 (.inl t)
      refine (congrArg _ ht.symm).trans (W.toCobordism.target.base_eq _
        (W.firstSide_eq_dartSide (d := .inr (S'.base.1 (.inl t))) ?_))
      have hd : dartTriangle S S' (.inr (S'.base.1 (.inl t))) = .inr t :=
        congrArg (fun f => Sum.inr (Equiv.sumEmpty _ ι f)) ht
      rw [hd]
      by_cases h : W.IsPositive (.inr t)
      · exact (congrArg W.target ((fst_base_inl S' t).1 h)).trans (W.corner_endTriangle h).symm
      · exact (congrArg W.target ((fst_base_inl S' t).2 h)).trans
          (W.corner_endTriangle_of_not h).symm
    · exact isEmptyElim j

omit [IsEmpty ι] in
/-- The edges of the cell decomposition are those of the complex. -/
noncomputable def edgeEquiv : W.manifold.toCellGluing.MEdge ≃ L.OrdEdge :=
  Equiv.ofBijective (cellEdge W.isOrientation) <| bijective_cellEdge W.isOrientation fun e =>
    hasConnectedLink W.isOrientation.2.2.2.1 W.isManifold e.verts_mem

/-- The edge of the side of a dart. -/
theorem verts_edgeEquiv_edgeOf (d : K.Dart ⊕ K'.Dart) :
    (W.edgeEquiv (W.manifold.toCellGluing.edgeOf (W.dartSide d))).verts =
      {(W.dartEnds d).1, (W.dartEnds d).2} := by
  rw [← (W.isSideOf_dartSide d).1]
  exact verts_cellEdge W.isOrientation (W.dartSide d)

omit [IsEmpty ι] in
/-- The ends of the edge of a dart. -/
theorem verts_edge {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} (d : A.Dart) :
    d.edge.verts = {d.1.1, d.1.2} := by
  by_cases h : d.1.1 < d.1.2
  · exact congrArg OrdEdge.verts (dif_pos h : d.edge = ⟨d.1, h, d.2.2⟩)
  · exact (congrArg OrdEdge.verts (dif_neg h : d.edge =
      ⟨d.swap.1, lt_of_le_of_ne (not_lt.1 h) d.2.1.symm, d.swap.2.2⟩)).trans (Finset.pair_comm _ _)

/-- The edges of the first surface. -/
theorem edgeEquiv_source (e : K.OrdEdge) :
    W.edgeEquiv (W.toCobordism.source.edge e).1 = W.sourceEdge e := by
  obtain ⟨d, rfl⟩ := Dart.edge_surjective e
  exact OrdEdge.verts_injective <|
    (congrArg (fun e => (W.edgeEquiv e.1).verts) (W.toCobordism.source.edge_apply d)).trans <|
      (W.verts_edgeEquiv_edgeOf (.inl d)).trans <| by
        rw [verts_mapEdge, verts_edge, Finset.image_insert, Finset.image_singleton]
        rfl

/-- The edges of the second surface. -/
theorem edgeEquiv_target (e : K'.OrdEdge) :
    W.edgeEquiv (W.toCobordism.target.edge e).1 = W.targetEdge e := by
  obtain ⟨d, rfl⟩ := Dart.edge_surjective e
  exact OrdEdge.verts_injective <|
    (congrArg (fun e => (W.edgeEquiv e.1).verts) (W.toCobordism.target.edge_apply d)).trans <|
      (W.verts_edgeEquiv_edgeOf (.inr d)).trans <| by
        rw [verts_mapEdge, verts_edge, Finset.image_insert, Finset.image_singleton]
        rfl

end TuraevViro.RelativeComplex
