import Canon.CombinatorialMap.Move
import Canon.Lemmas.CombinatorialMap.Erasure
import Canon.Lemmas.CombinatorialMap.Move
import Canon.Lemmas.StringNet.EdgeGraph
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.LoopStrandSlide
import Canon.Lemmas.StringNet.Relabel
import Canon.Lemmas.StringNet.Space

/-!
# Erasing an edge under a coloured graph: linearity and the slide relation

Let `M'` be the combinatorial map `M` with the edge of the dart `d` erased. A coloured graph
dual to `M` gives a coloured graph dual to `M'`, `StringNet.eraseEdgeGraph`: the strand across
the erased edge is contracted, so that the vertices in the two faces at the edge become one
vertex in the new face, and nothing else changes. This file proves that the vertices of the new
graph depend on the vertices of the old graph as the relations between coloured graphs require:
they are additive and homogeneous in each vertex, and a family of morphisms on the strands that
is absorbed in the vertices of the old graph is absorbed in the vertices of the new graph.

For the slide relation the legs of a vertex are not the colours of the strands, so the
construction is repeated for legs given by any family of objects indexed by the sign and the
edge of a dart (`StringNet.eraseVertex`).

## Main definitions

* `StringNet.EraseCompatible`: the orientations of the edges and the first sides of the faces
  of the two maps match.
* `StringNet.dartPairing`: the pairing of the two legs across an edge, for a family of legs.
* `StringNet.eraseVertex`: the vertices of the new graph, for a family of legs.

## Main results

* `StringNet.eraseEdgeVertex_eq`: for the colours of the strands, `StringNet.eraseVertex` gives
  the vertices of `StringNet.eraseEdgeGraph`.
* `StringNet.eraseVertex_add`, `StringNet.eraseVertex_smul`: the new vertices are additive and
  homogeneous in each old vertex.
* `StringNet.eraseVertex_natural`: morphisms on the legs of the old vertices pass to the legs
  of the new vertices and into the pairing.
* `StringNet.mk_eraseEdgeVertex_add`, `StringNet.mk_eraseEdgeVertex_smul`,
  `StringNet.mk_eraseEdgeVertex_slide`: the class of the new graph respects the relations
  between coloured graphs dual to `M`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {A B W : C}

/-- The mate of a vertex under a pairing of its first leg is additive in the vertex. -/
theorem contractLeg_add (e : B ⊗ A ⟶ 𝟙_ C) (φ φ' : 𝟙_ C ⟶ A ⊗ W) :
    contractLeg e (φ + φ') = contractLeg e φ + contractLeg e φ' := by
  dsimp only [contractLeg]
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The mate of a vertex under a pairing of its first leg is homogeneous in the vertex. -/
theorem contractLeg_smul {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (e : B ⊗ A ⟶ 𝟙_ C) (c : k) (φ : 𝟙_ C ⟶ A ⊗ W) :
    contractLeg e (c • φ) = c • contractLeg e φ := by
  dsimp only [contractLeg]
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Morphisms on the legs of two vertices pass through their contraction along the first legs:
those on the two first legs into the pairing, the others to the legs of the result. -/
theorem comp_contractLeg_whiskerRight_natural {T U A B T' U' A' B' : C} (ev : U' ⊗ T' ⟶ 𝟙_ C)
    (φ₁ : 𝟙_ C ⟶ T ⊗ A) (φ₂ : 𝟙_ C ⟶ U ⊗ B) (t : T ⟶ T') (a : A ⟶ A') (u : U ⟶ U')
    (b : B ⟶ B') :
    (φ₂ ≫ (u ⊗ₘ b)) ≫ contractLeg ev (φ₁ ≫ (t ⊗ₘ a)) ▷ B' =
      (φ₂ ≫ contractLeg ((u ⊗ₘ t) ≫ ev) φ₁ ▷ B) ≫ (a ⊗ₘ b) := by
  have h : (u ⊗ₘ t) ≫ ev = u ▷ T ≫ U' ◁ t ≫ ev := by
    rw [tensorHom_def, Category.assoc]
  rw [contractLeg_comp_tensorHom, h, contractLeg_whiskerRight_comp, comp_whiskerRight,
    comp_whiskerRight, tensorHom_def u b, tensorHom_def a b]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange]

end Mate

section Compatible

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D)
  (o : Orientation M) (o' : Orientation M') (base : F → D) (base' : F' → D')

/-- The orientations of the edges and the first sides of the faces of a combinatorial map `M`
and of the map `M'` obtained from it by erasing the edge of the dart `d` match: the edges of
`M'` are oriented as in `M`, the darts `d` and `flip d` are the first sides of their faces in
`M`, the first side of every face of `M'` is a side of that face, and it is the side that
follows `d` along the face of `d`, for the new face, or the first side in `M` of a face of
`M`. -/
def EraseCompatible : Prop :=
  M.IsEdgeErasure M' ι d ∧ (∀ x, o'.1 x = o.1 (ι x)) ∧
    base (M.face d) = d ∧ base (M.face (M.flip d)) = M.flip d ∧
    (∀ f', M'.face (base' f') = f') ∧
    ∀ f', ι (base' f') = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f'))) = ι (base' f')

variable {M M' ι d o o' base base'}

/-- The face of `M'` whose first side follows `d` is the new face: its first side lies in one
of the two faces of `M` at the erased edge. -/
theorem EraseCompatible.new_iff (hc : EraseCompatible M M' ι d o o' base base') (f' : F') :
    (M.face (ι (base' f')) = M.face d ∨ M.face (ι (base' f')) = M.face (M.flip d)) ↔
      ι (base' f') = (M.rot⁻¹ * M.flip) d := by
  constructor
  · intro hf
    rcases hc.2.2.2.2.2 f' with h1 | h1
    · exact h1
    · exfalso
      rcases hf with hf | hf
      · rw [hf, hc.2.2.1] at h1
        exact hc.1.ne_left _ h1.symm
      · rw [hf, hc.2.2.2.1] at h1
        exact hc.1.ne_right _ h1.symm
  · intro hx
    refine Or.inl (((M.face_eq_iff _ _).2 ⟨1, ?_⟩).symm)
    rw [zpow_one, hx]

/-- The boundary walk of the new face of `M'` from its first side is made of the sides of the
face of `d` after `d`, followed by the sides of the face of `flip d` after `flip d`. -/
theorem EraseCompatible.map_walk_new (hc : EraseCompatible M M' ι d o o' base base') (f' : F')
    (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) :
    (walk M' (base' f')).map ι = (walk M d).tail ++ (walk M (M.flip d)).tail :=
  hc.1.map_iterate_faceStep _ hx

/-- A face of `M'` other than the new face has the first side that it has in `M`. -/
theorem EraseCompatible.base_old (hc : EraseCompatible M M' ι d o o' base base') (f' : F')
    (hx : ι (base' f') ≠ (M.rot⁻¹ * M.flip) d) :
    base (M.face (ι (base' f'))) = ι (base' f') :=
  (hc.2.2.2.2.2 f').resolve_left hx

/-- The boundary walk of the face of `d` from its first side is `d` followed by the later
sides. -/
theorem EraseCompatible.walk_face (hc : EraseCompatible M M' ι d o o' base base') :
    walk M (base (M.face d)) = d :: (walk M d).tail := by
  rw [hc.2.2.1]
  exact CombinatorialMapB.iterate_eq_cons_tail _ _
    (minimalPeriod_pos_of_mem_periodicPts ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d))

/-- The boundary walk of the face of `flip d` from its first side is `flip d` followed by the
later sides. -/
theorem EraseCompatible.walk_face_flip (hc : EraseCompatible M M' ι d o o' base base') :
    walk M (base (M.face (M.flip d))) = M.flip d :: (walk M (M.flip d)).tail := by
  rw [hc.2.2.2.1]
  exact CombinatorialMapB.iterate_eq_cons_tail _ _
    (minimalPeriod_pos_of_mem_periodicPts ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _))

/-- The boundary walk of a face of `M'` other than the new face is the boundary walk of a face
of `M`. -/
theorem EraseCompatible.map_walk_old (hc : EraseCompatible M M' ι d o o' base base') (f' : F')
    (hx : ι (base' f') ≠ (M.rot⁻¹ * M.flip) d) :
    (walk M' (base' f')).map ι = walk M (base (M.face (ι (base' f')))) := by
  have hf := (hc.new_iff f').not.2 hx
  rw [hc.base_old f' hx]
  exact hc.1.map_iterate_faceStep_of_ne _ (fun h => hf (Or.inl h)) (fun h => hf (Or.inr h))

/-- A family of objects indexed by the sign and the edge of a dart has the same value at a
dart of `M'` and at that dart in `M`. -/
theorem EraseCompatible.obj_eq {C : Type u} (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C) (x : D') :
    Q (o'.1 x) (hc.1.edgeMap (M'.edge x)) = Q (o.1 (ι x)) (M.edge (ι x)) := by
  rw [hc.2.1 x, hc.1.edgeMap_edge x]

/-- Every face of `M` is used by exactly one face of `M'`: the two faces at the erased edge by
the new face, and any other face by the face of `M'` with the same sides. -/
theorem EraseCompatible.exists_user (hc : EraseCompatible M M' ι d o o' base base') (f : F) :
    ∃ f'₀ : F',
      (∀ f', f' ≠ f'₀ →
        (ι (base' f') = (M.rot⁻¹ * M.flip) d → f ≠ M.face d ∧ f ≠ M.face (M.flip d)) ∧
        (ι (base' f') ≠ (M.rot⁻¹ * M.flip) d → M.face (ι (base' f')) ≠ f)) ∧
      ((ι (base' f'₀) = (M.rot⁻¹ * M.flip) d ∧ (f = M.face d ∨ f = M.face (M.flip d))) ∨
        (ι (base' f'₀) ≠ (M.rot⁻¹ * M.flip) d ∧ M.face (ι (base' f'₀)) = f)) := by
  have hfb := hc.2.2.2.2.1
  simp only [ne_eq, ← hc.new_iff]
  by_cases hf12 : f = M.face d ∨ f = M.face (M.flip d)
  · obtain ⟨x₁, hx₁⟩ := hc.1.exists_face_eq
    have hnew₀ : M.face (ι (base' (M'.face x₁))) = M.face d ∨
        M.face (ι (base' (M'.face x₁))) = M.face (M.flip d) := by
      rcases (hc.1.face_eq_iff _ _).1 (hfb (M'.face x₁)) with h2 | ⟨h2, -⟩
      · rw [h2]
        exact hx₁.imp Eq.symm Eq.symm
      · exact h2.imp Eq.symm Eq.symm
    refine ⟨M'.face x₁, fun f' hne => ⟨fun hnew => absurd ?_ hne, fun hold hu => ?_⟩,
      Or.inl ⟨hnew₀, hf12⟩⟩
    · have h3 : M'.face (base' f') = M'.face (base' (M'.face x₁)) :=
        (hc.1.face_eq_iff _ _).2
          (Or.inr ⟨hnew.imp Eq.symm Eq.symm, hnew₀.imp Eq.symm Eq.symm⟩)
      rwa [hfb, hfb] at h3
    · exact hold (by rw [hu]; exact hf12)
  · obtain ⟨y, rfl⟩ := M.face_surjective f
    have hy1 : y ≠ d := fun h => hf12 (Or.inl (by rw [h]))
    have hy2 : y ≠ M.flip d := fun h => hf12 (Or.inr (by rw [h]))
    obtain ⟨x, rfl⟩ := hc.1.exists_eq hy1 hy2
    have hu₀ : M.face (ι (base' (M'.face x))) = M.face (ι x) := by
      rcases (hc.1.face_eq_iff _ _).1 (hfb (M'.face x)) with h2 | ⟨-, h2⟩
      · exact h2
      · exact absurd (h2.imp Eq.symm Eq.symm) hf12
    refine ⟨M'.face x, fun f' hne => ⟨fun _ => ⟨fun h => hf12 (Or.inl h),
      fun h => hf12 (Or.inr h)⟩, fun _ hu => hne ?_⟩, Or.inr ⟨by rw [hu₀]; exact hf12, hu₀⟩⟩
    have h3 : M'.face (base' f') = M'.face (base' (M'.face x)) :=
      (hc.1.face_eq_iff _ _).2 (Or.inl (hu.trans hu₀.symm))
    rwa [hfb, hfb] at h3

end Compatible

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A morphism on a strand may be absorbed in the pairing of the two legs of the strand from
either side. -/
theorem toSource_tensor_comp_signedPairing (b : Bool) {X Y : C} (g : X ⟶ Y) :
    (toSource (!b) g ⊗ₘ toSource b g) ≫ signedPairing b X =
      (toTarget (!b) g ⊗ₘ toTarget b g) ≫ signedPairing b Y := by
  cases b
  · change (𝟙 X ⊗ₘ gᘁ) ≫ pivotalEvaluation X = (g ⊗ₘ 𝟙 (Yᘁ : C)) ≫ pivotalEvaluation Y
    rw [id_tensorHom, tensorHom_id, pivotalEvaluation_dinatural]
  · change (gᘁ ⊗ₘ 𝟙 X) ≫ ε_ X (Xᘁ : C) = (𝟙 (Yᘁ : C) ⊗ₘ g) ≫ ε_ Y (Yᘁ : C)
    rw [id_tensorHom, tensorHom_id, rightAdjointMate_comp_evaluation]

end Pairing

section DartPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

/-- The pairing of the legs across the two darts of the edge of the dart `d`, for legs given
by a family `Q` of objects indexed by the sign and the edge of a dart and a pairing `p b e` of
the leg of sign opposite to `b` with the leg of sign `b` across each edge `e`. -/
def dartPairing (Q : Bool → E → C) (p : ∀ b e, Q (!b) e ⊗ Q b e ⟶ 𝟙_ C) (d : D) :
    Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C :=
  eqToHom (by rw [o.2 d, M.edge_flip_eq]) ≫ p (o.1 d) (M.edge d)

/-- Morphisms on the two legs across an edge followed by the pairing of the legs are the
pairing for the composite pairings. -/
theorem dartPairing_natural {Q Q₂ : Bool → E → C} (G : ∀ b e, Q b e ⟶ Q₂ b e)
    (p : ∀ b e, Q₂ (!b) e ⊗ Q₂ b e ⟶ 𝟙_ C) (d : D) :
    (G (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ₘ G (o.1 d) (M.edge d)) ≫ dartPairing M o Q₂ p d =
      dartPairing M o Q (fun b e => (G (!b) e ⊗ₘ G b e) ≫ p b e) d := by
  have key : ∀ (b' : Bool) (e' : E) (hb : b' = !o.1 d) (he : e' = M.edge d),
      (G b' e' ⊗ₘ G (o.1 d) (M.edge d)) ≫ eqToHom (by rw [hb, he]) ≫ p (o.1 d) (M.edge d) =
        eqToHom (by rw [hb, he]) ≫ (G (!o.1 d) (M.edge d) ⊗ₘ G (o.1 d) (M.edge d)) ≫
          p (o.1 d) (M.edge d) := by
    intro b' e' hb he
    subst hb he
    simp
  exact key _ _ (o.2 d) (M.edge_flip_eq d)

end DartPairing

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The product of the legs of a face of `M'` other than the new face is the product of the
legs of a face of `M`. -/
theorem EraseCompatible.listObj_old (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C) (f' : F') (hx : ι (base' f') ≠ (M.rot⁻¹ * M.flip) d) :
    listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')) =
      listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base (M.face (ι (base' f'))))) :=
  listObj_eq_of_map (hc.obj_eq Q) (hc.map_walk_old f' hx)

/-- The product of the legs of the new face of `M'` is the product of the legs of the two
faces of `M` at the erased edge, without the two legs across that edge. -/
theorem EraseCompatible.listObj_new (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C) (f' : F') (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) :
    listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')) =
      listObj (fun y => Q (o.1 y) (M.edge y)) ((walk M d).tail ++ (walk M (M.flip d)).tail) :=
  listObj_eq_of_map (hc.obj_eq Q) (hc.map_walk_new f' hx)

/-- The vertices of the coloured graph dual to `M'` obtained from a coloured graph dual to `M`
by erasing the edge of the dart `d`, for legs given by a family `Q` of objects indexed by the
sign and the edge of a dart and a pairing `ev` of the two legs across the erased edge. The
vertex in the new face is the contraction of the vertices in the two faces at the erased edge
along the strand across it, and the vertex in any other face is the vertex in that face of
`M`. -/
noncomputable def eraseVertex (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))) (f' : F') :
    𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')) :=
  open Classical in
  if hx : ι (base' f') = (M.rot⁻¹ * M.flip) d then
    (ψ (M.face (M.flip d)) ≫ (castIso _ hc.walk_face_flip).hom) ≫
      contractLeg ev (ψ (M.face d) ≫ (castIso _ hc.walk_face).hom) ▷
        listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (M.flip d)).tail ≫
      (appIso (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail (walk M (M.flip d)).tail).inv ≫
      eqToHom (hc.listObj_new Q f' hx).symm
  else ψ (M.face (ι (base' f'))) ≫ eqToHom (hc.listObj_old Q f' hx).symm

/-- Morphisms on the legs of the vertices of a coloured graph pass through the erasure of an
edge: those on the two legs across the erased edge into the pairing, and the others to the
legs of the new vertices. -/
theorem eraseVertex_natural (hc : EraseCompatible M M' ι d o o' base base')
    {Q Q₂ : Bool → E → C} (G : ∀ b e, Q b e ⟶ Q₂ b e)
    (ev : Q₂ (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q₂ (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))) (f' : F') :
    eraseVertex hc Q₂ ev
        (fun f => ψ f ≫ listMap (fun y => G (o.1 y) (M.edge y)) (walk M (base f))) f' =
      eraseVertex hc Q
          ((G (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ₘ G (o.1 d) (M.edge d)) ≫ ev) ψ f' ≫
        listMap (fun x => G (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')) := by
  have hG : ∀ x : D', G (o'.1 x) (hc.1.edgeMap (M'.edge x)) ≫ eqToHom (hc.obj_eq Q₂ x) =
      eqToHom (hc.obj_eq Q x) ≫ G (o.1 (ι x)) (M.edge (ι x)) := by
    intro x
    have key : ∀ (b b' : Bool) (e e' : E) (hb : b = b') (he : e = e'),
        G b e ≫ eqToHom (by rw [hb, he]) = eqToHom (by rw [hb, he]) ≫ G b' e' := by
      intro b b' e e' hb he
      subst hb he
      simp
    exact key _ _ _ _ (hc.2.1 x) (hc.1.edgeMap_edge x)
  have hrel : ∀ {W' : List D'} {W : List D} (hW : W'.map ι = W),
      listMap (fun y => G (o.1 y) (M.edge y)) W ≫
          eqToHom (listObj_eq_of_map (hc.obj_eq Q₂) hW).symm =
        eqToHom (listObj_eq_of_map (hc.obj_eq Q) hW).symm ≫
          listMap (fun x => G (o'.1 x) (hc.1.edgeMap (M'.edge x))) W' := by
    intro W' W hW
    have key := listMap_comp_eqToHom (P' := fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x)))
      (Q' := fun x => Q₂ (o'.1 x) (hc.1.edgeMap (M'.edge x)))
      (P := fun y => Q (o.1 y) (M.edge y)) (Q := fun y => Q₂ (o.1 y) (M.edge y))
      (hc.obj_eq Q) (hc.obj_eq Q₂) (fun x => G (o'.1 x) (hc.1.edgeMap (M'.edge x)))
      (fun y => G (o.1 y) (M.edge y)) hG hW
    rw [← cancel_epi (eqToHom (listObj_eq_of_map (hc.obj_eq Q) hW)), ← Category.assoc, ← key,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · simp only [eraseVertex, dif_pos hx]
    have happ : (listMap (fun y => G (o.1 y) (M.edge y)) (walk M d).tail ⊗ₘ
          listMap (fun y => G (o.1 y) (M.edge y)) (walk M (M.flip d)).tail) ≫
        (appIso (fun y => Q₂ (o.1 y) (M.edge y)) (walk M d).tail
          (walk M (M.flip d)).tail).inv =
        (appIso (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail (walk M (M.flip d)).tail).inv ≫
          listMap (fun y => G (o.1 y) (M.edge y))
            ((walk M d).tail ++ (walk M (M.flip d)).tail) := by
      rw [Iso.comp_inv_eq, Category.assoc, listMap_append, Iso.inv_hom_id_assoc]
    have h1 : (ψ (M.face d) ≫
            listMap (fun y => G (o.1 y) (M.edge y)) (walk M (base (M.face d)))) ≫
          (castIso (fun y => Q₂ (o.1 y) (M.edge y)) hc.walk_face).hom =
        (ψ (M.face d) ≫ (castIso (fun y => Q (o.1 y) (M.edge y)) hc.walk_face).hom) ≫
          (G (o.1 d) (M.edge d) ⊗ₘ listMap (fun y => G (o.1 y) (M.edge y)) (walk M d).tail) := by
      rw [Category.assoc, Category.assoc, ← castIso_hom_listMap, listMap_cons]
    have h2 : (ψ (M.face (M.flip d)) ≫
            listMap (fun y => G (o.1 y) (M.edge y)) (walk M (base (M.face (M.flip d))))) ≫
          (castIso (fun y => Q₂ (o.1 y) (M.edge y)) hc.walk_face_flip).hom =
        (ψ (M.face (M.flip d)) ≫
            (castIso (fun y => Q (o.1 y) (M.edge y)) hc.walk_face_flip).hom) ≫
          (G (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ₘ
            listMap (fun y => G (o.1 y) (M.edge y)) (walk M (M.flip d)).tail) := by
      rw [Category.assoc, Category.assoc, ← castIso_hom_listMap, listMap_cons]
    rw [h1, h2, ← Category.assoc, comp_contractLeg_whiskerRight_natural, Category.assoc,
      reassoc_of% happ, hrel (hc.map_walk_new f' hx)]
    simp only [Category.assoc]
  · simp only [eraseVertex, dif_neg hx]
    rw [Category.assoc, Category.assoc, hrel (hc.map_walk_old f' hx)]

section Additive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The vertices of the graph with an edge erased are additive in each vertex of the given
graph: when a vertex of the given graph is a sum, exactly one vertex of the new graph changes,
and it is the sum of the two vertices. -/
theorem eraseVertex_add (hc : EraseCompatible M M' ι d o o' base base') (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    {ψ ψ₁ ψ₂ : ∀ f : F, 𝟙_ C ⟶ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))}
    (f : F) (h : ∀ g, g ≠ f → ψ₁ g = ψ g ∧ ψ₂ g = ψ g) (hf : ψ f = ψ₁ f + ψ₂ f) :
    ∃ f'₀ : F',
      (∀ f', f' ≠ f'₀ → eraseVertex hc Q ev ψ₁ f' = eraseVertex hc Q ev ψ f' ∧
        eraseVertex hc Q ev ψ₂ f' = eraseVertex hc Q ev ψ f') ∧
      eraseVertex hc Q ev ψ f'₀ = eraseVertex hc Q ev ψ₁ f'₀ + eraseVertex hc Q ev ψ₂ f'₀ := by
  obtain ⟨f'₀, hout, hin⟩ := hc.exists_user f
  refine ⟨f'₀, fun f' hne => ?_, ?_⟩
  · by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
    · obtain ⟨h1, h2⟩ := (hout f' hne).1 hx
      simp only [eraseVertex, dif_pos hx]
      rw [(h _ (Ne.symm h1)).1, (h _ (Ne.symm h1)).2, (h _ (Ne.symm h2)).1,
        (h _ (Ne.symm h2)).2]
      exact ⟨rfl, rfl⟩
    · have hu := (hout f' hne).2 hx
      simp only [eraseVertex, dif_neg hx]
      rw [(h _ hu).1, (h _ hu).2]
      exact ⟨rfl, rfl⟩
  · rcases hin with ⟨hx, hf12⟩ | ⟨hx, hu⟩
    · simp only [eraseVertex, dif_pos hx]
      rcases hf12 with rfl | rfl
      · rw [hf, (h _ hc.1.face_ne.symm).1, (h _ hc.1.face_ne.symm).2, Preadditive.add_comp,
          contractLeg_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
          Preadditive.comp_add]
      · rw [hf, (h _ hc.1.face_ne).1, (h _ hc.1.face_ne).2, Preadditive.add_comp,
          Preadditive.add_comp]
    · subst hu
      simp only [eraseVertex, dif_neg hx]
      rw [hf, Preadditive.add_comp]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The vertices of the graph with an edge erased are homogeneous in each vertex of the given
graph: when a vertex of the given graph is multiplied by a scalar, exactly one vertex of the new
graph changes, and it is multiplied by the scalar. -/
theorem eraseVertex_smul (hc : EraseCompatible M M' ι d o o' base base') (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    {ψ ψ₁ : ∀ f : F, 𝟙_ C ⟶ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f))}
    (f : F) (c : k) (h : ∀ g, g ≠ f → ψ₁ g = ψ g) (hf : ψ f = c • ψ₁ f) :
    ∃ f'₀ : F',
      (∀ f', f' ≠ f'₀ → eraseVertex hc Q ev ψ₁ f' = eraseVertex hc Q ev ψ f') ∧
      eraseVertex hc Q ev ψ f'₀ = c • eraseVertex hc Q ev ψ₁ f'₀ := by
  obtain ⟨f'₀, hout, hin⟩ := hc.exists_user f
  refine ⟨f'₀, fun f' hne => ?_, ?_⟩
  · by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
    · obtain ⟨h1, h2⟩ := (hout f' hne).1 hx
      simp only [eraseVertex, dif_pos hx]
      rw [h _ (Ne.symm h1), h _ (Ne.symm h2)]
    · have hu := (hout f' hne).2 hx
      simp only [eraseVertex, dif_neg hx]
      rw [h _ hu]
  · rcases hin with ⟨hx, hf12⟩ | ⟨hx, hu⟩
    · simp only [eraseVertex, dif_pos hx]
      rcases hf12 with rfl | rfl
      · rw [hf, h _ hc.1.face_ne.symm, Linear.smul_comp, contractLeg_smul,
          MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      · rw [hf, h _ hc.1.face_ne, Linear.smul_comp, Linear.smul_comp]
    · subst hu
      simp only [eraseVertex, dif_neg hx]
      rw [hf, Linear.smul_comp]

end Additive

end Vertex

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- For the colours of the strands as legs, `StringNet.eraseVertex` gives the vertices of the
graph `StringNet.eraseEdgeGraph`. -/
theorem eraseEdgeVertex_eq (hc : EraseCompatible M M' ι d o o' base base') (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    eraseEdgeVertex hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.2 X ψ =
      eraseVertex hc (fun b e => signed b (X e)) (legPairing o X d) ψ := by
  funext f'
  unfold eraseEdgeVertex eraseVertex
  by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
  · rw [dif_pos hx, dif_pos hx]
    rfl
  · rw [dif_neg hx, dif_neg hx]

/-- The pairing of the two legs of the strand across the edge of the dart `d` on which a
family of morphisms `g e : X e ⟶ Y e` acts towards the colours `X`, and the same pairing for
the action towards the colours `Y`, are one pairing of the mixed legs. -/
theorem dartPairing_toSource {X Y : E → C} (g : ∀ e, X e ⟶ Y e) (d : D) :
    dartPairing M o (fun b e => mixed b (X e) (Y e))
        (fun b e => (toSource (!b) (g e) ⊗ₘ toSource b (g e)) ≫ signedPairing b (X e)) d =
      dartPairing M o (fun b e => mixed b (X e) (Y e))
        (fun b e => (toTarget (!b) (g e) ⊗ₘ toTarget b (g e)) ≫ signedPairing b (Y e)) d := by
  congr 1
  funext b e
  exact toSource_tensor_comp_signedPairing b (g e)

/-- Erasing an edge under a graph in whose vertices a family of morphisms on the strands has
been absorbed at the ends towards the colours `X`: the family on the strands of the new graph
is absorbed in its vertices, and the morphism on the erased strand in the pairing. -/
theorem eraseVertex_toSource (hc : EraseCompatible M M' ι d o o' base base') {X Y : E → C}
    (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f)))
    (f' : F') :
    eraseVertex hc (fun b e => signed b (X e)) (legPairing o X d)
        (fun f => ψ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base f)))
        f' =
      eraseVertex hc (fun b e => mixed b (X e) (Y e))
          (dartPairing M o (fun b e => mixed b (X e) (Y e))
            (fun b e => (toSource (!b) (g e) ⊗ₘ toSource b (g e)) ≫ signedPairing b (X e))
            d) ψ f' ≫
        listMap (fun x => toSource (o'.1 x) (g (hc.1.edgeMap (M'.edge x))))
          (walk M' (base' f')) := by
  rw [← dartPairing_natural M o (fun b e => toSource b (g e))
    (fun b e => signedPairing b (X e)) d]
  exact eraseVertex_natural hc (fun b e => toSource b (g e)) _ ψ f'

/-- Erasing an edge under a graph in whose vertices a family of morphisms on the strands has
been absorbed at the ends towards the colours `Y`: the family on the strands of the new graph
is absorbed in its vertices, and the morphism on the erased strand in the pairing. -/
theorem eraseVertex_toTarget (hc : EraseCompatible M M' ι d o o' base base') {X Y : E → C}
    (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f)))
    (f' : F') :
    eraseVertex hc (fun b e => signed b (Y e)) (legPairing o Y d)
        (fun f => ψ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base f)))
        f' =
      eraseVertex hc (fun b e => mixed b (X e) (Y e))
          (dartPairing M o (fun b e => mixed b (X e) (Y e))
            (fun b e => (toSource (!b) (g e) ⊗ₘ toSource b (g e)) ≫ signedPairing b (X e))
            d) ψ f' ≫
        listMap (fun x => toTarget (o'.1 x) (g (hc.1.edgeMap (M'.edge x))))
          (walk M' (base' f')) := by
  rw [dartPairing_toSource g d, ← dartPairing_natural M o (fun b e => toTarget b (g e))
    (fun b e => signedPairing b (Y e)) d]
  exact eraseVertex_natural hc (fun b e => toTarget b (g e)) _ ψ f'

end Slide

section Class

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)
include hbase'

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- The vertices of the graph with an edge erased are additive in each vertex of the given
graph: when a vertex of the given graph is a sum, exactly one vertex of the new graph changes,
and it is the sum of the two vertices. -/
theorem eraseEdgeVertex_add (X : E → C) {ψ ψ₁ ψ₂ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f}
    (f : F) (hψ : ∀ g, g ≠ f → ψ₁ g = ψ g ∧ ψ₂ g = ψ g) (hf : ψ f = ψ₁ f + ψ₂ f) :
    ∃ f'₀ : F',
      (∀ f', f' ≠ f'₀ →
        eraseEdgeVertex h ho hd hd' hbase X ψ₁ f' = eraseEdgeVertex h ho hd hd' hbase X ψ f' ∧
        eraseEdgeVertex h ho hd hd' hbase X ψ₂ f' = eraseEdgeVertex h ho hd hd' hbase X ψ f') ∧
      eraseEdgeVertex h ho hd hd' hbase X ψ f'₀ =
        eraseEdgeVertex h ho hd hd' hbase X ψ₁ f'₀ +
          eraseEdgeVertex h ho hd hd' hbase X ψ₂ f'₀ := by
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  have e := eraseEdgeVertex_eq hc X
  rw [e ψ, e ψ₁, e ψ₂]
  exact eraseVertex_add hc _ _ f hψ hf

omit [Field k] in
/-- The vertices of the graph with an edge erased are homogeneous in each vertex of the given
graph: when a vertex of the given graph is multiplied by a scalar, exactly one vertex of the new
graph changes, and it is multiplied by the scalar. -/
theorem eraseEdgeVertex_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (X : E → C) {ψ ψ₁ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f}
    (f : F) (c : k) (hψ : ∀ g, g ≠ f → ψ₁ g = ψ g) (hf : ψ f = c • ψ₁ f) :
    ∃ f'₀ : F',
      (∀ f', f' ≠ f'₀ →
        eraseEdgeVertex h ho hd hd' hbase X ψ₁ f' = eraseEdgeVertex h ho hd hd' hbase X ψ f') ∧
      eraseEdgeVertex h ho hd hd' hbase X ψ f'₀ =
        c • eraseEdgeVertex h ho hd hd' hbase X ψ₁ f'₀ := by
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  have e := eraseEdgeVertex_eq hc X
  rw [e ψ, e ψ₁]
  exact eraseVertex_smul hc _ _ f c hψ hf

/-- The class of the graph with an edge erased is additive in each vertex of the given
graph. -/
theorem mk_eraseEdgeVertex_add (X : E → C) {ψ ψ₁ ψ₂ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f}
    (f : F) (hψ : ∀ g, g ≠ f → ψ₁ g = ψ g ∧ ψ₂ g = ψ g) (hf : ψ f = ψ₁ f + ψ₂ f) :
    mk k M' o' base' (fun e => X (h.edgeMap e)) (eraseEdgeVertex h ho hd hd' hbase X ψ) =
      mk k M' o' base' (fun e => X (h.edgeMap e)) (eraseEdgeVertex h ho hd hd' hbase X ψ₁) +
        mk k M' o' base' (fun e => X (h.edgeMap e))
          (eraseEdgeVertex h ho hd hd' hbase X ψ₂) := by
  obtain ⟨f'₀, h1, h2⟩ := eraseEdgeVertex_add h ho hd hd' hbase hbase' X f hψ hf
  exact mk_add f'₀ h1 h2

/-- The class of the graph with an edge erased is homogeneous in each vertex of the given
graph. -/
theorem mk_eraseEdgeVertex_smul (X : E → C) {ψ ψ₁ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f}
    (f : F) (c : k) (hψ : ∀ g, g ≠ f → ψ₁ g = ψ g) (hf : ψ f = c • ψ₁ f) :
    mk k M' o' base' (fun e => X (h.edgeMap e)) (eraseEdgeVertex h ho hd hd' hbase X ψ) =
      c • mk k M' o' base' (fun e => X (h.edgeMap e))
        (eraseEdgeVertex h ho hd hd' hbase X ψ₁) := by
  obtain ⟨f'₀, h1, h2⟩ := eraseEdgeVertex_smul h ho hd hd' hbase hbase' X f c hψ hf
  exact mk_smul f'₀ c h1 h2

/-- The class of the graph with an edge erased respects the slide relation: a family of
morphisms on the strands, absorbed in the vertices of the given graph at either end of the
strands, gives the same class. -/
theorem mk_eraseEdgeVertex_slide {X Y : E → C} (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f))) :
    mk k M' o' base' (fun e => X (h.edgeMap e))
        (eraseEdgeVertex h ho hd hd' hbase X fun f =>
          ψ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base f))) =
      mk k M' o' base' (fun e => Y (h.edgeMap e))
        (eraseEdgeVertex h ho hd hd' hbase Y fun f =>
          ψ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base f))) := by
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  rw [eraseEdgeVertex_eq hc X, eraseEdgeVertex_eq hc Y, funext (eraseVertex_toSource hc g ψ),
    funext (eraseVertex_toTarget hc g ψ)]
  exact mk_slide (fun e' => g (h.edgeMap e')) _

end Class

end StringNet
