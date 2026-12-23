import Canon.Lemmas.StringNet.CapLoop
import Canon.Lemmas.StringNet.MergeDress
import Canon.Lemmas.StringNet.StateSpace

/-!
# Adding an edge and erasing it again: the sum over the labels of the edge

Let `M'` be the combinatorial map `M` with the edge of the dart `d` erased. When an edge is
added under a coloured graph dual to `M'` and erased again, the new strand leaves the legs of a
vertex and turns back into them. This file computes the resulting vertex colours on the tensor
products over the faces, and sums over the labels of the new edge: the sum, weighted by the
dimensions of the labels, is the identity of the state space of `M'`, by the completeness
relation of the fusion category.

## Main definitions and results

* `StringNet.splitConj`: the endomorphism of a tensor product along a list given by an
  endomorphism of the tensor product along its first part.
* `StringNet.eraseVertex_addVertex_eq_update`: the vertices of a coloured graph after an edge
  is added and erased again.
* `StringNet.eraseEdgeTensor_addEdgeTensor_tprod`: the same for the sum over the dual bases,
  on a pure tensor.
* `StringNet.sum_scalarDim_smul_labelIncl_eraseEdgeTensor_addEdgeTensor`: on a pure tensor in
  the summand of a labelling of the edges of `M'`, the sum over the labellings of the edges of
  `M`, weighted by the dimension of the label of the new edge, of the tensors with the edge
  added and erased again is the given tensor.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function TensorCat
open scoped TensorProduct

section Split

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L L' : Type w}

/-- The endomorphism of the tensor product of a family of objects along a list `W` made of two
parts `A` and `B` given by an endomorphism of the tensor product along the part `A`. -/
def splitConj (P : L → C) {W A B : List L} (hW : W = A ++ B)
    (t : listObj P A ⟶ listObj P A) : listObj P W ⟶ listObj P W :=
  eqToHom (congrArg (listObj P) hW) ≫ (appIso P A B).hom ≫ t ▷ listObj P B ≫
    (appIso P A B).inv ≫ eqToHom (congrArg (listObj P) hW.symm)

/-- The identity of the first part of a list gives the identity. -/
@[simp]
theorem splitConj_id (P : L → C) {W A B : List L} (hW : W = A ++ B) :
    splitConj P hW (𝟙 _) = 𝟙 _ := by
  subst hW
  simp [splitConj]

/-- An endomorphism of the first part of a list of two parts, between the equalities of the
tensor products of two families of objects that agree along a function, is the endomorphism
given by the transported endomorphism of the first part. -/
theorem eqToHom_comp_appIso_conj {P' : L' → C} {P : L → C} {ι : L' → L}
    (hP : ∀ x, P' x = P (ι x)) {W' A' B' : List L'} (hW' : W' = A' ++ B') {A B : List L}
    (hA : A'.map ι = A) (hB : B'.map ι = B) (t : listObj P A ⟶ listObj P A)
    (h : listObj P' W' = listObj P (A ++ B)) :
    eqToHom h ≫ (appIso P A B).hom ≫ t ▷ listObj P B ≫ (appIso P A B).inv ≫ eqToHom h.symm =
      splitConj P' hW' (eqToHom (listObj_eq_of_map hP hA) ≫ t ≫
        eqToHom (listObj_eq_of_map hP hA).symm) := by
  subst hW' hA hB
  have key : ∀ {X X' Y Y' : C} (hX : X' = X) (hY : Y' = Y) (e : X' ⊗ Y' = X ⊗ Y)
      (t : X ⟶ X), eqToHom e.symm ≫ (eqToHom hX ≫ t ≫ eqToHom hX.symm) ▷ Y' ≫ eqToHom e =
        t ▷ Y := by
    intro X X' Y Y' hX hY e t
    subst hX hY
    simp
  have e₂ : listObj P' A' ⊗ listObj P' B' = listObj P (A'.map ι) ⊗ listObj P (B'.map ι) :=
    congrArg₂ (fun X Y : C => X ⊗ Y) (listObj_eq_of_map hP rfl) (listObj_eq_of_map hP rfl)
  simp only [splitConj, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [appIso_hom_map ι hP A' B' h e₂.symm, appIso_inv_eq_of_map ι hP rfl rfl e₂ h.symm,
    ← key (listObj_eq_of_map hP rfl) (listObj_eq_of_map hP rfl) e₂ t]
  simp only [Category.assoc]

end Split

section SplitLinear

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {L : Type w}

/-- The endomorphism given by a sum of endomorphisms of the first part of a list is the sum
of the endomorphisms. -/
theorem splitConj_sum (P : L → C) {W A B : List L} (hW : W = A ++ B) {J : Type*}
    (s : Finset J) (t : J → (listObj P A ⟶ listObj P A)) :
    splitConj P hW (∑ j ∈ s, t j) = ∑ j ∈ s, splitConj P hW (t j) := by
  simp only [splitConj, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The endomorphism given by a multiple of an endomorphism of the first part of a list is
the multiple of the endomorphism. -/
theorem splitConj_smul {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C] (P : L → C)
    {W A B : List L} (hW : W = A ++ B) (a : k) (t : listObj P A ⟶ listObj P A) :
    splitConj P hW (a • t) = a • splitConj P hW t := by
  simp only [splitConj, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The endomorphism of the tensor product along a list given by an endomorphism of the
tensor product along its first part, as a linear map. -/
def splitConjLinear (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C] (P : L → C)
    {W A B : List L} (hW : W = A ++ B) :
    (listObj P A ⟶ listObj P A) →ₗ[k] (listObj P W ⟶ listObj P W) where
  toFun := splitConj P hW
  map_add' t t' := by
    simp only [splitConj, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' a t := splitConj_smul P hW a t

end SplitLinear

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The first sides of the new face of `M'` are the sides of the face of `d` after `d`. -/
theorem EraseCompatible.map_take_walk (hc : EraseCompatible M M' ι d o o' base base') :
    ((walk M' (base' (hc.1.faceMap (M.face d)))).take (walk M d).tail.length).map ι =
      (walk M d).tail := by
  rw [List.map_take, hc.map_walk_new _ hc.new_faceMap, List.take_left']
  rfl

/-- The last sides of the new face of `M'` are the sides of the face of `flip d` after
`flip d`. -/
theorem EraseCompatible.map_drop_walk (hc : EraseCompatible M M' ι d o o' base base') :
    ((walk M' (base' (hc.1.faceMap (M.face d)))).drop (walk M d).tail.length).map ι =
      (walk M (M.flip d)).tail := by
  rw [List.map_drop, hc.map_walk_new _ hc.new_faceMap, List.drop_left']
  rfl

/-- The product of the legs of the new face of `M'` along its first sides is the product of
the legs of the face of `d` after `d`. -/
theorem EraseCompatible.listObj_take (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C) :
    listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x)))
        ((walk M' (base' (hc.1.faceMap (M.face d)))).take (walk M d).tail.length) =
      listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail :=
  listObj_eq_of_map (hc.obj_eq Q) hc.map_take_walk

/-- Adding an edge under a coloured graph and erasing it again changes only the vertex in the
face across which the edge was added: its legs in the face of `d` go to the new strand by the
morphism `m` and come back by the mate of the cap `c` under the pairing of the strand. -/
theorem eraseVertex_addVertex_eq_update [DecidableEq F']
    (hc : EraseCompatible M M' ι d o o' base base') (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (ψ : ∀ f' : F',
      𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))) :
    eraseVertex hc Q ev (addVertex hc Q c m ψ) =
      update ψ (hc.1.faceMap (M.face d))
        (ψ (hc.1.faceMap (M.face d)) ≫
          splitConj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x)))
            (List.take_append_drop (walk M d).tail.length
              (walk M' (base' (hc.1.faceMap (M.face d))))).symm
            (eqToHom (hc.listObj_take Q) ≫
              (m ≫ eqToHom (obj_flip_eq M o Q d) ≫ contractLeg ev c) ≫
              eqToHom (hc.listObj_take Q).symm)) := by
  rw [← eqToHom_comp_appIso_conj (hc.obj_eq Q) _ hc.map_take_walk hc.map_drop_walk _
    (hc.listObj_new Q _ hc.new_faceMap)]
  funext f'
  by_cases hf : f' = hc.1.faceMap (M.face d)
  · subst hf
    rw [update_self, ← Category.assoc m]
    exact eraseVertex_addVertex_of_new hc Q ev c m ψ _ hc.new_faceMap
  · rw [update_of_ne hf]
    exact eraseVertex_addVertex_of_old hc Q ev c m ψ f' fun hx =>
      hf (hc.eq_faceMap_of_new f' hx)

end Vertex

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- The mate of a vertex under the pairing of the two legs of the strand across the edge of
a dart `d` is the mate under the pairing of the strand with the sign of `d`. -/
theorem eqToHom_comp_contractLeg_legPairing (X : E → C) (d : D) {W : C}
    (φ : 𝟙_ C ⟶ leg M o X d ⊗ W) :
    eqToHom (obj_flip_eq M o (fun b e => signed b (X e)) d) ≫
        contractLeg (legPairing o X d) φ =
      contractLeg (signedPairing (o.1 d) (X (M.edge d))) φ := by
  have key : ∀ {B₀ B₁ A : C} (hB : B₀ = B₁) (h : B₁ ⊗ A = B₀ ⊗ A) (e : B₀ ⊗ A ⟶ 𝟙_ C)
      (φ : 𝟙_ C ⟶ A ⊗ W), eqToHom hB ≫ contractLeg (eqToHom h ≫ e) φ = contractLeg e φ := by
    intro B₀ B₁ A hB h e φ
    subst hB
    simp
  exact key _ _ _ φ

end Pairing

section Tensor

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- Adding an edge and erasing it again, on a pure tensor of vertex colours for a colouring
`X` of the edges: the vertex colour of the face across which the edge was added is followed by
the endomorphism of its legs in the face of `d` made by a strand of the colour of the new
edge that leaves these legs and turns back into them (`StringNet.capLoop`). -/
theorem eraseEdgeTensor_addEdgeTensor_tprod [DecidableEq F'] (X : E → C)
    (ψ : ∀ f', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => X (h.edgeMap e)) f') :
    eraseEdgeTensor k h ho hd hd' hbase hbase' X
        (addEdgeTensor k h ho hd hd' hbase hbase' X (PiTensorProduct.tprod k ψ)) =
      PiTensorProduct.tprod k (update ψ (h.faceMap (M.face d)) (ψ (h.faceMap (M.face d)) ≫
        splitConj (leg M' o' fun e => X (h.edgeMap e))
          (List.take_append_drop (walk M d).tail.length
            (walk M' (base' (h.faceMap (M.face d))))).symm
          (eqToHom (EraseCompatible.listObj_take (⟨h, ho, hd, hd', hbase', hbase⟩ :
              EraseCompatible M M' ι d o o' base base') fun b e => signed b (X e)) ≫
            capLoop k (o.1 d) (listObj (leg M o X) (walk M d).tail) (X (M.edge d)) ≫
            eqToHom (EraseCompatible.listObj_take (⟨h, ho, hd, hd', hbase', hbase⟩ :
              EraseCompatible M M' ι d o o' base base') fun b e => signed b (X e)).symm))) := by
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  have h1 : addEdgeTensor k h ho hd hd' hbase hbase' X (PiTensorProduct.tprod k ψ) =
      ∑ α, PiTensorProduct.tprod k (addVertex hc (fun b e => signed b (X e))
        (capVertex (o.1 d) (traceBasis k _ _ α) (traceDualBasis k _ _ α))
        (capMap (o.1 d) (traceBasis k _ _ α) (traceDualBasis k _ _ α)) ψ) := by
    rw [addEdgeTensor, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun α _ => PiTensorProduct.lift.tprod ψ
  rw [h1, map_sum]
  have h2 : ∀ α, eraseEdgeTensor k h ho hd hd' hbase hbase' X
      (PiTensorProduct.tprod k (addVertex hc (fun b e => signed b (X e))
        (capVertex (o.1 d) (traceBasis k _ _ α) (traceDualBasis k _ _ α))
        (capMap (o.1 d) (traceBasis k _ _ α) (traceDualBasis k _ _ α)) ψ)) =
      PiTensorProduct.tprod k (update ψ (h.faceMap (M.face d)) (ψ (h.faceMap (M.face d)) ≫
        splitConj (leg M' o' fun e => X (h.edgeMap e))
          (List.take_append_drop (walk M d).tail.length
            (walk M' (base' (h.faceMap (M.face d))))).symm
          (eqToHom (hc.listObj_take fun b e => signed b (X e)) ≫
            (capMap (o.1 d) (traceBasis k _ _ α) (traceDualBasis k _ _ α) ≫
              contractLeg (signedPairing (o.1 d) (X (M.edge d)))
                (capVertex (o.1 d) (traceBasis k _ _ α) (traceDualBasis k _ _ α))) ≫
            eqToHom (hc.listObj_take fun b e => signed b (X e)).symm))) := by
    intro α
    rw [eraseEdgeTensor_tprod, eraseEdgeVertex_eq hc, eraseVertex_addVertex_eq_update,
      eqToHom_comp_contractLeg_legPairing]
  rw [Finset.sum_congr rfl fun α _ => h2 α, ← MultilinearMap.map_update_sum]
  congr 2
  rw [capLoop, Preadditive.sum_comp, Preadditive.comp_sum, splitConj_sum, Preadditive.comp_sum]

end Tensor

section Sum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- Adding an edge to the component of a vector of the summand of a labelling `l'` of the
edges of `M'` in the summand of the restriction of a labelling `l` of the edges of `M`, and
erasing it again, gives zero when the restriction of `l` is not `l'`. -/
theorem labelIncl_eraseEdgeTensor_addEdgeTensor_of_ne (l : E → SimpleClass C)
    (l' : E' → SimpleClass C) (hl : (fun e => l (h.edgeMap e)) ≠ l')
    (y : labelSpace k C M' o' base' l') :
    labelIncl k C M' o' base' (fun e => l (h.edgeMap e))
        (eraseEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
          (addEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
            (labelProj k C M' o' base' (fun e => l (h.edgeMap e))
              (labelIncl k C M' o' base' l' y)))) = 0 := by
  rw [labelProj_labelIncl_of_ne fun h' => hl h'.symm]
  exact (congrArg (fun z => labelIncl k C M' o' base' (fun e => l (h.edgeMap e))
      (eraseEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out) z))
    (map_zero (addEdgeTensor k h ho hd hd' hbase hbase' fun e => (l e).out))).trans
    ((congrArg (labelIncl k C M' o' base' fun e => l (h.edgeMap e))
      (map_zero (eraseEdgeTensor k h ho hd hd' hbase hbase' fun e => (l e).out))).trans
      (map_zero _))

/-- Adding an edge and erasing it again, on a pure tensor of vertex colours in the summand of
a labelling `l'` of the edges of `M'`, for a labelling `l` of the edges of `M` that restricts
to `l'`: the vertex colour of the face across which the edge was added is followed by the
endomorphism of its legs in the face of `d` made by a strand of the colour of the new edge
that leaves these legs and turns back into them. -/
theorem labelIncl_eraseEdgeTensor_addEdgeTensor [DecidableEq F'] (l : E → SimpleClass C)
    (l' : E' → SimpleClass C) (hl : (fun e => l (h.edgeMap e)) = l')
    (ψ : ∀ f', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l' e).out) f')
    (hA : listObj (leg M' o' fun e => (l' e).out)
        ((walk M' (base' (h.faceMap (M.face d)))).take (walk M d).tail.length) =
      listObj (leg M o fun e => (l e).out) (walk M d).tail) :
    labelIncl k C M' o' base' (fun e => l (h.edgeMap e))
        (eraseEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
          (addEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
            (labelProj k C M' o' base' (fun e => l (h.edgeMap e))
              (labelIncl k C M' o' base' l' (PiTensorProduct.tprod k ψ))))) =
      labelIncl k C M' o' base' l' (PiTensorProduct.tprod k
        (update ψ (h.faceMap (M.face d)) (ψ (h.faceMap (M.face d)) ≫
          splitConj (leg M' o' fun e => (l' e).out)
            (List.take_append_drop (walk M d).tail.length
              (walk M' (base' (h.faceMap (M.face d))))).symm
            (eqToHom hA ≫
              capLoop k (o.1 d) (listObj (leg M o fun e => (l e).out) (walk M d).tail)
                (l (M.edge d)).out ≫ eqToHom hA.symm)))) := by
  subst hl
  refine congrArg (labelIncl k C M' o' base' fun e => l (h.edgeMap e)) (Eq.trans ?_
    (eraseEdgeTensor_addEdgeTensor_tprod k h ho hd hd' hbase hbase' (fun e => (l e).out) ψ))
  exact congrArg
    (fun z : labelSpace k C M' o' base' (fun e => l (h.edgeMap e)) =>
      eraseEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
        (addEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out) z))
    (labelProj_labelIncl_self (fun e => l (h.edgeMap e)) (PiTensorProduct.tprod k ψ))

/-- **Completeness for an edge that is added and erased**, on a pure tensor of vertex colours
in the summand of a labelling `l'` of the edges of `M'`: the sum over the labellings `l` of the
edges of `M`, weighted by the dimension of the label of the new edge, of the tensor with the
edge added and erased again, for the component in the summand of the restriction of `l`, is
the given tensor. Only the labellings that restrict to `l'` contribute, one for every label of
the new edge, and their sum is the completeness relation for the strand that leaves the legs
of a vertex and turns back into them. -/
theorem sum_scalarDim_smul_labelIncl_eraseEdgeTensor_addEdgeTensor
    [Fintype (E → SimpleClass C)] (l' : E' → SimpleClass C)
    (ψ : ∀ f', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l' e).out) f') :
    ∑ l : E → SimpleClass C, PivotalCategoryB.scalarDim k (l (M.edge d)).out •
        labelIncl k C M' o' base' (fun e => l (h.edgeMap e))
          (eraseEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
            (addEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
              (labelProj k C M' o' base' (fun e => l (h.edgeMap e))
                (labelIncl k C M' o' base' l' (PiTensorProduct.tprod k ψ))))) =
      labelIncl k C M' o' base' l' (PiTensorProduct.tprod k ψ) := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  -- the labellings of the edges of `M` that restrict to `l'`
  have hnot : ¬ ∃ e', h.edgeMap e' = M.edge d := fun ⟨e', he'⟩ => by
    have hmem : M.edge d ∈ Set.range h.edgeMap := ⟨e', he'⟩
    rw [h.range_edgeMap] at hmem
    exact hmem rfl
  have hext1 : ∀ x : SimpleClass C,
      (fun e' => Function.extend h.edgeMap l' (fun _ => x) (h.edgeMap e')) = l' := fun x =>
    funext fun e' => h.edgeMap_injective.extend_apply _ _ _
  have hext2 : ∀ x : SimpleClass C,
      Function.extend h.edgeMap l' (fun _ => x) (M.edge d) = x :=
    fun x => Function.extend_apply' _ _ _ hnot
  have hext3 : ∀ l : E → SimpleClass C, (fun e' => l (h.edgeMap e')) = l' →
      Function.extend h.edgeMap l' (fun _ => l (M.edge d)) = l := by
    intro l hl
    funext e
    by_cases he : e = M.edge d
    · rw [he, hext2]
    · obtain ⟨e', rfl⟩ : e ∈ Set.range h.edgeMap := by
        rw [h.range_edgeMap]
        exact he
      rw [h.edgeMap_injective.extend_apply, ← hl]
  have hinj : Function.Injective
      fun x : SimpleClass C => Function.extend h.edgeMap l' fun _ => x := fun x y hxy => by
    have hxy' : Function.extend h.edgeMap l' (fun _ => x) (M.edge d) =
        Function.extend h.edgeMap l' (fun _ => y) (M.edge d) := congrFun hxy (M.edge d)
    rwa [hext2, hext2] at hxy'
  have hA : ∀ x : SimpleClass C, listObj (leg M' o' fun e => (l' e).out)
        ((walk M' (base' (h.faceMap (M.face d)))).take (walk M d).tail.length) =
      listObj (leg M o fun e => (Function.extend h.edgeMap l' (fun _ => x) e).out)
        (walk M d).tail := fun x =>
    (congrArg (fun l'' : E' → SimpleClass C => listObj (leg M' o' fun e => (l'' e).out)
      ((walk M' (base' (h.faceMap (M.face d)))).take (walk M d).tail.length))
      (hext1 x).symm).trans
      (hc.listObj_take fun b e => signed b (Function.extend h.edgeMap l' (fun _ => x) e).out)
  refine (Fintype.sum_of_injective _ hinj (fun x => _) _ ?_ fun x => rfl).symm.trans ?_
  · intro l hl
    have hne : (fun e => l (h.edgeMap e)) ≠ l' := fun hl' => hl ⟨l (M.edge d), hext3 l hl'⟩
    exact (congrArg (fun z => PivotalCategoryB.scalarDim k (l (M.edge d)).out • z)
      (labelIncl_eraseEdgeTensor_addEdgeTensor_of_ne k h ho hd hd' hbase hbase' l l' hne
        (PiTensorProduct.tprod k ψ))).trans (smul_zero _)
  · have hterm : ∀ x : SimpleClass C,
        PivotalCategoryB.scalarDim k
            (Function.extend h.edgeMap l' (fun _ => x) (M.edge d)).out •
          labelIncl k C M' o' base'
            (fun e => Function.extend h.edgeMap l' (fun _ => x) (h.edgeMap e))
            (eraseEdgeTensor k h ho hd hd' hbase hbase'
              (fun e => (Function.extend h.edgeMap l' (fun _ => x) e).out)
              (addEdgeTensor k h ho hd hd' hbase hbase'
                (fun e => (Function.extend h.edgeMap l' (fun _ => x) e).out)
                (labelProj k C M' o' base'
                  (fun e => Function.extend h.edgeMap l' (fun _ => x) (h.edgeMap e))
                  (labelIncl k C M' o' base' l' (PiTensorProduct.tprod k ψ))))) =
          PivotalCategoryB.scalarDim k x.out •
            labelIncl k C M' o' base' l' (PiTensorProduct.tprod k
              (update ψ (h.faceMap (M.face d)) (ψ (h.faceMap (M.face d)) ≫
                splitConj (leg M' o' fun e => (l' e).out)
                  (List.take_append_drop (walk M d).tail.length
                    (walk M' (base' (h.faceMap (M.face d))))).symm
                  (eqToHom (hA x) ≫
                    capLoop k (o.1 d)
                      (listObj (leg M o fun e =>
                        (Function.extend h.edgeMap l' (fun _ => x) e).out) (walk M d).tail)
                      x.out ≫ eqToHom (hA x).symm)))) := by
      intro x
      have hV := labelIncl_eraseEdgeTensor_addEdgeTensor k h ho hd hd' hbase hbase'
        (Function.extend h.edgeMap l' fun _ => x) l' (hext1 x) ψ (hA x)
      rw [hext2 x] at hV
      rw [hext2 x]
      exact congrArg _ hV
    refine (Finset.sum_congr rfl fun x _ => hterm x).trans ?_
    have hsum := sum_scalarDim_smul_eqToHom_comp_capLoop k (o.1 d)
      (fun x : SimpleClass C => listObj
        (leg M o fun e => (Function.extend h.edgeMap l' (fun _ => x) e).out) (walk M d).tail) hA
    let Φ : (listObj (leg M' o' fun e => (l' e).out)
          ((walk M' (base' (h.faceMap (M.face d)))).take (walk M d).tail.length) ⟶
        listObj (leg M' o' fun e => (l' e).out)
          ((walk M' (base' (h.faceMap (M.face d)))).take (walk M d).tail.length)) →ₗ[k]
        labelSumSpace k C M' o' base' :=
      labelIncl k C M' o' base' l' ∘ₗ
        (PiTensorProduct.tprod k).toLinearMap ψ (h.faceMap (M.face d)) ∘ₗ
        Linear.leftComp k _ (ψ (h.faceMap (M.face d))) ∘ₗ
        splitConjLinear k (leg M' o' fun e => (l' e).out)
          (List.take_append_drop (walk M d).tail.length
            (walk M' (base' (h.faceMap (M.face d))))).symm
    have hΦ : ∀ t, Φ t = labelIncl k C M' o' base' l' (PiTensorProduct.tprod k
        (update ψ (h.faceMap (M.face d)) (ψ (h.faceMap (M.face d)) ≫
          splitConj (leg M' o' fun e => (l' e).out)
            (List.take_append_drop (walk M d).tail.length
              (walk M' (base' (h.faceMap (M.face d))))).symm t))) := fun t => rfl
    calc _ = ∑ x : SimpleClass C, PivotalCategoryB.scalarDim k x.out • Φ (eqToHom (hA x) ≫
          capLoop k (o.1 d) (listObj (leg M o fun e =>
            (Function.extend h.edgeMap l' (fun _ => x) e).out) (walk M d).tail) x.out ≫
          eqToHom (hA x).symm) := rfl
      _ = Φ (𝟙 _) := by
          rw [← hsum, map_sum]
          exact Finset.sum_congr rfl fun x _ => (map_smul _ _ _).symm
      _ = _ := by
          rw [hΦ, splitConj_id, Category.comp_id, update_eq_self]

end Sum

end StringNet
