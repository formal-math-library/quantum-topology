import Canon.Lemmas.StringNet.EdgeErase
import Canon.StringNet.Cylinder

/-!
# Adding an edge under a coloured graph

Let `M'` be the combinatorial map `M` with the edge of the dart `d` erased. A coloured graph
dual to `M'` gives coloured graphs dual to `M`: the vertex in the new face of `M'` is cut in two
along a new strand across the edge of `d`. The legs of the vertex that leave the face of `d`
are joined to the new strand by a morphism, which gives the vertex in the face of `flip d`, and
the vertex in the face of `d` is a cap: the new strand turning back into these legs. This file
defines the vertices of the new graphs, for any cap and any morphism, and the linear maps that
they induce on the tensor products over the faces of the spaces of vertex colours.

## Main definitions

* `StringNet.capSource`, `StringNet.capVertex`, `StringNet.capMap`: the cap and the morphism
  made from a pair of morphisms between the colour of the new strand and the product of the
  legs.
* `StringNet.addVertex`: the vertices of the graph with an edge added.
* `StringNet.eraseEdgeTensor`: the vertices of the graph with an edge erased, as a linear map
  on the tensor product over the faces of the spaces of vertex colours.
* `StringNet.addEdgeTensor`: the sum of the graphs with an edge added over a pair of dual
  families of morphisms, as a linear map on the tensor product over the faces.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function TensorCat
open scoped TensorProduct

section Cap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The object whose morphisms to an object `x` are bent into vertices with the first leg
`x` with the sign `b`, followed by the legs `W`: the dual of `W` for `b = true`, and `W` for
`b = false`. -/
def capSource : Bool → C → C
  | true, W => Wᘁ
  | false, W => W

/-- The cap made from a pair of morphisms `β : capSource b W ⟶ x` and `β' : x ⟶ capSource b W`:
the vertex with the first leg `x` with the sign `b`, followed by the legs `W`, in which the
strand `x` turns back into the legs `W`. For `b = true` it is the coevaluation of `W` followed
by `β` on the dual of `W`; for `b = false` it is the coevaluation of `x` followed by `β'`. -/
def capVertex : ∀ (b : Bool) {W x : C} (_ : capSource b W ⟶ x) (_ : x ⟶ capSource b W),
    𝟙_ C ⟶ signed b x ⊗ W
  | true, W, _, β, _ => pivotalCoevaluation W ≫ β ▷ W
  | false, _, x, _, β' => pivotalCoevaluation x ≫ (xᘁ : C) ◁ β'

/-- The morphism from the legs `W` to the strand `x` with the sign opposite to `b`, made from a
pair of morphisms `β : capSource b W ⟶ x` and `β' : x ⟶ capSource b W`: for `b = true` the dual
of `β'` after the pivotal isomorphism of `W`, and for `b = false` the morphism `β`. -/
def capMap : ∀ (b : Bool) {W x : C} (_ : capSource b W ⟶ x) (_ : x ⟶ capSource b W),
    W ⟶ signed (!b) x
  | true, W, _, _, β' => (PivotalCategoryB.pivotalIso W).hom ≫ β'ᘁ
  | false, _, _, β, _ => β

end Cap

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The first side of the face of `M'` that a face of `M` away from the erased edge becomes is
a side of that face. -/
theorem EraseCompatible.face_base'_faceMap (hc : EraseCompatible M M' ι d o o' base base')
    (f : F) (h1 : f ≠ M.face d) (h2 : f ≠ M.face (M.flip d)) :
    M.face (ι (base' (hc.1.faceMap f))) = f := by
  obtain ⟨x, hx, hx'⟩ := hc.1.exists_faceMap_eq f
  have hfx : M.face (ι x) = f := by
    rcases hx' with h | ⟨h, -⟩
    · exact h
    · exact absurd h (not_or.2 ⟨h1, h2⟩)
  rw [hx]
  rcases (hc.1.face_eq_iff _ _).1 (hc.2.2.2.2.1 (M'.face x)) with h | ⟨-, h⟩
  · rw [h, hfx]
  · rw [hfx] at h
    exact absurd (h.imp Eq.symm Eq.symm) (not_or.2 ⟨h1, h2⟩)

/-- The face of `M'` that a face of `M` away from the erased edge becomes is not the new
face. -/
theorem EraseCompatible.not_new_faceMap (hc : EraseCompatible M M' ι d o o' base base')
    (f : F) (h1 : f ≠ M.face d) (h2 : f ≠ M.face (M.flip d)) :
    ι (base' (hc.1.faceMap f)) ≠ (M.rot⁻¹ * M.flip) d := by
  rw [Ne, ← hc.new_iff, hc.face_base'_faceMap f h1 h2]
  exact not_or.2 ⟨h1, h2⟩

/-- The face of `M'` that the face of `d` becomes is the new face. -/
theorem EraseCompatible.new_faceMap (hc : EraseCompatible M M' ι d o o' base base') :
    ι (base' (hc.1.faceMap (M.face d))) = (M.rot⁻¹ * M.flip) d := by
  rw [← hc.new_iff]
  obtain ⟨x, hx, hx'⟩ := hc.1.exists_faceMap_eq (M.face d)
  have hfx : M.face (ι x) = M.face d ∨ M.face (ι x) = M.face (M.flip d) := by
    rcases hx' with h | ⟨-, h⟩
    · exact Or.inl h
    · exact h.imp Eq.symm Eq.symm
  rw [hx]
  rcases (hc.1.face_eq_iff _ _).1 (hc.2.2.2.2.1 (M'.face x)) with h | ⟨h, -⟩
  · rw [h]
    exact hfx
  · exact h.imp Eq.symm Eq.symm

omit [Category.{v} C] [MonoidalCategory C] in
/-- The leg across the other dart of the erased edge, for a family of objects indexed by the
sign and the edge of a dart. -/
theorem obj_flip_eq (M : CombinatorialMapB D V E F) (o : Orientation M) (Q : Bool → E → C)
    (d : D) : Q (!o.1 d) (M.edge d) = Q (o.1 (M.flip d)) (M.edge (M.flip d)) := by
  rw [o.2 d, M.edge_flip_eq]

/-- The vertices of a coloured graph dual to `M` obtained from a coloured graph dual to `M'`
by adding the edge of the dart `d`, for legs given by a family `Q` of objects indexed by the
sign and the edge of a dart, a cap `c` and a morphism `m` from the legs of the face of `d`
after `d` to the leg across `flip d`. The vertex in the face of `d` is the cap, the vertex in
the face of `flip d` is the vertex in the new face of `M'` with its legs in the face of `d`
joined to the new strand by `m`, and the vertex in any other face is the vertex in that face
of `M'`. -/
noncomputable def addVertex (hc : EraseCompatible M M' ι d o o' base base') (Q : Bool → E → C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (ψ : ∀ f' : F',
      𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')))
    (f : F) : 𝟙_ C ⟶ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)) :=
  open Classical in
  if h1 : f = M.face d then c ≫ eqToHom (by rw [h1, hc.walk_face])
  else if h2 : f = M.face (M.flip d) then
    ψ (hc.1.faceMap (M.face d)) ≫ eqToHom (hc.listObj_new Q _ hc.new_faceMap) ≫
      (appIso (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail (walk M (M.flip d)).tail).hom ≫
      (m ≫ eqToHom (obj_flip_eq M o Q d)) ▷ _ ≫ eqToHom (by rw [h2, hc.walk_face_flip])
  else
    ψ (hc.1.faceMap f) ≫
      eqToHom (by rw [hc.listObj_old Q _ (hc.not_new_faceMap f h1 h2),
        hc.face_base'_faceMap f h1 h2])

/-- Every face of `M'` is used by exactly one face of `M` when an edge is added: the new face
by the face of `flip d`, and any other face by the face of `M` with the same sides. -/
theorem EraseCompatible.exists_user' (hc : EraseCompatible M M' ι d o o' base base') (f' : F') :
    ∃ f₀ : F, f₀ ≠ M.face d ∧
      (∀ f, f ≠ f₀ → f ≠ M.face d →
        (f = M.face (M.flip d) → hc.1.faceMap (M.face d) ≠ f') ∧
        (f ≠ M.face (M.flip d) → hc.1.faceMap f ≠ f')) ∧
      ((f₀ = M.face (M.flip d) ∧ hc.1.faceMap (M.face d) = f') ∨
        (f₀ ≠ M.face (M.flip d) ∧ hc.1.faceMap f₀ = f')) := by
  have hF12 : hc.1.faceMap (M.face d) = hc.1.faceMap (M.face (M.flip d)) :=
    (hc.1.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  by_cases hnew : hc.1.faceMap (M.face d) = f'
  · refine ⟨M.face (M.flip d), hc.1.face_ne.symm, fun f hf hf1 => ⟨fun h => absurd h hf,
      fun _ h => ?_⟩, Or.inl ⟨rfl, hnew⟩⟩
    rw [← hnew, hc.1.faceMap_eq_iff] at h
    rcases h with h | ⟨h, -⟩
    · exact hf1 h
    · exact h.elim hf1 hf
  · obtain ⟨f₀, rfl⟩ := hc.1.faceMap_surjective f'
    have h1 : f₀ ≠ M.face d := fun h => hnew (by rw [h])
    have h2 : f₀ ≠ M.face (M.flip d) := fun h => hnew (by rw [h, hF12])
    refine ⟨f₀, h1, fun f hf hf1 => ⟨fun _ => hnew, fun hf2 h => ?_⟩, Or.inr ⟨h2, rfl⟩⟩
    rw [hc.1.faceMap_eq_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact hf h
    · exact h.elim h1 h2

section Additive

variable [Preadditive C]

/-- The vertices of the graph with an edge added are additive in each vertex of the given
graph: when a vertex of the given graph is a sum, exactly one vertex of the new graph changes,
and it is the sum of the two vertices. -/
theorem addVertex_add (hc : EraseCompatible M M' ι d o o' base base') (Q : Bool → E → C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    {ψ ψ₁ ψ₂ : ∀ f' : F',
      𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))}
    (f' : F') (h : ∀ g, g ≠ f' → ψ₁ g = ψ g ∧ ψ₂ g = ψ g) (hf : ψ f' = ψ₁ f' + ψ₂ f') :
    ∃ f₀ : F,
      (∀ f, f ≠ f₀ → addVertex hc Q c m ψ₁ f = addVertex hc Q c m ψ f ∧
        addVertex hc Q c m ψ₂ f = addVertex hc Q c m ψ f) ∧
      addVertex hc Q c m ψ f₀ = addVertex hc Q c m ψ₁ f₀ + addVertex hc Q c m ψ₂ f₀ := by
  obtain ⟨f₀, hf₀, hout, hin⟩ := hc.exists_user' f'
  refine ⟨f₀, fun f hne => ?_, ?_⟩
  · by_cases h1 : f = M.face d
    · simp only [addVertex, dif_pos h1, and_self]
    · by_cases h2 : f = M.face (M.flip d)
      · have hu := (hout f hne h1).1 h2
        simp only [addVertex, dif_neg h1, dif_pos h2]
        rw [(h _ hu).1, (h _ hu).2]
        exact ⟨rfl, rfl⟩
      · have hu := (hout f hne h1).2 h2
        simp only [addVertex, dif_neg h1, dif_neg h2]
        rw [(h _ hu).1, (h _ hu).2]
        exact ⟨rfl, rfl⟩
  · rcases hin with ⟨h2, hu⟩ | ⟨h2, hu⟩
    · subst hu
      simp only [addVertex, dif_neg hf₀, dif_pos h2]
      rw [hf, Preadditive.add_comp]
    · subst hu
      simp only [addVertex, dif_neg hf₀, dif_neg h2]
      rw [hf, Preadditive.add_comp]

variable {k : Type w} [Semiring k] [Linear k C]

/-- The vertices of the graph with an edge added are homogeneous in each vertex of the given
graph: when a vertex of the given graph is multiplied by a scalar, exactly one vertex of the new
graph changes, and it is multiplied by the scalar. -/
theorem addVertex_smul (hc : EraseCompatible M M' ι d o o' base base') (Q : Bool → E → C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    {ψ ψ₁ : ∀ f' : F',
      𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f'))}
    (f' : F') (a : k) (h : ∀ g, g ≠ f' → ψ₁ g = ψ g) (hf : ψ f' = a • ψ₁ f') :
    ∃ f₀ : F,
      (∀ f, f ≠ f₀ → addVertex hc Q c m ψ₁ f = addVertex hc Q c m ψ f) ∧
      addVertex hc Q c m ψ f₀ = a • addVertex hc Q c m ψ₁ f₀ := by
  obtain ⟨f₀, hf₀, hout, hin⟩ := hc.exists_user' f'
  refine ⟨f₀, fun f hne => ?_, ?_⟩
  · by_cases h1 : f = M.face d
    · simp only [addVertex, dif_pos h1]
    · by_cases h2 : f = M.face (M.flip d)
      · have hu := (hout f hne h1).1 h2
        simp only [addVertex, dif_neg h1, dif_pos h2]
        rw [h _ hu]
      · have hu := (hout f hne h1).2 h2
        simp only [addVertex, dif_neg h1, dif_neg h2]
        rw [h _ hu]
  · rcases hin with ⟨h2, hu⟩ | ⟨h2, hu⟩
    · subst hu
      simp only [addVertex, dif_neg hf₀, dif_pos h2]
      rw [hf, Linear.smul_comp]
    · subst hu
      simp only [addVertex, dif_neg hf₀, dif_neg h2]
      rw [hf, Linear.smul_comp]

end Additive

end Vertex

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The pure tensor of the vertices of the graph with an edge added, as a multilinear map of
the vertices of the given graph. -/
noncomputable def addVertexMultilinear (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d)) :
    MultilinearMap k
      (fun f' : F' =>
        𝟙_ C ⟶ listObj (fun x => Q (o'.1 x) (hc.1.edgeMap (M'.edge x))) (walk M' (base' f')))
      (⨂[k] f : F, (𝟙_ C ⟶ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)))) where
  toFun ψ := PiTensorProduct.tprod k (addVertex hc Q c m ψ)
  map_update_add' := by
    intro _ ψ f' x y
    obtain ⟨f₀, h1, h2⟩ := addVertex_add hc Q c m (ψ := update ψ f' (x + y))
      (ψ₁ := update ψ f' x) (ψ₂ := update ψ f' y) f'
      (fun g hg => ⟨by rw [update_of_ne hg, update_of_ne hg],
        by rw [update_of_ne hg, update_of_ne hg]⟩)
      (by rw [update_self, update_self, update_self])
    exact tprod_add_of_eq_on k f₀ h1 h2
  map_update_smul' := by
    intro _ ψ f' a x
    obtain ⟨f₀, h1, h2⟩ := addVertex_smul hc Q c m (ψ := update ψ f' (a • x))
      (ψ₁ := update ψ f' x) f' a (fun g hg => by rw [update_of_ne hg, update_of_ne hg])
      (by rw [update_self, update_self])
    exact tprod_smul_of_eq_on k f₀ a h1 h2

end Tensor

section EdgeTensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- The vertex colours of the graph with an edge erased, as a linear map of the vertex colours
of the given graph on the tensor product over the faces: the tensor product of the vertices in
the two faces at the erased edge goes to their contraction along the strand across the edge
(`StringNet.eraseEdgeVertex`), and the other vertices are kept. -/
noncomputable def eraseEdgeTensor (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) →ₗ[k]
      ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => X (h.edgeMap e)) f) :=
  PiTensorProduct.lift
    { toFun := fun ψ => PiTensorProduct.tprod k (eraseEdgeVertex h ho hd hd' hbase X ψ)
      map_update_add' := by
        intro _ ψ f x y
        obtain ⟨f'₀, h1, h2⟩ := eraseEdgeVertex_add h ho hd hd' hbase hbase' X
          (ψ := update ψ f (x + y)) (ψ₁ := update ψ f x) (ψ₂ := update ψ f y) f
          (fun g hg => ⟨by rw [update_of_ne hg, update_of_ne hg],
            by rw [update_of_ne hg, update_of_ne hg]⟩)
          (by rw [update_self, update_self, update_self])
        exact tprod_add_of_eq_on k f'₀ h1 h2
      map_update_smul' := by
        intro _ ψ f a x
        obtain ⟨f'₀, h1, h2⟩ := eraseEdgeVertex_smul h ho hd hd' hbase hbase' X
          (ψ := update ψ f (a • x)) (ψ₁ := update ψ f x) f a
          (fun g hg => by rw [update_of_ne hg, update_of_ne hg])
          (by rw [update_self, update_self])
        exact tprod_smul_of_eq_on k f'₀ a h1 h2 }

/-- The value of `StringNet.eraseEdgeTensor` on a pure tensor. -/
@[simp]
theorem eraseEdgeTensor_tprod (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    eraseEdgeTensor k h ho hd hd' hbase hbase' X (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k (eraseEdgeVertex h ho hd hd' hbase X ψ) :=
  PiTensorProduct.lift.tprod _

end EdgeTensor

section AddTensor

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

/-- The vertex colours of the graphs with an edge added, as a linear map on the tensor product
over the faces, for a colouring `X` of the edges of `M`: the sum, over the members `β`, with
dual members `β'`, of a family of morphisms between the colour of the new strand and the
product of the legs of the face of `d` after `d` (`StringNet.capSource`) which has a dual
family for the trace pairing, of the graph with the cap of `β`, `β'` in the face of `d`
(`StringNet.capVertex`) and, in the face of `flip d`, the vertex of the new face of `M'` with
its legs in the face of `d` joined to the new strand by the morphism of `β`, `β'`
(`StringNet.capMap`); the other vertices are kept (`StringNet.addVertex`). -/
noncomputable def addEdgeTensor (X : E → C) :
    (⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => X (h.edgeMap e)) f)) →ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f) :=
  ∑ α : Fin (Module.finrank k
      (capSource (o.1 d) (listObj (leg M o X) (walk M d).tail) ⟶ X (M.edge d))),
    PiTensorProduct.lift
      (addVertexMultilinear k (⟨h, ho, hd, hd', hbase', hbase⟩ :
          EraseCompatible M M' ι d o o' base base') (fun b e => signed b (X e))
        (capVertex (o.1 d) (traceBasis k _ _ α) (traceDualBasis k _ _ α))
        (capMap (o.1 d) (traceBasis k _ _ α) (traceDualBasis k _ _ α)))

end AddTensor

end StringNet
