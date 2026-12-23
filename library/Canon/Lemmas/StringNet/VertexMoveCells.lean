import Canon.CombinatorialMap.Move
import Canon.StringNet.StateSpace
import Canon.Lemmas.CombinatorialMap.VertexErasureWalk
import Canon.Lemmas.StringNet.BlockMap
import Canon.Lemmas.StringNet.CylinderCells

/-!
# The cells of the erasure of a vertex of a cell decomposition

When a vertex of valency two is erased from a cell decomposition, the two edges that met there
become one edge. A coloured graph dual to the old decomposition has one strand across each of
the two edges; seen in the new decomposition these are two parallel strands across the new
edge, and the local relations of string nets make one strand of them, coloured by the tensor
product of their colours. This file defines the coloured graph dual to the new decomposition
that is obtained in this way, and the operators between the state spaces of the two
decompositions that the Turaev–Viro state sum assigns to the cells that are added to a cylinder
when the vertex is erased or added, for any weights of the labels and of the vertex.

## Main definitions

* `StringNet.eraseVertexColour`: the colours of the strands after the vertex is erased.
* `StringNet.erasedVertexGraph`: the coloured graph dual to the decomposition with the vertex
  erased.
* `StringNet.weightedEraseVertex`, `StringNet.weightedAddVertex`: the operators of the cells of
  the erasure of the vertex and of its inverse, with weights `r` and `Dg`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Bundle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  (M : CombinatorialMapB D V E F) {M' : CombinatorialMapB D' V' E' F'} (ι : D' → D) (d : D)

/-- Whether the dart `x` of the map with the vertex of `d` erased is an end of the edge made of
the two edges at the erased vertex: in the old map it is the far end `flip d` or
`flip (rot d)` of one of these two edges. -/
noncomputable def isMerged (x : D') : Bool :=
  open Classical in decide (ι x = M.flip d ∨ ι x = M.flip (M.rot d))

/-- The sides in the old map of a side of a face of the new map: the side `y` alone, or, when
the side is an end of the merged edge, `y` and the side after it along the face. -/
def sides : Bool → D → List D
  | true, y => [y, (M.rot⁻¹ * M.flip) y]
  | false, y => [y]

/-- The colour of one strand, or the tensor product of the colours of two parallel strands
taken as one strand. -/
def mergeColour : Bool → C → C → C
  | true, A, Z => A ⊗ Z
  | false, A, _ => A

/-- The colours of the strands of the graph dual to the map with the vertex of `d` erased,
found from a colouring `X` of the edges of the old map. The strand across the edge made of the
two edges at the erased vertex is coloured by the tensor product of their two colours, in the
order in which the strand from the left of the positive dart of the new edge to its right meets
them; every other strand keeps its colour. -/
noncomputable def eraseVertexColour (o' : Orientation M') (X : E → C) (e : E') : C :=
  mergeColour (isMerged M ι d (posDart M' o' e)) (X (M.edge (ι (posDart M' o' e))))
    (X (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))

variable {M ι d}

omit [Finite D'] in
/-- A dart of the new map is an end of the merged edge exactly when it is the far end of one of
the two edges at the erased vertex. -/
theorem isMerged_eq_true_iff (x : D') :
    isMerged M ι d x = true ↔ (ι x = M.flip d ∨ ι x = M.flip (M.rot d)) := by
  classical
  exact decide_eq_true_iff

/-- The other end of an edge of the new map is an end of the merged edge exactly when the first
end is. -/
theorem isMerged_flip (h : M.IsVertexErasure M' ι d) (x : D') :
    isMerged M ι d (M'.flip x) = isMerged M ι d x := by
  rw [Bool.eq_iff_iff, isMerged_eq_true_iff, isMerged_eq_true_iff, h.flip_eq_or_iff]

/-- The sides of `StringNet.sides` are the first one or two darts of a walk along a face. -/
theorem sides_eq (a : Bool) (y : D) :
    sides M a y = List.iterate (M.rot⁻¹ * M.flip) y (cond a 1 0 + 1) := by
  cases a <;> rfl

/-- The boundary walk of a face of the old map is the boundary walk of the face of the new
map with every side replaced by its sides in the old map. -/
theorem walk_eq_flatMap_sides (h : M.IsVertexErasure M' ι d) (x : D') :
    walk M (ι x) = (walk M' x).flatMap fun y => sides M (isMerged M ι d y) (ι y) := by
  rw [walk, h.iterate_faceStep_eq_flatMap (isMerged M ι d) isMerged_eq_true_iff x]
  exact congrArg (fun s => List.flatMap s (walk M' x)) (funext fun y => (sides_eq _ _).symm)

variable {o : Orientation M} {o' : Orientation M'}

omit [RightRigidCategory C] in
/-- The strand across an edge of the new map other than the merged edge keeps its colour. -/
theorem eraseVertexColour_edge_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d) (X : E → C)
    {x : D'} (hx : isMerged M ι d x = false) :
    eraseVertexColour M ι d o' X (M'.edge x) = X (M.edge (ι x)) := by
  have hx' : ¬ (ι x = M.flip d ∨ ι x = M.flip (M.rot d)) := fun h1 => by
    rw [(isMerged_eq_true_iff x).2 h1] at hx
    cases hx
  have hp : posDart M' o' (M'.edge x) = x ∨ posDart M' o' (M'.edge x) = M'.flip x := by
    cases hb : o'.1 x with
    | true => exact Or.inl (posDart_edge_of_pos M' o' hb)
    | false => exact Or.inr (posDart_edge_of_neg M' o' hb)
  rcases hp with hp | hp
  · rw [eraseVertexColour, hp, hx]
    rfl
  · rw [eraseVertexColour, hp, isMerged_flip h, hx,
      h.flip_apply x (fun h1 => hx' (Or.inl h1)) (fun h1 => hx' (Or.inr h1)), M.edge_flip_eq]
    rfl

omit [RightRigidCategory C] in
/-- The colour of the strand across the merged edge, seen from its positive end: the colour of
the edge of that end, then the colour of the edge of the side after it. -/
theorem eraseVertexColour_edge_of_pos (X : E → C) {x : D'} (hx : isMerged M ι d x = true)
    (hb : o'.1 x = true) :
    eraseVertexColour M ι d o' X (M'.edge x) =
      X (M.edge (ι x)) ⊗ X (M.edge ((M.rot⁻¹ * M.flip) (ι x))) := by
  rw [eraseVertexColour, posDart_edge_of_pos M' o' hb, hx]
  rfl

omit [RightRigidCategory C] in
/-- The colour of the strand across the merged edge, seen from its negative end: the colour of
the edge of the side after that end, then the colour of the edge of that end. -/
theorem eraseVertexColour_edge_of_neg (h : M.IsVertexErasure M' ι d) (X : E → C) {x : D'}
    (hx : isMerged M ι d x = true) (hb : o'.1 x = false) :
    eraseVertexColour M ι d o' X (M'.edge x) =
      X (M.edge ((M.rot⁻¹ * M.flip) (ι x))) ⊗ X (M.edge (ι x)) := by
  have hx' := (isMerged_eq_true_iff x).1 hx
  have h1 := h.faceStep_eq_flip x hx'
  have h2 := h.faceStep_eq_flip (M'.flip x) (h.flip_eq_or x hx')
  rw [M'.flip_flip] at h2
  rw [eraseVertexColour, posDart_edge_of_neg M' o' hb, isMerged_flip h, hx, h2, h1,
    M.edge_flip_eq, M.edge_flip_eq]
  rfl

/-- The side of the old map after an end of the merged edge has the sign of that end. -/
theorem apply_faceStep_of_isMerged (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) {x : D'} (hx : isMerged M ι d x = true) :
    o.1 ((M.rot⁻¹ * M.flip) (ι x)) = o'.1 x := by
  rw [h.faceStep_eq_flip x ((isMerged_eq_true_iff x).1 hx), o.2, ← ho, o'.2, Bool.not_not]

/-- The isomorphism that makes one leg of a vertex of the new graph out of the legs across the
sides of the old map: the identity for a side away from the merged edge, the regrouping of the
two legs at the positive end of the merged edge, and at its negative end the identification
of the product of the duals of two colours with the dual of the product in the other order. -/
noncomputable def legIsoAux (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → C) (x : D') :
    ∀ a b : Bool, isMerged M ι d x = a → o'.1 x = b →
      (listObj (leg M o X) (sides M a (ι x)) ≅
        signed b (eraseVertexColour M ι d o' X (M'.edge x)))
  | false, b, ha, hb =>
      ρ_ (leg M o X (ι x)) ≪≫ eqToIso (by
        rw [eraseVertexColour_edge_of_isMerged_eq_false h X ha, ← hb, ho])
  | true, true, ha, hb =>
      whiskerLeftIso (leg M o X (ι x)) (ρ_ (leg M o X ((M.rot⁻¹ * M.flip) (ι x)))) ≪≫
        eqToIso (by
          rw [eraseVertexColour_edge_of_pos X ha hb, leg, leg,
            apply_faceStep_of_isMerged h ho ha, ← ho, hb]
          rfl)
  | true, false, ha, hb =>
      whiskerLeftIso (leg M o X (ι x)) (ρ_ (leg M o X ((M.rot⁻¹ * M.flip) (ι x)))) ≪≫
        eqToIso (by
          rw [leg, leg, apply_faceStep_of_isMerged h ho ha, ← ho, hb]
          rfl) ≪≫
        (rightDualTensorIso (X (M.edge ((M.rot⁻¹ * M.flip) (ι x)))) (X (M.edge (ι x)))).symm ≪≫
        eqToIso (by rw [eraseVertexColour_edge_of_neg h X ha hb]; rfl)

/-- The isomorphism that makes the leg across the side `x` of a vertex of the new graph out of
the legs across the sides of `x` in the old map. -/
noncomputable def legIso (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → C) (x : D') :
    listObj (leg M o X) (sides M (isMerged M ι d x) (ι x)) ≅
      leg M' o' (eraseVertexColour M ι d o' X) x :=
  legIsoAux h ho X x (isMerged M ι d x) (o'.1 x) rfl rfl

variable {base : F → D} {base' : F' → D'}

/-- The isomorphism from the product of the legs of the vertex of a coloured graph in a face of
the old map to the product of the legs of the vertex of the new graph in the same face of the
new map: the legs across the two sides at the erased vertex are made one leg. -/
noncomputable def wordIso (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (X : E → C) (f : F') :
    boundaryWord M o base X (M.face (ι (base' f))) ≅
      boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f :=
  castIso (leg M o X)
      ((congrArg (walk M) (hbase f)).trans (walk_eq_flatMap_sides h (base' f))) ≪≫
    blockIso (fun y => sides M (isMerged M ι d y) (ι y)) (legIso h ho X) (walk M' (base' f))

variable (C) in
/-- The coloured graph dual to the map `M'`, obtained from a coloured graph dual to `M` when a
vertex of valency two of `M` is erased: the same graph on the surface, written in the normal
form for `M'`. The strands across the two edges at the erased vertex run side by side across
the edge of `M'` made of these two edges, and they are taken as one strand, coloured by the
tensor product of their colours; at the two vertices where this strand ends the two legs are
made one leg. All other colours are kept.

The orientations of the edges are compatible: a dart of `M'` has the sign that it has in `M`.
The first sides of the faces are compatible: the first side of a face of `M'` is the first side
of that face in `M`. -/
noncomputable def erasedVertexGraph (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (G : Graph C M o base) : Graph C M' o' base' :=
  ⟨eraseVertexColour M ι d o' G.1, fun f =>
    G.2 (M.face (ι (base' f))) ≫ (wordIso h ho hbase G.1 f).hom⟩

/-- The faces of the new map are the faces of the old map: the face of the new map with a
given first side is the face of the old map with that first side. -/
noncomputable def firstSideFace (h : M.IsVertexErasure M' ι d)
    (hbase' : ∀ f, M'.face (base' f) = f) : F' ≃ F :=
  Equiv.ofBijective (fun f => M.face (ι (base' f))) (by
    have e : (fun f => M.face (ι (base' f))) = h.faceEquiv :=
      funext fun f => by rw [← h.faceEquiv_face, hbase' f]
    rw [e]
    exact h.faceEquiv.bijective)

/-- When the first sides of the map with a vertex erased are sides of their faces and are the
first sides of the old map, the first sides of the old map are sides of their faces too. -/
theorem face_base_of_compatible (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (g : F) : M.face (base g) = g := by
  obtain ⟨f, rfl⟩ := (firstSideFace h hbase').surjective g
  exact congrArg M.face (hbase f)

end Bundle

section Operator

open TensorCat
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The vertex colours of the graph dual to the map with a vertex erased, as a linear map of
the vertex colours of a graph dual to the old map, on the tensor products over the faces. -/
noncomputable def eraseVertexTensor (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) →ₗ[k]
      ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f) :=
  (PiTensorProduct.map fun f : F' =>
      Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).hom) ∘ₗ
    (PiTensorProduct.reindex k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f))
      (firstSideFace h hbase').symm).toLinearMap

/-- The vertex colours of a graph dual to a map, as a linear map of the vertex colours of the
graph dual to the map with a vertex erased whose strand across the merged edge is coloured by
a tensor product: the leg across the merged edge is made two legs again. -/
noncomputable def addVertexTensor (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C) :
    (⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f)) →ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f) :=
  (PiTensorProduct.reindex k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f))
      (firstSideFace h hbase').symm).symm.toLinearMap ∘ₗ
    PiTensorProduct.map fun f : F' =>
      Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).inv

open Classical in
/-- The operator that the Turaev–Viro state sum assigns to the cells that are added on top of
the cylinder over the surface of the map `M` when a vertex of valency two of `M` is erased, from
the state space of `M` to the state space of the map `M'` without that vertex. Over each of the
two faces at the erased vertex there is one 3-cell, and between them a 2-cell with two sides:
the two edges at the erased vertex, and the edge of `M'` made of them. A vector with the
labelling `l` goes to the sum over the labellings `l'` of the edges of `M'` of its image under
the sum over dual bases of this 2-cell (`StringNet.project`), which changes the colour of the
two strands across the two edges, taken as one strand (`StringNet.eraseVertexTensor`), to the
label of the new edge. The weights are the inverse of the square root `Dg` of the sum of the
squares of the dimensions of the simple objects, for the erased vertex, which is a vertex of
the boundary before the cells are added and an interior vertex after, and the square roots
`r (l e)` and `r (l' e)` of the dimensions of the labels of the edges of `M` and of `M'`; on
the edges away from the erased vertex these cancel against the dual bases. A dart of `M'` has
the sign that it has in `M`, the first side of a face of `M'` is the first side of that face in
`M`, and every face of `M'` is the face of its first side. -/
noncomputable def weightedEraseVertex (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base' :=
  Dg⁻¹ • DirectSum.toModule k (E → SimpleClass C) (labelSumSpace k C M' o' base') fun l =>
    ∑ᶠ l' : E' → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
      (labelIncl k C M' o' base' l' ∘ₗ
        project k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out)
          (fun e => (l' e).out) ∘ₗ
        eraseVertexTensor k h ho hbase hbase' fun e => (l e).out)

open Classical in
/-- The operator that the Turaev–Viro state sum assigns to the cells that are added on top of
the cylinder over the surface of the map `M'` when a vertex of valency two is added on an edge
of `M'`, from the state space of `M'` to the state space of the map `M` with that vertex. The
cells are those of `StringNet.weightedEraseVertex`, upside down. A vector with the labelling
`l'` goes to the sum over the labellings `l` of the edges of `M` of its image under the sum
over dual bases of the 2-cell with two sides (`StringNet.project`), which changes the label of
the edge with the new vertex to the tensor product of the labels of its two halves, followed
by the map that makes two legs of the leg across that edge (`StringNet.addVertexTensor`). The
weights are the inverse of the square root `Dg` of the sum of the squares of the dimensions of
the simple objects, for the new vertex, a vertex of the boundary, and the square roots
`r (l e)` and `r (l' e)` of the dimensions of the labels of the edges of `M` and of `M'`. The
signs of the darts and the first sides of the faces of `M` and `M'` correspond as for
`StringNet.weightedEraseVertex`. -/
noncomputable def weightedAddVertex (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    labelSumSpace k C M' o' base' →ₗ[k] labelSumSpace k C M o base :=
  Dg⁻¹ • DirectSum.toModule k (E' → SimpleClass C) (labelSumSpace k C M o base) fun l' =>
    ∑ᶠ l : E → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
      (labelIncl k C M o base l ∘ₗ
        addVertexTensor k h ho hbase hbase' (fun e => (l e).out) ∘ₗ
        project k M' o' base' (fun e => (l' e).out)
          (eraseVertexColour M ι d o' fun e => (l e).out))

end Operator


end StringNet
