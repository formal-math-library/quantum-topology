import Canon.Lemmas.StringNet.EdgeContract
import Canon.Lemmas.CombinatorialMap.Erasure

/-!
# The coloured graph after an edge is erased

When an edge that has two different faces on its two sides is erased from a cell decomposition,
a coloured graph dual to the decomposition becomes a coloured graph dual to the new one: the
strand across the erased edge lies inside the new face, and the two vertices at its ends are
contracted along it. This file defines the new graph, `StringNet.eraseEdgeGraph`.

The orientations and the first sides of the two decompositions are compatible: a dart of the new
map has the sign that it has in the old map; the two faces at the erased edge have the two darts
of the edge as first sides; the first side of the new face is the side after the erased dart,
and every other face keeps its first side.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous CombinatorialMapB Function

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- A leg of a vertex of the new graph is the leg across the same dart of the old map. -/
theorem leg_eraseEdge (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (X : E → C)
    (x : D') : leg M' o' (fun e => X (h.edgeMap e)) x = leg M o X (ι x) := by
  change signed (o'.1 x) (X (h.edgeMap (M'.edge x))) = signed (o.1 (ι x)) (X (M.edge (ι x)))
  rw [ho, h.edgeMap_edge]

/-- The product of the legs along a list of darts of the new map is the product of the legs
along the same darts of the old map. -/
theorem listObj_leg_eraseEdge (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → C) (l : List D') :
    listObj (leg M' o' (fun e => X (h.edgeMap e))) l = listObj (leg M o X) (l.map ι) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change leg M' o' (fun e => X (h.edgeMap e)) x ⊗ _ = leg M o X (ι x) ⊗ _
    rw [leg_eraseEdge h ho, ih]

/-- The product of the legs of the vertex in the face of a dart that is its first side: the leg
across the dart and the product of the other legs. -/
theorem boundaryWord_eq_tensor (X : E → C) {y : D} (hy : base (M.face y) = y) :
    boundaryWord M o base X (M.face y) =
      leg M o X y ⊗ listObj (leg M o X) (walk M y).tail := by
  change listObj (leg M o X) (walk M (base (M.face y))) = _
  rw [hy]
  exact congrArg (listObj (leg M o X)) (iterate_eq_cons_tail _ _
    (minimalPeriod_pos_of_mem_periodicPts ((M.rot⁻¹ * M.flip).injective.mem_periodicPts y)))

/-- The product of the legs of the vertex in the new face is the product of the legs of the two
vertices in the faces at the erased edge, without the two legs across that edge. -/
theorem boundaryWord_eraseEdge_merged (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (X : E → C) {f : F'}
    (hx : ι (base' f) = (M.rot⁻¹ * M.flip) d) :
    listObj (leg M o X) ((walk M d).tail ++ (walk M (M.flip d)).tail) =
      boundaryWord M' o' base' (fun e => X (h.edgeMap e)) f := by
  change _ = listObj (leg M' o' (fun e => X (h.edgeMap e))) (walk M' (base' f))
  rw [listObj_leg_eraseEdge h ho, h.map_iterate_faceStep (base' f) hx]

/-- The product of the legs of the vertex in a face that does not meet the erased edge is not
changed. -/
theorem boundaryWord_eraseEdge_of_ne (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d) (X : E → C) {f : F'}
    (hf : base (M.face (ι (base' f))) = ι (base' f)) :
    boundaryWord M o base X (M.face (ι (base' f))) =
      boundaryWord M' o' base' (fun e => X (h.edgeMap e)) f := by
  change listObj (leg M o X) (walk M (base (M.face (ι (base' f))))) =
    listObj (leg M' o' (fun e => X (h.edgeMap e))) (walk M' (base' f))
  rw [listObj_leg_eraseEdge h ho, hf, h.map_iterate_faceStep_of_ne (base' f)]
  · intro h1
    rw [h1, hd] at hf
    exact h.ne_left _ hf.symm
  · intro h1
    rw [h1, hd'] at hf
    exact h.ne_right _ hf.symm

end Word

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The vertex of the new graph in a face of the new map, when an edge is erased: in the face
made of the two faces at the erased edge, the two vertices of the old graph in these faces
contracted along the strand across the edge; in every other face, the vertex of the old graph. -/
noncomputable def eraseEdgeVertex (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F') :
    𝟙_ C ⟶ boundaryWord M' o' base' (fun e => X (h.edgeMap e)) f :=
  open Classical in
  if hx : ι (base' f) = (M.rot⁻¹ * M.flip) d then
    (ψ (M.face (M.flip d)) ≫ eqToHom (boundaryWord_eq_tensor X hd')) ≫
      contractLeg (legPairing o X d) (ψ (M.face d) ≫ eqToHom (boundaryWord_eq_tensor X hd)) ▷
        listObj (leg M o X) (walk M (M.flip d)).tail ≫
      (appIso (leg M o X) (walk M d).tail (walk M (M.flip d)).tail).inv ≫
      eqToHom (boundaryWord_eraseEdge_merged h ho X hx)
  else
    ψ (M.face (ι (base' f))) ≫
      eqToHom (boundaryWord_eraseEdge_of_ne h ho hd hd' X ((hbase f).resolve_left hx))

variable (C) in
/-- The coloured graph dual to the map `M'`, obtained from a coloured graph dual to `M` when an
edge of `M` with two different faces on its two sides is erased: the strands across the other
edges keep their colours, the two vertices in the faces at the erased edge are contracted along
the strand across it, and the other vertices are kept. -/
noncomputable def eraseEdgeGraph (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (G : Graph C M o base) : Graph C M' o' base' :=
  ⟨fun e => G.1 (h.edgeMap e), eraseEdgeVertex h ho hd hd' hbase G.1 G.2⟩

end Graph

end StringNet
