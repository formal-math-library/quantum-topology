/-
Data of a map from which a vertex of valency two is erased, carried back to the old map.
-/
import Canon.Lemmas.StringNet.VertexMoveCells

/-!
# Orientations and first sides carried back along the erasure of a vertex

Let `M'` be the map `M` with a vertex of valency two erased. An orientation of the edges of `M'`
and first sides of its faces determine an orientation of the edges of `M` and first sides of its
faces: a dart that the two maps share keeps its sign and stays a first side, and each of the two
darts at the erased vertex has the sign opposite to that of the other end of its edge. This file
constructs these data and shows that they are the only ones compatible with those of `M'`.

## Main definitions

* `StringNet.liftOrientation`: the orientation of `M` that gives every dart of `M'` its sign.
* `StringNet.liftBase`: the first sides of `M` that are the first sides of `M'`.
-/

universe t

namespace StringNet

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- The other end of an edge at the erased vertex is a dart of the new map. -/
theorem flip_mem_range_of_notMem (h : M.IsVertexErasure M' ι d) {y : D}
    (hy : y ∉ Set.range ι) : M.flip y ∈ Set.range ι := by
  rcases h.mem_of_notMem_range hy with rfl | rfl
  · exact h.exists_eq_flip
  · exact h.exists_eq_flip_rot

open Classical in
/-- The sign of a dart of the old map that is induced by signs of the darts of the new map: the
sign of the dart itself when the new map has it, and else the sign opposite to that of the other
end of its edge. -/
noncomputable def liftSign (h : M.IsVertexErasure M' ι d) (s : D' → Bool) (y : D) : Bool :=
  if hy : y ∈ Set.range ι then s hy.choose else !s (flip_mem_range_of_notMem h hy).choose

/-- A dart of the new map keeps its sign. -/
theorem liftSign_apply (h : M.IsVertexErasure M' ι d) (s : D' → Bool) (x : D') :
    liftSign h s (ι x) = s x := by
  have hx : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [liftSign, dif_pos hx]
  exact congrArg s (h.injective hx.choose_spec)

/-- A dart at the erased vertex has the sign opposite to that of the other end of its edge. -/
theorem liftSign_of_notMem (h : M.IsVertexErasure M' ι d) (s : D' → Bool) {y : D}
    (hy : y ∉ Set.range ι) : liftSign h s y = !liftSign h s (M.flip y) := by
  have hy' := (flip_mem_range_of_notMem h hy).choose_spec
  rw [← hy', liftSign_apply, liftSign, dif_neg hy]

/-- The orientation of the edges of the old map that is induced by an orientation `o'` of the
edges of the new map: a dart of the new map has its sign in `o'`. The two edges at the erased
vertex follow each other, one into the vertex and one out of it. -/
noncomputable def liftOrientation (h : M.IsVertexErasure M' ι d) (o' : Orientation M') :
    Orientation M :=
  ⟨liftSign h o'.1, fun y => by
    by_cases hy : y ∈ Set.range ι
    · by_cases hy' : M.flip y ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hy
        have h1 : ι x ≠ M.flip d := fun h1 => by
          rw [h1, M.flip_flip] at hy'
          obtain ⟨z, hz⟩ := hy'
          exact h.ne_left z hz
        have h2 : ι x ≠ M.flip (M.rot d) := fun h2 => by
          rw [h2, M.flip_flip] at hy'
          obtain ⟨z, hz⟩ := hy'
          exact h.ne_right z hz
        rw [← h.flip_apply x h1 h2, liftSign_apply, liftSign_apply, o'.2]
      · rw [liftSign_of_notMem h o'.1 hy', M.flip_flip]
    · rw [liftSign_of_notMem h o'.1 hy, Bool.not_not]⟩

/-- A dart of the new map has the same sign in the two orientations. -/
theorem liftOrientation_apply (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (x : D') :
    o'.1 x = (liftOrientation h o').1 (ι x) :=
  (liftSign_apply h o'.1 x).symm

/-- The induced orientation is the only orientation of the old map that gives every dart of the
new map its sign. -/
theorem liftOrientation_eq (h : M.IsVertexErasure M' ι d) {o : Orientation M}
    {o' : Orientation M'} (ho : ∀ x, o'.1 x = o.1 (ι x)) : liftOrientation h o' = o := by
  refine Subtype.ext (funext fun y => ?_)
  change liftSign h o'.1 y = o.1 y
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hy
    rw [liftSign_apply, ho]
  · obtain ⟨x, hx⟩ := flip_mem_range_of_notMem h hy
    rw [liftSign_of_notMem h o'.1 hy, ← hx, liftSign_apply, ho, hx, o.2, Bool.not_not]

variable {base : F → D} {base' : F' → D'}

/-- The first sides of the faces of the old map that are induced by first sides of the faces of
the new map: the first side of the face that contains `ι (base' f)` is `ι (base' f)`. -/
noncomputable def liftBase (h : M.IsVertexErasure M' ι d)
    (hbase' : ∀ f, M'.face (base' f) = f) (f : F) : D :=
  ι (base' ((firstSideFace h hbase').symm f))

/-- The induced first side of a face is a side of the face. -/
theorem face_liftBase (h : M.IsVertexErasure M' ι d) (hbase' : ∀ f, M'.face (base' f) = f)
    (f : F) : M.face (liftBase h hbase' f) = f :=
  (firstSideFace h hbase').apply_symm_apply f

/-- The induced first sides are compatible with the first sides of the new map. -/
theorem liftBase_face (h : M.IsVertexErasure M' ι d) (hbase' : ∀ f, M'.face (base' f) = f)
    (f : F') : liftBase h hbase' (M.face (ι (base' f))) = ι (base' f) :=
  congrArg (fun g => ι (base' g)) ((firstSideFace h hbase').symm_apply_apply f)

/-- The induced first sides are the only ones that are compatible with those of the new map. -/
theorem liftBase_eq (h : M.IsVertexErasure M' ι d) (hbase' : ∀ f, M'.face (base' f) = f)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) : liftBase h hbase' = base :=
  funext fun f => by
    obtain ⟨g, rfl⟩ := (firstSideFace h hbase').surjective f
    exact (liftBase_face h hbase' g).trans (hbase g).symm

end StringNet
