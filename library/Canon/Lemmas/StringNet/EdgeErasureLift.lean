/-
Orientations and first sides that are compatible with the erasure of an edge.
-/
import Canon.Lemmas.StringNet.EdgeAdd

/-!
# Compatible orientations and first sides for the erasure of an edge

Let `M'` be the combinatorial map `M` with the edge of the dart `d` erased. The formula for the
graph with the edge erased wants the orientations and first sides of the two maps to match.
From any orientation of `M` and any choice of first sides of `M'` this file makes matching ones:
the edges of `M'` are oriented as in `M`; in `M` the darts `d` and `flip d` are the first sides
of their faces and every other face has the first side that its face has in `M'`; in `M'` the
new face has as first side the side after `d`.

## Main definitions

* `StringNet.restrictOrientation`, `StringNet.splitFirstSide`, `StringNet.mergedFirstSide`.

## Main results

* `StringNet.eraseCompatible_split_merged`: these choices are compatible.
* `StringNet.EraseCompatible.splitFirstSide_eq`, `StringNet.EraseCompatible.mergedFirstSide_eq`:
  compatible first sides are given back.
-/

universe t

namespace StringNet

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The orientation of the edges of the map with an edge erased in which every dart has the sign
that it has in the old map. -/
def restrictOrientation (h : M.IsEdgeErasure M' ι d) (o : Orientation M) : Orientation M' :=
  ⟨fun x => o.1 (ι x), fun x => (congrArg o.1 (h.flip_apply x)).trans (o.2 _)⟩

/-- The side that follows `d` along the face of `d` is a side of the new map: the erased edge is
not a loop. -/
theorem exists_next_eq (h : M.IsEdgeErasure M' ι d) :
    ∃ x, ι x = (M.rot⁻¹ * M.flip) d := by
  have hface : M.face ((M.rot⁻¹ * M.flip) d) = M.face d :=
    ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  refine h.exists_eq (fun h1 => ?_) fun h1 => h.face_ne (by rw [← hface, h1])
  have h2 : M.rot d = M.flip d :=
    Equiv.Perm.eq_inv_iff_eq.1 (show d = M.rot⁻¹ (M.flip d) from h1.symm)
  exact h.vert_ne (by rw [← h2, M.vert_rot_eq])

/-- The first sides of the faces of the old map that match the first sides `base'` of the faces
of the new map: `d` and `flip d` in their faces, and in every other face the first side of the
face of the new map that it is. -/
noncomputable def splitFirstSide (h : M.IsEdgeErasure M' ι d) (base' : F' → D') (f : F) : D :=
  open Classical in
  if f = M.face d then d else if f = M.face (M.flip d) then M.flip d
  else ι (base' (h.faceMap f))

/-- The first sides of the faces of the new map with the side after `d` in the new face, and
the first side `base' f` in every other face `f`. -/
noncomputable def mergedFirstSide (h : M.IsEdgeErasure M' ι d) (base' : F' → D') (f : F') : D' :=
  open Classical in
  if f = h.faceMap (M.face d) then (exists_next_eq h).choose else base' f

variable (h : M.IsEdgeErasure M' ι d)

/-- The first side of the face of `d` is `d`. -/
theorem splitFirstSide_face : splitFirstSide h base' (M.face d) = d := by
  rw [splitFirstSide, if_pos rfl]

/-- The first side of the face of `flip d` is `flip d`. -/
theorem splitFirstSide_face_flip : splitFirstSide h base' (M.face (M.flip d)) = M.flip d := by
  rw [splitFirstSide, if_neg h.face_ne.symm, if_pos rfl]

/-- A face of the new map other than the new one has no side in the two faces at the erased
edge. -/
theorem face_ι_ne_of_ne_faceMap {x : D'} (hx : M'.face x ≠ h.faceMap (M.face d)) :
    M.face (ι x) ≠ M.face d ∧ M.face (ι x) ≠ M.face (M.flip d) := by
  refine ⟨fun h1 => hx ?_, fun h1 => hx ?_⟩
  · rw [← h.faceMap_face x, h1]
  · rw [← h.faceMap_face x, h1, h.faceMap_eq_iff]
    exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩

/-- The side after `d` lies in the new face. -/
theorem face_choose_next : M'.face (exists_next_eq h).choose = h.faceMap (M.face d) := by
  rw [← h.faceMap_face, (exists_next_eq h).choose_spec]
  congr 1
  exact ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm

variable (hbase' : ∀ f, M'.face (base' f) = f)

include hbase' in
/-- The first sides that match are sides of their faces, in the old map. -/
theorem face_splitFirstSide (f : F) : M.face (splitFirstSide h base' f) = f := by
  by_cases h1 : f = M.face d
  · rw [h1, splitFirstSide_face]
  by_cases h2 : f = M.face (M.flip d)
  · rw [h2, splitFirstSide_face_flip]
  rw [splitFirstSide, if_neg h1, if_neg h2]
  have h3 : h.faceMap (M.face (ι (base' (h.faceMap f)))) = h.faceMap f := by
    rw [h.faceMap_face, hbase']
  rcases (h.faceMap_eq_iff _ _).1 h3 with h4 | ⟨-, h4 | h4⟩
  · exact h4
  · exact absurd h4 h1
  · exact absurd h4 h2

include hbase' in
/-- The first sides that match are sides of their faces, in the new map. -/
theorem face_mergedFirstSide (f : F') : M'.face (mergedFirstSide h base' f) = f := by
  by_cases h1 : f = h.faceMap (M.face d)
  · rw [mergedFirstSide, if_pos h1, face_choose_next, h1]
  · rw [mergedFirstSide, if_neg h1, hbase']

include hbase' in
/-- The first side of a face of the new map follows `d` or is the first side of a face of the
old map. -/
theorem mergedFirstSide_spec (f : F') :
    ι (mergedFirstSide h base' f) = (M.rot⁻¹ * M.flip) d ∨
      splitFirstSide h base' (M.face (ι (mergedFirstSide h base' f))) =
        ι (mergedFirstSide h base' f) := by
  by_cases h1 : f = h.faceMap (M.face d)
  · rw [mergedFirstSide, if_pos h1]
    exact Or.inl (exists_next_eq h).choose_spec
  · right
    obtain ⟨h2, h3⟩ := face_ι_ne_of_ne_faceMap h (x := base' f) (by rw [hbase']; exact h1)
    rw [mergedFirstSide, if_neg h1, splitFirstSide, if_neg h2, if_neg h3, h.faceMap_face, hbase']

include hbase' in
/-- The orientations and first sides made here match. -/
theorem eraseCompatible_split_merged (o : Orientation M) :
    EraseCompatible M M' ι d o (restrictOrientation h o) (splitFirstSide h base')
      (mergedFirstSide h base') :=
  ⟨h, fun _ => rfl, splitFirstSide_face h, splitFirstSide_face_flip h,
    face_mergedFirstSide h hbase', mergedFirstSide_spec h hbase'⟩


/-- In compatible choices the first side of every face of the old map is a side of that face. -/
theorem EraseCompatible.face_base (hc : EraseCompatible M M' ι d o o' base base') (f : F) :
    M.face (base f) = f := by
  by_cases h1 : f = M.face d
  · rw [h1, hc.2.2.1]
  by_cases h2 : f = M.face (M.flip d)
  · rw [h2, hc.2.2.2.1]
  have h3 := hc.face_base'_faceMap f h1 h2
  have h4 := hc.base_old _ (hc.not_new_faceMap f h1 h2)
  rw [h3] at h4
  rw [h4, h3]

/-- Compatible first sides of the old map are given back. -/
theorem EraseCompatible.splitFirstSide_eq (hc : EraseCompatible M M' ι d o o' base base') :
    splitFirstSide hc.1 base' = base := by
  funext f
  by_cases h1 : f = M.face d
  · rw [h1, splitFirstSide_face, hc.2.2.1]
  by_cases h2 : f = M.face (M.flip d)
  · rw [h2, splitFirstSide_face_flip, hc.2.2.2.1]
  have h4 := hc.base_old _ (hc.not_new_faceMap f h1 h2)
  rw [hc.face_base'_faceMap f h1 h2] at h4
  rw [splitFirstSide, if_neg h1, if_neg h2, h4]

/-- Compatible first sides of the new map are given back. -/
theorem EraseCompatible.mergedFirstSide_eq (hc : EraseCompatible M M' ι d o o' base base') :
    mergedFirstSide hc.1 base' = base' := by
  funext f
  by_cases h1 : f = hc.1.faceMap (M.face d)
  · rw [mergedFirstSide, if_pos h1, h1]
    exact hc.1.injective ((exists_next_eq hc.1).choose_spec.trans hc.new_faceMap.symm)
  · rw [mergedFirstSide, if_neg h1]

/-- Compatible orientations: the edges of the new map are oriented as in the old one. -/
theorem EraseCompatible.restrictOrientation_eq (hc : EraseCompatible M M' ι d o o' base base') :
    restrictOrientation hc.1 o = o' :=
  Subtype.ext (funext fun x => (hc.2.1 x).symm)

end StringNet
