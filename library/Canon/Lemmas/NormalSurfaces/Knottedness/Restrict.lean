/-
The subcomplex on a list of darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Table

/-!
# The complex on a closed list of darts

A list of darts without repetition that is closed under the rotation, the flip and the gluing
consists of whole cells, glued only among themselves. It gives a complex whose darts are numbered
by their places in the list. A machine may write its table from codes of the listed darts and the
maps on codes, without listing the darts of the complex.

## Main definitions

* `PatternedComplex.IsClosedList`, `PatternedComplex.restrict`: the lists and their complexes.
* `DartTable.ofCodes`: the table written from codes of darts.

## Main results

* `DartTable.ofCodes_map`: the table from codes is that of the complex on the list.
-/

namespace NormalSurfaces.Knottedness

open Equiv

/-- The table of the darts with the codes in `L` under maps given on codes. -/
def DartTable.ofCodes {α : Type*} [DecidableEq α] (L : List α) (rot flip glue : α → α)
    (kind : α → Fin 3) (mark : α → Bool) : DartTable :=
  L.map fun a => (L.idxOf (rot a), L.idxOf (flip a), kind a, L.idxOf (glue a), mark a)

namespace PatternedComplex

variable (C : PatternedComplex)

/-- A list of darts without repetition, closed under the three maps of the complex. -/
structure IsClosedList (L : List (Fin C.size)) : Prop where
  /-- No dart is listed twice. -/
  nodup : L.Nodup
  /-- The list is closed under the rotation. -/
  rot_mem : ∀ d ∈ L, C.rot d ∈ L
  /-- The list is closed under the flip. -/
  flip_mem : ∀ d ∈ L, C.flip d ∈ L
  /-- The list is closed under the gluing. -/
  glue_mem : ∀ d ∈ L, C.glue d ∈ L

variable {C} {L : List (Fin C.size)}

namespace IsClosedList

variable (h : C.IsClosedList L)
include h

/-- A closed list holds a dart exactly when it holds its rotation. -/
theorem rot_mem_iff (d : Fin C.size) : C.rot d ∈ L ↔ d ∈ L :=
  ⟨fun hd => C.rot_rot_rot d ▸ h.rot_mem _ (h.rot_mem _ hd), h.rot_mem d⟩

/-- A closed list holds a dart exactly when it holds its flip. -/
theorem flip_mem_iff (d : Fin C.size) : C.flip d ∈ L ↔ d ∈ L :=
  ⟨fun hd => C.flip_flip d ▸ h.flip_mem _ hd, h.flip_mem d⟩

/-- A closed list holds a dart exactly when it holds its partner. -/
theorem glue_mem_iff (d : Fin C.size) : C.glue d ∈ L ↔ d ∈ L :=
  ⟨fun hd => C.glue_glue d ▸ h.glue_mem _ hd, h.glue_mem d⟩

/-- The places in the list are the listed darts. -/
def placeEquiv : {d // d ∈ L} ≃ Fin L.length :=
  (h.nodup.getEquiv L).symm

/-- The dart of a place of the list. -/
@[simp]
theorem placeEquiv_symm (i : Fin L.length) : (h.placeEquiv.symm i : Fin C.size) = L.get i :=
  rfl

end IsClosedList

/-- A map of darts that keeps a closed list, on its places. -/
def placePerm (h : C.IsClosedList L) (σ : Perm (Fin C.size)) (hσ : ∀ d, σ d ∈ L ↔ d ∈ L) :
    Perm (Fin L.length) :=
  h.placeEquiv.permCongr (σ.subtypePerm hσ)

/-- The map on places and the map on darts. -/
theorem get_placePerm (h : C.IsClosedList L) (σ : Perm (Fin C.size))
    (hσ : ∀ d, σ d ∈ L ↔ d ∈ L) (i : Fin L.length) :
    L.get (placePerm h σ hσ i) = σ (L.get i) := by
  rw [← h.placeEquiv_symm]
  simp [placePerm]

/-- Darts listed at two places are different. -/
theorem IsClosedList.get_injective (h : C.IsClosedList L) : Function.Injective L.get :=
  List.nodup_iff_injective_get.1 h.nodup

variable (C L) in
/-- The complex on the darts of a closed list. -/
def restrict (h : C.IsClosedList L) : PatternedComplex where
  size := L.length
  rot := placePerm h C.rot h.rot_mem_iff
  flip := placePerm h C.flip h.flip_mem_iff
  kind i := C.kind (L.get i)
  glue := placePerm h C.glue h.glue_mem_iff
  mark i := C.mark (L.get i)
  rot_rot_rot i := h.get_injective (by simp only [get_placePerm, C.rot_rot_rot])
  rot_ne i e := C.rot_ne (L.get i) ((get_placePerm h _ _ i).symm.trans (congrArg L.get e))
  flip_flip i := h.get_injective (by simp only [get_placePerm, C.flip_flip])
  flip_ne i e := C.flip_ne (L.get i) ((get_placePerm h _ _ i).symm.trans (congrArg L.get e))
  kind_next i := by simp only [get_placePerm, C.kind_next]
  glue_glue i := h.get_injective (by simp only [get_placePerm, C.glue_glue])
  glue_ne_iff i := by
    rw [← C.glue_ne_iff, ← get_placePerm h C.glue h.glue_mem_iff, h.get_injective.ne_iff]
  kind_glue i := by simp only [get_placePerm, C.kind_glue]
  next_glue_next i hi := h.get_injective (by simp only [get_placePerm, C.next_glue_next _ hi])
  glue_not_sameCycle i hi hs := by
    refine C.glue_not_sameCycle (L.get i) hi ?_
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    have key : ∀ m, L.get (((placePerm h C.rot h.rot_mem_iff *
        placePerm h C.flip h.flip_mem_iff) ^ m) i) = ((C.rot * C.flip) ^ m) (L.get i) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp only [pow_succ', Perm.mul_apply, get_placePerm, ih]
    exact ⟨n, by rw [zpow_natCast, ← key, hn, get_placePerm]⟩
  mark_flip i := by simp only [get_placePerm, C.mark_flip]
  mark_glue i := by simp only [get_placePerm, C.mark_glue]
  kind_ne_cap_of_mark i hi := C.kind_ne_cap_of_mark _ hi

variable (h : C.IsClosedList L)

/-- The rotation of the restriction is that of the complex. -/
@[simp]
theorem get_restrict_rot (i : Fin L.length) :
    L.get ((C.restrict L h).rot i) = C.rot (L.get i) :=
  get_placePerm h _ _ i

/-- The flip of the restriction is that of the complex. -/
@[simp]
theorem get_restrict_flip (i : Fin L.length) :
    L.get ((C.restrict L h).flip i) = C.flip (L.get i) :=
  get_placePerm h _ _ i

/-- The gluing of the restriction is that of the complex. -/
@[simp]
theorem get_restrict_glue (i : Fin L.length) :
    L.get ((C.restrict L h).glue i) = C.glue (L.get i) :=
  get_placePerm h _ _ i

/-- The kinds of the restriction are those of the complex. -/
@[simp]
theorem restrict_kind (i : Fin L.length) : (C.restrict L h).kind i = C.kind (L.get i) :=
  rfl

/-- The marks of the restriction are those of the complex. -/
@[simp]
theorem restrict_mark (i : Fin L.length) : (C.restrict L h).mark i = C.mark (L.get i) :=
  rfl

end PatternedComplex

/-- The table from codes is the table of the complex on the coded list. -/
theorem DartTable.ofCodes_map {C : PatternedComplex} {L : List (Fin C.size)}
    (h : C.IsClosedList L) {α : Type*} [DecidableEq α] {code : Fin C.size → α}
    (hcode : Function.Injective code) {rot flip glue : α → α} {kind : α → Fin 3}
    {mark : α → Bool} (hrot : ∀ d ∈ L, rot (code d) = code (C.rot d))
    (hflip : ∀ d ∈ L, flip (code d) = code (C.flip d))
    (hglue : ∀ d ∈ L, glue (code d) = code (C.glue d))
    (hkind : ∀ d ∈ L, kind (code d) = (C.kind d).code)
    (hmark : ∀ d ∈ L, mark (code d) = C.mark d) :
    DartTable.ofCodes (L.map code) rot flip glue kind mark = (C.restrict L h).table := by
  have hidx : ∀ j : Fin L.length, (L.map code).idxOf (code (L.get j)) = j := fun j => by
    have hj : j.1 < (L.map code).length := by rw [List.length_map]; exact j.2
    have e := (h.nodup.map hcode).idxOf_getElem j.1 hj
    simpa using e
  refine List.ext_getElem (by simp [DartTable.ofCodes, PatternedComplex.table,
    PatternedComplex.restrict]) fun i hi hi' => ?_
  have hiL : i < L.length := by simpa [DartTable.ofCodes] using hi
  let k : Fin L.length := ⟨i, hiL⟩
  have hm : L.get k ∈ L := List.get_mem L k
  simp only [DartTable.ofCodes, List.getElem_map, PatternedComplex.table, List.getElem_ofFn]
  rw [show L[i] = L.get k from rfl, hrot _ hm, hflip _ hm, hglue _ hm, hkind _ hm, hmark _ hm]
  have hr := hidx ((C.restrict L h).rot k)
  have hf := hidx ((C.restrict L h).flip k)
  have hg := hidx ((C.restrict L h).glue k)
  rw [PatternedComplex.get_restrict_rot] at hr
  rw [PatternedComplex.get_restrict_flip] at hf
  rw [PatternedComplex.get_restrict_glue] at hg
  exact Prod.ext hr (Prod.ext hf (Prod.ext rfl (Prod.ext hg rfl)))

end NormalSurfaces.Knottedness
