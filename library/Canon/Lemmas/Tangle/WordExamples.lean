/-
The sign words of explicit tangles: vertical strands, half circles standing on the bottom line
or hanging from the top line, and tangles without arcs; and the total length of the two words of
a tangle.
-/
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.Examples

open Set

namespace TangleB

variable {a c : ℕ}

/-! ### General facts -/

/-- A tangle without arcs has the empty word on each face. -/
theorem faceWord_of_no_arcs (T : TangleB 0 c) (top : Bool) : T.faceWord top = [] := by
  rw [T.faceWord_eq_map top (L := []) (fun e => e.1.elim0) List.Pairwise.nil]
  rfl

open Classical in
/-- The word on a face has one letter for each end point on that face. -/
theorem length_faceWord (T : TangleB a c) (top : Bool) :
    (T.faceWord top).length =
      (Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).card := by
  obtain ⟨L, hmem, hs⟩ := T.exists_list_faceWord top
  rw [T.faceWord_eq_map top hmem hs, List.length_map]
  have hnd : L.Nodup := hs.imp fun h => fun e => (lt_irrefl _ (e ▸ h))
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext e
  simp [hmem]

/-- The two words of a tangle with `a` arcs have `2 * a` letters altogether. -/
theorem length_topWord_add_length_botWord (T : TangleB a c) :
    T.topWord.length + T.botWord.length = 2 * a := by
  classical
  rw [topWord, botWord, length_faceWord, length_faceWord]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun e : Fin a × Bool => T.IsTopEnd e)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  rw [mul_comm]
  convert h using 3 <;> simp

open Classical in
/-- Reversing all the arcs of a tangle changes every sign: if each arc of `T'` starts where the
corresponding arc of `T` ends and ends where it starts, then the word of `T'` on a face is the
word of `T` with all letters changed. -/
theorem faceWord_of_reversed {T T' : TangleB a c}
    (h : ∀ i, T'.arc i 0 = T.arc i 1 ∧ T'.arc i 1 = T.arc i 0) (top : Bool) :
    T'.faceWord top = (T.faceWord top).map (!·) := by
  have hE : ∀ e : Fin a × Bool, T'.endPoint (e.1, !e.2) = T.endPoint e := by
    rintro ⟨i, b⟩
    cases b
    · exact (h i).2
    · exact (h i).1
  have hT : ∀ e : Fin a × Bool, T'.IsTopEnd (e.1, !e.2) ↔ T.IsTopEnd e := fun e =>
    not_iff_not.1 (by rw [not_isTopEnd_iff, not_isTopEnd_iff, hE])
  have hS : ∀ e : Fin a × Bool, T'.endSign (e.1, !e.2) = !T.endSign e := by
    rintro ⟨i, b⟩
    simp only [endSign, hT (i, b)]
    cases b <;> cases decide (T.IsTopEnd (i, false)) <;> cases decide (T.IsTopEnd (i, true)) <;>
      rfl
  obtain ⟨L, hmem, hs⟩ := T.exists_list_faceWord top
  have hmem' : ∀ e, e ∈ L.map (fun e : Fin a × Bool => (e.1, !e.2)) ↔
      (T'.IsTopEnd e ↔ top = true) := by
    rintro ⟨i, b⟩
    have h1 := hT (i, !b)
    rw [Bool.not_not] at h1
    rw [h1, ← hmem]
    simp only [List.mem_map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨i', b', hm, rfl, rfl⟩
      simpa using hm
    · intro hm
      exact ⟨i, !b, hm, rfl, by simp⟩
  have hs' : (L.map fun e : Fin a × Bool => (e.1, !e.2)).Pairwise
      fun e e' => (T'.endPoint e).1 < (T'.endPoint e').1 := by
    rw [List.pairwise_map]
    exact hs.imp fun {e e'} hlt => by rwa [hE, hE]
  rw [T'.faceWord_eq_map top hmem' hs', T.faceWord_eq_map top hmem hs, List.map_map,
    List.map_map]
  exact List.map_congr_left fun e _ => hS e

/-! ### Vertical strands -/

section signedStrands

variable {w h : ℝ} {hw : 0 < w} {hh : 0 < h} {n : ℕ} {p : Fin n → ℝ} {d : Fin n → Bool}
  {hp : Function.Injective p} {hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w}

/-- The end points of a family of vertical strands. -/
theorem signedStrands_endPoint (i : Fin n) (b : Bool) :
    (signedStrands w h hw hh p d hp hpw).endPoint (i, b) =
      (p i, 0, if b = d i then 0 else h) := by
  cases b <;> cases hd : d i <;> simp [endPoint, signedStrands, Curve.strand, hd]

/-- The end of a vertical strand on the top face is its initial point when it is directed
downwards and its final point when it is directed upwards. -/
theorem signedStrands_isTopEnd_iff (i : Fin n) (b : Bool) :
    (signedStrands w h hw hh p d hp hpw).IsTopEnd (i, b) ↔ b = !d i := by
  have hh' : (0 : ℝ) ≠ h := hh.ne
  rw [IsTopEnd, signedStrands_endPoint]
  cases b <;> cases hd : d i <;> simp [signedStrands, hh']

/-- Both ends of a vertical strand carry its direction as their sign. -/
theorem signedStrands_endSign (i : Fin n) (b : Bool) :
    (signedStrands w h hw hh p d hp hpw).endSign (i, b) = d i := by
  simp only [endSign, signedStrands_isTopEnd_iff]
  cases b <;> cases hd : d i <;> simp

/-- The word on either face of a family of vertical strands lists the directions of the strands
from left to right: if `σ` enumerates the strands by increasing position, the word is
`d ∘ σ`. -/
theorem faceWord_signedStrands (top : Bool) (σ : Equiv.Perm (Fin n)) (hσ : StrictMono (p ∘ σ)) :
    (signedStrands w h hw hh p d hp hpw).faceWord top = List.ofFn (d ∘ σ) := by
  rw [faceWord_eq_map _ top (L := List.ofFn fun k => (σ k, top ^^ d (σ k)))]
  · rw [List.map_ofFn]
    congr 1
    funext k
    simp [signedStrands_endSign]
  · rintro ⟨i, b⟩
    rw [signedStrands_isTopEnd_iff, List.mem_ofFn]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      cases top <;> cases d (σ k) <;> simp
    · intro hb
      refine ⟨σ.symm i, ?_⟩
      cases top <;> cases hd : d i <;> cases b <;> simp_all
  · rw [List.pairwise_ofFn]
    intro i j hij
    simpa [signedStrands_endPoint] using hσ hij

end signedStrands

/-! ### One vertical strand -/

section segment

variable {w h x : ℝ} {down : Bool} {hh : 0 < h} {hx : 0 < x} {hxw : x < w}

/-- The end points of a vertical strand. -/
theorem segment_endPoint (i : Fin 1) (b : Bool) :
    (segment w h x down hh hx hxw).endPoint (i, b) = (x, 0, if b = down then 0 else h) := by
  cases b <;> cases down <;> simp [endPoint, segment, Curve.strand]

/-- The end of a vertical strand on the top face is its initial point when it is run downwards
and its final point when it is run upwards. -/
theorem segment_isTopEnd_iff (i : Fin 1) (b : Bool) :
    (segment w h x down hh hx hxw).IsTopEnd (i, b) ↔ b = !down := by
  have hh' : (0 : ℝ) ≠ h := hh.ne
  rw [IsTopEnd, segment_endPoint]
  cases b <;> cases down <;> simp [segment, hh']

/-- The word on either face of a vertical strand is its direction. -/
theorem faceWord_segment (top : Bool) :
    (segment w h x down hh hx hxw).faceWord top = [down] := by
  rw [faceWord_eq_map _ top (L := [(0, top ^^ down)])]
  · simp only [List.map_cons, List.map_nil, endSign, segment_isTopEnd_iff]
    cases top <;> cases down <;> simp
  · rintro ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [segment_isTopEnd_iff]
    cases top <;> cases down <;> cases b <;> simp
  · simp

end segment

/-! ### Half circles -/

section halfCircle

variable {w h x r : ℝ} {rightward : Bool} {hr : 0 < r} {hx : r < x} {hxw : x + r < w}
  {hrh : r < h}

/-- The end points of a half circle standing on the bottom line. -/
theorem halfCircleCap_endPoint (i : Fin 1) (b : Bool) :
    (halfCircleCap w h x r rightward hr hx hxw hrh).endPoint (i, b) =
      (if b = rightward then x + r else x - r, 0, 0) := by
  cases b <;> cases rightward <;>
    simp [endPoint, halfCircleCap, Curve.arch_zero, Curve.arch_one, signedRadius, sub_eq_add_neg]

/-- A half circle standing on the bottom line has no end on the top face. -/
theorem halfCircleCap_not_isTopEnd (e : Fin 1 × Bool) :
    ¬ (halfCircleCap w h x r rightward hr hx hxw hrh).IsTopEnd e := by
  obtain ⟨i, b⟩ := e
  rw [IsTopEnd, halfCircleCap_endPoint]
  exact (hr.trans hrh).ne

/-- The top word of a half circle standing on the bottom line is empty. -/
theorem topWord_halfCircleCap : (halfCircleCap w h x r rightward hr hx hxw hrh).topWord = [] := by
  rw [topWord, faceWord_eq_map _ true (L := []) (fun e => by simp [halfCircleCap_not_isTopEnd])
    List.Pairwise.nil]
  rfl

/-- The bottom word of a half circle standing on the bottom line: run from left to right, it
leaves upwards on the left and arrives downwards on the right, and the other way round when run
from right to left. -/
theorem botWord_halfCircleCap :
    (halfCircleCap w h x r rightward hr hx hxw hrh).botWord = [!rightward, rightward] := by
  rw [botWord, faceWord_eq_map _ false (L := [(0, !rightward), (0, rightward)])]
  · simp only [List.map_cons, List.map_nil, endSign, halfCircleCap_not_isTopEnd]
    cases rightward <;> simp
  · rintro ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    cases rightward <;> cases b <;> simp [halfCircleCap_not_isTopEnd]
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, halfCircleCap_endPoint,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    cases rightward <;> simp <;> linarith

/-- The end points of a half circle hanging from the top line. -/
theorem halfCircleCup_endPoint (i : Fin 1) (b : Bool) :
    (halfCircleCup w h x r rightward hr hx hxw hrh).endPoint (i, b) =
      (if b = rightward then x + r else x - r, 0, h) := by
  cases b <;> cases rightward <;>
    simp [endPoint, halfCircleCup, Curve.arch_zero, Curve.arch_one, signedRadius, sub_eq_add_neg]

/-- Both ends of a half circle hanging from the top line lie on the top face. -/
theorem halfCircleCup_isTopEnd (e : Fin 1 × Bool) :
    (halfCircleCup w h x r rightward hr hx hxw hrh).IsTopEnd e := by
  obtain ⟨i, b⟩ := e
  rw [IsTopEnd, halfCircleCup_endPoint]
  rfl

/-- The bottom word of a half circle hanging from the top line is empty. -/
theorem botWord_halfCircleCup : (halfCircleCup w h x r rightward hr hx hxw hrh).botWord = [] := by
  rw [botWord, faceWord_eq_map _ false (L := []) (fun e => by simp [halfCircleCup_isTopEnd])
    List.Pairwise.nil]
  rfl

/-- The top word of a half circle hanging from the top line: run from left to right, it leaves
downwards on the left and arrives upwards on the right, and the other way round when run from
right to left. -/
theorem topWord_halfCircleCup :
    (halfCircleCup w h x r rightward hr hx hxw hrh).topWord = [rightward, !rightward] := by
  rw [topWord, faceWord_eq_map _ true (L := [(0, !rightward), (0, rightward)])]
  · simp only [List.map_cons, List.map_nil, endSign, halfCircleCup_isTopEnd]
    cases rightward <;> simp
  · rintro ⟨i, b⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    cases rightward <;> cases b <;> simp [halfCircleCup_isTopEnd]
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, halfCircleCup_endPoint,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    cases rightward <;> simp <;> linarith

end halfCircle

end TangleB
