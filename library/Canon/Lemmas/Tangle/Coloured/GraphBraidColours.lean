/-
The colours admitted by a braid of graphs whose strands end in the order in which they begin.
-/
import Canon.Lemmas.Tangle.GraphBraid.Basic
import Canon.Lemmas.Tangle.Coloured.Isotopy

/-!
# The colours of a braid of graphs

Every strand of a braid of graphs joins a point of the bottom line to a point of the top line.
When the strands reach the top line in the order in which they leave the bottom line, the braid
admits only the same colours on the two lines
(`TangleB.IsGraphBraid.eq_of_admits_tangle`).
-/

open Set

namespace TangleB

namespace IsGraphBraid

variable {S : Type*} {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}

/-- The end points of the strands of a braid of graphs. -/
theorem tangle_endPoint (h : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) (b : Bool) :
    (h.tangle d).endPoint (i, b) =
      ((P i (if b = d i then 0 else H)).1, (P i (if b = d i then 0 else H)).2,
        if b = d i then 0 else H) := by
  change (h.tangle d).arc i (if b then 1 else 0) = _
  rw [h.tangle_arc, h.arc_apply]
  cases b <;> cases d i <;> simp

/-- The end point of a strand of a braid of graphs that lies on the top face is its initial
point when the strand is run downwards and its final point otherwise. -/
theorem tangle_isTopEnd (h : IsGraphBraid W H P) (d : Fin n → Bool) (i : Fin n) (b : Bool) :
    (h.tangle d).IsTopEnd (i, b) ↔ b = !d i := by
  rw [IsTopEnd, tangle_endPoint]
  change (if b = d i then (0 : ℝ) else H) = H ↔ _
  have hH := h.height_pos
  cases b <;> cases d i <;> simp [hH.ne]

/-- The end points of the top face of a braid of graphs whose strands reach the top line in the
order in which they leave the bottom line: the other ends of the end points of the bottom
face, in the same order. -/
theorem tangle_faceEnds_true (h : IsGraphBraid W H P) (d : Fin n → Bool)
    (hP : ∀ i j, (P i 0).1 < (P j 0).1 → (P i H).1 < (P j H).1) :
    (h.tangle d).faceEnds true =
      ((h.tangle d).faceEnds false).map fun e => (e.1, !e.2) := by
  refine ((h.tangle d).eq_faceEnds true ?_ ?_).symm
  · rintro ⟨i, b⟩
    rw [tangle_isTopEnd]
    simp only [List.mem_map, Prod.mk.injEq, Prod.exists, iff_true]
    constructor
    · rintro ⟨j, b', hm, rfl, rfl⟩
      have h' := ((h.tangle d).mem_faceEnds false (j, b')).1 hm
      rw [tangle_isTopEnd] at h'
      cases b' <;> cases hd : d j <;> simp_all
    · intro hb
      refine ⟨i, !b, ((h.tangle d).mem_faceEnds false (i, !b)).2 ?_, rfl, by simp⟩
      rw [tangle_isTopEnd]
      cases b <;> cases hd : d i <;> simp_all
  · rw [List.pairwise_map]
    refine ((h.tangle d).pairwise_faceEnds false).imp_of_mem ?_
    rintro ⟨i, b⟩ ⟨j, b'⟩ hi hj hlt
    have hb := ((h.tangle d).mem_faceEnds false (i, b)).1 hi
    have hb' := ((h.tangle d).mem_faceEnds false (j, b')).1 hj
    rw [tangle_isTopEnd] at hb hb'
    have eb : b = d i := by cases b <;> cases hd : d i <;> simp_all
    have eb' : b' = d j := by cases b' <;> cases hd : d j <;> simp_all
    subst eb eb'
    rw [tangle_endPoint, tangle_endPoint] at hlt ⊢
    have e₁ : ∀ k : Fin n, ((!d k) = d k) = False := fun k => by cases d k <;> simp
    simp only [e₁, if_false, if_true] at hlt ⊢
    exact hP i j hlt

/-- **A braid of graphs whose strands reach the top line in the order in which they leave the
bottom line admits only the same colours on the two lines.** -/
theorem eq_of_admits_tangle [Nonempty S] (h : IsGraphBraid W H P) (d : Fin n → Bool)
    (hP : ∀ i j, (P i 0).1 < (P j 0).1 → (P i H).1 < (P j H).1) {α β : List S}
    (hA : (h.tangle d).Admits α β) : α = β := by
  obtain ⟨col, rfl, rfl⟩ := ((h.tangle d).admits_iff_exists_colWord).1 hA
  unfold colWord
  rw [h.tangle_faceEnds_true d hP, List.map_map, List.map_map, List.map_map]
  rfl

end IsGraphBraid

end TangleB
