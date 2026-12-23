/-
The tetrahedra of an oriented triangulated 3-manifold after an edge has been starred.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Triangulation

/-!
# Starring an edge

When an edge `uv` is starred at a new vertex `w`, every tetrahedron at it is cut in two halves by a
wall, a triangle with the vertex `w` and the opposite edge.  Every triangle at the edge is cut in
two halves by a spoke, an edge between `w` and the third vertex.

## Main definitions

* `TuraevViro.IsStarring`: the positive orders after the edge has been starred.
* `TuraevViro.IsWall`, `TuraevViro.IsSpoke`: the walls and the darts on the spokes.
* `TuraevViro.halved`: the name of a dart after the edge has been starred.
-/

open Function Equiv

namespace TuraevViro

variable {V : Type} {P P' : V → V → V → V → Prop} {u v w p a b c d : V}

/-- The orders `P'` are those after the edge `uv` has been starred at the new vertex `w`. -/
structure IsStarring (P P' : V → V → V → V → Prop) (u v w : V) : Prop where
  ne : u ≠ v
  notMem : w ∉ s(u, v)
  fresh : ∀ {b c d}, ¬ P w b c d
  iff_of_notMem : ∀ {a b c d}, w ∉ [a, b, c, d] →
    (P' a b c d ↔ P a b c d ∧ ¬ (u ∈ [a, b, c, d] ∧ v ∈ [a, b, c, d]))
  left : ∀ {c d}, P' u w c d ↔ P u v c d
  right : ∀ {c d}, P' w v c d ↔ P u v c d
  mem : ∀ {b c d}, P' w b c d → u ∈ [b, c, d] ∨ v ∈ [b, c, d]

/-- The triangle separates the halves of a tetrahedron at the starred edge `uv`. -/
def IsWall (u v w : V) (t : V × V × V) : Prop :=
  w ∈ [t.1, t.2.1, t.2.2] ∧ u ∉ [t.1, t.2.1, t.2.2] ∧ v ∉ [t.1, t.2.1, t.2.2]

/-- The dart runs on the edge that separates the halves of a triangle at the starred edge `uv`. -/
def IsSpoke (u v w : V) (t : V × V × V) : Prop :=
  t.2.2 ∈ s(u, v) ∧ w ∈ s(t.1, t.2.1)

open Classical in
/-- The third vertex of a triangle or of the half of it at the side `ab`: when the starred edge `uv`
ends there, it is replaced by the new vertex `w`. -/
noncomputable def half (u v w a b c : V) : V :=
  if s(a, c) = s(u, v) ∨ s(b, c) = s(u, v) then w else c

theorem half_comm (u v w a b c : V) : half u v w a b c = half u v w b a c := by
  unfold half
  congr 1
  exact propext or_comm

open Classical in
/-- The name that a dart gets when the edge `uv` is divided by the vertex `w`. -/
noncomputable def halved (u v w : V) (t : V × V × V) : V × V × V :=
  if s(t.1, t.2.1) = s(u, v) then (t.1, w, t.2.2) else (t.1, t.2.1, half u v w t.1 t.2.1 t.2.2)

namespace IsStarring

variable (hs : IsStarring P P' u v w)
include hs

/-- A triangle with a side that was there before is no wall. -/
theorem not_isWall_half (ha : w ≠ a) (hb : w ≠ b) (hc : w ≠ c) :
    ¬ IsWall u v w (a, b, half u v w a b c) := by
  have hw := hs.notMem
  unfold half
  rw [Sym2.mem_iff, not_or] at hw
  simp only [IsWall, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff]
  grind

section

variable (h : IsPositiveOrder P)
include h

theorem notMem_of_pos (hP : P a b c d) : w ∉ [a, b, c, d] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl)
  exacts [hs.fresh hP, hs.fresh (h.flip hP), hs.fresh (h.step (h.step hP)),
    hs.fresh (h.step (h.step (h.flip hP)))]

/-- The tetrahedra away from the starred edge. -/
theorem of_ne (hP : P a b c d) (h₁ : s(a, b) ≠ s(u, v)) (h₂ : s(a, c) ≠ s(u, v))
    (h₃ : s(a, d) ≠ s(u, v)) (h₄ : s(b, c) ≠ s(u, v)) (h₅ : s(b, d) ≠ s(u, v))
    (h₆ : s(c, d) ≠ s(u, v)) : P' a b c d := by
  refine (hs.iff_of_notMem (hs.notMem_of_pos h hP)).2 ⟨hP, fun ⟨hu, hv⟩ => ?_⟩
  have := hs.ne
  simp only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, Sym2.eq_iff] at *
  grind

theorem halved_injective : Injective fun t : OrderedTriangle P p => halved u v w t.1 := by
  rintro ⟨⟨a, b, c⟩, ha, hb, hc, d, hd⟩ ⟨⟨a', b', c'⟩, ha', hb', hc', d', hd'⟩ e
  have hn := hs.notMem_of_pos h hd
  have hn' := hs.notMem_of_pos h hd'
  have hn₁ := h.nodup hd
  have hn₂ := h.nodup hd'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn hn' hn₁ hn₂
  simp only [halved, half] at e
  refine Subtype.ext ?_
  split_ifs at e <;> simp only [Sym2.eq_iff, Prod.mk.injEq] at * <;> grind

end

section

variable (h' : IsPositiveOrder P')
include h'

/-- A new tetrahedron has one of the two ends. -/
theorem mem_or_mem (hP : P' a b c d) (hw : w ∈ [a, b, c, d]) :
    u ∈ [a, b, c, d] ∨ v ∈ [a, b, c, d] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (hs.mem hP).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  · have := hs.mem (h'.flip hP)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have := hs.mem (h'.step (h'.step hP))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have := hs.mem (h'.step (h'.step (h'.flip hP)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto

/-- The apex of a tetrahedron over a wall is an end of the starred edge. -/
theorem mem_of_isWall (ht : IsWall u v w (a, b, c)) (hP : P' a b c d) : d ∈ s(u, v) := by
  obtain ⟨hw, hu, hv⟩ := ht
  have := hs.mem_or_mem h' hP
  simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.mem_iff] at *
  grind

end

variable (h : IsPositiveOrder P) (h' : IsPositiveOrder P')
include h h'

/-- The halves of a tetrahedron at the starred edge, where the second vertex was an end. -/
theorem snd_iff (e : s(a, b) = s(u, v)) : P' a w c d ↔ P a b c d := by
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs.left
  · rw [h'.flip_iff, hs.right, h.flip_iff]

/-- The halves of a tetrahedron at the starred edge, where the first vertex was an end. -/
theorem fst_iff (e : s(a, b) = s(u, v)) : P' w b c d ↔ P a b c d := by
  rw [h'.flip_iff, hs.snd_iff h h' (Sym2.eq_swap.trans e), h.flip_iff]

/-- The halves of a tetrahedron at the starred edge, where the third vertex was an end. -/
theorem third_iff (e : s(a, c) = s(u, v) ∨ s(b, c) = s(u, v) ∨ s(c, d) = s(u, v)) :
    P' a b w d ↔ P a b c d := by
  rcases e with e | e | e
  · rw [h'.turn_iff, hs.snd_iff h h' e, ← h.turn_iff]
  · rw [h'.step_iff, hs.snd_iff h h' e, ← h.step_iff]
  · rw [h'.turn_iff, h'.step_iff, hs.fst_iff h h' e, ← h.step_iff, ← h.turn_iff]

/-- The halves of a tetrahedron at the starred edge, where the fourth vertex was an end. -/
theorem fourth_iff (e : s(a, d) = s(u, v) ∨ s(b, d) = s(u, v) ∨ s(c, d) = s(u, v)) :
    P' a b c w ↔ P a b c d := by
  rw [h'.flip_iff, hs.third_iff h h' (c := d) (by rwa [Sym2.eq_swap (a := d), or_left_comm]),
    h.flip_iff]

/-- The starred edge is gone. -/
theorem mk_ne (hP : P' a b c d) : s(a, b) ≠ s(u, v) := fun e => by
  by_cases hw : w ∈ [a, b, c, d]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hs.notMem (e ▸ Sym2.mem_mk_left w b)
    · exact hs.notMem (e ▸ Sym2.mem_mk_right a w)
    · simpa using h.nodup ((hs.snd_iff h h' e).1 (h'.turn_iff.1 hP))
    · simpa using h.nodup ((hs.snd_iff h h' e).1 (h'.turn_iff.1 (h'.turn_iff.1 hP)))
  · refine ((hs.iff_of_notMem hw).1 hP).2 ?_
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The half of a tetrahedron at the side `ab`, or the whole of it when it was not cut. -/
theorem half_half (hP : P a b c d) (h₁ : s(a, b) ≠ s(u, v)) (h₂ : s(c, d) ≠ s(u, v)) :
    P' a b (half u v w a b c) (half u v w a b d) := by
  have hn := h.nodup hP
  have hne := hs.ne
  unfold half
  split_ifs with hc hd hd
  · exfalso
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, ne_eq, Sym2.eq_iff] at *
    grind
  · exact (hs.third_iff h h' (hc.imp_right .inl)).2 hP
  · exact (hs.fourth_iff h h' (hd.imp_right .inl)).2 hP
  · rw [not_or] at hc hd
    exact hs.of_ne h hP h₁ hc.1 hd.1 hc.2 hd.2 h₂

/-- The names of a dart on a spoke. -/
theorem exists_of_isSpoke {t : OrderedTriangle P' p} (ht : IsSpoke u v w t.1) :
    ∃ a b c, s(a, b) = s(u, v) ∧ c ∉ s(u, v) ∧ (t.1 = (c, w, a) ∨ t.1 = (w, c, a)) := by
  obtain ⟨d, hd⟩ := t.2.2.2.2
  obtain ⟨⟨b, hb⟩, hw⟩ := ht
  have h₁ := hs.mk_ne h h' (h'.step hd)
  have h₂ := hs.mk_ne h h' (h'.step (h'.step hd))
  have hn := h'.nodup hd
  have hb' : s(t.1.2.2, b) = s(u, v) := hb.symm
  rw [← hb'] at h₁ h₂ ⊢
  obtain ⟨⟨x, y, a⟩, ht⟩ := t
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Sym2.mem_iff, ne_eq,
    Sym2.eq_iff] at *
  rcases hw with rfl | rfl
  · exact ⟨a, b, y, .inl ⟨rfl, rfl⟩, by tauto, .inr rfl⟩
  · exact ⟨a, b, x, .inl ⟨rfl, rfl⟩, by tauto, .inl rfl⟩

variable (hp : p ∉ s(u, v)) (hw : w ≠ p)
include hp hw

/-- The halves of the triangles are triangles. -/
theorem exists_eq_halved (t : OrderedTriangle P p) : ∃ t' : OrderedTriangle P' p,
    t'.1 = halved u v w t.1 ∧ ¬ IsWall u v w t'.1 ∧ ¬ IsSpoke u v w t'.1 := by
  obtain ⟨⟨a, b, c⟩, ha, hb, hc, d, hd⟩ := t
  have hn := hs.notMem_of_pos h hd
  have hn' := h.nodup hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn hn'
  by_cases e : s(a, b) = s(u, v)
  · refine ⟨⟨(a, w, c), ha, hw, hc, d, (hs.snd_iff h h' e).2 hd⟩, (if_pos e).symm, ?_, ?_⟩
    · rintro ⟨-, hu, hv⟩
      rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hu (by simp), hv (by simp)]
    · rintro ⟨hc, -⟩
      rw [← e, Sym2.mem_iff] at hc
      tauto
  · have h₁ : half u v w a b c ≠ p := by
      unfold half
      split_ifs
      exacts [hw, hc]
    have h₂ : ∃ d', P' a b (half u v w a b c) d' := by
      by_cases e' : s(c, d) = s(u, v)
      · refine ⟨w, ?_⟩
        rw [half, if_neg]
        · exact (hs.fourth_iff h h' (.inr (.inr e'))).2 hd
        · rw [← e']
          simp only [Sym2.eq_iff]
          tauto
      · exact ⟨_, hs.half_half h h' hd e e'⟩
    refine ⟨⟨(a, b, half u v w a b c), ha, hb, h₁, h₂⟩, (if_neg e).symm,
      hs.not_isWall_half hn.1 hn.2.1 hn.2.2.1, ?_⟩
    rintro ⟨-, hc⟩
    rw [Sym2.mem_iff] at hc
    tauto

/-- All other triangles are walls, start at the new vertex or belong to a dart on a spoke. -/
theorem exists_halved_eq {t' : OrderedTriangle P' p} (h₁ : ¬ IsWall u v w t'.1)
    (h₂ : ¬ IsSpoke u v w t'.1) (h₃ : t'.1.1 ≠ w) :
    ∃ t : OrderedTriangle P p, halved u v w t.1 = t'.1 := by
  obtain ⟨⟨a, b, c⟩, ha, hb, hc, d, hd⟩ := t'
  simp only [IsWall, IsSpoke, List.mem_cons, List.not_mem_nil, or_false, Sym2.mem_iff] at h₁ h₂ h₃
  have hw' := hs.notMem
  rw [Sym2.mem_iff, not_or] at hw'
  by_cases hb : b = w
  · subst hb
    obtain ⟨b', hb'⟩ : a ∈ s(u, v) := by
      rw [Sym2.mem_iff]
      grind
    refine ⟨⟨(a, b', c), ha, ?_, hc, d, (hs.snd_iff h h' hb'.symm).1 hd⟩, if_pos hb'.symm⟩
    exact fun e => hp (hb' ▸ e ▸ Sym2.mem_mk_right a b')
  · have hab := hs.mk_ne h h' hd
    have hbc := hs.mk_ne h h' (h'.step hd)
    have hca := hs.mk_ne h h' (h'.step (h'.step hd))
    by_cases hc : c = w
    · subst hc
      obtain ⟨c', hc'⟩ : ∃ c', s(a, c') = s(u, v) ∨ s(b, c') = s(u, v) := by
        simp only [Sym2.eq_iff]
        grind
      refine ⟨⟨(a, b, c'), ha, ‹_›, ?_, d, (hs.third_iff h h' (hc'.imp_right .inl)).1 hd⟩,
        (if_neg hab).trans (congrArg (fun c => (a, b, c)) (if_pos hc'))⟩
      rintro rfl
      rcases hc' with e | e
      exacts [hp (e ▸ Sym2.mem_mk_right _ _), hp (e ▸ Sym2.mem_mk_right _ _)]
    · have : ∃ d, P a b c d := by
        by_cases hdw : d = w
        · subst hdw
          obtain ⟨d', hd'⟩ :
              ∃ d', s(a, d') = s(u, v) ∨ s(b, d') = s(u, v) ∨ s(c, d') = s(u, v) := by
            have := hs.mem_or_mem h' hd (by simp)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            simp only [Sym2.eq_iff]
            grind
          exact ⟨d', (hs.fourth_iff h h' hd').1 hd⟩
        · refine ⟨d, ((hs.iff_of_notMem ?_).1 hd).1⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          grind
      refine ⟨⟨(a, b, c), ha, ‹_›, ‹_›, this⟩,
        (if_neg hab).trans (congrArg (fun c => (a, b, c)) (if_neg ?_))⟩
      rw [not_or, Sym2.eq_swap]
      exact ⟨hca, hbc⟩

/-- The halves of the triangles on the boundary are those on the boundary. -/
theorem halved_iff (t : OrderedTriangle P p) : P' (halved u v w t.1).1 (halved u v w t.1).2.1
    (halved u v w t.1).2.2 p ↔ P t.1.1 t.1.2.1 t.1.2.2 p := by
  obtain ⟨⟨a, b, c⟩, ha, hb, hc, d, hd⟩ := t
  have hp' {x : V} : s(x, p) ≠ s(u, v) := fun e => hp (e ▸ Sym2.mem_mk_right x p)
  by_cases e : s(a, b) = s(u, v)
  · simp only [halved, e, if_true]
    exact hs.snd_iff h h' e
  · by_cases e' : s(a, c) = s(u, v) ∨ s(b, c) = s(u, v)
    · simp only [halved, e, half, e', if_false, if_true]
      exact hs.third_iff h h' (e'.imp_right .inl)
    · simp only [halved, e, half, e', if_false]
      refine ⟨fun hP => ((hs.iff_of_notMem ?_).1 hP).1, fun hP => ?_⟩
      · have hn := hs.notMem_of_pos h hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
        grind
      · rw [not_or] at e'
        exact hs.of_ne h hP e e'.1 hp' e'.2 hp' hp'

end IsStarring

end TuraevViro
