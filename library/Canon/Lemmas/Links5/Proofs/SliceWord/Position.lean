import Canon.Lemmas.Links5.Proofs.SliceWord.Strands

/-!
# Polygonal ribbon graphs in general position

Seen from the front, the strands of a polygonal ribbon graph in general position meet only at their
common ends and in crossings, one at a time.

## Main definitions

* `Links5.SliceWord.IsGeneral`: the layout is in general position, seen from the front.

## Main statements

* `Links5.SliceWord.IsStrandChart.meet`: where two strands are over one place, they cross or have a
  common vertex or coupon.
-/

noncomputable section

open Set Filter Topology

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}

variable (L) in
/-- The layout is **in general position**, seen from the front: the ends at the bottom, those at the
top, and the segments at the height of a vertex or coupon differ in `x`, also from this vertex or
coupon, and at each height at most two segments are over one place, where they have different
slopes. -/
structure IsGeneral : Prop where
  bottom : Function.Injective fun i => (L.bottom i).1.1
  top : Function.Injective fun j => (L.top j).1.1
  event : ∀ a, Function.Injective (fun k => (L.levelAt (L.height a) k).1.1) ∧
    ∀ k, (L.levelAt (L.height a) k).1.1 ≠ L.pos (Shape.eventNode a) 0
  slopes : ∀ h (k l : L.Crossing h), k ≠ l → (L.levelAt h k).1.1 = (L.levelAt h l).1.1 →
    L.dir k.1 0 / L.dir k.1 1 ≠ L.dir l.1 0 / L.dir l.1 1
  pair : ∀ h (k l k' l' : L.Crossing h), k ≠ l → (L.levelAt h k).1.1 = (L.levelAt h l).1.1 →
    k' ≠ l' → (L.levelAt h k').1.1 = (L.levelAt h l').1.1 → k' = k ∧ l' = l ∨ k' = l ∧ l' = k

variable (hL : L.IsAdmissible) (hreg : L.IsRegular) (hG : IsGeneral L)

include hL hreg hG in
/-- Different nodes at one height differ in `x`. -/
theorem eq_of_pos {n n' : S.Node} (h₁ : L.pos n 1 = L.pos n' 1) (h₀ : L.pos n 0 = L.pos n' 0) :
    n = n' := by
  obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n <;>
    obtain ⟨a', rfl⟩ | ⟨i', rfl⟩ := S.exists_eventNode_or_end n'
  · rw [← L.height_eq, ← L.height_eq] at h₁
    rw [hreg h₁]
  · have := hL.height_mem a
    rw [← L.height_eq] at h₁
    rcases i' with i' | i'
    exacts [absurd h₁ this.1.ne', absurd h₁ this.2.ne]
  · have := hL.height_mem a'
    rw [← L.height_eq] at h₁
    rcases i with i | i
    exacts [absurd h₁ this.1.ne, absurd h₁ this.2.ne']
  · rcases i with i | i <;> rcases i' with i' | i'
    · rw [hG.bottom h₀]
    · norm_num [Layout.pos] at h₁
    · norm_num [Layout.pos] at h₁
    · rw [hG.top h₀]

include hL hG in
/-- A segment through the height of a node differs from the node in `x`. -/
theorem point_ne_node {n : S.Node} (l : L.Crossing (L.pos n 1)) :
    L.point l.1 (L.paramAt l.1 (L.pos n 1)) 0 ≠ L.pos n 0 := by
  obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
  · have := (hG.event a).2
    rw [L.height_eq] at this
    exact this l
  · have h := (L.crossing_iff (L.reaches_of_crossing l).2).1 l.2
    have h₁ := hL.pos_mem_Icc (L.lowNode l.1)
    have h₂ := hL.pos_mem_Icc (L.highNode l.1)
    rcases i with i | i
    exacts [absurd h.1 h₁.1.not_gt, absurd h.2 h₂.2.not_gt]

/-- A segment that reaches a height passes it or has a node there. -/
theorem crossing_or_node {k : Fin S.numSegments} {y : ℝ} (hk : L.Reaches k y) :
    (∃ l : L.Crossing y, l.1 = k) ∨ ∃ b, L.pos (S.node k b) 1 = y := by
  rcases hk.1.lt_or_eq with h | h
  · exact .inl ⟨⟨k, h⟩, rfl⟩
  · rcases mul_eq_zero.1 h with h | h
    exacts [.inr ⟨false, sub_eq_zero.1 h⟩, .inr ⟨true, sub_eq_zero.1 h⟩]

namespace IsStrandChart

variable (hC : IsStrandChart L C strand) (hs : L.HasSlopes)
include hC hs

/-- Above each of its heights but the last one a strand goes on along a segment. -/
theorem exists_up {i : Fin C.size} {e : ℝ} (he : e ∈ Ico (C.lo i) (C.hi i)) :
    ∃ k, strand k = i ∧ L.pos (L.lowNode k) 1 ≤ e ∧ e < L.pos (L.highNode k) 1 := by
  by_contra! h
  have h₁ : ∀ k, ∀ᶠ y in 𝓝[>] e, strand k = i → ¬ L.Reaches k y := fun k => by
    rcases le_or_gt (L.pos (L.lowNode k) 1) e with hk | hk
    · filter_upwards [self_mem_nhdsWithin] with y hy hi hr
      exact (((L.reaches_iff (hs k)).1 hr).2.trans (h k hi hk)).not_gt hy
    · filter_upwards [Ioo_mem_nhdsGT hk] with y hy _ hr
      exact ((L.reaches_iff (hs k)).1 hr).1.not_gt hy.2
  obtain ⟨y, hy, hy'⟩ := ((eventually_all.2 h₁).and (Ioo_mem_nhdsGT he.2)).exists
  obtain ⟨k, hk, hr⟩ := hC.exists_segment i y ⟨he.1.trans hy'.1.le, hy'.2.le⟩
  exact hy k hk hr

/-- Below each of its heights but the first one a strand goes on along a segment. -/
theorem exists_down {i : Fin C.size} {e : ℝ} (he : e ∈ Ioc (C.lo i) (C.hi i)) :
    ∃ k, strand k = i ∧ L.pos (L.lowNode k) 1 < e ∧ e ≤ L.pos (L.highNode k) 1 := by
  by_contra! h
  have h₁ : ∀ k, ∀ᶠ y in 𝓝[<] e, strand k = i → ¬ L.Reaches k y := fun k => by
    rcases le_or_gt e (L.pos (L.highNode k) 1) with hk | hk
    · have hk' : e ≤ L.pos (L.lowNode k) 1 ∨ strand k ≠ i := by
        by_contra! h'
        exact (h k h'.2 h'.1).not_ge hk
      filter_upwards [self_mem_nhdsWithin] with y hy hi hr
      exact ((hk'.resolve_right (not_not.2 hi)).trans ((L.reaches_iff (hs k)).1 hr).1).not_gt hy
    · filter_upwards [Ioo_mem_nhdsLT hk] with y hy _ hr
      exact ((L.reaches_iff (hs k)).1 hr).2.not_gt hy.1
  obtain ⟨y, hy, hy'⟩ := ((eventually_all.2 h₁).and (Ioo_mem_nhdsLT he.1)).exists
  obtain ⟨k, hk, hr⟩ := hC.exists_segment i y ⟨hy'.1.le, hy'.2.le.trans he.2⟩
  exact hy k hk hr

include hL hreg hG in
/-- Two strands over one place cross, or they have a common vertex or coupon. -/
theorem meet {i j : Fin C.size} {y : ℝ} (hi : y ∈ Icc (C.lo i) (C.hi i))
    (hj : y ∈ Icc (C.lo j) (C.hi j)) (hij : i ≠ j) (hx : C.place i y 0 = C.place j y 0) :
    (∃ k l : L.Crossing y, strand k.1 = i ∧ strand l.1 = j) ∨
      ∃ a, L.height a = y ∧ C.place i y = L.pos (Shape.eventNode a) ∧
        C.place j y = L.pos (Shape.eventNode a) := by
  obtain ⟨k, rfl, hk⟩ := hC.exists_segment i y hi
  obtain ⟨l, rfl, hl⟩ := hC.exists_segment j y hj
  have hp : ∀ {k : Fin S.numSegments} {b : Bool}, L.pos (S.node k b) 1 = y →
      C.place (strand k) y = L.pos (S.node k b) := fun {k b} h => h ▸ hC.place_node hs
  rcases crossing_or_node hk with ⟨k', hk'⟩ | ⟨b, hb⟩ <;>
    rcases crossing_or_node hl with ⟨l', hl'⟩ | ⟨b', hb'⟩
  · exact .inl ⟨k', l', by rw [hk'], by rw [hl']⟩
  · subst hb'
    refine absurd ?_ (point_ne_node hL hG k')
    rw [hk', hC.place k _ hk, hx, hp rfl]
  · subst hb
    refine absurd ?_ (point_ne_node hL hG l')
    rw [hl', hC.place l _ hl, ← hx, hp rfl]
  · have hn := eq_of_pos hL hreg hG (hb.trans hb'.symm) (by rw [← hp hb, ← hp hb', hx])
    obtain ⟨a, ha⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end (S.node k b)
    · exact .inr ⟨a, by rw [L.height_eq, ha, hb], by rw [ha, hp hb], by rw [ha, hn, hp hb']⟩
    · exact absurd (congrArg strand (S.node_eq_end hi (hn ▸ hi)).1) hij

end IsStrandChart

end Links5.SliceWord
