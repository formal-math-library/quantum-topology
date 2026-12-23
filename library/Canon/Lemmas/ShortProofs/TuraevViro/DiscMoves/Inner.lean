/-
The sides of triangles inside a disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.DiscOrientation

/-!
# The sides inside a disc

A side of a triangle of a disc that is no side of the rim is a side of a second triangle.

## Main results

* `Disc.exists_other`: the second triangle.
* `eq_or_of_isSide_snd`: the two sides of a cycle at its second vertex.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {V : Type*}

/-- The sides of a cycle at its second vertex go to the first and the third. -/
theorem eq_or_of_isSide_snd {a x b w : V} {l : List V} (h : (a :: x :: b :: l).Nodup)
    (hw : IsSide (a :: x :: b :: l) x w) : w = a ∨ w = b := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨⟨hax, -, -⟩, ⟨hxb, hxl⟩, -⟩ := h
  have hnot : x ∉ b :: l ++ [a] := by simp [hxb, hxl, Ne.symm hax]
  simp only [IsSide, sides_cons_cons, List.cons_append, pairs_cons_cons, List.mem_cons,
    Prod.mk.injEq] at hw
  rcases hw with (⟨e, -⟩ | ⟨-, e⟩ | e) | (⟨e, -⟩ | ⟨-, e⟩ | e)
  exacts [absurd e (Ne.symm hax), Or.inr e, absurd (mem_of_mem_pairs e).1 hnot, Or.inl e,
    absurd e hxb, absurd (mem_of_mem_pairs e).2 hnot]

/-- A side of a notched cycle is one of the two sides at the notch or a side of the closed
cycle. -/
theorem IsSide.notch {a x b p q : V} {l : List V} (h : IsSide (a :: x :: b :: l) p q) :
    IsSide (a :: b :: l) p q ∨ (p = a ∧ q = x ∨ p = x ∧ q = a) ∨
      (p = x ∧ q = b ∨ p = b ∧ q = x) := by
  simp only [IsSide, sides_cons_cons, List.cons_append, pairs_cons_cons, List.mem_cons,
    Prod.mk.injEq] at h ⊢
  rcases h with (h | h | h) | (h | h | h)
  exacts [Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr (Or.inl h)), Or.inl (Or.inl (Or.inr h)),
    Or.inr (Or.inl (Or.inr h.symm)), Or.inr (Or.inr (Or.inr h.symm)), Or.inl (Or.inr (Or.inr h))]

/-- A side of a cycle glued to another is the common side or a side of the glued cycle. -/
theorem IsSide.glue_left {u v p q : V} {l₁ l₂ : List V} (h : IsSide (u :: v :: l₁) p q) :
    (p = u ∧ q = v ∨ p = v ∧ q = u) ∨ IsSide (u :: l₂ ++ v :: l₁) p q := by
  simp only [IsSide, sides_cons_cons, sides_glue, List.mem_cons, List.mem_append,
    Prod.mk.injEq] at h ⊢
  rcases h with (h | h) | (h | h)
  exacts [Or.inl (Or.inl h), Or.inr (Or.inl (Or.inr h)), Or.inl (Or.inr h.symm),
    Or.inr (Or.inr (Or.inr h))]

/-- A side of a cycle glued to another is the common side or a side of the glued cycle. -/
theorem IsSide.glue_right {u v p q : V} {l₁ l₂ : List V} (h : IsSide (v :: u :: l₂) p q) :
    (p = u ∧ q = v ∨ p = v ∧ q = u) ∨ IsSide (u :: l₂ ++ v :: l₁) p q := by
  simp only [IsSide, sides_cons_cons, sides_glue, List.mem_cons, List.mem_append,
    Prod.mk.injEq] at h ⊢
  rcases h with (h | h) | (h | h)
  exacts [Or.inl (Or.inr h), Or.inr (Or.inl (Or.inl h)), Or.inl (Or.inl h.symm),
    Or.inr (Or.inr (Or.inl h))]

namespace Disc

variable [DecidableEq V]

omit [DecidableEq V] in
private theorem other_of_isSide {u v p q : V} (h : p = u ∧ q = v ∨ p = v ∧ q = u) {t : Finset V}
    (hu : u ∈ t) (hv : v ∈ t) : p ∈ t ∧ q ∈ t := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨hu, hv⟩, ⟨hv, hu⟩]

/-- **A side inside a disc lies in a second triangle.** -/
theorem exists_other {w : List V} {D : Finset (Finset V)} (h : Disc w D) {t : Finset V}
    (ht : t ∈ D) {p q : V} (hp : p ∈ t) (hq : q ∈ t) (hpq : p ≠ q) (hside : ¬IsSide w p q) :
    ∃ t' ∈ D, t' ≠ t ∧ p ∈ t' ∧ q ∈ t' := by
  induction h generalizing t p q with
  | @triangle a b c h =>
    obtain rfl := Finset.mem_singleton.1 ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    exfalso
    apply hside
    simp only [IsSide, sides_triangle, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hpq
        | tauto
  | @notch a x b l D hD hl hab ih =>
    have hnew : ({a, x, b} : Finset V) ∉ D := fun e => hab _ e (by simp) (by simp)
    have hba : IsSide (a :: b :: l) a b :=
      Or.inl (by rw [sides_cons_cons]; exact List.mem_cons_self)
    obtain ⟨ta, hta, ha₁, ha₂⟩ := hD.exists_mem_side (p := (a, x))
      (by rw [sides_cons_cons]; exact List.mem_cons_self)
    obtain ⟨tb, htb, hb₁, hb₂⟩ := hD.exists_mem_side (p := (x, b))
      (by simp [sides_cons_cons, pairs_cons_cons])
    rcases Finset.mem_insert.1 ht with rfl | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      exacts [absurd rfl hpq,
        ⟨ta, Finset.mem_insert_of_mem hta, ne_of_mem_of_not_mem hta hnew, ha₁, ha₂⟩,
        absurd hba hside,
        ⟨ta, Finset.mem_insert_of_mem hta, ne_of_mem_of_not_mem hta hnew, ha₂, ha₁⟩,
        absurd rfl hpq,
        ⟨tb, Finset.mem_insert_of_mem htb, ne_of_mem_of_not_mem htb hnew, hb₁, hb₂⟩,
        absurd hba.symm hside,
        ⟨tb, Finset.mem_insert_of_mem htb, ne_of_mem_of_not_mem htb hnew, hb₂, hb₁⟩,
        absurd rfl hpq]
    · by_cases hs : IsSide (a :: x :: b :: l) p q
      · refine ⟨{a, x, b}, Finset.mem_insert_self _ _, (ne_of_mem_of_not_mem ht hnew).symm, ?_⟩
        rcases hs.notch with e | e | e
        exacts [absurd e hside, other_of_isSide e (by simp) (by simp),
          other_of_isSide e (by simp) (by simp)]
      · obtain ⟨t', ht', hne, h'⟩ := ih ht hp hq hpq hs
        exact ⟨t', Finset.mem_insert_of_mem ht', hne, h'⟩
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    rcases Finset.mem_union.1 ht with ht | ht
    · by_cases hs : IsSide (u :: v :: l₁) p q
      · obtain ⟨s, hs₂, hv, hu⟩ := h₂.exists_mem_side (p := (v, u))
          (by rw [sides_cons_cons]; exact List.mem_cons_self)
        exact ⟨s, Finset.mem_union_right _ hs₂, fun e => notMem_of_meet h₁ hmeet ht (e ▸ hs₂),
          other_of_isSide (hs.glue_left.resolve_right hside) hu hv⟩
      · obtain ⟨t', ht', hne, h'⟩ := ih₁ ht hp hq hpq hs
        exact ⟨t', Finset.mem_union_left _ ht', hne, h'⟩
    · by_cases hs : IsSide (v :: u :: l₂) p q
      · obtain ⟨s, hs₁, hu, hv⟩ := h₁.exists_mem_side (p := (u, v))
          (by rw [sides_cons_cons]; exact List.mem_cons_self)
        exact ⟨s, Finset.mem_union_left _ hs₁, fun e => notMem_of_meet h₁ hmeet (e ▸ hs₁) ht,
          other_of_isSide (hs.glue_right.resolve_right hside) hu hv⟩
      · obtain ⟨t', ht', hne, h'⟩ := ih₂ ht hp hq hpq hs
        exact ⟨t', Finset.mem_union_right _ ht', hne, h'⟩
  | @rotate a l D hD ih =>
    exact ih ht hp hq hpq fun e =>
      hside (Or.imp (mem_sides_rotate a l).2 (mem_sides_rotate a l).2 e)

end Disc

end ShortProofs.TuraevViroExtended.DiscMoves
