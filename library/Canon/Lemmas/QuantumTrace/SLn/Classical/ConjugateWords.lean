/-
Cyclically reduced words of conjugate elements of a free group.
-/
import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Conj

/-!
# Conjugate cyclically reduced words

Two cyclically reduced words represent conjugate elements of the free group only if one is a
rotation of the other.

## Main statements

* `FreeGroup.IsCyclicallyReduced.isRotated_of_isConj`.
-/

namespace FreeGroup

variable {α : Type*}

/-- The first letter of a cyclically reduced word may be moved to its end. -/
theorem IsCyclicallyReduced.rotate_one {a : α × Bool} {L : List (α × Bool)}
    (h : IsCyclicallyReduced (a :: L)) : IsCyclicallyReduced (L ++ [a]) := by
  refine ⟨(h.flatten_replicate 2).isReduced.infix ⟨[a], L, by simp [List.replicate]⟩, ?_⟩
  intro x hx y hy
  obtain rfl : a = x := by simpa using hx
  cases L with
  | nil => obtain rfl : a = y := by simpa using hy
           exact fun _ => rfl
  | cons b L =>
    obtain rfl : b = y := by simpa using hy
    exact (isReduced_cons_cons.1 h.isReduced).1

/-- The last letter of a cyclically reduced word may be moved to its front. -/
theorem IsCyclicallyReduced.rotate_last {a : α × Bool} {L : List (α × Bool)}
    (h : IsCyclicallyReduced (L ++ [a])) : IsCyclicallyReduced (a :: L) := by
  refine ⟨(h.flatten_replicate 2).isReduced.infix ⟨L, [a], by simp [List.replicate]⟩, ?_⟩
  intro x hx y hy
  obtain rfl : a = y := by simpa using hy
  rcases L.eq_nil_or_concat' with rfl | ⟨L, b, rfl⟩
  · obtain rfl : a = x := by simpa using hx
    exact fun _ => rfl
  · obtain rfl : b = x := by simpa [List.getLast?_cons, List.getLast?_append] using hx
    exact (isReduced_cons_cons.1 (h.isReduced.infix (L₁ := [b, a]) ⟨L, [], by simp⟩)).1

/-- The inverse of a reduced word is reduced. -/
private theorem isReduced_invRev [DecidableEq α] {L : List (α × Bool)} (h : IsReduced L) :
    IsReduced (FreeGroup.invRev L) :=
  IsReduced.of_reduce_eq (by rw [reduce_invRev, h.reduce_eq])

/-- A conjugate by a reduced word of a cyclically reduced word which is again cyclically reduced
is a rotation. -/
private theorem isRotated_of_conj [DecidableEq α] (C : List (α × Bool)) :
    ∀ {L L' : List (α × Bool)}, IsReduced C → IsCyclicallyReduced L → IsCyclicallyReduced L' →
      mk L' = mk C * mk L * (mk C)⁻¹ → L.IsRotated L' := by
  induction C using List.reverseRecOn with
  | nil =>
    intro L L' _ hL hL' h
    rw [← one_eq_mk, one_mul, inv_one, mul_one] at h
    have h' := reduce.sound h
    rw [hL.isReduced.reduce_eq, hL'.isReduced.reduce_eq] at h'
    exact h' ▸ List.IsRotated.refl _
  | append_singleton C y ih =>
    intro L L' hC hL hL' h
    have hC' : IsReduced C := hC.infix ⟨[], [y], by simp⟩
    obtain _ | ⟨a, M⟩ := L
    · rw [← one_eq_mk, mul_one, mul_inv_cancel] at h
      have h' := reduce.sound (h.trans (one_eq_mk (α := α)))
      rw [hL'.isReduced.reduce_eq, IsReduced.nil.reduce_eq] at h'
      exact h' ▸ List.IsRotated.refl _
    by_cases h1 : a = (y.1, !y.2)
    · -- the conjugating letter cancels the first one
      subst h1
      refine List.IsRotated.trans (⟨1, ?_⟩ : List.IsRotated _ (M ++ [(y.1, !y.2)]))
        (ih hC' hL.rotate_one hL' ?_)
      · simp
      · rw [h, ← mul_mk (L₁ := C), ← mul_mk (L₁ := M),
          show mk ((y.1, !y.2) :: M) = (mk [y])⁻¹ * mk M by rw [inv_mk, mul_mk]; simp [FreeGroup.invRev],
          show mk [(y.1, !y.2)] = (mk [y])⁻¹ by rw [inv_mk]; simp [FreeGroup.invRev]]
        group
    obtain hM | ⟨M', b, hM⟩ := (a :: M).eq_nil_or_concat'
    · simp at hM
    rw [hM] at hL h ⊢
    by_cases h2 : b = y
    · -- the conjugating letter cancels the last one
      subst h2
      refine List.IsRotated.trans (⟨M'.length, ?_⟩ : List.IsRotated _ (b :: M'))
        (ih hC' hL.rotate_last hL' ?_)
      · simp [List.rotate_append_length_eq]
      · rw [h, ← mul_mk (L₁ := C), ← mul_mk (L₁ := M'),
          show mk (b :: M') = mk [b] * mk M' from (mul_mk (L₁ := [b])).symm]
        group
    -- nothing cancels, so the conjugate is not cyclically reduced
    exfalso
    set W := C ++ [y] with hW
    have hred : IsReduced (W ++ (M' ++ [b]) ++ FreeGroup.invRev W) := by
      refine IsReduced.append_overlap ?_ ?_ (by simp)
      · refine List.isChain_append.2 ⟨hC, hL.isReduced, ?_⟩
        intro u hu v hv
        obtain rfl : y = u := by simpa [hW] using hu
        obtain rfl : a = v := by rw [← hM] at hv; simpa using hv
        intro huv
        by_contra hne
        exact h1 (Prod.ext huv.symm (by revert hne; cases y.2 <;> cases a.2 <;> simp))
      · refine List.isChain_append.2 ⟨hL.isReduced, isReduced_invRev hC, ?_⟩
        intro u hu v hv
        obtain rfl : b = u := by simpa using hu
        obtain rfl : (y.1, !y.2) = v := by
          simpa [hW, invRev_append, FreeGroup.invRev] using hv
        intro huv
        by_contra hne
        exact h2 (Prod.ext huv (by revert hne; cases y.2 <;> cases b.2 <;> simp))
    have hL'eq : L' = W ++ (M' ++ [b]) ++ FreeGroup.invRev W := by
      have h' := reduce.sound (L₁ := L') (L₂ := W ++ (M' ++ [b]) ++ FreeGroup.invRev W)
        (by rw [h, inv_mk, mul_mk, mul_mk])
      rwa [hL'.isReduced.reduce_eq, hred.reduce_eq] at h'
    obtain ⟨c, W', hc⟩ : ∃ c W', W = c :: W' := List.exists_cons_of_ne_nil (by simp [hW])
    have := hL'.2 (c.1, !c.2) (by simp [hL'eq, hc, FreeGroup.invRev, List.getLast?_append, List.getLast?_cons])
      c (by simp [hL'eq, hc]) rfl
    simp at this

/-- **Conjugate cyclically reduced words are rotations of each other.** -/
theorem IsCyclicallyReduced.isRotated_of_isConj {L L' : List (α × Bool)}
    (hL : IsCyclicallyReduced L) (hL' : IsCyclicallyReduced L') (h : IsConj (mk L) (mk L')) :
    L.IsRotated L' := by
  classical
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isRotated_of_conj c.toWord isReduced_toWord hL hL' (by rw [mk_toWord]; exact hc.symm)

end FreeGroup
