/-
Maps by walks moved along tracks.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkShortcuts

/-!
# Moving a map along tracks

Tracks from new values of the vertices to the old ones conjugate a map by walks; on chosen pairs
whose conjugated walk moves to the two new values a single step is taken instead.  The image of a
walk then moves to the old image between the tracks of its ends.

## Main definitions

* `LowDimensionalTopology.Tower.retrack`: the new walks.

## Main results

* `LowDimensionalTopology.Tower.IsWalkMap.isWalkMap_retrack`: the new map.
* `LowDimensionalTopology.Tower.IsWalkMap.exists_movesWithin_retrack`: the images of walks.
-/

namespace LowDimensionalTopology.Tower

variable {U V : Type*} {G : U → U → U → Prop} {F : V → V → V → Prop} {L A B : ℕ}
  {f f' : U → V} {π : U → U → List V} {ρ : U → List V} {single : U → U → Prop}

open Classical in
/-- The walks conjugated by tracks, single steps on chosen pairs. -/
noncomputable def retrack (f' : U → V) (ρ : U → List V) (single : U → U → Prop)
    (π : U → U → List V) (a b : U) : List V :=
  if a = b then [f' a] else if single a b then [f' a, f' b] else ρ a ++ (π a b ++ (ρ b).reverse)

namespace IsWalkMap

variable (h : IsWalkMap G F L A f π) (hF : IsFaceRel F)
  (hρ : ∀ u, IsTrack F B (ρ u) (f' u) (f u))
  (hsingle : ∀ a b, single a b → a ≠ b → F (f' a) (f' a) (f' b) ∧
    MovesWithin F B (ρ a ++ (π a b ++ (ρ b).reverse)) [f' a, f' b])
include h hρ hsingle

variable (hrefl : ∀ a b, G a a b → F (f a) (f a) (f a) ∧ F (f b) (f b) (f b))

/-- A new walk moves to the conjugated one. -/
theorem movesWithin_retrack (a b : U) :
    MovesWithin F (2 * B + 1) (retrack f' ρ single π a b) (ρ a ++ (π a b ++ (ρ b).reverse)) := by
  unfold retrack
  split_ifs with hab hs
  · subst hab
    rw [h.self]
    exact (((hρ a).moves_append_reverse.symm).trans
      (MovesWithin.repeat_join (hρ a).last _)).mono le_rfl
  · exact ((hsingle a b hs hab).2.symm).mono (by omega)
  · exact .refl _ _

omit h hsingle in
/-- The ends of a new walk. -/
theorem ends_retrack (a b : U) :
    (retrack f' ρ single π a b).head? = some (f' a) ∧
      (retrack f' ρ single π a b).getLast? = some (f' b) := by
  unfold retrack
  split_ifs with hab hs
  · simp [hab]
  · simp
  · refine ⟨?_, ?_⟩
    · rw [List.head?_append, (hρ a).head]
      rfl
    · rw [← List.append_assoc, List.getLast?_append, List.getLast?_reverse, (hρ b).head]
      rfl

include hF hrefl

/-- **The new map.** -/
theorem isWalkMap_retrack :
    IsWalkMap G F (L + 2 * B + 1) (A + 8 * B + 6) f' (retrack f' ρ single π) := by
  refine ⟨fun a => by simp [retrack], ends_retrack (π := π) (single := single) hρ,
    fun a b hab => ?_,
    fun a b c habc => ?_⟩
  · obtain ⟨hwalk, hlen⟩ := h.walk a b hab
    unfold retrack
    split_ifs with e hs
    · exact ⟨List.isChain_singleton _, by simp⟩
    · exact ⟨List.isChain_pair.2 (hsingle a b hs e).1, by simp⟩
    · obtain ⟨-, ha, ca, la⟩ := hρ a
      obtain ⟨hb, -, cb, lb⟩ := (hρ b).reverse
      have hone : ∀ {x y : V}, F x y x ∧ F y x y → F x x y := fun e => hF.rot e.1
      refine ⟨(ca.imp fun x y => hone).append (hwalk.append (cb.imp fun x y => hone) ?_) ?_,
        by simp only [List.length_append] at *; omega⟩
      · intro x hx y hy
        rw [(h.ends a b).2, Option.mem_def, Option.some.injEq] at hx
        rw [hb, Option.mem_def, Option.some.injEq] at hy
        exact hx ▸ hy ▸ (hrefl a b hab).2
      · intro x hx y hy
        rw [ha, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_append, (h.ends a b).1, Option.some_or, Option.mem_def,
          Option.some.injEq] at hy
        exact hx ▸ hy ▸ (hrefl a b hab).1
  · obtain ⟨q, hq⟩ := exists_eq_cons (ends_retrack (π := π) (single := single) hρ b c).1
    obtain ⟨p, hp⟩ := exists_eq_cons (h.ends b c).1
    have h₁ : MovesWithin F 1 (retrack f' ρ single π a b ++ (retrack f' ρ single π b c).tail)
        (retrack f' ρ single π a b ++ retrack f' ρ single π b c) := by
      rw [hq, List.tail_cons]
      exact MovesWithin.repeat_join (ends_retrack (π := π) (single := single) hρ a b).2 q
    have h₂ := ((h.movesWithin_retrack hρ hsingle a b).append_right
      (retrack f' ρ single π b c)).trans ((h.movesWithin_retrack hρ hsingle b c).append_left
      (ρ a ++ (π a b ++ (ρ b).reverse)))
    have h₃ : MovesWithin F (2 * B + 1)
        ((ρ a ++ (π a b ++ (ρ b).reverse)) ++ (ρ b ++ (π b c ++ (ρ c).reverse)))
        (ρ a ++ (π a b ++ (π b c ++ (ρ c).reverse))) := by
      have e₁ := (hρ b).moves_reverse_append.congr (ρ a ++ π a b) (π b c ++ (ρ c).reverse)
      have e₂ := ((MovesWithin.repeat_join (F := F) (h.ends a b).2
        (π b c ++ (ρ c).reverse)).symm).append_left (ρ a)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ ⊢
      exact (e₁.trans e₂).mono (by omega)
    have h₄ : MovesWithin F 1 (ρ a ++ (π a b ++ (π b c ++ (ρ c).reverse)))
        (ρ a ++ ((π a b ++ (π b c).tail) ++ (ρ c).reverse)) := by
      have e := ((MovesWithin.repeat_join (F := F) (h.ends a b).2 p).symm).congr (ρ a)
        (ρ c).reverse
      rw [hp, List.tail_cons]
      simp only [List.append_assoc, List.cons_append] at e ⊢
      exact e
    have h₅ := (h.face a b c habc).congr (ρ a) (ρ c).reverse
    have h₆ := (h.movesWithin_retrack hρ hsingle a c).symm
    simp only [List.append_assoc] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    exact (((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).mono (by omega)

omit hF hrefl in
/-- **The image of a walk moves to the old image between the tracks.** -/
theorem exists_movesWithin_retrack :
    ∀ (a : U) (w : List U) (z : U), (a :: w).getLast? = some z →
      ∃ n, MovesWithin F n (walkImage f' (retrack f' ρ single π) (a :: w))
        (ρ a ++ (walkImage f π (a :: w) ++ (ρ z).reverse))
  | a, [], z, hz => by
    obtain rfl : a = z := by simpa using hz
    exact ⟨_, (hρ a).moves_append_reverse.symm.trans
      (MovesWithin.repeat_join (F := F) (hρ a).last _)⟩
  | a, b :: w, z, hz => by
    rw [List.getLast?_cons_cons] at hz
    obtain ⟨n, hn⟩ := exists_movesWithin_retrack b w z hz
    obtain ⟨p, hp⟩ := exists_eq_cons (h.head?_walkImage b w)
    have h₁ : MovesWithin F 1 (walkImage f' (retrack f' ρ single π) (a :: b :: w))
        (retrack f' ρ single π a b ++ walkImage f' (retrack f' ρ single π) (b :: w)) := by
      obtain ⟨q, hq⟩ : ∃ q, walkImage f' (retrack f' ρ single π) (b :: w) = f' b :: q := by
        cases w with
        | nil => exact ⟨[], rfl⟩
        | cons c w =>
          obtain ⟨q, hq⟩ := exists_eq_cons (ends_retrack (π := π) (single := single) hρ b c).1
          exact ⟨q ++ (walkImage f' (retrack f' ρ single π) (c :: w)).tail,
            by rw [walkImage, hq]; rfl⟩
      rw [walkImage, hq, List.tail_cons]
      exact MovesWithin.repeat_join (ends_retrack (π := π) (single := single) hρ a b).2 q
    have h₂ := ((h.movesWithin_retrack hρ hsingle a b).append_right
      (walkImage f' (retrack f' ρ single π) (b :: w))).trans
      (hn.append_left (ρ a ++ (π a b ++ (ρ b).reverse)))
    have h₃ := (hρ b).moves_reverse_append.congr (ρ a ++ π a b)
      (walkImage f π (b :: w) ++ (ρ z).reverse)
    have h₄ := ((MovesWithin.repeat_join (F := F) (h.ends a b).2
      (walkImage f π (b :: w) ++ (ρ z).reverse)).symm).append_left (ρ a)
    have h₅ := ((MovesWithin.repeat_join (F := F) (h.ends a b).2 p).symm).congr (ρ a)
      (ρ z).reverse
    rw [show walkImage f π (a :: b :: w) = π a b ++ p by rw [walkImage, hp, List.tail_cons]]
    rw [hp] at h₂ h₃ h₄
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ h₄ h₅ ⊢
    exact ⟨_, (((h₁.trans h₂).trans h₃).trans h₄).trans h₅⟩

end IsWalkMap

end LowDimensionalTopology.Tower
