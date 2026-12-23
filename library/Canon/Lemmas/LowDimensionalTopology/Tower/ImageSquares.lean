/-
Squares of tracks carried along a map by walks.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkShortcuts

/-!
# Images of squares

A square of two tracks and a walk is carried by a map by walks to a square, and tracks put in
front of the images give a square again.  The image of a path backwards is the image backwards up
to boundedly many moves.

## Main results

* `LowDimensionalTopology.Tower.IsMarking.isFaceRel_offFaces`: the faces off a surface.
* `LowDimensionalTopology.Tower.IsWalkMap.movesWithin_image_reverse`: images of reversed paths.
* `LowDimensionalTopology.Tower.IsWalkMap.movesWithin_image_square`: **the carried square.**

This file contains auxiliary lemmas only.
-/

namespace LowDimensionalTopology.Tower

variable {U V : Type*} {G : U → U → U → Prop} {F : V → V → V → Prop} {L A : ℕ} {f : U → V}
  {π : U → U → List V}

/-- The faces off a marked surface are a face relation. -/
theorem IsMarking.isFaceRel_offFaces {X : U → U → Prop} (h : IsMarking G X) :
    IsFaceRel (offFaces G X) where
  swap := fun hf => ⟨h.swap hf.1, fun e => hf.2.1 (h.symm e), h.not_cross hf⟩
  rot := fun hf => ⟨h.rot hf.1, h.not_cross hf, fun e => hf.2.2 (h.symm e)⟩
  dup := fun hf => ⟨h.dup hf.1, h.irrefl _, hf.2.1⟩

namespace IsWalkMap

/-- A map by walks is one for larger bounds. -/
theorem mono (h : IsWalkMap G F L A f π) {L' A' : ℕ} (hL : L ≤ L') (hA : A ≤ A') :
    IsWalkMap G F L' A' f π :=
  { h with
    walk := fun a b hab => ⟨(h.walk a b hab).1, (h.walk a b hab).2.trans (by omega)⟩
    face := fun a b c habc => (h.face a b c habc).mono hA }

variable (h : IsWalkMap G F L A f π) (hG : IsFaceRel G) (hF : IsFaceRel F)
include h hG hF

/-- **The image of a path backwards** is the image backwards up to moves. -/
theorem movesWithin_image_reverse {B : ℕ} {w : List U} {a b : U} (hw : IsTrack G B w a b) :
    MovesWithin F (2 * B * A + 2 * (L * B + 1) + 3) (walkImage f π w).reverse
      (walkImage f π w.reverse) := by
  have hI := h.isTrack_walkImage hF hw.head hw.last (hw.chain.imp fun _ _ e => hG.rot e.1)
    hw.length_le
  have hR := h.isTrack_walkImage hF hw.reverse.head hw.reverse.last
    (hw.reverse.chain.imp fun _ _ e => hG.rot e.1) hw.reverse.length_le
  have e₁ := MovesWithin.repeat_last (F := F) hI.reverse.last
  have e₂ := (h.movesWithin hw.moves_append_reverse).symm.append_left (walkImage f π w).reverse
  rw [h.walkImage_join hw.last hw.reverse.head, h.self, List.tail_cons, List.nil_append] at e₂
  simp only [walkImage, ← List.append_assoc] at e₂
  have e₃ := hI.moves_reverse_append.append_right (walkImage f π w.reverse).tail
  obtain ⟨t, ht⟩ := exists_eq_cons hR.head
  rw [ht, List.tail_cons] at e₂ e₃
  rw [List.singleton_append, ← ht] at e₃
  exact ((e₁.trans e₂).trans e₃).mono (by omega)

/-- **A carried square** with tracks in front. -/
theorem movesWithin_image_square {B n m : ℕ} {a a' k k' : U} {c c' : V} {l l' M : List U}
    {τ τ' : List V} (hl : IsTrack G B l a k) (hl' : IsTrack G B l' a' k')
    (hM : M.head? = some a ∧ M.getLast? = some a')
    (hsquare : MovesWithin G n (l.reverse ++ M.tail ++ l'.tail) [k, k'])
    (hτ : MovesWithin F m (τ ++ π k k' ++ τ'.reverse) [c, c']) :
    MovesWithin F (n * A + m + (2 * B * A + 2 * (L * B + 1) + 3) + 2)
      ((τ ++ (walkImage f π l).reverse) ++
        (walkImage f π M ++ (τ' ++ (walkImage f π l').reverse).reverse)) [c, c'] := by
  have hrev := (h.movesWithin_image_reverse hG hF hl).congr τ
    (walkImage f π M ++ (walkImage f π l' ++ τ'.reverse))
  have hsq := (h.movesWithin hsquare).congr τ τ'.reverse
  obtain ⟨u, hu⟩ := exists_eq_concat hl.reverse.last
  obtain ⟨p, hp⟩ := exists_eq_cons hM.1
  obtain ⟨r, hr⟩ := exists_eq_concat hM.2
  obtain ⟨t, ht⟩ := exists_eq_cons hl'.head
  have hIM : walkImage f π (M ++ l'.tail) = walkImage f π M ++ (walkImage f π l').tail := by
    rw [hr, ht, List.tail_cons, List.append_assoc, List.singleton_append,
      h.walkImage_append r a' t]
  have himage : walkImage f π (l.reverse ++ M.tail ++ l'.tail) =
      walkImage f π l.reverse ++
        ((walkImage f π M).tail ++ (walkImage f π l').tail) := by
    rw [show l.reverse ++ M.tail ++ l'.tail = u ++ a :: (p ++ l'.tail) by
      rw [hu, hp, List.tail_cons]; simp, h.walkImage_append u a (p ++ l'.tail), ← hu,
      show a :: (p ++ l'.tail) = M ++ l'.tail by rw [hp]; rfl, hIM]
    obtain ⟨x, hx⟩ := exists_eq_cons (show (walkImage f π M).head? = some (f a) by
      rw [hp]; exact h.head?_walkImage a p)
    rw [hx]
    rfl
  rw [himage] at hsq
  have hlast : (walkImage f π l.reverse).getLast? = some (f a) := by
    rw [hu]; exact h.getLast?_walkImage u a
  obtain ⟨x, hx⟩ := exists_eq_cons (show (walkImage f π M).head? = some (f a) by
    rw [hp]; exact h.head?_walkImage a p)
  obtain ⟨x', hx'⟩ := exists_eq_cons (show (walkImage f π l').head? = some (f a') by
    rw [ht]; exact h.head?_walkImage a' t)
  have hlastM : (walkImage f π M).getLast? = some (f a') := by
    rw [hr]; exact h.getLast?_walkImage r a'
  have j₁ := (MovesWithin.repeat_join (F := F) hlast (x ++ (walkImage f π l').tail)).congr τ
    τ'.reverse
  have j₂ := (MovesWithin.repeat_join (F := F) hlastM x').congr
    (τ ++ walkImage f π l.reverse) τ'.reverse
  rw [hx, List.tail_cons] at hsq
  rw [hx', List.tail_cons] at hsq j₁
  rw [hx'] at hrev ⊢
  rw [show walkImage f π [k, k'] = π k k' by simp [walkImage]] at hsq
  rw [hx] at hrev j₂ ⊢
  simp only [List.reverse_append, List.reverse_reverse, List.append_assoc, List.cons_append]
    at hrev hsq j₁ j₂ hτ ⊢
  exact ((((hrev.trans j₂.symm).trans j₁.symm).trans hsq).trans hτ).mono (by omega)

end IsWalkMap

end LowDimensionalTopology.Tower
