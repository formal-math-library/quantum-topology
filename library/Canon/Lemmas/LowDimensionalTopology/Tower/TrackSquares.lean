/-
Squares over maps given by walks.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkShortcuts

/-!
# Squares between tracks

A square over a pair of vertices is the image of their edge between the tracks of the two ends,
moving to the two values at the starts of the tracks.  Squares over the sides of a face give one
over the third side, and moving the foot of a track along a face keeps the square.

## Main results

* `LowDimensionalTopology.Tower.IsWalkMap.movesWithin_reverse`: the edge backwards.
* `LowDimensionalTopology.Tower.IsWalkMap.movesWithin_square_join`: two squares in a row.
* `LowDimensionalTopology.Tower.IsWalkMap.movesWithin_square_shift`: new feet.

This file contains auxiliary lemmas only.
-/

namespace LowDimensionalTopology.Tower

variable {U V : Type*} {G : U → U → U → Prop} {F : V → V → V → Prop} {L A B n : ℕ}
  {f : U → V} {π : U → U → List V}

namespace IsWalkMap

/-- A map by walks composed with a map of the vertices that takes faces to faces. -/
theorem precomp (h : IsWalkMap G F L A f π) {W : Type*} {H : W → W → W → Prop} {σ : W → U}
    (hσ : ∀ a b c, H a b c → G (σ a) (σ b) (σ c)) :
    IsWalkMap H F L A (f ∘ σ) fun a b => π (σ a) (σ b) :=
  ⟨fun a => h.self (σ a), fun a b => h.ends (σ a) (σ b), fun a b e => h.walk _ _ (hσ a a b e),
    fun a b c e => h.face _ _ _ (hσ a b c e)⟩

/-- The images under the composed map. -/
theorem walkImage_precomp {W : Type*} (f : U → V) (π : U → U → List V) (σ : W → U) :
    ∀ w : List W, walkImage (f ∘ σ) (fun a b => π (σ a) (σ b)) w = walkImage f π (w.map σ)
  | [] => rfl
  | [a] => rfl
  | a :: b :: w => by
    simp only [walkImage, List.map_cons, walkImage_precomp f π σ (b :: w)]

variable (h : IsWalkMap G F L A f π)
include h

/-- A walk of the map is a track. -/
theorem isTrack (hF : IsFaceRel F) {x y : U} (hxy : G x x y) :
    IsTrack F (L + 1) (π x y) (f x) (f y) :=
  ⟨(h.ends x y).1, (h.ends x y).2, (h.walk x y hxy).1.imp fun _ _ e => track_step hF e,
    (h.walk x y hxy).2⟩

/-- Two walks in a row over a face. -/
theorem movesWithin_append {x y z : U} (hf : G x y z) :
    MovesWithin F (A + 1) (π x y ++ π y z) (π x z) := by
  obtain ⟨q, hq⟩ := exists_eq_cons (h.ends y z).1
  have e₁ := (MovesWithin.repeat_join (F := F) (h.ends x y).2 q).symm
  have e₂ := h.face x y z hf
  rw [hq, List.tail_cons] at e₂
  rw [hq]
  exact (e₁.trans e₂).mono (by omega)

/-- **The edge backwards.** -/
theorem movesWithin_reverse {x y : U} (hT : IsTrack F B (π x y) (f x) (f y)) (hf : G y x y) :
    MovesWithin F (A + 2 * B + 3) (π x y).reverse (π y x) := by
  obtain ⟨r, hr⟩ := exists_eq_cons hT.reverse.head
  have e₁ := MovesWithin.repeat_last (F := F) (h.ends y x).2
  have e₂ := hT.moves_append_reverse.symm.append_left (π y x)
  have e₃ := (h.movesWithin_append hf).append_right (π x y).reverse
  rw [h.self] at e₃
  have e₄ : MovesWithin F 1 ([f y] ++ (π x y).reverse) (π x y).reverse := by
    rw [hr]
    exact MovesWithin.of_move (by simpa using PathMove.repeated (F := F) [] r (f y))
  rw [← List.append_assoc] at e₂
  exact ((((e₁.trans e₂).trans e₃).trans e₄).symm).mono (by omega)

/-- **Two squares in a row.** -/
theorem movesWithin_square_join {a b c : U} {x y z : V} {τa τb τc : List V}
    (hTb : IsTrack F B τb y (f b)) (hG : G a b c) (hF : F x y z)
    (hab : MovesWithin F n (τa ++ (π a b ++ τb.reverse)) [x, y])
    (hbc : MovesWithin F n (τb ++ (π b c ++ τc.reverse)) [y, z]) :
    MovesWithin F (2 * n + A + 2 * B + 4) (τa ++ (π a c ++ τc.reverse)) [x, z] := by
  have e₁ := ((h.movesWithin_append hG).symm.append_right τc.reverse).append_left τa
  have e₂ := (MovesWithin.repeat_join (F := F) (h.ends a b).2
    (π b c ++ τc.reverse)).append_left τa
  have e₃ := (hTb.moves_reverse_append.symm).congr (τa ++ π a b) (π b c ++ τc.reverse)
  have e₄ := (hab.append_right (τb ++ (π b c ++ τc.reverse))).trans (hbc.append_left [x, y])
  have e₅ : MovesWithin F 2 [x, y, y, z] [x, z] :=
    (MovesWithin.of_move (by simpa using PathMove.repeated (F := F) [x] [z] y)).trans
      (MovesWithin.of_move (by simpa using PathMove.face [] [] x y z hF))
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ e₃ e₄
  exact ((((e₁.trans e₂).trans e₃).trans e₄).trans e₅).mono (by omega)

/-- **New feet.**  Tracks extended by walks of the map inside faces give the old square. -/
theorem movesWithin_square_shift {a b x y : U} {τa τb : List V}
    (hT : IsTrack F B (π b y) (f b) (f y)) (h₁ : G a x y) (h₂ : G a y b) (h₃ : G y b y) :
    MovesWithin F (3 * A + 2 * B + 5)
      ((τa ++ π a x) ++ (π x y ++ (τb ++ π b y).reverse)) (τa ++ (π a b ++ τb.reverse)) := by
  have e₁ := ((h.movesWithin_append h₁).congr τa ((π b y).reverse ++ τb.reverse))
  have e₂ := ((h.movesWithin_reverse hT h₃).congr (τa ++ π a y) τb.reverse)
  have e₃ := ((h.movesWithin_append h₂).congr τa τb.reverse)
  simp only [List.reverse_append, List.append_assoc] at e₁ e₂ e₃ ⊢
  exact ((e₁.trans e₂).trans e₃).mono (by omega)

end IsWalkMap

end LowDimensionalTopology.Tower
