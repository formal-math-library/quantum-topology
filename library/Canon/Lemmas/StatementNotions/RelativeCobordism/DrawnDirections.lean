/-
The directions of the ends of a drawn tangle.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawsClass

/-!
# Directions of the ends of a diagram

An undotted circle round some strands keeps their directions.

## Main results

* `StatementNotions.DrawsClass.hasDirections`: the directions of the ends of a drawn class fit the
  diagram.
* `StatementNotions.hasDirections_meridianCircle`.
-/

open CategoryTheory Kirby KirbyDiagram
open TangleB (FT)

namespace StatementNotions

/-- Some directions of the strands of a diagram give its two rows of ends the directions `v` and
`w`. -/
def HasDirections : {a b : ℕ} → KirbyDiagram a b → List Bool → List Bool → Prop
  | _, _, KirbyDiagram.id n => fun v w => v = w ∧ v.length = n
  | _, _, comp D E => fun v w => ∃ u, HasDirections D v u ∧ HasDirections E u w
  | _, _, tensor D E => fun v w => ∃ v₁ v₂ w₁ w₂, v = v₁ ++ v₂ ∧ w = w₁ ++ w₂ ∧
      HasDirections D v₁ w₁ ∧ HasDirections E v₂ w₂
  | _, _, crossing m n => fun v w => ∃ x y, x.length = m ∧ y.length = n ∧ v = x ++ y ∧ w = y ++ x
  | _, _, crossingInv m n => fun v w =>
      ∃ x y, x.length = m ∧ y.length = n ∧ v = y ++ x ∧ w = x ++ y
  | _, _, cup => fun v w => v = [] ∧ ∃ s, w = [s, !s]
  | _, _, cap => fun v w => w = [] ∧ ∃ s, v = [!s, s]
  | _, _, ring n => fun v w => v = w ∧ v.length = n

variable {a b c : ℕ} {v w : List Bool}

theorem HasDirections.length {D : KirbyDiagram a b} (h : HasDirections D v w) :
    v.length = a ∧ w.length = b := by
  induction D generalizing v w with
  | id n | ring n => obtain ⟨rfl, h⟩ := h; exact ⟨h, h⟩
  | comp D E hD hE => obtain ⟨u, h, h'⟩ := h; exact ⟨(hD h).1, (hE h').2⟩
  | tensor D E hD hE =>
    obtain ⟨_, _, _, _, rfl, rfl, h, h'⟩ := h
    simp [(hD h).1, (hD h).2, (hE h').1, (hE h').2]
  | crossing m n | crossingInv m n =>
    obtain ⟨_, _, hx, hy, rfl, rfl⟩ := h
    simp [hx, hy, Nat.add_comm]
  | cup | cap => obtain ⟨rfl, s, rfl⟩ := h; simp

theorem hasDirections_strands_comp (h : a = b) (D : KirbyDiagram b c) :
    HasDirections ((strands h).comp D) v w ↔ HasDirections D v w := by
  subst h
  exact ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨v, ⟨rfl, h.length.1⟩, h⟩⟩

theorem hasDirections_comp_strands (D : KirbyDiagram a b) (h : b = c) :
    HasDirections (D.comp (strands h)) v w ↔ HasDirections D v w := by
  subst h
  exact ⟨fun ⟨_, h, rfl, _⟩ => h, fun h => ⟨w, h, rfl, h.length.2⟩⟩

/-- An undotted circle round some strands keeps their directions. -/
theorem hasDirections_meridianCircle {n : ℕ} (h : HasDirections (meridianCircle n) v w) :
    v = w ∧ v.length = n := by
  obtain ⟨z, ⟨z', h₁, h₂⟩, h₃⟩ := h
  rw [hasDirections_comp_strands, hasDirections_strands_comp] at h₁
  rw [hasDirections_comp_strands] at h₂ h₃
  obtain ⟨_, x', _, _, rfl, rfl, ⟨rfl, s, rfl⟩, rfl, hx⟩ := h₁
  obtain ⟨u, v, _, _, e, rfl, ⟨rfl, hu⟩, _, ⟨p, q, hp, hq, rfl, rfl⟩, r, t, hr, ht, e', rfl⟩ := h₂
  obtain ⟨_, y', _, _, e'', rfl, ⟨rfl, d, rfl⟩, rfl, hy⟩ := h₃
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hp
  obtain ⟨rfl, rfl⟩ := List.append_inj e' (hq.trans hr.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e e''
  exact ⟨e.2.2.trans e''.2.2, hx⟩

/-- The directions of the ends of a drawn class fit the diagram. -/
theorem DrawsClass.hasDirections {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) : HasDirections D v w := by
  induction h with
  | id v => exact ⟨rfl, rfl⟩
  | comp _ _ h₁ h₂ => exact ⟨_, h₁, h₂⟩
  | tensor _ _ h₁ h₂ => exact ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩
  | crossing v w => exact ⟨v, w, rfl, rfl, rfl, rfl⟩
  | crossingInv v w => exact ⟨v, w, rfl, rfl, rfl, rfl⟩
  | cup s => exact ⟨rfl, s, rfl⟩
  | cap s => exact ⟨rfl, s, rfl⟩
  | ring _ h => exact hasDirections_meridianCircle h

end StatementNotions
