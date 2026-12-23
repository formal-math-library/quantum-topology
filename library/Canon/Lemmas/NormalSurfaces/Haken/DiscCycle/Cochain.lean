/-
Null walks in a surface given by three involutions of its flags.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Cochains across the sides of flags

A walk of flags is a start and the list of the involutions applied.  A flip cochain gives a value
in a group to every flip, so that flipping back inverts and going round a point, that is, applying
two of the involutions in turn until the flag returns, gives one.  A closed walk is null when every
cochain gives it one; when all are, the surface is simply connected.

## Main definitions

* `NormalSurfaces.Haken.FlipCochain`, with `FlipCochain.value` on walks.
* `NormalSurfaces.Haken.IsFlipSimplyConnected`: all closed walks are null.
-/

open Equiv

namespace NormalSurfaces.Haken

variable {Φ : Type*} {r : Fin 3 → Perm Φ} {G : Type*} [Group G]

/-- The end of a walk. -/
def flipEnd (r : Fin 3 → Perm Φ) (φ : Φ) (l : List (Fin 3)) : Φ :=
  l.foldl (fun ψ k => r k ψ) φ

/-- The two flips `i`, `j`, in turn, `n` times each. -/
def roundList (i j : Fin 3) : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => i :: j :: roundList i j n

/-- The value of a walk, from values of the flips. -/
def flipValue (r : Fin 3 → Perm Φ) (u : Fin 3 → Φ → G) : Φ → List (Fin 3) → G
  | _, [] => 1
  | φ, k :: l => u k φ * flipValue r u (r k φ) l

/-- The empty walk ends where it starts. -/
@[simp]
theorem flipEnd_nil (φ : Φ) : flipEnd r φ [] = φ := rfl

/-- A walk ends where its rest ends from the first flip. -/
@[simp]
theorem flipEnd_cons (φ : Φ) (k : Fin 3) (l : List (Fin 3)) :
    flipEnd r φ (k :: l) = flipEnd r (r k φ) l := rfl

/-- The second walk starts at the end of the first. -/
theorem flipEnd_append (φ : Φ) (l m : List (Fin 3)) :
    flipEnd r φ (l ++ m) = flipEnd r (flipEnd r φ l) m :=
  List.foldl_append ..

/-- A walk goes to the walk of the images. -/
theorem flipEnd_map {Ψ : Type*} {r : Fin 3 → Perm Φ} {s : Fin 3 → Perm Ψ} {π : Φ → Ψ}
    (hπ : ∀ k φ, π (r k φ) = s k (π φ)) (φ : Φ) (l : List (Fin 3)) :
    π (flipEnd r φ l) = flipEnd s (π φ) l := by
  induction l generalizing φ with
  | nil => rfl
  | cons k l ih => rw [flipEnd_cons, flipEnd_cons, ← hπ, ih]

/-- Along involutions some walk leads back. -/
theorem exists_flipEnd_back {r : Fin 3 → Perm Φ} (hr : ∀ k, Function.Involutive (r k)) (φ : Φ)
    (l : List (Fin 3)) : ∃ m, flipEnd r (flipEnd r φ l) m = φ := by
  induction l generalizing φ with
  | nil => exact ⟨[], rfl⟩
  | cons k l ih =>
    obtain ⟨m, hm⟩ := ih (r k φ)
    exact ⟨m ++ [k], by rw [flipEnd_append, flipEnd_cons φ k l, hm]; exact hr k φ⟩

/-- The value of two walks, one after the other, is the product of their values. -/
theorem flipValue_append (u : Fin 3 → Φ → G) (φ : Φ) (l m : List (Fin 3)) :
    flipValue r u φ (l ++ m) = flipValue r u φ l * flipValue r u (flipEnd r φ l) m := by
  induction l generalizing φ with
  | nil => simp [flipValue]
  | cons k l ih => simp [flipValue, ih, mul_assoc]

/-- A cochain on the flips with values in a group. -/
structure FlipCochain (r : Fin 3 → Perm Φ) (G : Type*) [Group G] where
  /-- The value of a flip. -/
  val : Fin 3 → Φ → G
  /-- Flipping back inverts. -/
  val_flip : ∀ k φ, val k (r k φ) = (val k φ)⁻¹
  /-- Going round gives one. -/
  round : ∀ i j φ n, i ≠ j → flipEnd r φ (roundList i j n) = φ →
    flipValue r val φ (roundList i j n) = 1

namespace FlipCochain

/-- The value of a walk. -/
abbrev value (c : FlipCochain r G) : Φ → List (Fin 3) → G := flipValue r c.val

end FlipCochain

/-- Every closed walk is null: it has value one in every cochain. -/
def IsFlipSimplyConnected {Φ : Type} (r : Fin 3 → Perm Φ) : Prop :=
  ∀ (H : Type) [Group H] (c : FlipCochain r H) (φ : Φ) (l : List (Fin 3)),
    flipEnd r φ l = φ → c.value φ l = 1

end NormalSurfaces.Haken
