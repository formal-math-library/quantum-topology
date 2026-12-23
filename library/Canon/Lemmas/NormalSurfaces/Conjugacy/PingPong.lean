/-
Axes across a cut from transformations which play ping-pong on its two halves.
-/
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Logic.Basic
import Mathlib.Tactic.Group

/-!
# Axes across a cut

A cut has two disjoint halves `V`, `U` with points `q₁`, `q₂`.  A transformation has its axis
across the cut when it carries `U` into itself, its inverse carries `V` into itself and `q₂`
into `V`.  Then positive powers carry `q₂` into `U` and negative ones both points into `V`.

Let `c` exchange the halves from `U` to `V` and `b` from `V` to `U`, with their inverses.  Then
the axis of `b * c` is across the cut, and when `a` and `b * a = a * c` each either keep the cut
ordered or fold it to one side, one of them keeps it ordered.

## Main definitions

* `NormalSurfaces.Conjugacy.IsAxisAcross`, `NormalSurfaces.Conjugacy.Folds`.

## Main results

* `NormalSurfaces.Conjugacy.isAxisAcross_mul`: the product of two exchanges.
* `NormalSurfaces.Conjugacy.ordered_or_ordered`: one of `a`, `b * a` keeps the order.

This file contains lemmas and auxiliary definitions only.
-/

open Set

namespace NormalSurfaces.Conjugacy

variable {G X : Type*} [Group G] [MulAction G X] {U V : Set X} {q₁ q₂ : X} {a b c h : G}

/-- The transformation carries `S` into `T` and so does its inverse. -/
def Folds (g : G) (S T : Set X) : Prop :=
  (∀ x ∈ S, g • x ∈ T) ∧ ∀ x ∈ S, g⁻¹ • x ∈ T

/-- The transformation pushes `U` into itself and, backwards, `V` and `q₂` into `V`. -/
structure IsAxisAcross (h : G) (U V : Set X) (q₁ q₂ : X) : Prop where
  /-- The first point is in `V`. -/
  mem₁ : q₁ ∈ V
  /-- The second point is in `U`. -/
  mem₂ : q₂ ∈ U
  /-- Forwards `U` is kept. -/
  fwd : ∀ x ∈ U, h • x ∈ U
  /-- Backwards `V` is kept. -/
  bwd : ∀ x ∈ V, h⁻¹ • x ∈ V
  /-- Backwards the second point crosses. -/
  cross : h⁻¹ • q₂ ∈ V

namespace IsAxisAcross

/-- Positive powers keep the second point in `U`. -/
theorem pow_mem (H : IsAxisAcross h U V q₁ q₂) : ∀ n : ℕ, h ^ n • q₂ ∈ U
  | 0 => by simpa using H.mem₂
  | n + 1 => by simpa [pow_succ', mul_smul] using H.fwd _ (pow_mem H n)

/-- Negative powers carry the first point into `V`. -/
theorem inv_pow_mem (H : IsAxisAcross h U V q₁ q₂) : ∀ n : ℕ, h⁻¹ ^ n • q₁ ∈ V
  | 0 => by simpa using H.mem₁
  | n + 1 => by simpa [pow_succ', mul_smul] using H.bwd _ (inv_pow_mem H n)

/-- Negative powers carry the second point into `V`. -/
theorem inv_pow_succ_mem (H : IsAxisAcross h U V q₁ q₂) :
    ∀ n : ℕ, h⁻¹ ^ (n + 1) • q₂ ∈ V
  | 0 => by simpa using H.cross
  | n + 1 => by
    simpa [pow_succ' _ (n + 1), mul_smul] using H.bwd _ (inv_pow_succ_mem H n)

/-- An axis across disjoint halves is not the identity. -/
theorem ne_one (H : IsAxisAcross h U V q₁ q₂) (hd : Disjoint U V) : h ≠ 1 := fun e =>
  disjoint_left.1 hd H.mem₂ (by simpa [e] using H.cross)

end IsAxisAcross

/-- **The product of two exchanges** has its axis across the cut. -/
theorem isAxisAcross_mul (h₁ : q₁ ∈ V) (h₂ : q₂ ∈ U) (hc : Folds c U V) (hb : Folds b V U)
    (hbU : b⁻¹ • q₂ ∈ U) : IsAxisAcross (b * c) U V q₁ q₂ where
  mem₁ := h₁
  mem₂ := h₂
  fwd x hx := by rw [mul_smul]; exact hb.1 _ (hc.1 x hx)
  bwd x hx := by rw [mul_inv_rev, mul_smul]; exact hc.2 _ (hb.2 x hx)
  cross := by rw [mul_inv_rev, mul_smul]; exact hc.2 _ hbU

/-- **One of two keeps the order.**  If `a` and `b * a = a * c` each keep the order of the halves
or fold one of them into the other, one of them keeps the order. -/
theorem ordered_or_ordered (hd : Disjoint U V) (h₁ : q₁ ∈ V) (h₂ : q₂ ∈ U) (hc : Folds c U V)
    (hb : Folds b V U) (hac : b * a = a * c)
    (ha : ((∀ x ∈ U, a • x ∈ U) ∧ ∀ x ∈ V, a⁻¹ • x ∈ V) ∨ Folds a U V ∨ Folds a V U)
    (ha' : ((∀ x ∈ U, (b * a) • x ∈ U) ∧ ∀ x ∈ V, (b * a)⁻¹ • x ∈ V) ∨ Folds (b * a) U V ∨
      Folds (b * a) V U) :
    ((∀ x ∈ U, a • x ∈ U) ∧ ∀ x ∈ V, a⁻¹ • x ∈ V) ∨
      ((∀ x ∈ U, (b * a) • x ∈ U) ∧ ∀ x ∈ V, (b * a)⁻¹ • x ∈ V) := by
  rcases ha with ha | ha | ha
  · exact .inl ha
  all_goals rcases ha' with ha' | ha' | ha'
  · exact .inr ha'
  · have h := hb.1 _ (ha.1 _ h₂)
    rw [← mul_smul] at h
    exact absurd (ha'.1 _ h₂) (disjoint_left.1 hd h)
  · have hw := ha'.2 _ h₁
    have h := hb.1 _ (ha.1 _ hw)
    rw [← mul_smul, smul_inv_smul] at h
    exact absurd h₁ (disjoint_left.1 hd h)
  · exact .inr ha'
  · have h := ha'.1 _ h₂
    have h' := hc.2 _ (ha.2 _ h)
    rw [hac, smul_smul, smul_smul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, one_smul] at h'
    exact absurd h' (disjoint_left.1 hd h₂)
  · have h := hc.2 _ (ha.2 _ h₁)
    rw [smul_smul, ← mul_inv_rev, ← hac] at h
    exact absurd h (disjoint_left.1 hd (ha'.2 _ h₁))

end NormalSurfaces.Conjugacy
