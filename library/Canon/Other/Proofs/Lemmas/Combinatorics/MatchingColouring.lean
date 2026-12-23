import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-!
# Two-colouring the union of two perfect matchings

Two fixed point free involutions of a type admit a colouring by two colours that both reverse.
-/

namespace Function.Involutive

open Equiv Equiv.Perm

/-- The union of two perfect matchings is two-colourable: its cycles are even. -/
theorem exists_twoColouring {α : Type*} {f g : α → α} (hf : Involutive f) (hf' : ∀ x, f x ≠ x)
    (hg : Involutive g) (hg' : ∀ x, g x ≠ x) :
    ∃ χ : α → Bool, ∀ x, χ (f x) = !χ x ∧ χ (g x) = !χ x := by
  classical
  set σ : Perm α := hf.toPerm f with hσ
  set π : Perm α := hg.toPerm g * σ with hπ
  have hσa : ∀ x, σ x = f x := fun x => rfl
  have hπa : ∀ x, π x = g (f x) := fun x => rfl
  have hσσ : σ * σ = 1 := Equiv.ext fun x => hf x
  have hinv : π⁻¹ = σ * hg.toPerm g := by
    refine inv_eq_of_mul_eq_one_right (Equiv.ext fun x => ?_)
    simp [hπ, hσ, Perm.mul_apply, hf (g x), hg x]
  have hconj : σ * π = π⁻¹ * σ := by rw [hinv, hπ, mul_assoc]
  have hcomm : ∀ (j : ℤ) x, f ((π ^ j) x) = (π ^ (-j)) (f x) := by
    intro j x
    have h : SemiconjBy σ π π⁻¹ := hconj
    have := congrArg (fun e : Perm α => e x) (h.zpow_right j).eq
    simp only [Perm.mul_apply, inv_zpow', hσa] at this
    exact this
  have hne : ∀ x, ¬ π.SameCycle x (f x) := by
    rintro x ⟨k, hk⟩
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine hf' ((π ^ j) x) ?_
      rw [hcomm, ← hk, ← Perm.mul_apply, ← zpow_add, neg_add_cancel_left]
    · refine hg' (f ((π ^ j) x)) ?_
      rw [← hπa, ← Perm.mul_apply, ← zpow_one_add, hcomm, ← hk, ← Perm.mul_apply, ← zpow_add]
      congr 2
      ring
  -- a chosen point in the orbit of `x` under both maps
  let R : Setoid α :=
    { r := fun x y => π.SameCycle x y ∨ π.SameCycle x (f y)
      iseqv :=
        { refl := fun x => Or.inl (SameCycle.refl _ _)
          symm := ?_
          trans := ?_ } }
  rotate_left
  · have hf_sc : ∀ {x y}, π.SameCycle x y → π.SameCycle (f x) (f y) := by
      rintro x y ⟨k, rfl⟩
      exact ⟨-k, (hcomm k x).symm⟩
    rintro x y (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by simpa [hf y] using (hf_sc h).symm)
  · have hf_sc : ∀ {x y}, π.SameCycle x y → π.SameCycle (f x) (f y) := by
      rintro x y ⟨k, rfl⟩
      exact ⟨-k, (hcomm k x).symm⟩
    rintro x y z (h | h) (h' | h')
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')
    · exact Or.inr (h.trans (hf_sc h'))
    · exact Or.inl (h.trans (by simpa [hf z] using hf_sc h'))
  let rep : α → α := fun x => (Quotient.mk R x).out
  have hrep : ∀ x, π.SameCycle x (rep x) ∨ π.SameCycle x (f (rep x)) := fun x =>
    R.symm (Quotient.exact (Quotient.out_eq (Quotient.mk R x)))
  have hrepf : ∀ x, rep (f x) = rep x := fun x =>
    congrArg Quotient.out (Quotient.sound (s := R) (Or.inr (SameCycle.refl _ _)))
  refine ⟨fun x => decide (π.SameCycle x (rep x)), fun x => ?_⟩
  have step : ∀ x, decide (π.SameCycle (f x) (rep (f x))) = !decide (π.SameCycle x (rep x)) := by
    intro x
    rw [hrepf]
    by_cases h : π.SameCycle x (rep x)
    · simp only [h, decide_true, Bool.not_true, decide_eq_false_iff_not]
      exact fun h' => hne x (h.trans h'.symm)
    · simp only [h, decide_false, Bool.not_false, decide_eq_true_eq]
      obtain ⟨k, hk⟩ := (hrep x).resolve_left h
      exact ⟨-k, by rw [← hcomm, hk, hf]⟩
  refine ⟨step x, ?_⟩
  -- `g x = π (f x)`
  have hgx : g x = π (f x) := by rw [hπa, hf]
  have hsc : π.SameCycle (f x) (g x) := hgx ▸ ⟨1, by simp⟩
  have hrg : rep (g x) = rep (f x) :=
    congrArg Quotient.out (Quotient.sound (s := R) (Or.inl hsc.symm))
  change decide _ = !decide _
  rw [hrg, ← step x]
  exact decide_eq_decide.2 ⟨fun h => hsc.trans h, fun h => hsc.symm.trans h⟩

end Function.Involutive
