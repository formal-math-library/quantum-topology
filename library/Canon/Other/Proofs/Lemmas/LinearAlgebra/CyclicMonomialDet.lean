import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-!
# One less a monomial matrix on a single cycle

A matrix whose row `p` has one entry `a p`, in the column `σ p`, for a permutation `σ` with one
cycle, has only the identity and `σ` in the expansion of the determinant of one less it, so that
determinant is `1 - ∏ p, a p`.

## Main results

* `Matrix.det_one_sub_of_sameCycle`
* `Matrix.det_toSquareBlock_of_sameCycle`: the same for a diagonal block of a matrix.
-/

namespace Matrix

open Equiv

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- If every row `p` is `a p` in the column `σ p` and `σ` has a single cycle, the determinant of
one less the matrix is `1 - ∏ p, a p`. -/
theorem det_one_sub_of_sameCycle [Nonempty α] {σ : Perm α} (hσ : ∀ x y, σ.SameCycle x y)
    (a : α → R) : (1 - of fun p => Pi.single (σ p) (a p)).det = 1 - ∏ p, a p := by
  by_cases h1 : σ = 1
  · have : Subsingleton α := ⟨fun x y => by simpa [h1] using hσ x y⟩
    obtain ⟨x⟩ := ‹Nonempty α›
    rw [det_eq_elem_of_subsingleton _ x, Finset.prod_eq_single x (fun y _ h => absurd
      (Subsingleton.elim y x) h) (by simp)]
    simp [h1]
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra! h
    exact h1 (Equiv.ext h)
  have hne : ∀ y, σ y ≠ y := fun y e => hx <| by
    have h := (hσ y x).eq_of_left e
    rw [← h, e]
  have hsign : (Perm.sign σ : ℤ) = -(-1) ^ Fintype.card α := by
    have hc : σ.IsCycle := ⟨x, hx, fun y _ => hσ x y⟩
    have hs : σ.support = Finset.univ := Finset.eq_univ_iff_forall.2 fun y => by simp [hne y]
    rw [hc.sign, hs, Finset.card_univ]
    simp
  rw [← det_transpose, det_apply']
  simp only [transpose_apply, sub_apply, of_apply]
  rw [Finset.sum_eq_add (1 : Perm α) σ (Ne.symm h1) (fun τ _ hτ => ?_)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  · have e1 : ∀ p, ((1 : Matrix α α R) p ((1 : Perm α) p) -
        Pi.single (M := fun _ => R) (σ p) (a p) ((1 : Perm α) p)) = 1 :=
      fun p => by
        show (1 : Matrix α α R) p p - Pi.single (M := fun _ => R) (σ p) (a p) p = 1
        simp [one_apply_eq, Pi.single_eq_of_ne (hne p).symm]
    have e2 : ∀ p, ((1 : Matrix α α R) p (σ p) -
        Pi.single (M := fun _ => R) (σ p) (a p) (σ p)) =
        -1 * a p := fun p => by
        simp [one_apply_ne (hne p).symm]
    simp only [e1, e2, Finset.prod_const_one, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hsign]
    have hsq : ((-1 : R) ^ Fintype.card α) * (-1) ^ Fintype.card α = 1 := by
      rw [← mul_pow]; simp
    simp only [Perm.sign_one, Units.val_one, Int.cast_one, Int.cast_neg, Int.cast_pow, one_mul]
    linear_combination -(∏ p, a p) * hsq
  · -- a permutation that moves a point by `σ` moves the whole cycle by it
    obtain ⟨p, hp⟩ : ∃ p, τ p ≠ p ∧ τ p ≠ σ p := by
      by_contra! h
      obtain ⟨y, hy⟩ : ∃ y, τ y ≠ y := by
        by_contra! h'
        exact hτ.1 (Equiv.ext h')
      refine hτ.2 (Equiv.ext fun z => ?_)
      obtain ⟨k, rfl⟩ := (hσ y z).exists_nat_pow_eq
      induction k with
      | zero => exact h y hy
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        exact h _ fun e => hne _ (τ.injective (e.trans ih.symm))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ p) ?_)
    simp [one_apply_ne hp.1.symm, Pi.single_eq_of_ne hp.2]

/-- A diagonal block on one cycle whose rows are those of one less a monomial matrix. -/
theorem det_toSquareBlock_of_sameCycle {β : Type*} [DecidableEq β] {M : Matrix α α R} {b : α → β}
    {π : Perm α} {a : α → R} {k : β} (hne : ∃ p, b p = k)
    (hb : ∀ p, b p = k → ∀ q, b q = k ↔ π.SameCycle p q)
    (hM : ∀ p, b p = k → ∀ q, b q = k →
      M p q = (1 : Matrix α α R) p q - Pi.single (M := fun _ => R) (π p) (a p) q) :
    (M.toSquareBlock b k).det = 1 - ∏ p, if b p = k then a p else 1 := by
  have : Nonempty {p // b p = k} := nonempty_subtype.2 hne
  have hπ : ∀ p, b (π p) = k ↔ b p = k := fun p =>
    ⟨fun h => (hb _ h p).2 ⟨-1, by simp⟩, fun h => (hb p h _).2 ⟨1, by simp⟩⟩
  let σ : Perm {p // b p = k} := π.subtypePerm (p := (b · = k)) hπ
  have h := det_one_sub_of_sameCycle (σ := σ)
    (fun x y => Perm.sameCycle_subtypePerm.2 ((hb _ x.2 _).1 y.2)) fun p => a p
  rw [← Finset.prod_filter, Finset.prod_subtype _ (p := (b · = k)) (fun p => by simp)]
  refine (congrArg det (ext fun p q => ?_)).trans h
  rw [toSquareBlock_def, of_apply, hM p p.2 q q.2, sub_apply, of_apply]
  simp [one_apply, Pi.single_apply, Subtype.ext_iff, σ]

end Matrix
