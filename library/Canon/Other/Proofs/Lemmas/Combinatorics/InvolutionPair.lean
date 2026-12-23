import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Basic

/-!
# Two fixed-point-free involutions

The pairs of two fixed-point-free involutions form cycles of even length, so one can choose one
point in each pair of both.
-/

namespace Canon.InvolutionPair

open Equiv

variable {X : Type*} {a b : X → X}

/-- The composite of two involutions, as a permutation. -/
def composite (ha : a.Involutive) (hb : b.Involutive) : Perm X :=
  hb.toPerm.trans ha.toPerm

/-- The composite takes `x` to `a (b x)`. -/
@[simp] theorem composite_apply (ha : a.Involutive) (hb : b.Involutive) (x : X) :
    composite ha hb x = a (b x) := rfl

variable (ha : a.Involutive) (hb : b.Involutive)

/-- The second involution inverts the composite. -/
theorem apply_composite_pow (n : ℕ) (x : X) :
    (composite ha hb ^ n) (b ((composite ha hb ^ n) x)) = b x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h2 : ∀ y, composite ha hb (b (composite ha hb y)) = b y := fun y => by
      simp [hb (a (b y)), ha (b y)]
    have e : (composite ha hb ^ (n + 1)) x = composite ha hb ((composite ha hb ^ n) x) := by
      rw [pow_succ', Perm.mul_apply]
    rw [e, pow_succ, Perm.mul_apply, h2, ih]

include ha hb in
/-- A point and its partner lie in different cycles of the composite. -/
theorem not_sameCycle [Finite X] (ha' : ∀ x, a x ≠ x) (hb' : ∀ x, b x ≠ x) (x : X) :
    ¬(composite ha hb).SameCycle x (b x) := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · refine hb' ((composite ha hb ^ m) x) ((composite ha hb ^ m).injective ?_)
    rw [apply_composite_pow, ← Perm.mul_apply, ← pow_add, ← two_mul, hn]
  · refine ha' (b ((composite ha hb ^ m) x)) ((composite ha hb ^ m).injective ?_)
    rw [apply_composite_pow, ← composite_apply ha hb, ← Perm.mul_apply, ← Perm.mul_apply,
      ← pow_succ, ← pow_add, show m + 1 + m = 2 * m + 1 by omega, hn]

include ha hb in
/-- Two fixed-point-free involutions of a finite type have a common set of representatives. -/
theorem exists_transversal [Finite X] (ha' : ∀ x, a x ≠ x) (hb' : ∀ x, b x ≠ x) :
    ∃ H : Set X, (∀ x, a x ∈ H ↔ x ∉ H) ∧ ∀ x, b x ∈ H ↔ x ∉ H := by
  classical
  set s := Perm.SameCycle.setoid (composite ha hb)
  have := Fintype.ofFinite (Quotient s)
  let q : X → Fin (Fintype.card (Quotient s)) := fun x => Fintype.equivFin _ (Quotient.mk s x)
  have hq : ∀ x, q (b x) ≠ q x := fun x h =>
    not_sameCycle ha hb ha' hb' x
      (Quotient.exact ((Fintype.equivFin _).injective h.symm))
  have hσ : ∀ x, q (composite ha hb x) = q x := fun x =>
    congrArg (Fintype.equivFin (Quotient s)) (Quotient.sound (s := s) (Perm.sameCycle_apply_left.2
      (Perm.SameCycle.refl _ x)))
  refine ⟨{x | q x < q (b x)}, fun x => ?_, fun x => ?_⟩
  · have h1 : q (a x) = q (b x) := by simpa [hb x] using hσ (b x)
    have h2 : q (b (a x)) = q x := by simpa [hb (a x), ha x] using (hσ (b (a x))).symm
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1, h2, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hq x)⟩
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hb, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hq x)⟩

end Canon.InvolutionPair
