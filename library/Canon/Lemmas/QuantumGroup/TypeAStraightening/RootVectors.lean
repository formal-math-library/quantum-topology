/-
The q-root vectors of type A in an algebra whose elements satisfy the quantum Serre relations.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
# Root vectors of type A and their q-commutation relations

For a family `E : ℕ → A` in an algebra over a field that satisfies the quantum Serre relations of
the infinite chain, the root vector of the interval `[i, i + d]` is the iterated q-commutator of
`E i, …, E (i + d)`.  The relations proved here are those needed for the straightening of words
into ordered monomials: a root vector q-commutes with the generators at its two ends, commutes
with the generators strictly inside or far outside, and two root vectors with the same left end
q-commute.  A family indexed by a finite chain is extended by zero.
-/

namespace QuantumGroup.TypeAStraightening

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The q-commutator `x * y - q • (y * x)`. -/
def qComm (q : k) (x y : A) : A :=
  x * y - q • (y * x)

/-- The quantum Serre relations of the chain on the natural numbers. -/
structure IsChainSerre (q : k) (E : ℕ → A) : Prop where
  /-- Generators that are not neighbours commute. -/
  comm : ∀ i j, i + 1 < j → Commute (E i) (E j)
  /-- The Serre relation which is quadratic in the left generator. -/
  left : ∀ i, E i * E i * E (i + 1) + E (i + 1) * E i * E i =
    (q + q⁻¹) • (E i * E (i + 1) * E i)
  /-- The Serre relation which is quadratic in the right generator. -/
  right : ∀ i, E (i + 1) * E (i + 1) * E i + E i * E (i + 1) * E (i + 1) =
    (q + q⁻¹) • (E (i + 1) * E i * E (i + 1))

/-- The root vector of the interval `[i, i + d]`. -/
def rootVec (q : k) (E : ℕ → A) (i : ℕ) : ℕ → A
  | 0 => E i
  | d + 1 => qComm q (rootVec q E i d) (E (i + d + 1))

/-- q-commutators are associative when the two outer elements commute. -/
theorem qComm_assoc (q : k) {x y z : A} (h : Commute x z) :
    qComm q (qComm q x y) z = qComm q x (qComm q y z) := by
  simp only [qComm, mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_assoc]
  rw [h.eq, ← mul_assoc x z y, h.eq, mul_assoc]
  abel

/-- An element commuting with two elements commutes with their q-commutator. -/
theorem commute_qComm (q : k) {a x y : A} (hx : Commute a x) (hy : Commute a y) :
    Commute a (qComm q x y) :=
  (hx.mul_right hy).sub_right ((hy.mul_right hx).smul_right q)

/-- If `x * a = c • (a * x)` and `y` commutes with `a`, then so does their q-commutator with the
same scalar. -/
theorem qComm_mul_of_commute_right (q c : k) {a x y : A} (hx : x * a = c • (a * x))
    (hy : Commute a y) : qComm q x y * a = c • (a * qComm q x y) := by
  have e1 : x * y * a = c • (a * (x * y)) := by
    rw [mul_assoc, ← hy.eq, ← mul_assoc, hx, smul_mul_assoc, mul_assoc]
  have e2 : y * x * a = c • (a * (y * x)) := by
    rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, ← hy.eq, mul_assoc]
  rw [qComm, sub_mul, smul_mul_assoc, e1, e2, mul_sub, smul_sub, mul_smul_comm, smul_comm]

/-- If `y * a = c • (a * y)` and `x` commutes with `a`, then so does their q-commutator with the
same scalar. -/
theorem qComm_mul_of_commute_left (q c : k) {a x y : A} (hy : y * a = c • (a * y))
    (hx : Commute a x) : qComm q x y * a = c • (a * qComm q x y) := by
  have e1 : y * x * a = c • (a * (y * x)) := by
    rw [mul_assoc, ← hx.eq, ← mul_assoc, hy, smul_mul_assoc, mul_assoc]
  have e2 : x * y * a = c • (a * (x * y)) := by
    rw [mul_assoc, hy, mul_smul_comm, ← mul_assoc, ← hx.eq, mul_assoc]
  rw [qComm, sub_mul, smul_mul_assoc, e1, e2, mul_sub, smul_sub, mul_smul_comm, smul_comm]

namespace IsChainSerre

variable {q : k} {E : ℕ → A} (h : IsChainSerre q E)
include h

/-- A generator far outside an interval commutes with its root vector. -/
theorem commute_rootVec_outside {i d l : ℕ} (hl : l + 1 < i ∨ i + d + 1 < l) :
    Commute (E l) (rootVec q E i d) := by
  induction d with
  | zero =>
    rcases hl with hl | hl
    · exact h.comm l i hl
    · exact (h.comm i l (by omega)).symm
  | succ d ih =>
    refine commute_qComm q (ih (by omega)) ?_
    rcases hl with hl | hl
    · exact h.comm l (i + d + 1) (by omega)
    · exact (h.comm (i + d + 1) l (by omega)).symm

/-- The root vector of an interval is also built from its left end. -/
theorem rootVec_succ_left (i d : ℕ) :
    rootVec q E i (d + 1) = qComm q (E i) (rootVec q E (i + 1) d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hc : Commute (E i) (E (i + (d + 1) + 1)) := h.comm _ _ (by omega)
    conv_rhs => rw [rootVec, ← qComm_assoc q (by convert hc using 2; omega)]
    rw [rootVec, ih, show i + (d + 1) + 1 = i + 1 + d + 1 by omega]

/-- The root vector of a pair q-commutes with its right generator. -/
theorem rootVec_one_mul_right (hq : q ≠ 0) (i : ℕ) :
    rootVec q E i 1 * E (i + 1) = q⁻¹ • (E (i + 1) * rootVec q E i 1) := by
  have hs := h.right i
  simp only [rootVec, qComm, Nat.add_zero, sub_mul, mul_sub, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_assoc] at hs ⊢
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) hs

/-- The root vector of a pair q-commutes with its left generator. -/
theorem left_mul_rootVec_one (hq : q ≠ 0) (i : ℕ) :
    E i * rootVec q E i 1 = q⁻¹ • (rootVec q E i 1 * E i) := by
  have hs := h.left i
  simp only [rootVec, qComm, Nat.add_zero, sub_mul, mul_sub, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_assoc] at hs ⊢
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) hs

/-- The middle generator commutes with the root vector of a triple. -/
theorem commute_rootVec_two (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) (i : ℕ) :
    Commute (E (i + 1)) (rootVec q E i 2) := by
  have hl := congrArg (fun x => E i * x) (h.left (i + 1))
  have hl' := congrArg (fun x => x * E i) (h.left (i + 1))
  have hr := congrArg (fun x => E (i + 2) * x) (h.right i)
  have hr' := congrArg (fun x => x * E (i + 2)) (h.right i)
  have hc : E (i + 2) * E i = E i * E (i + 2) := (h.comm i (i + 2) (by omega)).eq.symm
  have hc' : ∀ z, E (i + 2) * (E i * z) = E i * (E (i + 2) * z) := fun z => by
    rw [← mul_assoc, hc, mul_assoc]
  show _ = _
  apply smul_right_injective A hq2
  simp only [rootVec, qComm, Nat.add_zero, show i + 1 + 1 = i + 2 by omega,
    sub_mul, mul_sub, add_mul, mul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_assoc, hc, hc'] at hl hl' hr hr' ⊢
  linear_combination (norm := (match_scalars <;> field_simp <;> ring))
    hl - hr' + q ^ 2 • hr - q ^ 2 • hl'

/-- A generator strictly inside an interval commutes with its root vector. -/
theorem commute_rootVec_inside (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {i d l : ℕ} (h1 : i < l)
    (h2 : l < i + d) : Commute (E l) (rootVec q E i d) := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    by_cases hi : i + 1 < l
    · rw [h.rootVec_succ_left]
      exact commute_qComm q (h.comm i l hi).symm (ih hi (by omega))
    · obtain rfl : l = i + 1 := by omega
      clear ih h1 hi
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      clear h2
      induction e with
      | zero => exact h.commute_rootVec_two hq hq2 i
      | succ e ih => exact commute_qComm q ih (h.comm (i + 1) _ (by omega))

/-- A root vector q-commutes with the generator at its right end. -/
theorem rootVec_mul_right (hq : q ≠ 0) (i d : ℕ) :
    rootVec q E i (d + 1) * E (i + d + 1) = q⁻¹ • (E (i + d + 1) * rootVec q E i (d + 1)) := by
  induction d generalizing i with
  | zero => exact h.rootVec_one_mul_right hq i
  | succ d ih =>
    rw [h.rootVec_succ_left]
    refine qComm_mul_of_commute_left q q⁻¹ ?_ (h.comm i _ (by omega)).symm
    have := ih (i + 1)
    rwa [show i + 1 + d + 1 = i + (d + 1) + 1 by omega] at this

/-- A root vector q-commutes with the generator at its left end. -/
theorem rootVec_mul_left (hq : q ≠ 0) (i d : ℕ) :
    rootVec q E i (d + 1) * E i = q • (E i * rootVec q E i (d + 1)) := by
  induction d with
  | zero => rw [h.left_mul_rootVec_one hq, smul_smul, mul_inv_cancel₀ hq, one_smul]
  | succ d ih =>
    exact qComm_mul_of_commute_right q q ih (h.comm i _ (by omega))

/-- Two root vectors with the same left end q-commute. -/
theorem rootVec_mul_rootVec (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) (i : ℕ) {d e : ℕ} (hde : d < e) :
    rootVec q E i e * rootVec q E i d = q • (rootVec q E i d * rootVec q E i e) := by
  induction d with
  | zero =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact h.rootVec_mul_left hq i e
  | succ d ih =>
    have hc := (h.commute_rootVec_inside hq hq2 (i := i) (d := e) (l := i + d + 1)
      (by omega) (by omega)).eq
    have hx := ih (by omega)
    have e1 : rootVec q E i e * (rootVec q E i d * E (i + d + 1)) =
        q • (rootVec q E i d * E (i + d + 1) * rootVec q E i e) := by
      rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, ← hc, ← mul_assoc]
    have e2 : rootVec q E i e * (E (i + d + 1) * rootVec q E i d) =
        q • (E (i + d + 1) * rootVec q E i d * rootVec q E i e) := by
      rw [← mul_assoc, ← hc, mul_assoc, hx, mul_smul_comm, ← mul_assoc]
    show rootVec q E i e * qComm q (rootVec q E i d) (E (i + d + 1)) =
      q • (qComm q (rootVec q E i d) (E (i + d + 1)) * rootVec q E i e)
    rw [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, e1, e2]

omit h in
/-- Moving the generator that follows an interval past its root vector produces the root vector
of the longer interval. -/
theorem mul_rootVec_next (hq : q ≠ 0) (i d : ℕ) :
    E (i + d + 1) * rootVec q E i d =
      q⁻¹ • (rootVec q E i d * E (i + d + 1)) - q⁻¹ • rootVec q E i (d + 1) := by
  rw [rootVec, qComm, smul_sub, smul_smul, inv_mul_cancel₀ hq, one_smul, sub_sub_cancel]

/-- A generator beyond the left end of an interval moves past its root vector up to a scalar and
a multiple of a root vector with the same left end. -/
theorem exists_mul_rootVec (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) {i l : ℕ} (hl : i < l) (d : ℕ) :
    ∃ (a b : k) (e : ℕ), i + e ≤ max (i + d) l ∧
      E l * rootVec q E i d = a • (rootVec q E i d * E l) + b • rootVec q E i e := by
  rcases lt_trichotomy l (i + d) with h1 | rfl | h1
  · exact ⟨1, 0, d, le_max_left _ _, by
      simp [(h.commute_rootVec_inside hq hq2 hl h1).eq]⟩
  · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    refine ⟨q, 0, d + 1, le_max_left _ _, ?_⟩
    rw [← add_assoc, h.rootVec_mul_right hq i d]
    simp [smul_smul, hq]
  · by_cases h2 : l = i + d + 1
    · subst h2
      exact ⟨q⁻¹, -q⁻¹, d + 1, le_max_right _ _, by
        rw [mul_rootVec_next hq, neg_smul, sub_eq_add_neg]⟩
    · exact ⟨1, 0, d, le_max_left _ _, by
        simp [(h.commute_rootVec_outside (i := i) (d := d) (l := l) (by omega)).eq]⟩

end IsChainSerre

end QuantumGroup.TypeAStraightening
