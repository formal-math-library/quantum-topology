/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.WPFoot
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The reflection of a right-angled hexagon

Two unimodular matrices `A`, `B` whose commutator `K = A B - B A` has negative determinant are
both inverted by one reflection, `K` scaled to determinant `-1`.  This is the case for two
generators of a pair of pants.  The reflection is unique up to sign, the reflections of the other
pairs of the three ends differ from it by a generator, and on the axis of `A` its fixed line
stands at the foot read from the matrix of `B` and the ends of the axis.

## Main definitions and statements

* `Teichmuller.Penner.reflMat`: the reflection of two matrices.
* `Teichmuller.Penner.eq_or_eq_neg_reflMat`: uniqueness.
* `Teichmuller.Penner.reflMat_mul_self_left`: the reflection of another pair of ends.
* `Teichmuller.Penner.det_mulVec_eq_neg_sq_mul`: the foot.
* `Teichmuller.Penner.reflMat_eq_or_eq_neg_of_foot`: equal feet give the same reflection.
-/

namespace Teichmuller.Penner

open Matrix Real

section Field

variable {K : Type*} [Field K] (A B : Matrix (Fin 2) (Fin 2) K)

/-- The commutator inverts the first matrix. -/
theorem commutator_mul_left : (A * B - B * A) * A = A.adjugate * (A * B - B * A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, adjugate_fin_two] <;> ring

/-- The commutator inverts the second matrix. -/
theorem commutator_mul_right : (A * B - B * A) * B = B.adjugate * (A * B - B * A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, adjugate_fin_two] <;> ring

/-- The inverse of the first matrix is carried to the matrix. -/
theorem commutator_mul_adjugate_left :
    (A * B - B * A) * A.adjugate = A * (A * B - B * A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, adjugate_fin_two] <;> ring

/-- The inverse of the second matrix is carried to the matrix. -/
theorem commutator_mul_adjugate_right :
    (A * B - B * A) * B.adjugate = B * (A * B - B * A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, adjugate_fin_two] <;> ring

/-- The commutator squares to a scalar. -/
theorem commutator_mul_self :
    (A * B - B * A) * (A * B - B * A) = (-(A * B - B * A).det) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.det_fin_two] <;> ring

/-- The commutator has trace zero. -/
theorem trace_commutator : (A * B - B * A).trace = 0 := by
  rw [trace_sub, trace_mul_comm, sub_self]

/-- What commutes with two matrices with a nonsingular commutator is a scalar. -/
theorem eq_smul_one_of_mul_comm {Y : Matrix (Fin 2) (Fin 2) K} (h : (A * B - B * A).det ≠ 0)
    (hA : Y * A = A * Y) (hB : Y * B = B * Y) : Y = Y 0 0 • 1 := by
  -- the three coordinates of a matrix modulo scalars, and their cross product
  have e := fun i j => congrFun (congrFun hA i) j
  have f := fun i j => congrFun (congrFun hB i) j
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have f00 := f 0 0
  have f01 := f 0 1
  have f10 := f 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 f00 f01 f10
  have hkey : ∀ y : K, y * (A 0 1 * B 1 0 - B 0 1 * A 1 0) = 0 →
      (y * (A 0 1 * (B 1 1 - B 0 0) - B 0 1 * (A 1 1 - A 0 0)) = 0 ∨
        y * (A 1 0 * (B 1 1 - B 0 0) - B 1 0 * (A 1 1 - A 0 0)) = 0) → y = 0 := by
    intro y h1 h2
    by_contra hy
    have c1 := (mul_eq_zero.1 h1).resolve_left hy
    apply h
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases h2 with h2 | h2 <;> have c2 := (mul_eq_zero.1 h2).resolve_left hy
    · linear_combination -(A 0 1 * B 1 0 - B 0 1 * A 1 0) * c1 +
        (A 1 0 * (B 1 1 - B 0 0) - B 1 0 * (A 1 1 - A 0 0)) * c2
    · linear_combination -(A 0 1 * B 1 0 - B 0 1 * A 1 0) * c1 +
        (A 0 1 * (B 1 1 - B 0 0) - B 0 1 * (A 1 1 - A 0 0)) * c2
  have y01 : Y 0 1 = 0 := hkey _ (by linear_combination A 0 1 * f00 - B 0 1 * e00)
    (Or.inl (by linear_combination A 0 1 * f01 - B 0 1 * e01))
  have y10 : Y 1 0 = 0 := hkey _ (by linear_combination A 1 0 * f00 - B 1 0 * e00)
    (Or.inr (by linear_combination B 1 0 * e10 - A 1 0 * f10))
  have y11 : Y 1 1 - Y 0 0 = 0 := hkey _
    (by linear_combination A 1 0 * f01 - B 1 0 * e01 +
      (B 1 0 * (A 1 1 - A 0 0) - A 1 0 * (B 1 1 - B 0 0)) * y01)
    (Or.inl (by linear_combination (A 1 1 - A 0 0) * f01 - (B 1 1 - B 0 0) * e01))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [y01, y10, sub_eq_zero.1 y11]

end Field

/-- The reflection that inverts two matrices: their commutator scaled to determinant `-1`. -/
noncomputable def reflMat (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (√(-(A * B - B * A).det))⁻¹ • (A * B - B * A)

variable {A B : Matrix (Fin 2) (Fin 2) ℝ}

/-- The reflection has trace zero. -/
theorem trace_reflMat : (reflMat A B).trace = 0 := by
  rw [reflMat, trace_smul, trace_commutator, smul_zero]

/-- The reflection inverts the first matrix. -/
theorem reflMat_mul_left : reflMat A B * A = A.adjugate * reflMat A B := by
  rw [reflMat, smul_mul_assoc, commutator_mul_left, mul_smul_comm]

/-- The reflection inverts the second matrix. -/
theorem reflMat_mul_right : reflMat A B * B = B.adjugate * reflMat A B := by
  rw [reflMat, smul_mul_assoc, commutator_mul_right, mul_smul_comm]

/-- The reflection is an involution. -/
theorem reflMat_mul_self (h : (A * B - B * A).det < 0) : reflMat A B * reflMat A B = 1 := by
  rw [reflMat, smul_mul_smul_comm, commutator_mul_self, smul_smul, ← mul_inv,
    mul_self_sqrt (by linarith), inv_mul_cancel₀ (by linarith), one_smul]

/-- The reflection has determinant `-1`. -/
theorem det_reflMat (h : (A * B - B * A).det < 0) : (reflMat A B).det = -1 := by
  rw [reflMat, det_smul, Fintype.card_fin, inv_pow, sq_sqrt (by linarith)]
  field_simp [h.ne]

/-- **Uniqueness.** A matrix of determinant `-1` inverting both matrices is the reflection up to
sign. -/
theorem eq_or_eq_neg_reflMat (h : (A * B - B * A).det < 0) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : X * A = A.adjugate * X) (hB : X * B = B.adjugate * X) (hX : X.det = -1) :
    X = reflMat A B ∨ X = -reflMat A B := by
  set C := A * B - B * A with hC
  have hcA : C * X * A = A * (C * X) := by
    rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hC, commutator_mul_adjugate_left,
      Matrix.mul_assoc]
  have hcB : C * X * B = B * (C * X) := by
    rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hC, commutator_mul_adjugate_right,
      Matrix.mul_assoc]
  set r := (C * X) 0 0 / -C.det with hr
  have hXC : X = r • C := by
    have e := congrArg (C * ·) (eq_smul_one_of_mul_comm A B h.ne hcA hcB)
    simp only [← Matrix.mul_assoc, mul_smul_comm, Matrix.mul_one] at e
    rw [hC, commutator_mul_self, smul_mul_assoc, Matrix.one_mul, ← hC] at e
    rw [hr, div_eq_inv_mul, ← smul_smul, ← e, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have hr2 : r * r = (√(-C.det))⁻¹ * (√(-C.det))⁻¹ := by
    rw [← mul_inv, mul_self_sqrt (by linarith)]
    rw [hXC, det_smul, Fintype.card_fin] at hX
    field_simp [h.ne]
    linear_combination hX
  rcases mul_self_eq_mul_self_iff.1 hr2 with e | e
  · exact Or.inl (by rw [hXC, e, reflMat])
  · exact Or.inr (by rw [hXC, e, reflMat, neg_smul])

/-- The pair in the opposite order has the opposite reflection. -/
theorem reflMat_swap : reflMat B A = -reflMat A B := by
  rw [reflMat, reflMat, ← smul_neg, neg_sub, ← neg_sub (A * B), det_neg, Fintype.card_fin]
  norm_num

/-- The commutator of the product with the first matrix. -/
theorem det_commutator_mul_self_left (hA : A.det = 1) :
    (A * B * A - A * (A * B)).det = (A * B - B * A).det := by
  rw [Matrix.mul_assoc, ← Matrix.mul_sub, det_mul, hA, one_mul, ← neg_sub (A * B), det_neg,
    Fintype.card_fin]
  ring

/-- **The reflection of another pair of ends.** -/
theorem reflMat_mul_self_left (hA : A.det = 1) :
    reflMat (A * B) A = -(A * reflMat A B) := by
  rw [reflMat, det_commutator_mul_self_left hA, reflMat, mul_smul_comm, ← smul_neg]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.mul_neg, neg_sub]

/-- Conjugation by a unimodular matrix is multiplicative. -/
theorem conj_mul_conj {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det = 1)
    (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    P * U * P.adjugate * (P * V * P.adjugate) = P * (U * V) * P.adjugate := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.adjugate, ← Matrix.mul_assoc P.adjugate,
    adjugate_mul, hP, one_smul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- Conjugation keeps the determinant of the commutator. -/
theorem det_commutator_conj {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det = 1) :
    (P * A * P.adjugate * (P * B * P.adjugate) - P * B * P.adjugate * (P * A * P.adjugate)).det =
      (A * B - B * A).det := by
  rw [conj_mul_conj hP, conj_mul_conj hP, ← Matrix.sub_mul, ← Matrix.mul_sub, det_mul, det_mul,
    det_adjugate, hP, one_mul, one_pow, mul_one]

/-- The reflection moves with the matrices. -/
theorem reflMat_conj {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det = 1) :
    reflMat (P * A * P.adjugate) (P * B * P.adjugate) = P * reflMat A B * P.adjugate := by
  rw [reflMat, det_commutator_conj hP, conj_mul_conj hP, conj_mul_conj hP, ← Matrix.sub_mul,
    ← Matrix.mul_sub, reflMat, mul_smul_comm, smul_mul_assoc]

/-- A unimodular matrix carries a vector to its eigenline once the reflection inverts it. -/
theorem mulVec_mulVec_of_inverts {N X : Matrix (Fin 2) (Fin 2) ℝ} (hN : N.det = 1)
    (hXN : X * N = N.adjugate * X) {e : Fin 2 → ℝ} {μ : ℝ} (he : N *ᵥ e = μ • e) :
    μ • (N *ᵥ (X *ᵥ e)) = X *ᵥ e := by
  rw [← mulVec_smul, ← mulVec_smul X, ← he, mulVec_mulVec e X, hXN, mulVec_mulVec,
    ← Matrix.mul_assoc, mul_adjugate, hN, one_smul, Matrix.one_mul]

/-- **The reflection exchanges the ends of the axis.** -/
theorem exists_mulVec_eq_smul_of_inverts {N X : Matrix (Fin 2) (Fin 2) ℝ} (hN : N.det = 1)
    (hX : X * X = 1) (hXN : X * N = N.adjugate * X) {ep em : Fin 2 → ℝ} {μ : ℝ}
    (hep : N *ᵥ ep = μ • ep) (hem : N *ᵥ em = μ⁻¹ • em) (hμ : μ * μ ≠ 1) (hμ0 : μ ≠ 0)
    (hne : det (of ![ep, em]) ≠ 0) :
    ∃ β : ℝ, β ≠ 0 ∧ X *ᵥ em = β • ep ∧ X *ᵥ ep = β⁻¹ • em := by
  set v := X *ᵥ em
  have hv : N *ᵥ v = μ • v := by
    have h := congrArg (fun w : Fin 2 → ℝ => μ • w) (mulVec_mulVec_of_inverts hN hXN hem)
    simpa only [smul_smul, mul_inv_cancel₀ hμ0, one_smul] using h
  have h0 : det (of ![ep, v]) = 0 := by
    have h := det_mulVec_pair N ep v
    rw [hN, one_mul, hep, hv] at h
    simp only [det_pair, Pi.smul_apply, smul_eq_mul] at h ⊢
    refine mul_left_cancel₀ (sub_ne_zero.2 hμ) ?_
    linear_combination h
  have hvep : v = (det (of ![v, em]) / det (of ![ep, em])) • ep := by
    rw [div_eq_inv_mul, ← smul_smul, eq_inv_smul_iff₀ hne]
    simp only [det_pair] at h0 ⊢
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    · linear_combination em 0 * h0
    · linear_combination em 1 * h0
  have hXv : X *ᵥ v = em := by rw [mulVec_mulVec, hX, one_mulVec]
  set β := det (of ![v, em]) / det (of ![ep, em])
  rw [hvep, mulVec_smul] at hXv
  have hβ : β ≠ 0 := fun e => hne (by
    rw [e, zero_smul] at hXv
    simp [det_pair, ← hXv])
  exact ⟨β, hβ, hvep, by rw [← hXv, smul_smul, inv_mul_cancel₀ hβ, one_smul]⟩

/-- **The foot.** A reflection inverting `h` that exchanges the two ends of an axis reads the
scale between them from the matrix of `h`. -/
theorem det_mulVec_eq_neg_sq_mul {h X : Matrix (Fin 2) (Fin 2) ℝ} (hh : h.det = 1)
    (hX : X.det = -1) (hXh : X * h = h.adjugate * X) {ep em : Fin 2 → ℝ} {β : ℝ}
    (hem : X *ᵥ em = β • ep) :
    det (of ![h *ᵥ em, em]) = -β ^ 2 * det (of ![ep, h *ᵥ ep]) := by
  have h1 := det_mulVec_pair X (h *ᵥ em) em
  rw [hX, mulVec_mulVec, hXh, ← mulVec_mulVec, hem, mulVec_smul] at h1
  have h2 : det (of ![h.adjugate *ᵥ ep, ep]) = det (of ![ep, h *ᵥ ep]) := by
    have := det_mulVec_pair h (h.adjugate *ᵥ ep) ep
    rwa [mulVec_mulVec, mul_adjugate, hh, one_smul, one_mulVec, one_mul, eq_comm] at this
  rw [← h2]
  simp only [det_pair, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  linear_combination h1

/-- The sign of the commutator is read at the ends of the axis. -/
theorem det_commutator_mul_sq (N h : Matrix (Fin 2) (Fin 2) ℝ) {ep em : Fin 2 → ℝ} {μ ν : ℝ}
    (hep : N *ᵥ ep = μ • ep) (hem : N *ᵥ em = ν • em) :
    (N * h - h * N).det * det (of ![ep, em]) ^ 2 =
      (μ - ν) ^ 2 * (det (of ![h *ᵥ em, em]) * det (of ![ep, h *ᵥ ep])) := by
  have p0 := congrFun hep 0
  have p1 := congrFun hep 1
  have m0 := congrFun hem 0
  have m1 := congrFun hem 1
  simp only [mulVec_pair, Pi.smul_apply, smul_eq_mul] at p0 p1 m0 m1
  set D := ep 0 * em 1 - ep 1 * em 0
  have n00 : N 0 0 * D = μ * ep 0 * em 1 - ν * ep 1 * em 0 := by
    linear_combination em 1 * p0 - ep 1 * m0
  have n01 : N 0 1 * D = (ν - μ) * ep 0 * em 0 := by
    linear_combination -em 0 * p0 + ep 0 * m0
  have n10 : N 1 0 * D = (μ - ν) * ep 1 * em 1 := by
    linear_combination em 1 * p1 - ep 1 * m1
  have n11 : N 1 1 * D = ν * ep 0 * em 1 - μ * ep 1 * em 0 := by
    linear_combination -em 0 * p1 + ep 0 * m1
  have e : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det * D ^ 2 = (D • M).det := fun M => by
    rw [det_smul, Fintype.card_fin, mul_comm]
  rw [show det (of ![ep, em]) = D by simp [det_pair, D], e, smul_sub, ← smul_mul_assoc,
    ← mul_smul_comm]
  simp only [det_pair, mulVec_pair]
  simp only [det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, mul_comm D, n00, n01, n10, n11]
  ring

/-- **Equal feet give the same reflection.** -/
theorem reflMat_eq_or_eq_neg_of_foot {N h h' : Matrix (Fin 2) (Fin 2) ℝ} (hN : N.det = 1)
    (hh : h.det = 1) (hh' : h'.det = 1) (hK : (N * h - h * N).det < 0)
    (hK' : (N * h' - h' * N).det < 0) {ep em : Fin 2 → ℝ} {μ : ℝ} (hep : N *ᵥ ep = μ • ep)
    (hem : N *ᵥ em = μ⁻¹ • em) (hμ : μ * μ ≠ 1) (hμ0 : μ ≠ 0) (hne : det (of ![ep, em]) ≠ 0)
    (hd : det (of ![ep, h *ᵥ ep]) ≠ 0) (hd' : det (of ![ep, h' *ᵥ ep]) ≠ 0)
    (hfoot : |det (of ![h *ᵥ em, em]) / det (of ![ep, h *ᵥ ep])| =
      |det (of ![h' *ᵥ em, em]) / det (of ![ep, h' *ᵥ ep])|) :
    reflMat N h' = reflMat N h ∨ reflMat N h' = -reflMat N h := by
  obtain ⟨β, hβ, hb1, hb2⟩ := exists_mulVec_eq_smul_of_inverts hN (reflMat_mul_self hK)
    reflMat_mul_left hep hem hμ hμ0 hne
  obtain ⟨γ, hγ, hc1, hc2⟩ := exists_mulVec_eq_smul_of_inverts hN (reflMat_mul_self hK')
    reflMat_mul_left hep hem hμ hμ0 hne
  rw [det_mulVec_eq_neg_sq_mul hh (det_reflMat hK) reflMat_mul_right hb1,
    det_mulVec_eq_neg_sq_mul hh' (det_reflMat hK') reflMat_mul_right hc1,
    mul_div_cancel_right₀ _ hd, mul_div_cancel_right₀ _ hd', abs_neg, abs_neg,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)] at hfoot
  have hext : ∀ U V : Matrix (Fin 2) (Fin 2) ℝ, U *ᵥ ep = V *ᵥ ep → U *ᵥ em = V *ᵥ em → U = V := by
    intro U V h1 h2
    ext i j
    have a := congrFun h1 i
    have b := congrFun h2 i
    simp only [mulVec_pair] at a b
    simp only [det_pair] at hne
    fin_cases i <;> fin_cases j <;> simp_all <;>
      (refine mul_left_cancel₀ hne ?_; first
        | linear_combination em 1 * a - ep 1 * b
        | linear_combination -em 0 * a + ep 0 * b)
  rcases eq_or_eq_neg_of_sq_eq_sq γ β hfoot.symm with rfl | rfl
  · exact Or.inl (hext _ _ (by rw [hc2, hb2]) (by rw [hc1, hb1]))
  · exact Or.inr (hext _ _ (by rw [neg_mulVec, hc2, hb2, inv_neg, neg_smul])
      (by rw [neg_mulVec, hc1, hb1, neg_smul]))

end Teichmuller.Penner
