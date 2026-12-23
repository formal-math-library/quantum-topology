/-
Conjugating the trace of a braid word by a tensor power.
-/
import Canon.Lemmas.QuantumInvariant.MarkovTrace
import Canon.Lemmas.QuantumInvariant.TensorLatticeOps

/-!
# Conjugation of the trace of a braid word

A change of the basis of one factor, applied to every factor, changes neither the operator of a
braid word nor its twisted trace.

* `QuantumInvariant.powOp_mul_wordOp_conj`: the tensor power intertwines the operators of a word.
* `QuantumInvariant.trace_powOp_mul_wordOp_conj`: the twisted traces agree.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {n : ℕ}
  {T T' : Matrix ι ι K} {c c' : Matrix (ι × ι) (ι × ι) K}

/-- If `T ⊗ T` intertwines `c` and `c'` then the tensor power of `T` intertwines the operators of
`c` and `c'` on the slots of a letter. -/
theorem powOp_mul_siteOp_conj (h : (T ⊗ₖ T) * c = c' * (T ⊗ₖ T)) (i : Fin (n - 1)) :
    powOp T * siteOp i c = siteOp i c' * (powOp T : Matrix (Fin n → ι) (Fin n → ι) K) := by
  rw [siteOp_eq_pair, siteOp_eq_pair]
  ext f g
  rw [powOp_mul_pair_apply T c (fstSlot_ne_sndSlot i),
    pair_mul_powOp_apply T c' (fstSlot_ne_sndSlot i), h]

/-- If `T ⊗ T` intertwines invertible `c` and `c'` then the tensor power of `T` intertwines the
operators of every word. -/
theorem powOp_mul_wordOp_conj (h : (T ⊗ₖ T) * c = c' * (T ⊗ₖ T)) (hc : IsUnit c.det)
    (hc' : IsUnit c'.det) (w : List (Fin (n - 1) × Bool)) :
    powOp T * wordOp c w = wordOp c' w * (powOp T : Matrix (Fin n → ι) (Fin n → ι) K) := by
  have hinv : (T ⊗ₖ T) * c⁻¹ = c'⁻¹ * (T ⊗ₖ T) := by
    calc (T ⊗ₖ T) * c⁻¹ = c'⁻¹ * (c' * (T ⊗ₖ T)) * c⁻¹ := by
          rw [← Matrix.mul_assoc c'⁻¹, Matrix.nonsing_inv_mul _ hc', Matrix.one_mul]
      _ = c'⁻¹ * (T ⊗ₖ T) := by
          rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hc, Matrix.mul_one]
  induction w with
  | nil => simp [wordOp]
  | cons l w ih =>
    simp only [wordOp]
    rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, powOp_mul_siteOp_conj ?_ l.1, ← Matrix.mul_assoc]
    cases l.2
    · exact hinv
    · exact h

/-- **A change of basis does not change the twisted trace of a braid word.** -/
theorem trace_powOp_mul_wordOp_conj (hT : T' * T = 1) {G G' : Matrix ι ι K}
    (hG : T * G = G' * T) (h : (T ⊗ₖ T) * c = c' * (T ⊗ₖ T)) (hc : IsUnit c.det)
    (w : List (Fin (n - 1) × Bool)) :
    (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K).trace =
      (powOp G' * wordOp c' w : Matrix (Fin n → ι) (Fin n → ι) K).trace := by
  have hT' : T * T' = 1 := mul_eq_one_comm.1 hT
  have h2 : (T ⊗ₖ T) * (T' ⊗ₖ T') = 1 := by
    rw [← Matrix.mul_kronecker_mul, hT', Matrix.one_kronecker_one]
  have hc' : IsUnit c'.det := by
    have he : c' = (T ⊗ₖ T) * c * (T' ⊗ₖ T') := by
      rw [h, Matrix.mul_assoc, h2, Matrix.mul_one]
    have h3 : IsUnit ((T ⊗ₖ T).det * (T' ⊗ₖ T').det) := by
      rw [← Matrix.det_mul, h2, Matrix.det_one]; exact isUnit_one
    rw [IsUnit.mul_iff] at h3
    rw [he, Matrix.det_mul, Matrix.det_mul]
    exact (h3.1.mul hc).mul h3.2
  set P : Matrix (Fin n → ι) (Fin n → ι) K := powOp T
  set P' : Matrix (Fin n → ι) (Fin n → ι) K := powOp T'
  have hP : P * P' = 1 := by rw [powOp_mul, hT', powOp_one]
  have hP' : P' * P = 1 := mul_eq_one_comm.1 hP
  have e1 : (powOp G' : Matrix (Fin n → ι) (Fin n → ι) K) = P * powOp G * P' := by
    rw [powOp_mul, hG, ← powOp_mul, Matrix.mul_assoc]
    change _ = powOp G' * (P * P')
    rw [hP, Matrix.mul_one]
  have e2 : (wordOp c' w : Matrix (Fin n → ι) (Fin n → ι) K) = P * wordOp c w * P' := by
    rw [powOp_mul_wordOp_conj h hc hc' w, Matrix.mul_assoc]
    change _ = wordOp c' w * (P * P')
    rw [hP, Matrix.mul_one]
  rw [e1, e2]
  rw [show P * powOp G * P' * (P * wordOp c w * P') =
      P * (powOp G * (P' * P) * (wordOp c w * P')) by simp only [Matrix.mul_assoc],
    hP', Matrix.mul_one, Matrix.trace_mul_comm P, Matrix.mul_assoc, Matrix.mul_assoc, hP',
    Matrix.mul_one]

end QuantumInvariant
