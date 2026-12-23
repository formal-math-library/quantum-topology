/-
The inverse of the T-Cartan matrix turns differences at the shifts into one step.
-/
import Canon.Lemmas.QuantumGroup.GTL.Representation
import Canon.Lemmas.QuantumGroup.TCartanInverse

/-!
# Contracting the shifts with the inverse of the T-Cartan matrix

With `δ = (l + r) ħ / 2` for the exponents `r` of `c_ij(T)`, the differences at the shifts
`± ħ d_i a_ik / 2` sum to a difference over the step `l ħ`.
-/

noncomputable section

open Finset QuantumGroup.Yangian

namespace QuantumGroup.GTL

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The contraction in the first index.** -/
theorem sum_shift_left (h : C.IsTCartanInverse l c) (F : I → ℂ → M) (ħ w : ℂ) (ε : Bool) (k : I) :
    ∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
        (F j (w + ((l : ℂ) + r) * ħ / 2 + sgn ε * shift C ħ i k) -
          F j (w + ((l : ℂ) + r) * ħ / 2 - sgn ε * shift C ħ i k)) =
      sgn ε • (F k (w + l * ħ) - F k w) := by
  set G : I → ℤ → M := fun j r => F j (w + ((l : ℂ) + r) * ħ / 2)
  have hterm : ∀ i j r, ((c i j).coeff r : ℂ) •
      (F j (w + ((l : ℂ) + r) * ħ / 2 + sgn ε * shift C ħ i k) -
        F j (w + ((l : ℂ) + r) * ħ / 2 - sgn ε * shift C ħ i k)) =
      sgn ε • ((c i j).coeff r • (G j (r + C.pairing i k) - G j (r - C.pairing i k))) := by
    intro i j r
    rw [← Int.cast_smul_eq_zsmul ℂ ((c i j).coeff r), smul_comm (sgn ε)]
    congr 1
    cases ε <;> simp only [sgn, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul, one_smul,
      neg_smul, neg_sub, G, shift, Int.cast_add, Int.cast_sub] <;> ring_nf
  simp only [hterm, ← smul_sum]
  congr 1
  rw [sum_comm]
  simp only [h.symm _ _]
  rw [sum_congr rfl fun j _ => h.sum_sub (G j) j k, sum_ite_eq' univ k, if_pos (mem_univ k)]
  simp only [G, Int.cast_natCast, Int.cast_neg]
  congr 2 <;> ring

/-- **The contraction in the second index**, at the opposite argument. -/
theorem sum_shift_right (h : C.IsTCartanInverse l c) (F : I → ℂ → M) (ħ w : ℂ) (ε : Bool)
    (k : I) :
    ∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
        (F i (-(w + ((l : ℂ) + r) * ħ / 2) + sgn ε * shift C ħ j k) -
          F i (-(w + ((l : ℂ) + r) * ħ / 2) - sgn ε * shift C ħ j k)) =
      sgn ε • (F k (-w) - F k (-w - l * ħ)) := by
  set G : I → ℤ → M := fun i r => F i (-(w + ((l : ℂ) + r) * ħ / 2))
  have hterm : ∀ i j r, ((c i j).coeff r : ℂ) •
      (F i (-(w + ((l : ℂ) + r) * ħ / 2) + sgn ε * shift C ħ j k) -
        F i (-(w + ((l : ℂ) + r) * ħ / 2) - sgn ε * shift C ħ j k)) =
      -(sgn ε) • ((c i j).coeff r • (G i (r + C.pairing j k) - G i (r - C.pairing j k))) := by
    intro i j r
    rw [← Int.cast_smul_eq_zsmul ℂ ((c i j).coeff r), smul_comm (-(sgn ε))]
    congr 1
    cases ε <;> simp only [sgn, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul, one_smul,
      neg_smul, neg_neg, neg_sub, G, shift, Int.cast_add, Int.cast_sub] <;> ring_nf
  simp only [hterm, ← smul_sum]
  rw [sum_congr rfl fun i _ => h.sum_sub (G i) i k, sum_ite_eq' univ k, if_pos (mem_univ k),
    neg_smul, ← smul_neg, neg_sub]
  simp only [G, Int.cast_natCast, Int.cast_neg]
  congr 3 <;> ring

end QuantumGroup.GTL
