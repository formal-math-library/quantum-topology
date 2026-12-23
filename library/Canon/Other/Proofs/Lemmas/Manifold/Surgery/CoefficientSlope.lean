import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Mathlib.Data.Rat.Lemmas

/-!
# The slope of a surgery coefficient

## Main results

* `Canon.Slope.ofRat_ite_eq_ofCoprime`
-/

noncomputable section

namespace Canon

/-- The slope of the surgery coefficient `p / q` is that of `p μ + q λ`. -/
theorem Slope.ofRat_ite_eq_ofCoprime {p q : ℤ} (hpq : IsCoprime p q) :
    Slope.ofRat (if q = 0 then (OnePoint.infty : OnePoint ℚ)
      else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) = Slope.ofCoprime p q hpq := by
  by_cases hq : q = 0
  · subst hq
    rw [if_pos rfl]
    refine (Slope.ofCoprime_eq_iff isCoprime_one_left hpq).2 ?_
    rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq) with h | h <;> simp [h]
  · rw [if_neg hq]
    refine (Slope.ofCoprime_eq_iff (Rat.isCoprime_num_den _) hpq).2 ?_
    have hg : Nat.Coprime p.natAbs q.natAbs := by
      simpa [Int.isCoprime_iff_gcd_eq_one, Int.gcd] using hpq
    rcases lt_or_gt_of_ne hq with h | h
    · have e : ((p : ℚ) / q) = ((-p : ℤ) : ℚ) / ((-q : ℤ) : ℚ) := by
        push_cast; rw [neg_div_neg_eq]
      refine Or.inr ⟨?_, ?_⟩ <;> rw [e]
      · exact Rat.num_div_eq_of_coprime (by omega) (by simpa using hg)
      · exact Rat.den_div_eq_of_coprime (by omega) (by simpa using hg)
    · exact Or.inl ⟨Rat.num_div_eq_of_coprime h hg, Rat.den_div_eq_of_coprime h hg⟩

end Canon

end
