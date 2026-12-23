import Canon.Lemmas.Soergel.SymmetricValues
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Symmetric values from power sums

In a rational algebra two commuting families whose power sums agree up to the number of members
give every integer symmetric polynomial the same value, by Newton's identities.

## Main results

* `Soergel.map_symmetric_of_psum`: the power sums decide the values of symmetric polynomials.
-/

open MvPolynomial Finset

namespace Soergel

variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℚ A]

/-- In a rational algebra the power sums of degree at most the number of variables decide the
values of all symmetric polynomials. -/
theorem map_symmetric_of_psum {x y : ι → A}
    (h : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ∑ i, x i ^ k = ∑ i, y i ^ k)
    (φ ψ : MvPolynomial ι ℤ →+* A) (hφ : ∀ i, φ (X i) = x i) (hψ : ∀ i, ψ (X i) = y i)
    (p : MvPolynomial ι ℤ) (hp : p.IsSymmetric) : φ p = ψ p := by
  have hs : ∀ k, k ≤ Fintype.card ι → φ (esymm ι ℤ k) = ψ (esymm ι ℤ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [esymm_zero]
      have e := mul_esymm_eq_sum ι ℤ k
      have h1 := congrArg φ e
      have h2 := congrArg ψ e
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at h1 h2
      have h3 : (k : A) * φ (esymm ι ℤ k) = (k : A) * ψ (esymm ι ℤ k) := by
        rw [h1, h2]
        refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        have hp : φ (psum ι ℤ a.2) = ψ (psum ι ℤ a.2) := by
          simpa [psum, hφ, hψ] using h a.2 (by omega) (by omega)
        rw [ih a.1 ha.2 (by omega), hp]
      have hk0 : IsUnit (k : A) := by
        simpa using (IsUnit.mk0 (k : ℚ) (by exact_mod_cast hpos.ne')).map (algebraMap ℚ A)
      exact hk0.mul_left_cancel h3
  obtain ⟨g, hg⟩ := esymmAlgHom_surjective (σ := ι) (n := Fintype.card ι) ℤ le_rfl ⟨p, hp⟩
  have hg' : aeval (fun q : Fin (Fintype.card ι) => esymm ι ℤ (q + 1)) g = p :=
    (esymmAlgHom_apply _).symm.trans (congrArg Subtype.val hg)
  have hh : φ.comp (aeval fun q : Fin (Fintype.card ι) => esymm ι ℤ (q + 1)).toRingHom =
      ψ.comp (aeval fun q : Fin (Fintype.card ι) => esymm ι ℤ (q + 1)).toRingHom :=
    ringHom_eq_of_X fun q => by simpa using hs _ q.isLt
  rw [← hg']
  exact RingHom.congr_fun hh g

end Soergel
