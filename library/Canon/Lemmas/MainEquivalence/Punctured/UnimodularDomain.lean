import Canon.Lemmas.MainEquivalence.Punctured.UnimodularCover
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Smooth.Flat

/-!
# The chart of a punctured space over a domain

The algebra `A[y₁, …, yₙ] / (∑ fᵢ yᵢ - 1)` is a domain if `A` is one and some `fᵢ` is not zero: it
is flat, and over the field of fractions the equation is of degree one.

## Main result

* `UnimodularCover.isDomain`
-/

open MvPolynomial

/-- **The chart of a punctured space** over a domain is a domain. -/
theorem UnimodularCover.isDomain {A : Type*} [CommRing A] [IsDomain A] {n : ℕ} {f : Fin n → A}
    {j : Fin n} (hj : f j ≠ 0) : IsDomain (UnimodularCover f) := by
  let K := FractionRing A
  let p : MvPolynomial (Fin n) A := ∑ i, C (f i) * X i - 1
  let ρ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) K := map (algebraMap A K)
  have hρ : ρ p = ∑ i, C (algebraMap A K (f i)) * X i - 1 := by simp [ρ, p]
  have hc : (ρ p).coeff (Finsupp.single j 1) = algebraMap A K (f j) := by
    classical
    simp [hρ, coeff_sum, coeff_C_mul, coeff_X, coeff_one, Finsupp.single_left_inj, eq_comm]
  have hj' : algebraMap A K (f j) ≠ 0 := by simpa
  have hp : Irreducible (ρ p) := by
    refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
    · rw [hρ]
      refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by simp)
    · exact le_trans (by simp) (le_totalDegree (mem_support_iff.2 (hc.trans_ne hj')))
    · exact isUnit_iff_ne_zero.2 fun h => hj' (hc ▸ zero_dvd_iff.1 (h ▸ hx _))
  have hq : (Ideal.span {ρ p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
  suffices h : Ideal.span {p} = (Ideal.span {ρ p}).comap ρ from
    have : (Ideal.span {p}).IsPrime := h ▸ Ideal.comap_isPrime _ _
    Ideal.Quotient.isDomain _
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _))
    fun P hP => ?_
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.1 hP
  let := algebraMvPolynomial (σ := Fin n) (R := A) (S := K)
  obtain ⟨⟨Q', _, a, ha, rfl⟩, h⟩ :=
    IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin n))) Q
  have h₁ : C a * P = Q' * p := by
    refine map_injective (algebraMap A K) (IsFractionRing.injective A K) ?_
    have h' : Q * ρ (C a) = ρ Q' := h
    change ρ (C a * P) = ρ (Q' * p)
    rw [map_mul, map_mul, ← hQ, ← h']
    ring
  have h₂ : a • (Ideal.Quotient.mk (Ideal.span {p}) P : UnimodularCover f) = 0 :=
    (Algebra.smul_def (A := UnimodularCover f) a _).trans ((map_mul _ _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2
        (h₁ ▸ Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self p))))
  exact Ideal.Quotient.eq_zero_iff_mem.1
    ((smul_eq_zero.1 h₂).resolve_left (nonZeroDivisors.ne_zero ha))
