import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Twist
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The terms of Habiro's twist element

The proofs on the Habiro ring pair the terms of the twist element with the representation of
dimension `2k + 1`. The value of the `n`-th term is `v ^ (n(n+3)/2) [2k+1] {k+n}_(2n) / {n}!`, where
the quotient is the Laurent polynomial `[k choose n] {k+n}_n` in `v`.

## Main results

* `Published3.Links.TwistPairing.twistTerm_eq`
-/

namespace Published3.Links.TwistPairing

open Canon LaurentPolynomial

/-- The terms in the notation of the proofs. -/
private theorem term_eq {R : Type*} [CommRing R] (v : Rˣ) (k n : ℕ) :
    (v : R) ^ (n * (n + 3) / 2) * balancedInt v (2 * k + 1) *
        (balancedBinomial v k n * balancedFallingProd v (k + n) n) =
      (v : R) ^ twistExponent n * qNat v (2 * k + 1) *
        (qBinom v k n * qBraceProd v (k + n) n) := by
  have h : balancedInt v (2 * k + 1) = qNat v (2 * k + 1) := by
    rw [← qInt_natCast, QuantumGroup.otherQInt_eq]
    push_cast
    rfl
  rw [h, QuantumGroup.Uq.balancedBinomial_natCast, ← QuantumGroup.otherQBinom_eq]
  rfl

/-- The variable of the integral Laurent polynomials, as a unit. -/
private noncomputable def unitT : ℤ[T;T⁻¹]ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; rfl, by rw [← T_add]; rfl⟩

/-- The numbers `{i} = T ^ i - T ^ (-i)` do not vanish for positive `i`. -/
private theorem qBrace_unitT_ne_zero {i : ℕ} (hi : 0 < i) : qBrace unitT (i : ℤ) ≠ 0 := by
  intro h
  have h1 : unitT ^ (i + i) = 1 := by
    have h2 : unitT ^ (i : ℤ) = unitT ^ (-(i : ℤ)) := Units.ext (sub_eq_zero.1 h)
    rwa [zpow_neg, eq_inv_iff_mul_eq_one, zpow_natCast, ← pow_add] at h2
  have h2 : (T ((i + i : ℕ) * 1) : ℤ[T;T⁻¹]) = T 0 := by
    rw [← T_pow, T_zero]
    exact congrArg Units.val h1
  have h3 := congrArg degree h2
  rw [degree_T, degree_T, WithBot.coe_inj] at h3
  omega

/-- The terms at the variable. -/
private theorem twistTerm_unitT (k n : ℕ) :
    twistTerm unitT n k = (unitT : ℤ[T;T⁻¹]) ^ twistExponent n * qNat unitT (2 * k + 1) *
      (qBinom unitT k n * qBraceProd unitT (k + n) n) := by
  have h1 : (unitT : ℤ[T;T⁻¹]) - ((unitT⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ≠ 0 := by
    simpa [qBrace] using qBrace_unitT_ne_zero one_pos
  have hn : qBraceProd unitT (n : ℤ) n ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [← Nat.cast_sub this.le]
    exact qBrace_unitT_ne_zero (by omega)
  refine mul_right_cancel₀ hn (mul_right_cancel₀ h1 ?_)
  rw [twistTerm_mul, two_mul n, qBraceProd_add, add_sub_cancel_right,
    qBraceProd_eq_qBinom_mul unitT k n]
  have h2 := qBrace_natCast unitT (2 * k + 1)
  push_cast at h2
  rw [h2]
  ring

/-- **The terms of the twist element**, at every unit of a commutative ring. -/
theorem twistTerm_eq {R : Type*} [CommRing R] (v : Rˣ) (k n : ℕ) :
    twistTerm v n k = (v : R) ^ (n * (n + 3) / 2) * balancedInt v (2 * k + 1) *
      (balancedBinomial v k n * balancedFallingProd v (k + n) n) := by
  let φ : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) v
  have hv : Units.map (φ : ℤ[T;T⁻¹] →* R) unitT = v :=
    Units.ext ((eval₂_T (Int.castRingHom R) v 1).trans (by rw [zpow_one]))
  have h := congrArg φ (twistTerm_unitT k n)
  rw [map_twistTerm] at h
  simp only [map_mul, map_pow, map_qNat, map_qBinom, map_qBraceProd, hv] at h
  rw [h, term_eq, ← hv]
  rfl

end Published3.Links.TwistPairing
