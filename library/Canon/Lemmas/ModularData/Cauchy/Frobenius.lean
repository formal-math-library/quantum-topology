import Canon.Lemmas.FrobeniusSchur.EuclidDescent
import Canon.Lemmas.ModularData.Cauchy.Integers

/-!
# The Frobenius congruence in a cyclotomic field

For a prime `p` and an integer polynomial `f`, the polynomials `f ^ p` and `f (X ^ p)` agree
modulo `p`. Hence an automorphism `σ` of the cyclotomic field `ℚ(ζ)` that raises `ζ` to the
power `p` satisfies `σ x ≡ x ^ p` modulo `p` on the algebraic integers `x` of `ℚ(ζ)`
(`ModularData.isIntegral_algEquiv_sub_pow_div`).
-/

namespace ModularData

open IntermediateField Polynomial

/-- For a prime `p`, the integer polynomial `f ^ p - f (X ^ p)` is divisible by `p`. -/
theorem exists_pow_sub_expand_eq_C_mul {p : ℕ} (hp : p.Prime) (f : ℤ[X]) :
    ∃ g : ℤ[X], f ^ p - expand ℤ p f = C (p : ℤ) * g := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (f ^ p - expand ℤ p f).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self]
  have h2 : C (p : ℤ) ∣ f ^ p - expand ℤ p f := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h3 := congrArg (fun q => q.coeff i) h1
    simp only [coeff_map, coeff_zero] at h3
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h3
  exact h2

/-- For a prime `p`, an integer polynomial `f` and an algebraic integer `ζ`, the numbers
`f(ζ) ^ p` and `f(ζ ^ p)` are congruent modulo `p` in the ring of algebraic integers. -/
theorem isIntegral_aeval_pow_sub_div {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsIntegral ℤ ζ)
    (f : ℤ[X]) : IsIntegral ℤ ((aeval ζ f ^ p - aeval (ζ ^ p) f) / (p : ℂ)) := by
  obtain ⟨g, hg⟩ := exists_pow_sub_expand_eq_C_mul hp f
  have h1 := congrArg (aeval ζ) hg
  rw [map_sub, map_pow, expand_aeval, map_mul, aeval_C] at h1
  have h2 : algebraMap ℤ ℂ (p : ℤ) = (p : ℂ) := by simp
  rw [h2] at h1
  rw [h1, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  exact isIntegral_aeval hζ g

/-- **The Frobenius congruence.** Let `ζ` be a primitive `N`-th root of unity in `ℂ` and `σ` an
automorphism of `ℚ(ζ)` raising `ζ` to the power `p`, for a prime `p`. For every algebraic
integer `x` of `ℚ(ζ)` the number `σ x - x ^ p` is `p` times an algebraic integer. -/
theorem isIntegral_algEquiv_sub_pow_div {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {p : ℕ} (hp : p.Prime) {σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯}
    (hσ : σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ (p : ℤ)) (x : ℚ⟮ζ⟯)
    (hx : IsIntegral ℤ (x : ℂ)) :
    IsIntegral ℤ ((((σ x : ℚ⟮ζ⟯) : ℂ) - (x : ℂ) ^ p) / (p : ℂ)) := by
  have hmem := FrobeniusSchur.mem_adjoin_int_of_isIntegral hN hζ x.2 hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨f, hf⟩ := hmem
  have hf' : aeval ζ f = (x : ℂ) := hf
  have hq : aeval (AdjoinSimple.gen ℚ ζ) (f.map (Int.castRingHom ℚ)) = x := by
    apply Subtype.ext
    have h := aeval_algHom_apply ℚ⟮ζ⟯.val (AdjoinSimple.gen ℚ ζ) (f.map (Int.castRingHom ℚ))
    rw [IntermediateField.coe_val] at h
    have h2 : aeval ζ (f.map (Int.castRingHom ℚ)) = aeval ζ f :=
      aeval_map_algebraMap (A := ℚ) ζ f
    rw [← hf', ← h2]
    simpa using h.symm
  have h3 := FrobeniusSchur.coe_algEquiv_aeval_gen hσ (f.map (Int.castRingHom ℚ))
  rw [hq] at h3
  have h4 : aeval (ζ ^ (p : ℤ)) (f.map (Int.castRingHom ℚ)) = aeval (ζ ^ p) f := by
    rw [zpow_natCast]
    exact aeval_map_algebraMap (A := ℚ) (ζ ^ p) f
  rw [h3, h4, ← hf']
  have h5 := (isIntegral_aeval_pow_sub_div hp (hζ.isIntegral hN) f).neg
  have h6 : (aeval (ζ ^ p) f - aeval ζ f ^ p) / (p : ℂ) =
      -((aeval ζ f ^ p - aeval (ζ ^ p) f) / (p : ℂ)) := by ring
  rw [h6]
  exact h5

end ModularData
