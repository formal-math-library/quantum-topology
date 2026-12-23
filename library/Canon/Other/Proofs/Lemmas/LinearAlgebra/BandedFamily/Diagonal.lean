import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Limit
import Canon.Other.Proofs.Lemmas.LinearAlgebra.QuantumTerm

/-!
# Banded operators conjugated by diagonal twists

Multiplying the coefficient of each shift `s` by a signed power of the parameter with an affine
exponent is again banded, with the same shifts. Conjugating by a map that multiplies a vector of
the point `σ` by the power `n` of the twist `(-1) ^ a * A ^ (a ^ 2 + 2 * a)` of one coordinate
`a = σ k` is of this kind. The factor is `1` at `A = -1`.

## Main definitions

* `Canon.BandedFamily.reweigh`: the coefficients multiplied shift by shift;
* `Canon.BandedFamily.twistConj`: the conjugate by a power of the twist of a coordinate.

## Main results

* `Canon.BandedFamily.coeff_reweigh`, `Canon.BandedFamily.ActsAt.twistConj`,
  `Canon.BandedFamily.ActsInLimit.twistConj`
-/

noncomputable section

open MvPolynomial Finset Filter Topology

namespace Canon

namespace BandedFamily

variable {ι κ : Type*} [Fintype ι] {K : Type*} [Field K] [Algebra ℂ K]

/-- The banded operator with the coefficient of the shift `s` multiplied by `c s * A ^ f s`. -/
def reweigh (T : BandedFamily ι κ) (c : (ι → ℤ) → ℤ) (f : (ι → ℤ) → AffineForm ι) :
    BandedFamily ι κ := by
  classical exact
  { shifts := T.shifts
    num := fun s l l' => T.num s l l' * C (c s : ℂ) * QuantumTerm.powNum (f s) *
      ∏ t ∈ T.shifts.erase s, QuantumTerm.powNum (-f t)
    den := T.den * ∏ t ∈ T.shifts, QuantumTerm.powNum (-f t) }

/-- The new coefficient is the old one times the weight of its shift. -/
lemma coeff_reweigh (T : BandedFamily ι κ) (c : (ι → ℤ) → ℤ) (f : (ι → ℤ) → AffineForm ι)
    (A : Kˣ) (σ : ι → ℤ) {s : ι → ℤ} (hs : s ∈ T.shifts) (l l' : κ) :
    (T.reweigh c f).coeff (A : K) σ s l l' =
      (c s : K) * ((A ^ AffineForm.eval σ (f s) : Kˣ) : K) * T.coeff (A : K) σ s l l' := by
  classical
  simp only [coeff, reweigh, map_mul, map_prod, map_intCast]
  rw [← mul_prod_erase T.shifts _ hs, ← QuantumTerm.aeval_powNum_neg_mul A σ (f s)]
  have h₁ := QuantumTerm.aeval_powNum_ne_zero (K := K) A σ (-f s)
  have h₂ : ∏ t ∈ T.shifts.erase s, aeval (point (A : K) σ) (QuantumTerm.powNum (-f t)) ≠ 0 :=
    prod_ne_zero_iff.2 fun t _ => QuantumTerm.aeval_powNum_ne_zero A σ _
  by_cases hd : aeval (point (A : K) σ) T.den = 0
  · simp [hd]
  · field_simp

/-- The weights do not make the denominator vanish. -/
lemma aeval_den_reweigh_ne_zero {T : BandedFamily ι κ} (c : (ι → ℤ) → ℤ)
    (f : (ι → ℤ) → AffineForm ι) (A : Kˣ) {σ : ι → ℤ}
    (h : aeval (point (A : K) σ) T.den ≠ 0) :
    aeval (point (A : K) σ) (T.reweigh c f).den ≠ 0 := by
  classical
  simp only [reweigh, map_mul, map_prod]
  exact mul_ne_zero h (prod_ne_zero_iff.2 fun t _ => QuantumTerm.aeval_powNum_ne_zero A σ _)

variable [DecidableEq ι]

/-- The exponent that a conjugation by the power `n` of the twist of `σ k` puts on a shift. -/
def twistExponent (k : ι) (n : ℤ) (s : ι → ℤ) : AffineForm ι :=
  (n * (s k ^ 2 + 2 * s k), Pi.single k (2 * n * s k))

/-- The conjugate by the power `n` of the twist of the coordinate `k`. -/
def twistConj (T : BandedFamily ι κ) (k : ι) (n : ℤ) : BandedFamily ι κ :=
  T.reweigh (fun s => (-1) ^ (n * s k).natAbs) (twistExponent k n)

/-- The reach is unchanged. -/
lemma radius_twistConj (T : BandedFamily ι κ) (k : ι) (n : ℤ) :
    (T.twistConj k n).radius = T.radius :=
  rfl

/-- The conjugation does not make the denominator vanish. -/
lemma aeval_den_twistConj_ne_zero {T : BandedFamily ι κ} (k : ι) (n : ℤ) (A : Kˣ) {σ : ι → ℤ}
    (h : aeval (point (A : K) σ) T.den ≠ 0) :
    aeval (point (A : K) σ) (T.twistConj k n).den ≠ 0 :=
  aeval_den_reweigh_ne_zero _ _ A h

omit [Algebra ℂ K] [DecidableEq ι] [Fintype ι] in
/-- A power of `-1` by the distance to `0`. -/
lemma neg_one_pow_natAbs (m : ℤ) : ((-1 : K) ^ m.natAbs) = (-1 : K) ^ m := by
  rcases Int.natAbs_eq m with h | h
  · conv_rhs => rw [h, zpow_natCast]
  · conv_rhs => rw [h, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

omit [Algebra ℂ K] in
/-- The twist of a translated coordinate over that of the coordinate. -/
lemma twist_div_twist (A : Kˣ) (k : ι) (n : ℤ) (σ s : ι → ℤ) :
    ((-1 : K) ^ (σ + s) k * ((A ^ ((σ + s) k ^ 2 + 2 * (σ + s) k) : Kˣ) : K)) ^ n =
      (((-1) ^ (n * s k).natAbs : ℤ) : K) *
        ((A ^ AffineForm.eval σ (twistExponent k n s) : Kˣ) : K) *
        ((-1 : K) ^ σ k * ((A ^ (σ k ^ 2 + 2 * σ k) : Kˣ) : K)) ^ n := by
  have he : AffineForm.eval σ (twistExponent k n s) =
      n * (2 * σ k * s k + s k ^ 2 + 2 * s k) := by
    simp [AffineForm.eval_apply, twistExponent, Pi.single_apply, ite_mul]
    ring
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, neg_one_pow_natAbs, he, mul_zpow,
    ← zpow_mul, Units.val_zpow_eq_zpow_val, Pi.add_apply]
  rw [show (σ k + s k) * n = n * s k + σ k * n by ring,
    show ((σ k + s k) ^ 2 + 2 * (σ k + s k)) * n =
      n * (2 * σ k * s k + s k ^ 2 + 2 * s k) + (σ k ^ 2 + 2 * σ k) * n by ring,
    zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_add₀ A.ne_zero]
  ring

/-- The conjugated coefficient is the old one times the ratio of the twists. -/
lemma coeff_twistConj (T : BandedFamily ι κ) (k : ι) (n : ℤ) (A : Kˣ) (σ : ι → ℤ) {s : ι → ℤ}
    (hs : s ∈ T.shifts) (l l' : κ) :
    (T.twistConj k n).coeff (A : K) σ s l l' =
      ((-1 : K) ^ (σ + s) k * ((A ^ ((σ + s) k ^ 2 + 2 * (σ + s) k) : Kˣ) : K)) ^ n /
        ((-1 : K) ^ σ k * ((A ^ (σ k ^ 2 + 2 * σ k) : Kˣ) : K)) ^ n *
        T.coeff (A : K) σ s l l' := by
  rw [twistConj, coeff_reweigh T _ _ A σ hs, twist_div_twist,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ (mul_ne_zero
      (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Units.ne_zero _)))]

variable [Fintype κ] {W : Type*} [AddCommGroup W] [Module ℂ W] {e : (ι → ℤ) → κ → W} {A : ℂˣ}

/-- Maps that multiply the vectors of a point by the twist of a coordinate, before and after,
conjugate the action. -/
lemma ActsAt.twistConj {T : BandedFamily ι κ} {f : Module.End ℂ W} {σ : ι → ℤ}
    (h : T.ActsAt e f A σ) (k : ι) (n : ℤ) {D D' : Module.End ℂ W}
    (hD : ∀ s ∈ T.shifts, ∀ l, D (e (σ + s) l) =
      ((-1 : ℂ) ^ (σ + s) k * (A : ℂ) ^ ((σ + s) k ^ 2 + 2 * (σ + s) k)) ^ n • e (σ + s) l)
    (hD' : ∀ l, D' (e σ l) =
      (((-1 : ℂ) ^ σ k * (A : ℂ) ^ (σ k ^ 2 + 2 * σ k)) ^ n)⁻¹ • e σ l) :
    (T.twistConj k n).ActsAt e (D * f * D') A σ := by
  intro hden l
  classical
  have h₀ : aeval (point (A : ℂ) σ) T.den ≠ 0 := fun h0 => hden (by
    simp only [BandedFamily.twistConj, reweigh, map_mul, h0, zero_mul])
  rw [Module.End.mul_apply, Module.End.mul_apply, hD', map_smul, h h₀ l]
  simp only [map_smul, map_sum, smul_sum]
  refine sum_congr rfl fun s hs => sum_congr rfl fun l' _ => ?_
  rw [hD s hs, coeff_twistConj T k n A σ hs, smul_smul, smul_smul,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  congr 1
  ring

omit [Fintype κ] [Module ℂ W] [AddCommGroup W] in
/-- The weight of a conjugation by a twist tends to one at `-1`. -/
lemma tendsto_twistWeight (k : ι) (n : ℤ) (σ s : ι → ℤ) :
    Tendsto (fun x : ℂ => (((-1) ^ (n * s k).natAbs : ℤ) : ℂ) *
      x ^ AffineForm.eval σ (twistExponent k n s)) (𝓝[≠] (-1)) (𝓝 1) := by
  have he : AffineForm.eval σ (twistExponent k n s) =
      n * (2 * σ k * s k + s k ^ 2 + 2 * s k) := by
    simp [AffineForm.eval_apply, twistExponent, Pi.single_apply, ite_mul]
    ring
  have h : (((-1) ^ (n * s k).natAbs : ℤ) : ℂ) *
      (-1 : ℂ) ^ AffineForm.eval σ (twistExponent k n s) = 1 := by
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one, neg_one_pow_natAbs, he,
      ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
    exact Even.neg_one_zpow (by
      rw [show n * s k + n * (2 * σ k * s k + s k ^ 2 + 2 * s k) =
        n * (s k * (s k + 1)) + 2 * (n * (σ k * s k + s k)) by ring]
      exact ((Int.even_mul_succ_self _).mul_left n).add (even_two_mul _))
  conv => arg 3; rw [← h]
  exact (((continuousAt_zpow₀ (-1 : ℂ) _ (.inl (neg_ne_zero.2 one_ne_zero))).const_mul
    _).tendsto).mono_left nhdsWithin_le_nhds

/-- At `-1` a conjugation by a twist keeps the action in the limit. -/
lemma ActsInLimit.twistConj {T : BandedFamily ι κ} {f : W →ₗ[ℂ] W} {σ : ι → ℤ}
    (h : T.ActsInLimit (-1) e f σ) (k : ι) (n : ℤ) :
    (T.twistConj k n).ActsInLimit (-1) e f σ := by
  obtain ⟨hden, c, hc, hf⟩ := h
  have h0 : ∀ᶠ x in 𝓝[≠] (-1 : ℂ), x ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_id.eventually_ne (neg_ne_zero.2 (one_ne_zero (α := ℂ))))
  refine ⟨?_, c, fun s hs l l' => ?_, hf⟩
  · filter_upwards [hden, h0] with x hx hx0
    exact aeval_den_twistConj_ne_zero k n (Units.mk0 x hx0) hx
  · have hlim := (tendsto_twistWeight k n σ s).mul (hc s hs l l')
    rw [one_mul] at hlim
    refine hlim.congr' (h0.mono fun x hx0 => ?_)
    have := coeff_reweigh T (fun s => (-1) ^ (n * s k).natAbs) (twistExponent k n)
      (Units.mk0 x hx0) σ hs l l'
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at this
    exact this.symm

end BandedFamily

end Canon

end
