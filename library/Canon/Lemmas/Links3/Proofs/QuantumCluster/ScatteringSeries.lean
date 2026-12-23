import Canon.Lemmas.Links3.QuantumCluster.Factorization
import Canon.Other.Proofs.QuantumGroup.Cluster.Scattering

/-!
# The scattering series of a compatible pair

Over the rational functions of `v` the proofs write formal series in the quantum torus of a
compatible pair as families of coefficients, with a product of their own. These are the official
series in quasi-commuting variables, with the same factorisations and the same scattering series.

## Main definitions

* `Published3.Links.ScatteringSeries.toSeries`: a family of coefficients as an official series.

## Main results

* `Published3.Links.ScatteringSeries.seriesMul_agreement`
* `Published3.Links.ScatteringSeries.isFactorizationAt_agreement`
* `Published3.Links.ScatteringSeries.incomingLog_agreement`
* `Published3.Links.ScatteringSeries.isScatteringSeries_agreement`
-/

noncomputable section

open Canon.QuantumSeed Matrix
open Published3.QuantumCluster (pairForm)
open Published3.QuantumPowerSeries (coeff)

namespace Published3.Links.ScatteringSeries

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The official series with a family of coefficients. -/
def toSeries : ((ex →₀ ℕ) → RatFunc ℚ) ≃ₗ[RatFunc ℚ]
    QuantumPowerSeries (RatFunc ℚ) qUnit (pairForm B Λ) :=
  LinearEquiv.refl _ _

/-- The coefficients are kept. -/
theorem coeff_toSeries (f : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    coeff n (toSeries B Λ f) = f n :=
  rfl

/-- **Products of series.** -/
theorem seriesMul_agreement (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    toSeries B Λ (seriesMul B Λ f g) = toSeries B Λ f * toSeries B Λ g := by
  classical
  ext n
  rw [coeff_toSeries, QuantumPowerSeries.coeff_mul, seriesMul]
  refine Finset.sum_congr (by congr!) fun p _ => ?_
  rw [mul_assoc]
  rfl

/-- The unit series. -/
theorem seriesOne_agreement : toSeries B Λ seriesOne = 1 := by
  classical
  ext n
  exact (if_congr Iff.rfl rfl rfl).trans (QuantumPowerSeries.coeff_X 0 n).symm

/-- The point `x` of the proofs as an official one, with the value `Λ(x, B n)` at the exponent
`n`. -/
def point (x : ι → ℤ) : (ex →₀ ℕ) →+ ℝ :=
  AddMonoidHom.mk' (fun n => (seriesPairing B Λ n x : ℝ)) fun m n => by
    have h : seriesExponent B (m + n) = seriesExponent B m + seriesExponent B n := by
      simp only [seriesExponent, ← mulVec_add]
      congr 1
    simp only [seriesPairing, h, mulVec_add, dotProduct_add, Int.cast_add]

/-- **Ordered factorisations.** -/
theorem isFactorizationAt_agreement (x : ι → ℤ) (g a b c : (ex →₀ ℕ) → RatFunc ℚ) :
    IsFactorizationAt B Λ x g a b c ↔ QuantumCluster.IsFactorizationAt (point B Λ x)
      (toSeries B Λ g) (toSeries B Λ a) (toSeries B Λ b) (toSeries B Λ c) := by
  have hmul : g = seriesMul B Λ (seriesMul B Λ a b) c ↔
      toSeries B Λ g = toSeries B Λ a * toSeries B Λ b * toSeries B Λ c := by
    rw [← seriesMul_agreement, ← seriesMul_agreement, (toSeries B Λ).injective.eq_iff]
  constructor
  · intro h
    exact ⟨hmul.1 h.eq_mul, ⟨h.left_zero, h.middle_zero, h.right_zero⟩,
      fun n hn ha => Int.cast_lt_zero.2 (h.left_neg n hn ha),
      fun n hn hb => Int.cast_eq_zero.2 (h.middle_eq n hn hb),
      fun n hn hc => Int.cast_pos.2 (h.right_pos n hn hc)⟩
  · intro h
    exact ⟨h.coeff_zero.1, h.coeff_zero.2.1, h.coeff_zero.2.2,
      fun n hn ha => Int.cast_lt_zero.1 (h.neg n hn ha),
      fun n hn hb => Int.cast_eq_zero.1 (h.zero n hn hb),
      fun n hn hc => Int.cast_pos.1 (h.pos n hn hc), hmul.2 h.eq_mul⟩

/-- **The logarithm of the incoming walls.** -/
theorem incomingLog_agreement :
    toSeries B Λ (incomingLog B Λ) = QuantumCluster.incomingLog qUnit B Λ := by
  classical
  ext n
  rw [coeff_toSeries, QuantumCluster.coeff_incomingLog, incomingLog]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : n j = 0
  · simp [hj]
  · simp only [hj, ne_eq, not_false_iff, and_true, Units.val_zpow_eq_zpow_val]

/-- The logarithm of a series. -/
theorem seriesLog_agreement (f : (ex →₀ ℕ) → RatFunc ℚ) :
    toSeries B Λ (seriesLog B Λ f) = QuantumCluster.seriesLog (toSeries B Λ f) := by
  have hpow (f : (ex →₀ ℕ) → RatFunc ℚ) (k : ℕ) :
      toSeries B Λ (seriesPow B Λ f k) = toSeries B Λ f ^ k := by
    induction k with
    | zero => exact seriesOne_agreement B Λ
    | succ k ih => rw [seriesPow, seriesMul_agreement, ih, pow_succ]
  ext n
  rw [coeff_toSeries, QuantumCluster.coeff_seriesLog, seriesLog, Finsupp.degree_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← seriesOne_agreement, ← map_sub, ← hpow, coeff_toSeries]

/-- **The scattering series.** Officially the logarithm of the middle factor at the point of `n` is
prescribed in all multiples of the degree `n`, in the proofs in the degree `n` alone; the points of
the multiples of `n` have the same middle factor. -/
theorem isScatteringSeries_agreement (g : (ex →₀ ℕ) → RatFunc ℚ) :
    IsScatteringSeries B Λ g ↔ QuantumCluster.IsScatteringSeries (toSeries B Λ g) := by
  have hpoint (n : ex →₀ ℕ) :
      point B Λ (seriesExponent B n) = QuantumCluster.pairPoint B Λ n := rfl
  refine and_congr_right fun _ => ⟨fun h n hn => ?_, fun h n hn => ?_⟩
  · obtain ⟨a, b, c, h1, h2⟩ := h n hn
    rw [isFactorizationAt_agreement, hpoint] at h1
    refine ⟨_, _, _, h1, fun m => ?_⟩
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [zero_smul, QuantumCluster.coeff_zero_seriesLog, QuantumCluster.coeff_zero_incomingLog]
    obtain ⟨a', b', c', h3, h4⟩ := h (m • n) (smul_ne_zero hm.ne' hn)
    rw [isFactorizationAt_agreement, hpoint] at h3
    have h5 := (h1.congr (QuantumCluster.sign_pairPoint_smul n hm)).unique h3
    rw [h5.2.1, ← seriesLog_agreement, ← incomingLog_agreement]
    exact h4
  · obtain ⟨a, b, c, h1, h2⟩ := h n hn
    obtain ⟨a, rfl⟩ := (toSeries B Λ).surjective a
    obtain ⟨b, rfl⟩ := (toSeries B Λ).surjective b
    obtain ⟨c, rfl⟩ := (toSeries B Λ).surjective c
    refine ⟨a, b, c, (isFactorizationAt_agreement B Λ _ g a b c).2 h1, ?_⟩
    have h3 := h2 1
    rwa [one_smul, ← seriesLog_agreement, ← incomingLog_agreement] at h3

end Published3.Links.ScatteringSeries

end
