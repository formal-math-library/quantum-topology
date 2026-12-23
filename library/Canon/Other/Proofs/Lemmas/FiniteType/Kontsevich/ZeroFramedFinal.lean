import Canon.Other.Proofs.FiniteType.Kontsevich.Final
import Canon.Other.Proofs.FiniteType.Kontsevich.ZeroFramed
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle

/-!
# The final integral of zero-framed knots is the deframed final integral

The deframing embedding respects connected sum, and the integral of the hump is invertible, so
the two divisions agree.

## Main results

* `Canon.Knot.isZeroFramedFinalKontsevichIntegral_iff`
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

/-- The zero-framed final integral is, in each order, the deframed final integral. -/
theorem Knot.isZeroFramedFinalKontsevichIntegral_iff {K : Knot} {J : CircleChordSeries ℂ} :
    K.IsZeroFramedFinalKontsevichIntegral J ↔ ∃ I, K.IsFinalKontsevichIntegral I ∧
      ∀ n, CircleChordSeries.component ℂ n J =
        ChordSpace.deframe (UnframedCircleSeries.component ℂ n I) := by
  have pow : ∀ (x : UnframedCircleSeries ℂ) (k : ℕ), (x ^ k).deframe = x.deframe ^ k := by
    intro x k
    cases k with
    | zero => rw [pow_zero, pow_zero, UnframedCircleSeries.deframe_one]
    | succ k => exact x.deframe_pow k.succ_pos
  constructor
  · rintro ⟨Z, H, hZ, hH, e⟩
    obtain ⟨u, hu⟩ := isUnit_mk_of_isKontsevichIntegral hH
    set k := K.numCriticalPoints / 2
    have hI : UnframedCircleSeries.mk Z * (↑u⁻¹ : UnframedCircleSeries ℂ) ^ k *
        UnframedCircleSeries.mk H ^ k = UnframedCircleSeries.mk Z := by
      rw [mul_assoc, ← mul_pow, ← hu, Units.inv_mul, one_pow, mul_one]
    refine ⟨_, ⟨Z, H, hZ, hH, hI⟩, fun n => ?_⟩
    have hd := congrArg UnframedCircleSeries.deframe hI
    rw [UnframedCircleSeries.deframe_mul, pow (UnframedCircleSeries.mk H), ← e] at hd
    have hunit : IsUnit (UnframedCircleSeries.mk H).deframe :=
      IsUnit.of_mul_eq_one (↑u⁻¹ : UnframedCircleSeries ℂ).deframe (by
        rw [← UnframedCircleSeries.deframe_mul, ← hu, Units.mul_inv,
          UnframedCircleSeries.deframe_one])
    rw [← (hunit.pow k).mul_left_inj.1 hd, UnframedCircleSeries.deframe,
      CircleChordSeries.component_mk]
  · rintro ⟨I, ⟨Z, H, hZ, hH, e⟩, hJ⟩
    refine ⟨Z, H, hZ, hH, ?_⟩
    rw [show J = I.deframe from CircleChordSeries.ext fun n => by
        rw [hJ n, UnframedCircleSeries.deframe, CircleChordSeries.component_mk],
      ← pow, ← UnframedCircleSeries.deframe_mul, e]

end Canon
