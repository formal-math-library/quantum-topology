/-
Integrals over boxes of configurations, bounded through one coordinate.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.ScreenDensity
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Bounds through one coordinate

An integral over a box of configurations is bounded by the integrals along one coordinate.

## Main results

* `Manifold3.KKT.setLIntegral_box_le`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ}

/-- The configurations from their coordinates. -/
def fromCoords (m : ℕ) : (Fin m × Fin 3 → ℝ) ≃L[ℝ] (Fin m → R3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q v => WithLp.toLp 2 fun i => q (v, i)
      invFun := fun w c => w c.1 c.2
      map_add' := fun q q' => by ext v i; simp
      map_smul' := fun s q => by ext v i; simp
      left_inv := fun q => rfl
      right_inv := fun w => rfl }

theorem fromCoords_apply (q : Fin m × Fin 3 → ℝ) (v : Fin m) (i : Fin 3) :
    fromCoords m q v i = q (v, i) :=
  rfl

/-- The box of radius `R`. -/
def coordBox (m : ℕ) (R : ℝ) : Set (Fin m → R3) :=
  {w | ∀ v i, |w v i| ≤ R}

theorem preimage_coordBox (R : ℝ) :
    fromCoords m ⁻¹' coordBox m R = univ.pi fun _ => Icc (-R) R := by
  ext q
  simp only [mem_preimage, coordBox, mem_ofPred_eq, fromCoords_apply, mem_univ_pi, mem_Icc,
    abs_le, Prod.forall]

theorem isCompact_coordBox (R : ℝ) : IsCompact (coordBox m R) := by
  have h : coordBox m R = fromCoords m '' univ.pi fun _ => Icc (-R) R := by
    rw [← preimage_coordBox, image_preimage_eq _ (fromCoords m).surjective]
  exact h ▸ (isCompact_univ_pi fun _ => isCompact_Icc).image (fromCoords m).continuous

theorem measurableSet_coordBox (R : ℝ) : MeasurableSet (coordBox m R) :=
  (isCompact_coordBox R).isClosed.measurableSet

/-- The vector moving one coordinate to a value. -/
theorem fromCoords_update (q : Fin m × Fin 3 → ℝ) (c : Fin m × Fin 3) (r : ℝ) :
    fromCoords m (Function.update q c r) = fromCoords m q + (r - q c) • screenVector c := by
  ext v i
  rw [fromCoords_apply]
  rcases eq_or_ne (v, i) c with h | h
  · subst h
    simp [fromCoords_apply, screenVector]
  · rw [Function.update_of_ne h]
    rcases eq_or_ne v c.1 with hv | hv
    · have hi : i ≠ c.2 := fun e => h (Prod.ext hv e)
      subst hv
      simp [fromCoords_apply, screenVector, hi]
    · simp [fromCoords_apply, screenVector, hv]

/-- **An integral over a box through one coordinate.** If the integral along one coordinate is at
most a function independent of it, the integral is at most that of this function divided by the
length of the side. -/
theorem setLIntegral_box_le {R : ℝ} (hR : 0 < R) (c : Fin m × Fin 3)
    {g K : (Fin m → R3) → ℝ≥0∞} (hg : Measurable g) (hK : Measurable K)
    (hKc : ∀ (w : Fin m → R3) (r : ℝ), K (w + r • screenVector c) = K w)
    (hsec : ∀ w ∈ coordBox m R,
      ∫⁻ r in Icc (-R) R, g (w + (r - w c.1 c.2) • screenVector c) ≤ K w) :
    ∫⁻ w in coordBox m R, g w ≤ (ENNReal.ofReal (2 * R))⁻¹ * ∫⁻ w in coordBox m R, K w := by
  classical
  have hΓ : Measurable (fromCoords m) := (fromCoords m).continuous.measurable
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0, (volume : Measure (Fin m → R3)) =
      κ • Measure.map (fromCoords m) volume := by
    have := (fromCoords m).isAddHaarMeasure_map (μ := (volume : Measure (Fin m × Fin 3 → ℝ)))
    exact ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hkey : ∀ f : (Fin m → R3) → ℝ≥0∞, Measurable f → ∫⁻ w in coordBox m R, f w =
      κ * ∫⁻ q, f (fromCoords m q) ∂Measure.pi fun _ : Fin m × Fin 3 =>
        volume.restrict (Icc (-R) R) := fun f hf => by
    rw [← Measure.restrict_pi_pi, ← preimage_coordBox (m := m), ← volume_pi,
      ← setLIntegral_map (measurableSet_coordBox R) hf hΓ]
    conv_lhs => rw [hκ, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  rw [hkey g hg, hkey K hK, mul_left_comm]
  gcongr
  rw [← lintegral_const_mul _ (show Measurable fun q => K (fromCoords m q) from hK.comp hΓ)]
  have hvol : (volume.restrict (Icc (-R) R)) univ = ENNReal.ofReal (2 * R) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    congr 1
    ring
  set μ : Fin m × Fin 3 → Measure ℝ := fun _ => volume.restrict (Icc (-R) R)
  set Q : Set (Fin m × Fin 3 → ℝ) := univ.pi fun _ => Icc (-R) R
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hae : ∀ᵐ q ∂Measure.pi μ, q ∈ Q := by
    rw [show μ = fun _ => volume.restrict (Icc (-R) R) from rfl, ← Measure.restrict_pi_pi]
    exact ae_restrict_mem hQ
  calc ∫⁻ q, g (fromCoords m q) ∂Measure.pi μ
      = ∫⁻ q, Q.indicator (fun q => g (fromCoords m q)) q ∂Measure.pi μ :=
        lintegral_congr_ae (hae.mono fun q hq =>
          (indicator_of_mem hq (fun q => g (fromCoords m q))).symm)
    _ ≤ ∫⁻ q, (ENNReal.ofReal (2 * R))⁻¹ * K (fromCoords m q) ∂Measure.pi μ := by
        refine lintegral_le_of_lmarginal_le {c} ((hg.comp hΓ).indicator hQ)
          ((hK.comp hΓ).const_mul _) fun q => ?_
        rw [lmarginal_singleton, lmarginal_singleton]
        have hconst : ∀ r, K (fromCoords m (Function.update q c r)) = K (fromCoords m q) :=
          fun r => by rw [fromCoords_update, hKc]
        simp only [hconst, lintegral_const]
        rw [show μ c = volume.restrict (Icc (-R) R) from rfl, hvol, mul_right_comm,
          ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
        by_cases hq : ∀ b, b ≠ c → q b ∈ Icc (-R) R
        · have hw : fromCoords m (Function.update q c 0) ∈ coordBox m R := by
            rw [← mem_preimage, preimage_coordBox]
            intro b _
            rcases eq_or_ne b c with rfl | hb
            · simp [hR.le]
            · rw [Function.update_of_ne hb]
              exact hq b hb
          refine le_trans (le_trans (lintegral_mono fun r => indicator_le_self _ _ _) (le_of_eq ?_))
            ((hsec _ hw).trans_eq ((hconst 0)))
          refine lintegral_congr fun r => congrArg g ?_
          rw [fromCoords_update, fromCoords_update,
            show (fromCoords m q + (0 - q c) • screenVector c) c.1 c.2 = 0 by
              simp [screenVector, fromCoords_apply]]
          module
        · refine le_of_eq_of_le ?_ zero_le
          refine (lintegral_congr fun r => indicator_of_notMem (fun hm => hq fun b hb => ?_) _).trans
            lintegral_zero
          have := hm b trivial
          rwa [Function.update_of_ne hb] at this

end Manifold3.KKT

end
