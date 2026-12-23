/-
The angle between a flat band and the twisted one.
-/
import Canon.Lemmas.Skein.CoverTwist
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.TwistClass.Direction
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# The angle between a flat band and the twisted one

A band runs through a coordinate ball as the flat strip, and a second band arises when the flat
strip is replaced by the twisted one.  Both are read in new parameters `Φ`, whose centre line
crosses the window along the axis of the strip.

## Main results

* `Skein.StripSurgery.IsWide.exists_angle`: the second band makes one turn about the centre line
  relative to the first.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripSurgery

/-- Outside the interval from `-1` to `1` the twisted strip has turned by full turns. -/
theorem cos_sin_twistAngle {t : ℝ} (ht : 1 ≤ |t|) :
    Real.cos (twistAngle t) = 1 ∧ Real.sin (twistAngle t) = 0 := by
  rcases le_abs'.1 ht with h | h
  · simp [twistAngle_of_le h]
  · simp [twistAngle_of_ge h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {m : ℕ} {c : Fin m → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin m} {t₀ l e : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {K : ℤ}

/-- **The two bands in the window.**  Where the parameters `Φ` are in the window, the flat band and
the twisted one are read in a coordinate ball through one smooth map `R`. -/
theorem IsWide.exists_reading (hw : IsWide I o c φ i₀ t₀ l e) (hΦ : IsAnnulusReparam Φ) {s : ℝ}
    (hs : |coord t₀ l (Φ (s / (2 * Real.pi), 0)).1| < 3) :
    ∃ R : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ R ∧
      R (s, 0) = (coord t₀ l (Φ (s / (2 * Real.pi), 0)).1, e * (Φ (s / (2 * Real.pi), 0)).2) ∧
      (∀ v : ℝ × ℝ, fderiv ℝ R (s, 0) v =
        ((fderiv ℝ Φ (s / (2 * Real.pi), 0) (v.1 / (2 * Real.pi), v.2)).1 / l,
          e * (fderiv ℝ Φ (s / (2 * Real.pi), 0) (v.1 / (2 * Real.pi), v.2)).2)) ∧
      ∀ᶠ q in 𝓝 (s, 0), c i₀ (Φ (q.1 / (2 * Real.pi), q.2)) = φ (flatStrip (R q)) ∧
        StripSurgery.strip c φ i₀ t₀ l e twistedStrip i₀ (Φ (q.1 / (2 * Real.pi), q.2)) =
          φ (twistedStrip (R q)) := by
  set B : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 / (2 * Real.pi), q.2) with hB
  set x := (Φ (s / (2 * Real.pi), 0)).1 with hx
  have hBc : ContDiff ℝ ∞ B := (contDiff_fst.div_const _).prodMk contDiff_snd
  have hΦB : ContDiff ℝ ∞ fun q => Φ (B q) := hΦ.contDiff.comp hBc
  refine ⟨fun q => (((Φ (B q)).1 - t₀ - round (x - t₀)) / l, e * (Φ (B q)).2),
    ((((contDiff_fst.comp hΦB).sub contDiff_const).sub contDiff_const).div_const l).prodMk
      (contDiff_const.mul (contDiff_snd.comp hΦB)), rfl, fun v => ?_, ?_⟩
  · have h1 : HasFDerivAt B (((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
      (hasFDerivAt_fst.mul_const (2 * Real.pi)⁻¹).prodMk hasFDerivAt_snd
    have h2 := (hΦ.contDiff.differentiable (by simp) (B (s, 0))).hasFDerivAt.comp (s, 0) h1
    have h3 := (((h2.fst.sub_const t₀).sub_const (round (x - t₀) : ℝ)).mul_const l⁻¹).prodMk
      (h2.snd.const_mul e)
    have h4 : (v.1 / (2 * Real.pi), v.2) = ((2 * Real.pi)⁻¹ * v.1, v.2) := by
      rw [div_eq_inv_mul]
    rw [h4, div_eq_inv_mul]
    exact congrArg (· v) h3.fderiv
  · have hcc : Continuous fun q => |coord t₀ l (Φ (B q)).1| :=
      (continuous_abs_coord t₀).comp (continuous_fst.comp hΦB.continuous)
    have h1 := ((continuous_fst.comp hΦB.continuous).continuousAt (x := (s, 0))).eventually
      (eventually_coord_eq hw (τ₀ := x) hs.le)
    filter_upwards [h1, hcc.continuousAt.eventually_lt_const hs,
      (continuous_abs.comp continuous_snd).continuousAt.eventually_lt_const
        (show |((s, 0) : ℝ × ℝ).2| < 1 by simp)] with q hq hq1 hq2
    have h2 := hΦ.abs_snd_le (q.1 / (2 * Real.pi)) q.2 hq2.le
    rw [← show coord t₀ l (Φ (B q)).1 = ((Φ (B q)).1 - t₀ - round (x - t₀)) / l from hq]
    exact ⟨hw.apply_eq hq1.le h2,
      strip_eq_of_le hw (isStripOn_twistedStrip Fin.elim0).flat hq1.le h2⟩

/-- **The angle between the flat band and the twisted one.**  Read in the parameters `Φ`, the band
`g'` with the twisted strip makes one turn about the centre line relative to the band `g` with the
flat strip; outside the window the two have the same differential. -/
theorem IsWide.exists_angle (hw : IsWide I o c φ i₀ t₀ l e) (hl : 0 < l)
    (hΦ : IsAnnulusReparam Φ) (hK : K = 1 ∨ K = -1)
    (hΦK : ∀ s t, Φ (s + 1, t) = Φ (s, t) + ((K : ℝ), 0))
    (hcross : ∀ s, |coord t₀ l (Φ (s, 0)).1| < 1 → (Φ (s, 0)).2 = 0 ∧
      (fderiv ℝ Φ (s, 0) (1, 0)).2 = 0 ∧ 0 < K * (fderiv ℝ Φ (s, 0) (1, 0)).1)
    {g g' : ℝ × ℝ → M} (hg : ∀ s t, |t| ≤ 1 → g (s, t) = c i₀ (Φ (s / (2 * Real.pi), t)))
    (hg' : ∀ s t, |t| ≤ 1 →
      g' (s, t) = StripSurgery.strip c φ i₀ t₀ l e twistedStrip i₀ (Φ (s / (2 * Real.pi), t))) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ s, θ (s + 2 * Real.pi) = θ s + 2 * Real.pi) ∧
      ∀ s, (∃ N, IsThickeningAt o g N s ∧ ∃ a r : ℝ, 0 < r ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I g' (s, 0) ((0, 1) : ℝ × ℝ) : E) = mfderiv (𝓡 3) I N !₂[s, 0, 0]
            (!₂[a, r * Real.cos (θ s), r * Real.sin (θ s)] : EuclideanSpace ℝ (Fin 3))) ∨
        (∃ j : ℤ, θ s = 2 * Real.pi * j) ∧
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I g' (s, 0) : ℝ × ℝ →L[ℝ] E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) := by
  have hK2 : (K : ℝ) * K = 1 := by rcases hK with rfl | rfl <;> norm_num
  have hl4 : l ≤ 1 / 4 := by linarith [(le_abs_self l).trans_lt hw.abs_c_lt]
  refine ⟨fun s => K * (2 * Real.pi * twistStair l ((Φ (s / (2 * Real.pi), 0)).1 - t₀)), ?_,
    fun s => ?_, fun s => ?_⟩
  · have := hΦ.contDiff.continuous
    have := (contDiff_twistStair hl hl4).continuous
    fun_prop
  · have e1 : (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := by
      field_simp
    have e2 : (Φ (s / (2 * Real.pi) + 1, 0)).1 - t₀ = (Φ (s / (2 * Real.pi), 0)).1 - t₀ + K := by
      rw [hΦK, Prod.fst_add]
      ring
    simp only [e1, e2, twistStair_add_int]
    linear_combination 2 * Real.pi * hK2
  beta_reduce
  set x := (Φ (s / (2 * Real.pi), 0)).1 with hx
  have hstrip : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| ≤ 1 :=
    ((continuous_abs.comp continuous_snd).continuousAt.eventually_lt_const
      (show |((s, 0) : ℝ × ℝ).2| < 1 by simp)).mono fun q hq => le_of_lt hq
  by_cases h1 : |coord t₀ l x| < 1
  -- in the window
  · left
    obtain ⟨R, hR, hR0, hRd, hev⟩ := hw.exists_reading hΦ (s := s) (h1.trans (by norm_num))
    obtain ⟨hy, hy', hx'⟩ := hcross _ h1
    set L := fderiv ℝ Φ (s / (2 * Real.pi), 0) with hL
    have hL1 : L (1 / (2 * Real.pi), 0) = (2 * Real.pi)⁻¹ • L (1, 0) := by
      rw [← map_smul]
      simp
    have hR1 : fderiv ℝ R (s, 0) (1, 0) = ((2 * Real.pi)⁻¹ * (L (1, 0)).1 / l, 0) := by
      rw [hRd]
      dsimp only
      rw [hL1]
      simp [hy']
    have hR2 : (fderiv ℝ R (s, 0) (0, 1)).2 = e * (L (0, 1)).2 := by
      rw [hRd]
      simp
    have hst : 2 * Real.pi * twistStair l (x - t₀) =
        twistAngle (coord t₀ l x) + round (x - t₀) * (2 * Real.pi) := by
      unfold twistStair twistAngle coord
      ring
    refine exists_isThickeningAt_of_angleStrip hw.isOrientedBall contDiff_twistAngle hR
      (by simp [hR0, hy]) (by rw [hR1]) (κ := K) ?_ ?_
      (hev.mp (hstrip.mono fun q h2 h3 => (hg _ _ h2).trans h3.1))
      (hev.mp (hstrip.mono fun q h2 h3 => (hg' _ _ h2).trans h3.2)) ?_ ?_
    · rw [hR1, show (K : ℝ) * ((2 * Real.pi)⁻¹ * (L (1, 0)).1 / l) =
        K * (L (1, 0)).1 * ((2 * Real.pi)⁻¹ / l) by ring]
      positivity
    · rw [hR2]
      refine mul_ne_zero (fun he => by simpa [he] using hw.abs_e) fun h2 => ?_
      have h3 : (L (1, 0)).1 ≠ 0 := fun h3 => by simp [h3] at hx'
      have h4 : L (0, 1) = L (((L (0, 1)).1 / (L (1, 0)).1) • ((1, 0) : ℝ × ℝ)) := by
        rw [map_smul]
        ext
        · simp [div_mul_cancel₀ _ h3]
        · simp [h2, hy']
      simpa using congrArg Prod.snd (hΦ.injective_fderiv _ 0 (by simp) h4)
    · rw [hst, hR0]
      rcases hK with rfl | rfl
      · rw [Int.cast_one, one_mul, Real.cos_add_int_mul_two_pi]
      · rw [Int.cast_neg, Int.cast_one, neg_one_mul, Real.cos_neg, Real.cos_add_int_mul_two_pi]
    · rw [hst, hR0]
      rcases hK with rfl | rfl
      · rw [Int.cast_one, one_mul, one_mul, Real.sin_add_int_mul_two_pi]
      · rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul, Real.sin_neg, neg_neg,
          Real.sin_add_int_mul_two_pi]
  -- outside the window
  · right
    obtain ⟨j, hj⟩ := twistStair_of_one_le (not_lt.1 h1)
    refine ⟨⟨K * j, ?_⟩, ?_⟩
    · rw [hj]
      push_cast
      ring
    by_cases h3 : |coord t₀ l x| < 3
    · obtain ⟨R, hR, hR0, -, hev⟩ := hw.exists_reading hΦ h3
      have h4 : 1 ≤ |(R (s, 0)).1| := by
        rw [hR0]
        exact not_lt.1 h1
      exact mfderiv_eq_of_angleStrip hw.isOrientedBall contDiff_twistAngle
        (hR.differentiable (by simp) _) (deriv_twistAngle h4) (cos_sin_twistAngle h4).1
        (cos_sin_twistAngle h4).2 (hev.mp (hstrip.mono fun q h2 h3 => (hg _ _ h2).trans h3.1))
        (hev.mp (hstrip.mono fun q h2 h3 => (hg' _ _ h2).trans h3.2))
    · have hc : Continuous fun q : ℝ × ℝ => |coord t₀ l (Φ (q.1 / (2 * Real.pi), q.2)).1| :=
        (continuous_abs_coord t₀).comp (continuous_fst.comp (hΦ.contDiff.continuous.comp
          (by fun_prop)))
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [hstrip, hc.continuousAt.eventually_const_lt (u := 2)
        (lt_of_lt_of_le (by norm_num) (not_lt.1 h3))] with q hq hq'
      have h5 := strip_eq_of_gt hw (isStripOn_twistedStrip Fin.elim0).flat hq'
        (Φ (q.1 / (2 * Real.pi), q.2)).2
      rw [clamp_of_abs_le ((hΦ.abs_snd_le _ _ hq).trans (by norm_num))] at h5
      exact (hg' _ _ hq).trans (h5.trans (hg _ _ hq).symm)

end Skein.StripSurgery
