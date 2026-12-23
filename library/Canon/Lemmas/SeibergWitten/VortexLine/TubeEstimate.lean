/-
The linear estimate in a tube about a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Massive
import Canon.Lemmas.SeibergWitten.VortexLine.TubeBump
import Canon.Lemmas.SeibergWitten.VortexLine.TubeHessian

/-!
# The linear estimate in a tube about a closed orbit

Near a vortex along a closed orbit the extended Hessian is bounded below on the fields that are
orthogonal to the zero modes of the vortex, and the zero modes are variables of their own.

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_le_sliceOperator`: the estimate.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.LargeField
open FarTopology.InstantonClosed (FrameFields contMDiff_systemApply jetNorm jetNorm_nonneg
  jetNorm_succ_le_of_diracType meanNorm meanNorm_le_mul meanNorm_sq systemApply)
open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ} {q α : ℂ → ℂ}

/-- The extended Hessian is local. -/
theorem sliceOperator_eq_zero (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) {V : FrameFields he SpinorPair} {y : Y}
    (hy : V =ᶠ[𝓝 y] 0) : sliceOperator hn isSmoothMap_zero hw V y = 0 := by
  rw [coe_sliceOperator_zero, systemApply, hy.eq_of_nhds, Pi.zero_apply, map_zero, add_zero]
  exact Finset.sum_eq_zero fun k _ => by
    rw [frameDeriv_eq_zero_of_notMem_tsupport e k (notMem_tsupport_iff_eventuallyEq.2 hy),
      map_zero]

variable [T2Space Y]

/-- In the tube the extended Hessian is near the linear part of the equations at the vortex. -/
theorem LinearTube.IsAdapted.norm_sub_sq_le {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (hκ : 0 < κ) {ρ : ℝ} (hρ : 0 < ρ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {R B ε : ℝ} (hR : R / ρ < T.radius)
    (hB : ∀ t, |T.rotation t| ≤ B ∧ ‖T.shear t‖ ≤ B) {w : MonopoleFloer.Field Y}
    (hw : IsSmoothField w) {V : FrameFields he SpinorPair}
    (hwv : ∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ → ‖extendedSection (0, w) (T p) -
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2‖ ≤ ε * ρ)
    (hV : ∀ y ∉ T.image (R / ρ), V y = 0) (f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (t : ℝ)
    (z : ℂ) : ‖I • deriv (fun s => firstPart (T.pull V (s, z / ρ))) t +
        (ρ : ℂ) • adjointLinearised κ q α (fun z => secondPart (T.pull V (t, z / ρ))) z +
        (ρ : ℂ) • f t z - firstPart (T.pull (sliceOperator hn isSmoothMap_zero hw V) (t, z / ρ) +
          T.firstField ρ f (t, z / ρ))‖ ^ 2 +
      ‖(ρ : ℂ) • linearised κ q α (fun z => firstPart (T.pull V (t, z / ρ))) z -
        I • deriv (fun s => secondPart (T.pull V (s, z / ρ))) t - secondPart (T.pull
          (sliceOperator hn isSmoothMap_zero hw V) (t, z / ρ) + T.firstField ρ f (t, z / ρ))‖ ^ 2 ≤
      (24 * B ^ 2 * (1 + R) ^ 2 + 16 * ε ^ 2 * ρ ^ 2) *
          (planeEnergy q (fun z => firstPart (T.pull V (t, z / ρ))) z +
            planeEnergy q (fun z => secondPart (T.pull V (t, z / ρ))) z) +
        3 * (1 - T.cutoff (z / ρ)) ^ 2 * ‖(ρ : ℂ) • f t z‖ ^ 2 := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hzρ : ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := by rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have hmode : ∀ A B : EuclideanSpace ℂ (Fin 2), pairValue A B + T.firstField ρ f (t, z / ρ) =
      pairValue (A + (T.cutoff (z / ρ) : ℂ) • (ρ : ℂ) • f t z) B := fun A B => by
    have h := pairValue_add_smul A B ((T.cutoff (z / ρ) : ℂ) • (ρ : ℂ) • f t z) 0 1
    rw [LinearTube.firstField_apply, mul_div_cancel₀ _ hρ0, ← one_smul ℝ (pairValue _ 0), h]
    simp
  rcases le_or_gt ‖z‖ R with hz | hz
  · have hz' : ‖z / (ρ : ℂ)‖ < T.radius := by
      rw [hzρ]
      exact (div_le_div_of_nonneg_right hz hρ.le).trans_lt hR
    have hs2 : (0 : ℝ) < ρ * √(2 * κ) := by positivity
    set D : ℝ × ℂ → SpinorPair := fun p => (ρ * √(2 * κ))⁻¹ • (extendedSection (0, w) (T p) -
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2) with hD
    have hLt := hT.sliceOperator_eq (κ := κ) (q := q) (α := α) hρ hn hw
      (x := fun t z => firstPart (D (t, z / ρ))) (y := fun t z => secondPart (D (t, z / ρ)))
      (V := V) (x' := fun t z => firstPart (T.pull V (t, z / ρ)))
      (y' := fun t z => secondPart (T.pull V (t, z / ρ))) (p := (t, z / ρ))
      (fun p hp => by
        rw [mul_div_cancel_left₀ _ hρ0, pairValue_parts, hD, smul_inv_smul₀ hs2.ne']
        abel)
      (fun p hp => by
        rw [mul_div_cancel_left₀ _ hρ0, pairValue_parts, T.pull_apply hp]) hz'
    simp only [mul_div_cancel₀ _ hρ0] at hLt
    rw [T.pull_apply hz', hLt, hmode, firstPart_pairValue, secondPart_pairValue]
    have hxy : (‖firstPart (D (t, z / ρ))‖ ^ 2 + ‖secondPart (D (t, z / ρ))‖ ^ 2) *
        (‖firstPart (T.pull V (t, z / ρ))‖ ^ 2 + ‖secondPart (T.pull V (t, z / ρ))‖ ^ 2) ≤
        ε ^ 2 / (2 * κ) * (‖firstPart (T.pull V (t, z / ρ))‖ ^ 2 +
          ‖secondPart (T.pull V (t, z / ρ))‖ ^ 2) := by
      rw [norm_parts_sq, norm_parts_sq]
      rcases lt_or_ge ‖z‖ R with h | h
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h2 := hwv (t, z / ρ) (by
          rw [hzρ]
          exact div_lt_div_of_pos_right h hρ)
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        rw [hD, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hs2.le, inv_pow, mul_pow,
          Real.sq_sqrt (by positivity), inv_mul_le_iff₀ (by positivity)]
        refine h3.trans (le_of_eq ?_)
        field_simp
      · rw [T.pull_eq_zero hR.le hV (by rw [hzρ]; exact div_le_div_of_nonneg_right h hρ.le)]
        simp
    refine (norm_sub_operator_sq_le hκ.le (by positivity) (hB t).1 (hB t).2 hz
      (x := fun t z => firstPart (D (t, z / ρ))) (y := fun t z => secondPart (D (t, z / ρ)))
      (x' := fun t z => firstPart (T.pull V (t, z / ρ)))
      (y' := fun t z => secondPart (T.pull V (t, z / ρ))) hxy ((ρ : ℂ) • f t z)).trans_eq ?_
    rw [mul_comm (‖(ρ : ℂ) • f t z‖ ^ 2)]
    congr 3
    field_simp
    ring
  · have e0 : ∀ t, T.pull V (t, z / ρ) = 0 := fun t =>
      T.pull_eq_zero hR.le hV (by rw [hzρ]; exact div_le_div_of_nonneg_right hz.le hρ.le)
    have e1 : (fun z => T.pull V (t, z / ρ)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with z' hz'
      refine T.pull_eq_zero hR.le hV ?_
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
      exact div_le_div_of_nonneg_right (le_of_lt hz') hρ.le
    have e2 : T.pull (sliceOperator hn isSmoothMap_zero hw V) (t, z / ρ) = 0 := by
      by_cases h : ‖z / (ρ : ℂ)‖ < T.radius
      · rw [T.pull_apply h]
        refine sliceOperator_eq_zero hn hw (T.eventuallyEq_zero hR hV fun ⟨p, hp, hp'⟩ => ?_)
        have h2 := ((T.eq_iff p (t, z / ρ) (lt_of_le_of_lt hp hR) h).1 hp').1
        have h3 : ‖z / (ρ : ℂ)‖ ≤ R / ρ := le_of_eq_of_le (congrArg norm h2.symm) hp
        rw [hzρ] at h3
        exact hz.not_ge ((div_le_div_iff_of_pos_right hρ).1 h3)
      · exact T.pull_of_not_lt h
    have e4 := hmode 0 0
    rw [pairValue_zero, zero_add, zero_add] at e4
    have e5 : (fun z => firstPart (T.pull V (t, z / ρ))) =ᶠ[𝓝 z] 0 :=
      e1.mono fun w hw => (congrArg firstPart hw).trans firstPart_zero
    have e6 : (fun z => secondPart (T.pull V (t, z / ρ))) =ᶠ[𝓝 z] 0 :=
      e1.mono fun w hw => (congrArg secondPart hw).trans secondPart_zero
    have e7 : (ρ : ℂ) • f t z - (T.cutoff (z / ρ) : ℂ) • (ρ : ℂ) • f t z =
        ((1 - T.cutoff (z / ρ) : ℝ) : ℂ) • (ρ : ℂ) • f t z := by
      rw [ofReal_sub, ofReal_one, sub_smul, one_smul]
    simp only [e0, e2, e4, firstPart_zero, secondPart_zero, firstPart_pairValue,
      secondPart_pairValue, (linearised_of_eventuallyEq_zero e5).1,
      (linearised_of_eventuallyEq_zero e6).2, deriv_const, planeEnergy_of_eventuallyEq_zero e5,
      planeEnergy_of_eventuallyEq_zero e6, smul_zero, zero_add, add_zero, sub_zero, mul_zero]
    rw [e7, norm_smul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_zero]
    have e8 : 0 ≤ (1 - T.cutoff (z / ρ)) ^ 2 * ‖(ρ : ℂ) • f t z‖ ^ 2 := by positivity
    linarith

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The linear estimate in a tube for the field and the zero modes, without derivatives. -/
theorem LinearTube.IsAdapted.exists_le_mean {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (h : IsVortex κ q α) (hκ : 0 < κ) (hO : Filter.Tendsto (outerPart κ q α) Filter.atTop (𝓝 0))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ R, ∀ᶠ ρ in Filter.atTop, ∀ (w : MonopoleFloer.Field Y)
      (hw : IsSmoothField w) (V : FrameFields he SpinorPair) (f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2))
      (P : ℝ → ℝ), (∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ → ‖extendedSection (0, w) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2‖ ≤ ε * ρ) →
      (∀ y ∉ T.image (R / ρ), V y = 0) → IsModePath κ q α f → (∀ t, f (t + T.period) = f t) →
      Continuous P → (∀ t, 0 ≤ P t) → (∀ t, ∀ e ∈ zeroModes κ q α,
        ρ ^ 4 * ‖∫ z, inner ℂ (e (ρ * z)) (firstPart (T.pull V (t, z)))‖ ^ 2 +
          ρ ^ 2 * ‖∫ z, inner ℂ (e (ρ * z)) (deriv (fun s => firstPart (T.pull V (s, z))) t)‖ ^ 2 ≤
            P t * ∫ z, ‖e z‖ ^ 2) →
      c * (ρ ^ 2 * ‖V‖ ^ 2 + ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2) ≤
        meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw V y +
          T.extend (T.firstField ρ f) y) ^ 2 + ∫ t in 0..T.period, P t := by
  obtain ⟨c, hc, hA⟩ := exists_le_of_norm_sub_le h hκ
  obtain ⟨B, hB⟩ := T.exists_norm_le
  refine ⟨√(c / 32), c, by positivity, hc, fun R => ?_⟩
  have hev : ∀ᶠ ρ : ℝ in Filter.atTop, 0 < ρ ∧ R / ρ < T.radius ∧
      3 * outerPart κ q α (ρ * (T.radius / 3)) ≤ c ∧ 24 * B ^ 2 * (1 + R) ^ 2 ≤ c / 2 * ρ ^ 2 := by
    have h1 : Filter.Tendsto (fun ρ : ℝ => R / ρ) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have h2 : Filter.Tendsto (fun ρ : ℝ => c / 2 * ρ ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
    have h3 := (hO.comp (Filter.tendsto_id.atTop_mul_const
      (div_pos T.radius_pos three_pos))).const_mul 3
    rw [mul_zero] at h3
    filter_upwards [Filter.eventually_gt_atTop 0, h1.eventually (gt_mem_nhds T.radius_pos),
      h3.eventually (ge_mem_nhds hc), h2.eventually_ge_atTop _] with ρ a b c d
    exact ⟨a, b, c, d⟩
  filter_upwards [hev] with ρ ⟨hρ, hR, hk1, hBR⟩ w hw V f P hwv hV hf hfl hPc hP0 hP
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  set L := sliceOperator hn isSmoothMap_zero hw V with hL
  obtain ⟨d, hd1, hd2⟩ := exists_between hR
  have hLd : ∀ y ∉ T.image d, L y = 0 := fun y hy => sliceOperator_eq_zero hn hw
    (T.eventuallyEq_zero hR hV fun ⟨p, hp, h⟩ => hy ⟨p, (lt_of_le_of_lt hp hd1 : ‖p.2‖ < d), h⟩)
  have hX := T.contDiff_pull V.contMDiff hR hV
  have hA' := T.contDiff_pull L.contMDiff hd2 hLd
  have hMc := T.continuous_firstField (ρ := ρ) hf.continuous
  have hMl := T.firstField_add_period (ρ := ρ) hfl
  have hr : 2 * T.radius / 3 < T.radius := by linarith [T.radius_pos]
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.1, p.2 / ρ) : ℝ × ℂ) :=
    contDiff_fst.prodMk (contDiff_snd.div_const _)
  have h0 : ∀ t z, ρ * T.radius ≤ ‖z‖ → T.pull V (t, z / ρ) = 0 ∧
      T.pull L (t, z / ρ) + T.firstField ρ f (t, z / ρ) = 0 := fun t z hz => by
    have h1 : T.radius ≤ ‖z / (ρ : ℂ)‖ := by
      rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, le_div_iff₀ hρ, mul_comm]
    rw [T.pull_eq_zero hR.le hV (hR.le.trans h1), T.pull_eq_zero hd2.le hLd (hd2.le.trans h1),
      T.firstField_eq_zero (p := (t, z / ρ)) (by linarith [T.radius_pos]), add_zero]
    exact ⟨rfl, rfl⟩
  have hF := hf.const_smul ρ
  set k : ℝ → ℂ → ℝ := fun t z => 3 * (1 - T.cutoff (z / ρ)) ^ 2 * ‖(ρ : ℂ) • f t z‖ ^ 2
  have hk : ∀ t, Integrable (k t) ∧ ∫ z, k t z ≤ c * ∫ z, ‖(ρ : ℂ) • f t z‖ ^ 2 := fun t => by
    have h2 := integrable_norm_sq_of_mem_zeroModes (hF.mem_zeroModes t)
    have h3 : Continuous (k t) := (continuous_const.mul ((continuous_const.sub
      (T.contDiff_cutoff.continuous.comp (continuous_id.div_const (ρ : ℂ)))).pow 2)).mul
        ((hF.mem_zeroModes t).1.continuous.norm.pow 2)
    have h4 : ∀ z, k t z ≤ {z : ℂ | ρ * (T.radius / 3) ≤ ‖z‖}.indicator
        (fun z => 3 * ‖(ρ : ℂ) • f t z‖ ^ 2) z := fun z => by
      by_cases hz : z ∈ {z : ℂ | ρ * (T.radius / 3) ≤ ‖z‖}
      · rw [Set.indicator_of_mem hz]
        have h5 := T.cutoff_mem_Icc (z / ρ)
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_three
          (pow_le_one₀ (sub_nonneg.2 h5.2) (sub_le_self _ h5.1))) (sq_nonneg _)
      · have h5 : ‖z / (ρ : ℂ)‖ ≤ T.radius / 3 := by
          rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀' hρ]
          exact (not_le.1 hz).le
        rw [Set.indicator_of_notMem hz]
        simp [k, T.cutoff_eq_one h5]
    have h5 := (h2.const_mul 3).indicator (measurableSet_outside (ρ * (T.radius / 3)))
    have h6 : ∀ z, 0 ≤ k t z := fun z => by positivity
    refine ⟨h5.mono' h3.aestronglyMeasurable (ae_of_all _ fun z => ?_), ?_⟩
    · rw [Real.norm_of_nonneg (h6 z)]
      exact h4 z
    · refine (integral_mono_of_nonneg (ae_of_all _ h6) h5 (ae_of_all _ h4)).trans ?_
      rw [integral_indicator (measurableSet_outside _), integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (setIntegral_norm_sq_le (hF.mem_zeroModes t) _)
        zero_le_three).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk1 (integral_nonneg fun _ => sq_nonneg _)
  have he' : ∀ (e g : ℂ → EuclideanSpace ℂ (Fin 2)), ‖∫ z, inner ℂ (e z) (g (z / ρ))‖ ^ 2 =
      ρ ^ 4 * ‖∫ z, inner ℂ (e (ρ * z)) (g z)‖ ^ 2 := fun e g => by
    have h2 := integral_comp_div (fun z => inner ℂ (e (ρ * z)) (g z)) ρ
    simp only [mul_div_cancel₀ _ hρ0] at h2
    rw [h2, norm_smul, mul_pow, norm_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h1 := hA ρ T.period (ρ * T.radius) (fun t z => firstPart (T.pull V (t, z / ρ)))
    (fun t z => secondPart (T.pull V (t, z / ρ))) (fun t z => (ρ : ℂ) • f t z)
    (fun t z => firstPart (T.pull L (t, z / ρ) + T.firstField ρ f (t, z / ρ)))
    (fun t z => secondPart (T.pull L (t, z / ρ) + T.firstField ρ f (t, z / ρ)))
    (fun t => ρ ^ 2 * P t) k hρ T.period_pos (contDiff_firstPart.comp (hX.comp hσ))
    (contDiff_secondPart.comp (hX.comp hσ))
    (contDiff_firstPart.continuous.comp ((hA'.continuous.add hMc).comp hσ.continuous))
    (contDiff_secondPart.continuous.comp ((hA'.continuous.add hMc).comp hσ.continuous)) hF
    (fun t => by simp only [T.pull_add_period]) (fun t => by simp only [T.pull_add_period])
    (fun t z hz => ?_) (hPc.const_mul _) (fun t => mul_nonneg (sq_nonneg ρ) (hP0 t))
    (fun t e he => ?_) (fun t => (hk t).1) (fun t => (hk t).2) (fun t z => ?_)
  · have e1 := T.sq_mul_meanNorm_sq he V.contMDiff.continuous (fun y hy =>
      hV y fun ⟨p, hp, h⟩ => hy ⟨p, lt_trans hp hR, h⟩) ρ
    obtain ⟨hm, -⟩ := T.meanNorm_smul_firstField_sq_le he hf hfl hρ (R := 0) (a := fun _ => 1)
      continuous_const (fun _ => abs_one.le) fun z hz => by
        rw [zero_div] at hz
        exact absurd hz (norm_nonneg z).not_gt
    simp only [one_smul] at hm
    have e2 := T.sq_mul_meanNorm_sq he (f := fun y => L y + T.extend (T.firstField ρ f) y)
      (L.contMDiff.continuous.add hm) (fun y hy => by
          rw [hLd y fun ⟨p, hp, h⟩ => hy ⟨p, lt_trans hp hd2, h⟩, T.extend_eq_zero hy, add_zero]) ρ
    simp only [T.pull_add_extend hMl hr.le fun p hp => T.firstField_eq_zero hp] at e2
    have e3 : Continuous fun t => ∫ z, ‖T.pull V (t, z / ρ)‖ ^ 2 :=
      continuous_integral (F := fun p : ℝ × ℂ => ‖T.pull V (p.1, p.2 / ρ)‖ ^ 2)
        ((hX.continuous.comp hσ.continuous).norm.pow 2) (R := ρ * T.radius) fun t z hz => by
          simp [h0 t z hz]
    simp only [norm_parts_sq, norm_smul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
      integral_const_mul, ← mul_add] at h1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← e2, ← mul_add,
      intervalIntegral.integral_add (hf.continuous_integral.intervalIntegrable _ _)
        (e3.intervalIntegrable _ _), ← e1, ← FrameFields.norm_eq] at h1
    have h2 : 0 < ρ ^ 2 := by positivity
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h1) h2
    ring
  · obtain ⟨e1, e2⟩ := h0 t z hz
    simp only [e1, e2, firstPart_zero, secondPart_zero, and_self]
  · rw [he' e fun z => firstPart (T.pull V (t, z)),
      he' e fun z => deriv (fun s => firstPart (T.pull V (s, z))) t, mul_assoc]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hP t e he) (sq_nonneg ρ))
    ring
  · refine (hT.norm_sub_sq_le hκ hρ hn hR hB hw hwv hV f t z).trans (add_le_add
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg (planeEnergy_nonneg _ _) (planeEnergy_nonneg _ _)))
        le_rfl)
    rw [Real.sq_sqrt (by positivity)]
    linarith

/-- The vortex along the orbit is bounded. -/
theorem norm_vortexSection_sq_le {ρ ν B C R : ℝ} {μ z : ℂ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hq : ‖q (ρ * z)‖ ≤ C) (hα : ‖α (ρ * z)‖ ≤ 1) (hν : |ν| ≤ B) (hμ : ‖μ‖ ≤ B) (hz : ‖z‖ ≤ R / ρ) :
    ‖vortexSection κ q α ρ ν μ z‖ ^ 2 ≤ ρ ^ 2 * (C ^ 2 + 2 * κ) + (2 * B * C * R + B) ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg μ).trans hμ
  have hC : 0 ≤ C := (norm_nonneg _).trans hq
  have h1 : |(conj (ρ * q (ρ * z)) * flow ν μ z).re + ν / 2| ≤ 2 * B * C * R + B := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_re_le_norm _).trans ?_) ?_)
    · rw [norm_mul, RCLike.norm_conj, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hq hρ.le) (norm_flow_le hν hμ hz)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    · rw [abs_div, abs_two]
      linarith
  rw [vortexSection, norm_pairValue_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h2 : ‖(ρ : ℂ) * q (ρ * z)‖ ^ 2 ≤ ρ ^ 2 * C ^ 2 := by
    rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2) (sq_nonneg _)
  have h3 : ‖(ρ : ℂ) * √(2 * κ) * α (ρ * z)‖ ^ 2 ≤ ρ ^ 2 * (2 * κ) := by
    rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hα)
  have h4 : ‖I * (((conj (ρ * q (ρ * z)) * flow ν μ z).re + ν / 2 : ℝ) : ℂ)‖ ^ 2 ≤
      (2 * B * C * R + B) ^ 2 := by
    rw [norm_mul, norm_I, one_mul, norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  show ‖(ρ : ℂ) * q (ρ * z)‖ ^ 2 + ‖(ρ : ℂ) * √(2 * κ) * α (ρ * z)‖ ^ 2 +
    (‖I * (((conj (ρ * q (ρ * z)) * flow ν μ z).re + ν / 2 : ℝ) : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) ≤ _
  rw [norm_zero]
  linarith

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The term of order zero of the extended Hessian is bounded by the pair. -/
theorem norm_sliceTerm_le {w : MonopoleFloer.Field Y} {y : Y} (hd : ‖direction he u y‖ ≤ 1)
    (v : SpinorPair) : ‖sliceTerm u w he y v‖ ≤
      ‖sliceTerm u 0 he y v‖ + 4 * ‖extendedSection (0, w) y‖ * ‖v‖ := by
  have h1 : ‖imQ (direction he u y)‖ ≤ 2 := (norm_imQ_le _).trans (by linarith)
  have h2 : ‖massTerm (w.2 y * imQ (direction he u y)) v‖ ≤
      2 * ‖extendedSection (0, w) y‖ * ‖v‖ := by
    have h3 : ‖massTerm (w.2 y * imQ (direction he u y)) v‖ =
        ‖w.2 y * imQ (direction he u y)‖ * ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, norm_massTerm_sq]
    rw [h3, norm_mul]
    have h4 : ‖w.2 y‖ ≤ ‖extendedSection (0, w) y‖ := by
      simpa [extendedSection_apply] using WithLp.norm_snd_le _ (extendedSection (0, w) y)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith [norm_nonneg (w.2 y), norm_nonneg (imQ (direction he u y))]
  have h5 : ‖WithLp.toLp 2 ((0 : ℍ[ℝ]), (1 / 2 : ℝ) • (imQ (w.1 y) * v.snd *
      imQ (direction he u y)))‖ ≤ 2 * ‖extendedSection (0, w) y‖ * ‖v‖ := by
    have h6 : ‖(1 / 2 : ℝ) • imQ (w.1 y)‖ ≤ ‖extendedSection (0, w) y‖ := by
      have h7 := WithLp.norm_fst_le _ (extendedSection (0, w) y)
      simpa [extendedSection_apply] using h7
    rw [WithLp.norm_toLp_snd, ← smul_mul_assoc, ← smul_mul_assoc, norm_mul, norm_mul]
    have h7 := mul_le_mul h6 (WithLp.norm_snd_le _ v) (norm_nonneg _) (norm_nonneg _)
    nlinarith [mul_le_mul h7 h1 (norm_nonneg _)
      (mul_nonneg (norm_nonneg (extendedSection (0, w) y)) (norm_nonneg v))]
  rw [sliceTerm_eq_add]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le (massTerm (w.2 y * imQ (direction he u y)) v) (WithLp.toLp 2 ((0 : ℍ[ℝ]),
    (1 / 2 : ℝ) • (imQ (w.1 y) * v.snd * imQ (direction he u y))))]

omit [T2Space Y] in
/-- The term of order zero of the extended Hessian on fields in the tube. -/
theorem LinearTube.IsAdapted.exists_meanNorm_sliceTerm_le {T : LinearTube e}
    (hT : T.IsAdapted he u v b) (h : IsVortex κ q α) (hκ : 0 < κ) (hq : ∃ C, ∀ z, ‖q z‖ ≤ C)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (ε : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ R, ∀ᶠ ρ in Filter.atTop, ∀ (w : MonopoleFloer.Field Y)
      (V : FrameFields he SpinorPair), (∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ → ‖extendedSection (0, w) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2‖ ≤ ε * ρ) →
      (∀ y ∉ T.image (R / ρ), V y = 0) →
      meanNorm e (fun y => sliceTerm u w he y (V y)) ≤ K * ρ * ‖V‖ := by
  obtain ⟨B, hB⟩ := T.exists_norm_le
  obtain ⟨C, hC⟩ := hq
  have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).continuous
  obtain ⟨B₀, hB₀⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
  refine ⟨|B₀| + 4 * (√(C ^ 2 + 2 * κ + 1) + |ε|), by positivity, fun R => ?_⟩
  have h1 : Filter.Tendsto (fun ρ : ℝ => R / ρ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop 1, h1.eventually (gt_mem_nhds T.radius_pos),
    (Filter.tendsto_pow_atTop two_ne_zero).eventually_ge_atTop ((2 * B * C * R + B) ^ 2)]
    with ρ hρ1 hR hBR w V hwv hV
  have hρ : 0 < ρ := one_pos.trans_le hρ1
  rw [FrameFields.norm_eq]
  refine meanNorm_le_mul he V.contMDiff.continuous (by positivity)
    fun y => ?_
  by_cases hy : y ∈ T.image (R / ρ)
  · obtain ⟨p, hp, rfl⟩ := hy
    have hp' : ‖p.2‖ < R / ρ := hp
    have h2 := norm_vortexSection_sq_le hκ.le hρ (hC (ρ * p.2)) (h.norm_le_one _) (hB p.1).1
      (hB p.1).2 hp'.le
    have h3 : ‖vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2‖ ≤
        ρ * √(C ^ 2 + 2 * κ + 1) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h2.trans ?_)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have h4 : ‖extendedSection (0, w) (T p)‖ ≤ (√(C ^ 2 + 2 * κ + 1) + |ε|) * ρ := by
      have h5 := norm_le_norm_add_norm_sub' (extendedSection (0, w) (T p))
        (vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2)
      have h6 := hwv p hp'
      nlinarith [le_abs_self ε]
    refine (norm_sliceTerm_le ?_ _).trans ?_
    · rw [hT.direction_eq p (hp'.trans hR)]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      fin_cases i <;> simp
    · have h5 : ‖sliceTerm u 0 he (T p) (V (T p))‖ ≤ |B₀| * ‖V (T p)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hB₀ ⟨_, rfl⟩).trans (le_abs_self _)) (norm_nonneg _))
      have h6 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (V (T p)))
      have h7 := mul_nonneg (mul_nonneg (abs_nonneg B₀) (norm_nonneg (V (T p))))
        (sub_nonneg.2 hρ1)
      linarith
  · rw [hV y hy, map_zero, norm_zero, mul_zero]

/-- **The linear estimate in a tube**, up to the part `P` along the zero modes. -/
theorem LinearTube.IsAdapted.exists_le_sliceOperator {T : LinearTube e}
    (hT : T.IsAdapted he u v b) (h : IsVortex κ q α) (hκ : 0 < κ) (hq : ∃ C, ∀ z, ‖q z‖ ≤ C)
    (hO : Filter.Tendsto (outerPart κ q α) Filter.atTop (𝓝 0))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ R, ∀ᶠ ρ in Filter.atTop, ∀ (w : MonopoleFloer.Field Y)
      (hw : IsSmoothField w) (V : FrameFields he SpinorPair) (f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2))
      (P : ℝ → ℝ), (∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ → ‖extendedSection (0, w) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2‖ ≤ ε * ρ) →
      (∀ y ∉ T.image (R / ρ), V y = 0) → IsModePath κ q α f → (∀ t, f (t + T.period) = f t) →
      Continuous P → (∀ t, 0 ≤ P t) → (∀ t, ∀ e ∈ zeroModes κ q α,
        ρ ^ 4 * ‖∫ z, inner ℂ (e (ρ * z)) (firstPart (T.pull V (t, z)))‖ ^ 2 +
          ρ ^ 2 * ‖∫ z, inner ℂ (e (ρ * z)) (deriv (fun s => firstPart (T.pull V (s, z))) t)‖ ^ 2 ≤
            P t * ∫ z, ‖e z‖ ^ 2) →
      c * (ρ ^ 2 * ‖V‖ ^ 2 + jetNorm e 1 V ^ 2 + ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2) ≤
        meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw V y +
          T.extend (T.firstField ρ f) y) ^ 2 + ∫ t in 0..T.period, P t := by
  obtain ⟨ε, c, hε, hc, hA⟩ := hT.exists_le_mean h hκ hO hn
  obtain ⟨K, hK, hK'⟩ := hT.exists_meanNorm_sliceTerm_le h hκ hq hn ε
  obtain ⟨B, hB, hB'⟩ := jetNorm_succ_le_of_diracType he
    isCliffordSystem_sliceSymbol.skew isCliffordSystem_sliceSymbol.clifford
    (Y := fun _ : Y => 0) contMDiff_const 0
  set M := outerPart κ q α 0
  have hM0 : 0 ≤ M := outerPart_nonneg 0
  refine ⟨ε, (1 / c + 2 * B ^ 2 * (2 + (2 * M + (K + 1) ^ 2) / c))⁻¹, hε, by positivity,
    fun R => ?_⟩
  have h1 : Filter.Tendsto (fun ρ : ℝ => R / ρ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  filter_upwards [hA R, hK' R, Filter.eventually_ge_atTop 1,
    h1.eventually (gt_mem_nhds T.radius_pos)]
    with ρ h2 h3 hρ1 hR w hw V f P hwv hV hf hfl hPc hP0 hP
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  replace h2 := h2 w hw V f P hwv hV hf hfl hPc hP0 hP
  replace h3 := h3 w V hwv hV
  set L := sliceOperator hn isSmoothMap_zero hw V with hL
  obtain ⟨hm, h4⟩ := T.meanNorm_smul_firstField_sq_le he hf hfl hρ0 (R := 0) (a := fun _ => 1)
    continuous_const (fun _ => abs_one.le) fun z hz => by
      rw [zero_div] at hz
      exact absurd hz (norm_nonneg z).not_gt
  simp only [one_smul] at hm h4
  have h5 := meanNorm_sub_le he (L.contMDiff.continuous.add hm) hm
  simp only [Pi.add_apply, add_sub_cancel_right] at h5
  rw [← FrameFields.norm_eq] at h5
  set N' := meanNorm e fun y => L y + T.extend (T.firstField ρ f) y
  have hP' : 0 ≤ ∫ t in 0..T.period, P t :=
    intervalIntegral.integral_nonneg T.period_pos.le fun t _ => hP0 t
  set N := N' ^ 2 + ∫ t in 0..T.period, P t
  set S := ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2
  have hN : N' ^ 2 ≤ N := le_add_of_nonneg_right hP'
  have hS : 0 ≤ S := intervalIntegral.integral_nonneg T.period_pos.le fun t _ =>
    integral_nonneg fun _ => sq_nonneg _
  change ‖L‖ ≤ N' + _ at h5
  change _ ≤ M * S at h4
  replace h4 : ‖L‖ ^ 2 ≤ 2 * N + 2 * M * S := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h5 2,
      sq_nonneg (N' - meanNorm e (T.extend fun p => T.firstField ρ f p))]
  clear h5
  set D : FrameFields he SpinorPair := .mk he (systemApply sliceSymbol (fun _ => 0) e V)
    (contMDiff_systemApply he contMDiff_const V.contMDiff)
  have h5 : ⇑(L - D) = fun y => sliceTerm u w he y (V y) := funext fun y => by
    have h6 := congrFun (coe_sliceOperator_zero hn hw V) y
    rw [systemApply] at h6
    rw [FrameFields.coe_sub, Pi.sub_apply, hL, h6]
    show _ - ((∑ k, sliceSymbol k (frameDeriv e k V y)) + 0) = _
    abel
  rw [← h5, ← FrameFields.norm_eq] at h3
  have h6 : ‖D‖ ≤ ‖L‖ + K * ρ * ‖V‖ := by
    have h7 := norm_sub_le L (L - D)
    rw [sub_sub_cancel] at h7
    exact h7.trans (add_le_add le_rfl h3)
  have h7 : jetNorm e 1 V ≤ B * (‖L‖ + (K + 1) * (ρ * ‖V‖)) := by
    refine (hB' V V.contMDiff).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have h8 : meanNorm e V ≤ ρ * ‖V‖ := by
      rw [← FrameFields.norm_eq]
      exact le_mul_of_one_le_left (norm_nonneg _) hρ1
    have h9 := (FrameFields.norm_eq D).symm.trans_le h6
    refine (add_le_add h9 h8).trans_eq (by ring)
  have h8 := pow_le_pow_left₀ (jetNorm_nonneg _ _) h7 2
  have h9 : ρ ^ 2 * ‖V‖ ^ 2 + S ≤ N / c := by
    rw [le_div_iff₀ hc]
    linarith
  rw [inv_mul_le_iff₀ (by positivity)]
  have h10 : (1 / c + 2 * B ^ 2 * (2 + (2 * M + (K + 1) ^ 2) / c)) * N =
      N / c + 2 * B ^ 2 * (2 * N + (2 * M + (K + 1) ^ 2) * (N / c)) := by ring
  have h11 : ‖L‖ ^ 2 + (K + 1) ^ 2 * (ρ ^ 2 * ‖V‖ ^ 2) ≤
      2 * N + (2 * M + (K + 1) ^ 2) * (N / c) := by
    have h12 : S ≤ N / c := by linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖V‖)]
    have h13 : ρ ^ 2 * ‖V‖ ^ 2 ≤ N / c := by linarith
    linarith [mul_le_mul_of_nonneg_left h12 hM0, mul_le_mul_of_nonneg_left h13 (sq_nonneg (K + 1))]
  have h12 : (‖L‖ + (K + 1) * (ρ * ‖V‖)) ^ 2 ≤
      2 * (‖L‖ ^ 2 + (K + 1) ^ 2 * (ρ ^ 2 * ‖V‖ ^ 2)) := by
    nlinarith [sq_nonneg (‖L‖ - (K + 1) * (ρ * ‖V‖))]
  have h13 := mul_le_mul_of_nonneg_left (h12.trans (mul_le_mul_of_nonneg_left h11 zero_le_two))
    (sq_nonneg B)
  rw [h10]
  rw [mul_pow] at h8
  linarith

end SeibergWitten.VortexLine
