/-
The linearised equation of a holomorphic curve on a coordinate chart.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneSolvable
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlySolvable
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField

/-!
# Solutions in a chart of a holomorphic curve

In coordinates on a part of a holomorphic curve the linearised equation is an operator of order one
on the plane. Its solutions there give solutions along the curve.

## Main result

* `SeibergWitten.VortexSurface.IsCurveChart.isNearlySolvable`
-/

open Complex Filter MeasureTheory SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The integral over the curve depends on the values there only. -/
theorem IsRetraction.curveIntegral_eq_zero (hd : IsRetraction e σ d foot R) {f : ℝ → Y → ℝ}
    (hf : ∀ t y, σ t y = 0 → f t y = 0) : curveIntegral e σ foot f = 0 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hd.pos] with r hr
  have h1 (p : ℝ × Y) (hp : p ∈ {p : ℝ × Y | ‖σ p.1 p.2‖ < r}) : f (foot p).1 (foot p).2 = 0 :=
    hf _ _ (hd.eq_zero p (lt_trans hp hr.2))
  rw [setIntegral_eq_zero_of_forall_eq_zero h1, mul_zero]

variable {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- **The function of a conormal field** which vanishes off the part `X` of the chart. -/
theorem IsCurveChart.exists_function_eq_zero
    (hF : IsCurveChart he u v σ P B d foot K U F k k' A A' C) (hd : IsRetraction e σ d foot R)
    {X : Set ℂ} (hX : IsClosed X) (hXU : X ⊆ U) {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
    (hwc : IsConormal he u v σ w) {Q : Set ℂ} (hQ : IsCompact Q) (hQX : Q ⊆ X)
    (hwQ : ∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ F '' Q) :
    ∃ f, IsPlaneTest U f ∧ (∀ z ∈ U, w (F z).1 (F z).2 = k' z (f z)) ∧ (∀ z ∉ X, f z = 0) ∧
      ∫ z, ‖f z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := by
  obtain ⟨f, hf, hfw⟩ := hF.exists_function w hw hwc Q hQ (hQX.trans hXU) hwQ
  have hfU (g : ℂ → ℂ) (hg : IsPlaneTest U g) : ∫ z in U, ‖g z‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (hg.tsupport_subset h), norm_zero,
        zero_pow two_ne_zero]
  refine ⟨f, hf, hfw, fun z₀ hz₀ => ?_, (hfU f hf).symm.trans_le
    (hF.curveIntegral_le w hw.1.continuous Q hQ (hQX.trans hXU) hwQ f (.inr hfw)).2⟩
  -- the part of the function off `X` belongs to a field without values on the curve
  obtain ⟨φ, hφX, -, hφ, -, hφ1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (hX.isOpen_compl.mem_nhds hz₀)
  have hg := hf.smul hφ
  obtain ⟨s, hs, -, hsk, hs0⟩ := hF.exists_conormal _ hg
  have h1 (t : ℝ) (y : Y) (h0 : σ t y = 0) : s t y = 0 := by
    by_contra hsy
    obtain ⟨z, hz, hzt⟩ : (t, y) ∈ F '' tsupport fun z => φ z • f z :=
      by_contra fun h => hsy (hs0 t y h0 h)
    have h2 {z : ℂ} (hz : z ∈ U) (hzt : F z = (t, y)) : s t y = φ z • w t y := by
      have h3 := hsk z hz
      rw [map_smul, ← hfw z hz, hzt] at h3
      exact h3
    have h3 : w t y ≠ 0 := fun h => hsy ((h2 (hg.tsupport_subset hz) hzt).trans (by
      rw [h, smul_zero]))
    obtain ⟨z', hz', hzt'⟩ := hwQ t y h0 h3
    exact hsy ((h2 (hXU (hQX hz')) hzt').trans (by
      rw [image_eq_zero_of_notMem_tsupport fun h => hφX h (hQX hz'), zero_smul]))
  have h2 := (hF.curveIntegral_le s hs.1.continuous ∅ isCompact_empty (empty_subset _)
    (fun t y h0 h => (h (h1 t y h0)).elim) _ (.inr hsk)).2
  rw [hfU _ hg, hd.curveIntegral_eq_zero fun t y h0 => by rw [h1 t y h0, norm_zero,
    zero_pow two_ne_zero], mul_zero] at h2
  have h3 : Continuous fun z => ‖φ z • f z‖ ^ 2 := hg.contDiff.continuous.norm.pow 2
  have h4 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
    (integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport)).1
      (h2.antisymm (integral_nonneg fun z => sq_nonneg _))
  have h5 := (h3.ae_eq_iff_eq volume continuous_zero).1 h4
  have h6 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h5 z₀))
  rwa [hφ1, one_smul] at h6

/-- **Solutions in a chart** from solutions on the plane. -/
theorem IsCurveChart.isNearlySolvable (hF : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hd : IsRetraction e σ d foot R) (hK : 1 ≤ K) {X X' : Set ℂ} {c δ : ℝ} {T : Set (ℂ → ℂ)}
    (h : IsPlaneSolvable (planeOperator A A' C) X X' c δ T) {V : Set ℂ} (hV : IsOpen V)
    (hA : ContinuousOn A V) (hA' : ContinuousOn A' V) (hC : ContinuousOn C V) (hX : IsClosed X)
    (hXX' : X ⊆ X') (hXU : X' ⊆ U) (hXV : X' ⊆ V) (hTU : ∀ f ∈ T, IsPlaneTest U f)
    {Z Z' : Set (ℝ × Y)}
    (hZ : ∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ z ∈ X, F z = p)
    (hFX : ∀ r : ℝ, ∃ r', ∀ z ∈ X, |(F z).1| ≤ r → ‖z‖ ≤ r') (hZ' : ∀ z ∈ X', F z ∈ Z') :
    IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z')
      (K * c) (K * δ) {s | IsTestField univ s ∧ IsConormal he u v σ s ∧ ∃ f ∈ T,
        (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport f → s t y = 0) ∧
          ∀ z ∈ U, s (F z).1 (F z).2 = k' z (√K • f z)} := by
  intro w hw hws hwc hw1
  -- the part of the chart where `w` does not vanish
  obtain ⟨W, hW, hWX, hwW⟩ : ∃ W, IsCompact W ∧ W ⊆ X ∧
      ∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ F '' W := by
    obtain ⟨r, hr⟩ := (hw.2.1.isCompact.image continuous_fst).isBounded.exists_norm_le
    obtain ⟨r', hr'⟩ := hFX r
    refine ⟨X ∩ Metric.closedBall 0 r', (isCompact_closedBall 0 _).inter_left hX,
      inter_subset_left, fun t y h0 hwy => ?_⟩
    have h1 : (t, y) ∈ Z := mem_of_tsupport_spread hd hws.2.2 h0 (subset_tsupport _ (by
      show spread σ d foot w t y ≠ 0
      rwa [spread_of_eq_zero hd h0]))
    obtain ⟨z, hz, hzt⟩ := hZ _ h1 h0
    refine ⟨z, ⟨hz, mem_closedBall_zero_iff.2 (hr' z hz ?_)⟩, hzt⟩
    rw [hzt]
    exact hr t ⟨(t, y), subset_tsupport _ hwy, rfl⟩
  have hWU := hWX.trans (hXX'.trans hXU)
  obtain ⟨f, hf, hfw, hfX, hfK⟩ := hF.exists_function_eq_zero hd hX (hXX'.trans hXU) hw hwc hW hWX
    hwW
  have hK0 : 0 < K := one_pos.trans_le hK
  have hK1 : √K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
  have hK2 : √K ^ 2 = K := Real.sq_sqrt hK0.le
  have hsq {f : ℂ → ℂ} : ∫ z, ‖√K • f z‖ ^ 2 = K * ∫ z, ‖f z‖ ^ 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul, hK2]
  -- the equation on the plane
  obtain ⟨h, hh, g, hgX, hgc, hgh⟩ := h (fun z => (√K)⁻¹ • f z)
    (IsPlaneTest.smul contDiff_const (hf.mono (subset_univ _)))
    (fun z hz => by rw [hfX z hz, smul_zero]) (by
      refine le_of_mul_le_mul_left ?_ hK0
      rw [← hsq, mul_one]
      simp only [smul_inv_smul₀ hK1]
      exact hfK.trans (mul_le_of_le_one_right hK0.le hw1))
  have hg : IsPlaneTest U fun z => √K • g z := (hgX.mono hXU).smul contDiff_const
  have hgV : IsPlaneTest V fun z => √K • g z := (hgX.mono hXV).smul contDiff_const
  have hgs : tsupport (fun z => √K • g z) ⊆ X' :=
    (tsupport_smul_subset_right (fun _ => √K) g).trans hgX.tsupport_subset
  obtain ⟨η, w', hη, hw', hηu, hηw, hgz, hg0, hgΩ⟩ := hF.exists_field _ hg
  -- the error of the cut-off
  have hh' := (hTU h hh).smul (ψ := fun _ => √K) contDiff_const
  have hhs : tsupport (fun z => √K • h z) ⊆ tsupport h :=
    tsupport_smul_subset_right (fun _ => √K) h
  obtain ⟨s, hs, hsc, hsz, hs0⟩ := hF.exists_conormal _ hh'
  refine ⟨s, ⟨hs, hsc, h, hh, fun t y h0 hn => hs0 t y h0 fun h => hn (image_mono hhs h), hsz⟩, η,
    w', hη, hgΩ _ fun p _ hpg _ => ?_, hηu, hw', hηw, ?_, ?_⟩
  · obtain ⟨z, hz, hzp⟩ := hpg
    exact hzp ▸ hZ' z (hgs hz)
  · refine ((hF.curveIntegral_le η hη.1.continuous _ hg.hasCompactSupport hg.tsupport_subset
      (fun t y h0 hn => by_contra fun h => hn (hg0 t y h0 h).1) _
        (.inl fun z hz => (hgz z hz).1)).1.trans (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport)
            (.of_forall fun z => sq_nonneg _)) hK0.le)).trans ?_
    rw [hsq, mul_pow, sq K, mul_assoc]
    gcongr
  · obtain ⟨hD, hDc⟩ := hgV.continuous_planeOperator hV hA hA' hC
    have h1 := (hF.curveIntegral_le (fun t y => w' t y - w t y - s t y)
      ((hw'.1.continuous.sub hw.1.continuous).sub hs.1.continuous)
      (tsupport (fun z => √K • g z) ∪ W ∪ tsupport fun z => √K • h z)
      ((hg.hasCompactSupport.isCompact.union hW).union hh'.hasCompactSupport)
      (union_subset (union_subset hg.tsupport_subset hWU) hh'.tsupport_subset)
      (fun t y h0 hn => ?_)
      (fun z => planeOperator A A' C (fun z => √K • g z) z - f z - √K • h z)
      (.inr fun z hz => ?_)).1
    · refine (h1.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_norm_sq
        ((hD.sub hf.contDiff.continuous).sub hh'.contDiff.continuous)
          ((hDc.sub hf.hasCompactSupport).sub hh'.hasCompactSupport))
            (.of_forall fun z => sq_nonneg _)) hK0.le)).trans ?_
      have h2 (z : ℂ) : planeOperator A A' C (fun z => √K • g z) z - f z - √K • h z =
          √K • (planeOperator A A' C g z - (√K)⁻¹ • f z - h z) := by
        rw [planeOperator_smul (differentiableAt_const _) (hgX.contDiff.differentiable (by simp) z)]
        simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul, add_zero, smul_sub,
          smul_inv_smul₀ hK1]
      simp only [h2]
      rw [hsq, mul_pow, sq K, mul_assoc]
      gcongr
    · rw [image_union, image_union]
      by_contra h
      simp only [mem_union, not_or] at h
      refine hn ?_
      rw [(hg0 t y h0 h.1.1).2, hs0 t y h0 h.2, by_contra fun h' => h.1.2 (hwW t y h0 h'), sub_zero,
        sub_zero]
    · rw [(hgz z hz).2, hfw z hz, hsz z hz, map_sub, map_sub]

end SeibergWitten.VortexSurface
