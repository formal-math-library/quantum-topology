/-
The adjoint of the linearised equation of a holomorphic curve on a coordinate chart.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.DualChart
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyDualSolvable
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField

/-!
# Solutions of the adjoint equation in a chart of a holomorphic curve

In coordinates on a part of a holomorphic curve the linearised equation is an operator of order one
on the plane. Solutions of the adjoint equation there give solutions along the curve.

## Main results

* `SeibergWitten.VortexSurface.IsDualChart.curveIntegral_inner_sub_eq`: the adjoint in a chart.
* `SeibergWitten.VortexSurface.IsDualChart.isNearlyDualSolvable`
-/

open Complex Filter MeasureTheory SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The inequality of Cauchy and Schwarz on a compact set. -/
theorem abs_setIntegral_inner_le {Q : Set ℂ} (hQ : IsCompact Q) {f g : ℂ → ℂ}
    (hf : ContinuousOn f Q) (hg : ContinuousOn g Q) :
    |∫ z in Q, ⟪f z, g z⟫| ≤ √(∫ z in Q, ‖f z‖ ^ 2) * √(∫ z in Q, ‖g z‖ ^ 2) := by
  have h1 {f : ℂ → ℂ} (hf : ContinuousOn f Q) :
      MemLp (fun z => ‖f z‖) (ENNReal.ofReal 2) (volume.restrict Q) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq (hf.norm.aestronglyMeasurable hQ.measurableSet)).2
      ((hf.norm.pow 2).integrableOn_compact hQ)
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun z => norm_nonneg (f z)) (.of_forall fun z => norm_nonneg (g z)) (h1 hf) (h1 hg)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((hf.norm.mul hg.norm).integrableOn_compact hQ)
    (.of_forall fun _ => abs_real_inner_le_norm _ _))).trans ?_
  simpa using h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {Ω : Set (ℝ × Y)}
  {K K' : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {a : ℂ → ℝ}
  {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- **Products in a chart**: the adjoint of the linearised equation is the adjoint on the plane. -/
theorem IsDualChart.curveIntegral_inner_sub_eq (hF : IsDualChart he u v σ d foot Ω K U F k k' a)
    (hF' : IsCurveChart he u v σ P B d foot K' U F k k' A A' C) {V : Set ℂ} (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ A V) (hA' : ContDiffOn ℝ ∞ A' V) (hC : ContDiffOn ℝ ∞ C V)
    {g w : ℝ → Y → ℍ[ℝ]} (hg : Continuous fun p : ℝ × Y => g p.1 p.2)
    (hw : Continuous fun p : ℝ × Y => w p.1 p.2) {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hgw : ∀ t y, σ t y = 0 → (t, y) ∉ F '' Q → g t y = 0 ∧ w t y = 0) {G f : ℂ → ℂ}
    (hG : Continuous G) (hf : IsPlaneTest (Q ∩ V) f)
    (hgG : ∀ z ∈ U, ∀ b, ⟪g (F z).1 (F z).2, k z b⟫ * a z = ⟪G z, b⟫)
    (hwf : ∀ z ∈ U, ∀ b, ⟪w (F z).1 (F z).2, k' z b⟫ * a z = ⟪f z, b⟫) {η w' : ℝ → Y → ℍ[ℝ]}
    (hη : IsTestField univ η) (hηs : IsTestField univ (spread σ d foot η))
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) (hw' : IsTestField univ w')
    (hηw : ∀ t y, σ t y = 0 →
      w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) {η₀ : ℂ → ℂ}
    (hη₀ : ContDiffOn ℝ ∞ η₀ U) (hηk : ∀ z ∈ U, η (F z).1 (F z).2 = k z (η₀ z)) :
    curveIntegral e σ foot (fun t y => ⟪g t y, η t y⟫ - ⟪w t y, w' t y⟫) =
      ∫ z in Q, ⟪G z - planeAdjoint A A' C f z, η₀ z⟫ := by
  have hwU (z : ℂ) (hz : z ∈ U) : w' (F z).1 (F z).2 = k' z (planeOperator A A' C η₀ z) := by
    have hzU := hF.isOpen.mem_nhds hz
    exact (hηw _ _ (hF.eq_zero z hz)).trans (hF'.curveOperator_eq η hη hηs hηv η₀ z hz
      (hη₀.contDiffAt hzU) (Filter.eventually_of_mem hzU hηk))
  have hUV : IsOpen (U ∩ V) := hF.isOpen.inter hV
  have hAV {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A V) : ContDiffOn ℝ ∞ A (U ∩ V) :=
    hA.mono inter_subset_right
  have hfV : IsPlaneTest (U ∩ V) f := hf.mono (inter_subset_inter_left V hQU)
  have hη₀' : ContDiffOn ℝ ∞ η₀ (U ∩ V) := hη₀.mono inter_subset_left
  have hD := isPlaneTest_planeAdjoint hUV (hAV hA) (hAV hA') (hAV hC) hfV
  have hη₀c := hη₀.continuousOn.mono hQU
  have i1 : IntegrableOn (fun z => ⟪G z, η₀ z⟫) Q :=
    (hG.continuousOn.inner hη₀c).integrableOn_compact hQ
  have i2 : IntegrableOn (fun z => ⟪planeAdjoint A A' C f z, η₀ z⟫) Q :=
    (hD.contDiff.continuous.continuousOn.inner hη₀c).integrableOn_compact hQ
  have i3 : IntegrableOn (fun z => ⟪f z, planeOperator A A' C η₀ z⟫) Q := by
    have h3 (v : ℂ) : ContinuousOn (fun z => fderiv ℝ η₀ z v) (U ∩ V) :=
      (hη₀'.continuousOn_fderiv_of_isOpen hUV (by simp)).clm_apply continuousOn_const
    refine (hfV.integrable hUV (hf.contDiff.continuous.continuousOn.inner
      ((((hAV hA).continuousOn.clm_apply (h3 1)).add ((hAV hA').continuousOn.clm_apply (h3 I))).add
        ((hAV hC).continuousOn.clm_apply hη₀'.continuousOn))) fun z hz => ?_).integrableOn
    rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left]
  have hf0 {z : ℂ} (hz : z ∉ Q) : f z = 0 ∧ planeAdjoint A A' C f z = 0 := by
    have h1 : IsPlaneTest ((U ∩ V) \ {z}) f := ⟨hf.contDiff, hf.hasCompactSupport,
      subset_sdiff_singleton hfV.tsupport_subset fun h => hz (hf.tsupport_subset h).1⟩
    have h2 := isPlaneTest_planeAdjoint (hUV.sdiff isClosed_singleton)
      ((hAV hA).mono sdiff_subset) ((hAV hA').mono sdiff_subset) ((hAV hC).mono sdiff_subset) h1
    exact ⟨image_eq_zero_of_notMem_tsupport fun h => (h1.tsupport_subset h).2 rfl,
      image_eq_zero_of_notMem_tsupport fun h => (h2.tsupport_subset h).2 rfl⟩
  have h1 : ∫ z in Q, ⟪planeAdjoint A A' C f z, η₀ z⟫ =
      ∫ z in Q, ⟪f z, planeOperator A A' C η₀ z⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [(hf0 hz).2, inner_zero_left],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [(hf0 hz).1, inner_zero_left]]
    exact hfV.integral_inner_planeAdjoint hUV (hAV hA) (hAV hA') (hAV hC) hη₀'
  rw [hF.curveIntegral_eq (fun t y => ⟪g t y, η t y⟫ - ⟪w t y, w' t y⟫)
    ((hg.inner hη.1.continuous).sub (hw.inner hw'.1.continuous)) Q hQ hQU fun t y h0 hn =>
      by_contra fun h => hn (by simp [hgw t y h0 h])]
  simp only [inner_sub_left]
  rw [integral_sub i1 i2, h1, ← integral_sub i1 i3]
  refine setIntegral_congr_fun hQ.measurableSet fun z hz => ?_
  have hzU := hQU hz
  rw [hηk z hzU, hwU z hzU, sub_mul, hwf z hzU, hgG z hzU]

/-- Coordinates of normal vectors are unique. -/
theorem IsDualChart.injective (hF : IsDualChart he u v σ d foot Ω K U F k k' a) {z : ℂ}
    (hz : z ∈ U) : Function.Injective (k z) := by
  refine (injective_iff_map_eq_zero (k z)).2 fun b hb => ?_
  obtain ⟨ψ, hψU, hψc, hψ, -, hψz⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (hF.isOpen.mem_nhds hz)
  obtain ⟨s, -, -, -, hs⟩ := hF.exists_normal (fun x => ψ x • b) ⟨hψ.smul contDiff_const,
    hψc.smul_right, (tsupport_smul_subset_left ψ _).trans hψU⟩
  have h1 := hs z hz b
  rw [hb, inner_zero_right, zero_mul, hψz, one_smul, eq_comm] at h1
  exact inner_self_eq_zero.1 h1

/-- Spinors on a part of the curve as functions with support in that part. -/
theorem IsDualChart.exists_isPlaneTest (hF : IsDualChart he u v σ d foot Ω K U F k k' a)
    {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η) {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (h : ∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈ F '' Q) : ∃ g, IsPlaneTest Q g ∧
      (∀ z ∈ U, ∀ b, ⟪η (F z).1 (F z).2, k z b⟫ * a z = ⟪g z, b⟫) ∧
      ∫ z, ‖g z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 := by
  obtain ⟨g, hg, hgη, hgK⟩ := hF.exists_function η hη Q hQ hQU h
  refine ⟨g, ⟨hg.contDiff, hg.hasCompactSupport, closure_minimal (fun z hz => by_contra fun hzQ =>
    hz ?_) hQ.isClosed⟩, hgη, hgK⟩
  have hzU : z ∈ U := hg.tsupport_subset (subset_tsupport _ hz)
  have h1 : η (F z).1 (F z).2 = 0 := by
    by_contra h1
    obtain ⟨x, hx, hxz⟩ := h _ _ (hF.eq_zero z hzU) h1
    exact hzQ (hF.injOn (hQU hx) hzU hxz ▸ hx)
  refine ext_inner_right ℝ fun b => ?_
  rw [← hgη z hzU, h1, inner_zero_left, zero_mul, inner_zero_left]

/-- **Solutions of the adjoint equation in a chart** from solutions on the plane. -/
theorem IsDualChart.isNearlyDualSolvable (hF : IsDualChart he u v σ d foot Ω K U F k k' a)
    (hF' : IsCurveChart he u v σ P B d foot K' U F k k' A A' C) (hd : IsRetraction e σ d foot R)
    (hK : 1 ≤ K) {X X' : Set ℂ} {c δ : ℝ} {T : Set (ℂ → ℂ)} (hδ : 0 ≤ δ)
    (h : IsPlaneSolvable (planeAdjoint A A' C) X X' c δ T) {V : Set ℂ} (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ A V) (hA' : ContDiffOn ℝ ∞ A' V) (hC : ContDiffOn ℝ ∞ C V)
    (hX : IsClosed X) (hXX' : X ⊆ X') (hXU : X' ⊆ U) (hXV : X' ⊆ V)
    (hTU : ∀ f ∈ T, IsPlaneTest U f) {Z₀ Z Z' : Set (ℝ × Y)} (hZ₀ : IsClosed Z₀ ∧ Z₀ ⊆ Ω)
    (hZ : ∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ z ∈ X, F z = p)
    (hFX : ∀ r : ℝ, ∃ r', ∀ z ∈ X, |(F z).1| ≤ r → ‖z‖ ≤ r') (hZ' : ∀ z ∈ X', F z ∈ Z') :
    IsNearlyDualSolvable he u v σ P B d foot (curveRegion σ d foot Z₀) (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') (K * c) (K * δ) {s | IsTestField univ s ∧
        (∀ t y, imQ (v t y) * s t y = s t y * imQ (direction he u y)) ∧ ∃ f ∈ T,
        (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport f → s t y = 0) ∧
        ∀ (φ : ℝ → Y → ℍ[ℝ]) (g : ℂ → ℂ), (Continuous fun p : ℝ × Y => φ p.1 p.2) →
          (∀ z ∈ U, φ (F z).1 (F z).2 = k z (g z)) →
            curveIntegral e σ foot (fun t y => ⟪s t y, φ t y⟫) = ∫ z, ⟪√K • f z, g z⟫} := by
  intro g hg hgs hgv hg1
  -- the part of the chart where `g` does not vanish
  obtain ⟨W, hW, hWX, hgW⟩ : ∃ W, IsCompact W ∧ W ⊆ X ∧
      ∀ t y, σ t y = 0 → g t y ≠ 0 → (t, y) ∈ F '' W := by
    obtain ⟨r, hr⟩ := (hg.2.1.isCompact.image continuous_fst).isBounded.exists_norm_le
    obtain ⟨r', hr'⟩ := hFX r
    refine ⟨X ∩ Metric.closedBall 0 r', (isCompact_closedBall 0 _).inter_left hX,
      inter_subset_left, fun t y h0 hwy => ?_⟩
    have h1 : (t, y) ∈ Z := mem_of_tsupport_spread hd hgs.2.2 h0 (subset_tsupport _ (by
      show spread σ d foot g t y ≠ 0
      rwa [spread_of_eq_zero hd h0]))
    obtain ⟨z, hz, hzt⟩ := hZ _ h1 h0
    refine ⟨z, ⟨hz, mem_closedBall_zero_iff.2 (hr' z hz ?_)⟩, hzt⟩
    rw [hzt]
    exact hr t ⟨(t, y), subset_tsupport _ hwy, rfl⟩
  have hXU' := hXX'.trans hXU
  have hWU := hWX.trans hXU'
  obtain ⟨G, hG, hGg, hGK⟩ := hF.exists_isPlaneTest hg hW hWU hgW
  have hK0 : 0 < K := one_pos.trans_le hK
  have hK1 : √K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
  have hK2 : √K ^ 2 = K := Real.sq_sqrt hK0.le
  have hsq {f : ℂ → ℂ} : ∫ z, ‖√K • f z‖ ^ 2 = K * ∫ z, ‖f z‖ ^ 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul, hK2]
  -- the equation on the plane
  obtain ⟨h, hh, f, hfX, hfc, hfh⟩ := h (fun z => (√K)⁻¹ • G z)
    (IsPlaneTest.smul contDiff_const (hG.mono (subset_univ _)))
    (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (hWX (hG.tsupport_subset h)), smul_zero]) (by
      refine le_of_mul_le_mul_left ?_ hK0
      rw [← hsq, mul_one]
      simp only [smul_inv_smul₀ hK1]
      exact hGK.trans (mul_le_of_le_one_right hK0.le hg1))
  have hf : IsPlaneTest U fun z => √K • f z := (hfX.mono hXU).smul contDiff_const
  have hfs : tsupport (fun z => √K • f z) ⊆ X' :=
    (tsupport_smul_subset_right (fun _ => √K) f).trans hfX.tsupport_subset
  have hh' := (hTU h hh).smul (ψ := fun _ => √K) contDiff_const
  have hhs : tsupport (fun z => √K • h z) ⊆ tsupport h :=
    tsupport_smul_subset_right (fun _ => √K) h
  obtain ⟨w, hw, hwc, hw0, hwf, hwΩ, hwK⟩ := hF.exists_conormal _ hf
  obtain ⟨s, hs, hsv, hs0, hsh⟩ := hF.exists_normal _ hh'
  refine ⟨s, ⟨hs, hsv, h, hh, fun t y h0 hn => hs0 t y h0 fun h => hn (image_mono hhs h),
    fun φ f hφ hf => ?_⟩, w, hw, hwΩ _ fun p _ hpf _ => ?_, hwc, ?_,
    fun η w' hη hηs hηv hw' hηw => ?_⟩
  · refine (hF.curveIntegral_eq (fun t y => ⟪s t y, φ t y⟫) (hs.1.continuous.inner hφ) _
      hh'.hasCompactSupport hh'.tsupport_subset fun t y h0 hn => by_contra fun h => hn (by
        rw [hs0 t y h0 h, inner_zero_left])).trans
      ((setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun z hz => ?_).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left]))
    have hzU := hh'.tsupport_subset hz
    rw [hf z hzU, hsh z hzU]
  · obtain ⟨z, hz, hzp⟩ := hpf
    exact hzp ▸ hZ' z (hfs hz)
  · refine hwK.trans ?_
    rw [hsq, mul_pow, sq K, mul_assoc]
    gcongr
  · -- normal fields in the coordinates
    have hηΩ : closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩
        Function.support fun p : ℝ × Y => η p.1 p.2) ⊆ Ω := by
      refine (closure_minimal (fun p hp => ?_) hZ₀.1).trans hZ₀.2
      refine mem_of_tsupport_spread hd hηs.2.2 hp.1 (subset_tsupport _ ?_)
      show spread σ d foot η p.1 p.2 ≠ 0
      rw [spread_of_eq_zero hd hp.1]
      exact hp.2
    obtain ⟨η₀, hη₀, hηk, hηK⟩ := hF.exists_coordinates η hη hηv hηΩ
    -- the integral on the plane
    set f' := fun z => √K • f z with hf'
    set h' := fun z => √K • h z with hh''
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = W ∪ tsupport f' ∪ tsupport h' := ⟨_, rfl⟩
    have hQc : IsCompact Q := hQ ▸
      (hW.union hf.hasCompactSupport.isCompact).union hh'.hasCompactSupport
    have hQU : Q ⊆ U := hQ ▸
      union_subset (union_subset hWU hf.tsupport_subset) hh'.tsupport_subset
    have hfQ : IsPlaneTest (Q ∩ V) f' := ⟨hf.contDiff, hf.hasCompactSupport,
      subset_inter (hQ ▸ subset_union_right.trans subset_union_left) (hfs.trans hXV)⟩
    have hGh : Continuous fun z => G z + h' z :=
      hG.contDiff.continuous.add hh'.contDiff.continuous
    rw [hF.curveIntegral_inner_sub_eq hF' hV hA hA' hC (g := fun t y => g t y + s t y)
      (hg.1.continuous.add hs.1.continuous) hw.1.continuous hQc hQU (fun t y h0 h3 => ?_) hGh hfQ
      (fun z hz b => by rw [inner_add_left, add_mul, hGg z hz, hsh z hz, inner_add_left]) hwf hη
      ⟨hηs.1, hηs.2.1, subset_univ _⟩ hηv hw' hηw hη₀ hηk]
    · have hD {f : ℂ → ℂ} (hf : IsPlaneTest V f) := isPlaneTest_planeAdjoint hV hA hA' hC hf
      have hfV := hfQ.mono inter_subset_right
      have h3 (z : ℂ) : G z + h' z - planeAdjoint A A' C f' z =
          -(√K • (planeAdjoint A A' C f z - (√K)⁻¹ • G z - h z)) := by
        have h3 {f : ℂ → ℂ} (hf : IsPlaneTest V f) := hf.planeAdjoint_eq (C := C) hV
          (hA.differentiableOn (by simp)) (hA'.differentiableOn (by simp)) z
        rw [h3 hfV, hf', planeOperator_smul (differentiableAt_const _)
          (hfX.contDiff.differentiable (by simp) z), ← h3 (hfX.mono hXV)]
        simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul, add_zero, smul_sub,
          smul_inv_smul₀ hK1, hh'']
        abel
      have h4 : ∫ z in Q, ‖G z + h' z - planeAdjoint A A' C f' z‖ ^ 2 ≤ K * δ ^ 2 := by
        have h5 : Integrable fun z => ‖G z + h' z - planeAdjoint A A' C f' z‖ ^ 2 :=
          integrable_norm_sq (hGh.sub (hD hfV).contDiff.continuous) ((hG.hasCompactSupport.add
            hh'.hasCompactSupport).sub (hD hfV).hasCompactSupport)
        refine (setIntegral_le_integral h5 (.of_forall fun z => sq_nonneg _)).trans ?_
        simp only [h3, norm_neg]
        rw [hsq]
        gcongr
      refine (abs_setIntegral_inner_le hQc (hGh.sub (hD hfV).contDiff.continuous).continuousOn
        (hη₀.continuousOn.mono hQU)).trans
        ((mul_le_mul (Real.sqrt_le_sqrt h4) (Real.sqrt_le_sqrt (hηK Q hQU hQc)) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [Real.sqrt_mul hK0.le, Real.sqrt_mul hK0.le, Real.sqrt_sq hδ]
      linear_combination δ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) * hK2
    · rw [hQ, image_union, image_union, mem_union, mem_union, not_or, not_or] at h3
      rw [hs0 t y h0 h3.2, by_contra fun h' => h3.1.1 (hgW t y h0 h'), add_zero]
      exact ⟨rfl, hw0 t y h0 h3.1.2⟩

end SeibergWitten.VortexSurface
