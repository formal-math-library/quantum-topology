/-
Non-degenerate monopoles persist under small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Push.GlobalGauge
import Canon.Lemmas.MonopoleFloer.Push.Lifts
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugePaths

/-!
# Monopoles for small changes of the perturbation

In the global gauge of its spinor a non-degenerate monopole is a regular zero of a semilinear
equation.  So there are non-degenerate monopoles near it for all small changes of the perturbation
in a family, and all monopoles near by are their gauge transforms.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.exists_tendsto`: the monopoles.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

section Abstract

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Z : E → S → S} {K : E → S → End ℝ S} {A : S → E →ₗ[ℝ] S}

/-- Maps with smooth derivatives that are affine in a parameter are smooth together with it. -/
theorem isSmoothFamilyTerm_of_affine (hK : ∀ ε, IsSmoothTerm hT (K ε))
    (hZ : ∀ n, 2 ≤ n → ∀ ε w v, HasDerivAt (fun t : ℝ => hT.embed n (Z ε (w + t • v)))
      (hT.embed n (K ε w v)) 0) (hA : ∀ ε w, Z ε w = Z 0 w + A w ε)
    (hA' : ∀ n w, ∃ C : ℝ, ∀ δ, ‖hT.embed n (A w δ)‖ ≤ C * ‖δ‖) : IsSmoothFamilyTerm hT Z :=
  fun n hn => by
    choose G hG hGZ using fun ε => exists_contDiff_of_isSmoothTerm (hK ε) hn (hZ n hn ε)
    have h1 := (contDiff_prod_of_dense (N := fun ε x => G ε x - G 0 x)
      (fun ε => (hG ε).sub (hG 0)) (hT.denseRange_embed n) (by
        rintro _ ⟨w, rfl⟩
        obtain ⟨B, hB⟩ := hA' n w
        refine ⟨(hT.embed n ∘ₗ A w).mkContinuous B hB, fun ε => ?_⟩
        rw [(hGZ ε w).1, (hGZ 0 w).1, ← map_sub, hA, add_sub_cancel_left]
        rfl)).add ((hG 0).comp contDiff_snd)
    exact ⟨fun p => G p.1 p.2, by simpa using h1, fun t w => (hGZ t w).1⟩

end Abstract

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {χ : Y → ℍ[ℝ]} {x : Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

section Kernel

variable (hq : IsTame he u q)
include hq

omit [ConnectedSpace Y] in
/-- A monopole is non-degenerate if the derivative of the gradient vanishes only along its gauge
orbit. -/
theorem isNondegenerate_blowUp_iff_hasGaugeKernel (hx : IsMonopole he u q x) :
    IsNondegenerate he u q (blowUp e x) ↔ HasGaugeKernel he u q x := by
  have h1 := blowDown_blowUp he hx.smooth hx.spinor_ne_zero
  have hr := (isConfiguration_blowUp he hx.smooth hx.spinor_ne_zero).2.ne'
  refine ⟨fun hN k hk hk0 => ?_, fun h => isNondegenerate_of_hasGaugeKernel hu hu0 hq
    hx.isCriticalPoint hr (h1.symm ▸ h)⟩
  rw [isNondegenerate_iff (contMDiff_direction he u hu hu0) hq.smooth hx.isCriticalPoint hr,
    h1] at hN
  exact hN k hk ⟨0, contMDiff_const, by rw [hk0, orbitDirection_zero]⟩

/-- **The linearised equation in a global gauge** is injective if the derivative of the gradient
vanishes only along the gauge orbit. -/
theorem HasGaugeKernel.eq_zero_of_fixedHessian (hN : HasGaugeKernel he u q x)
    (hx : IsStationary he u q x) (h0 : ∫ y, ⟪χ y, x.2 y⟫ ∂frameVolume e ≠ 0) {w : Extended Y}
    (hw : IsSmoothExtended w) (h : fixedHessian he u χ q x w = 0) : w = 0 := by
  have h1 : fieldDerivative (gradient he u q) ![w.2] x + fixingDirection he u χ w.1 = 0 :=
    congrArg Prod.snd h
  have h2 : w.1 = 0 := eq_zero_of_fieldInner_fixingDirection hu hu0 h0 hw.1 fun f hf => by
    rw [eq_neg_of_add_eq_zero_right h1, ← neg_one_smul ℝ, fieldInner_smul_left,
      hx.fieldInner_fieldDerivative_orbitDirection hu hu0 hq hw.2 hf, mul_zero]
  rw [h2, fixingDirection_zero, add_zero] at h1
  obtain ⟨f, hf, hwf⟩ := hN w.2 hw.2 h1
  have h3 : fixingAdjoint he u χ w.2 = 0 := congrArg Prod.fst h
  rw [hwf] at h3
  rw [eq_zero_of_fixingAdjoint hu hu0 hx.smooth h0 hf h3, orbitDirection_zero] at hwf
  exact Prod.ext h2 hwf

end Kernel

section Equation

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {q : Field Y → Field Y}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : TameFamily e.isFrame u E)

/-- The values of a family of perturbations as sections. -/
def familySection (w : FrameFields e.isFrame SpinorPair) :
    E →ₗ[ℝ] FrameFields e.isFrame SpinorPair where
  toFun ε := MonopoleFloer.pairSection e
    (isSmoothField_apply (Q.isTame ε).smooth (isSmoothExtended_symm w.contMDiff).2)
  map_add' ε δ := FrameFields.ext' (by
    rw [FrameFields.coe_add]
    refine .trans ?_ (extendedSection.map_add _ _)
    exact congrArg extendedSection (Prod.ext (add_zero _).symm (congrFun (map_add Q.map ε δ) _)))
  map_smul' r ε := FrameFields.ext' (by
    rw [FrameFields.coe_smul]
    refine .trans ?_ (extendedSection.map_smul _ _)
    exact congrArg extendedSection (Prod.ext (smul_zero _).symm (congrFun (map_smul Q.map r ε) _)))

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
  (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ)

omit [T2Space Y] [ConnectedSpace Y] hu hu0 in
/-- **The equation of monopoles in a global gauge.** -/
theorem coe_add_fixedMap (hq : IsSmoothMap q) (w : FrameFields e.isFrame SpinorPair) :
    ⇑(freeOperator hn w + fixedMap hn hq hχ w) = -extendedSection
      (fixingAdjoint e.isFrame u χ (extendedSection.symm ⇑w).2,
        gradient e.isFrame u q (extendedSection.symm ⇑w).2 +
          fixingDirection e.isFrame u χ (extendedSection.symm ⇑w).1) := by
  rw [fixedMap, ← sub_eq_add_neg, sub_add_eq_sub_sub_swap, FrameFields.coe_sub,
    coe_freeOperator_sub hn hχ w, gradientSection, FrameFields.coe_mk, ← neg_add', ← map_add]
  exact congrArg (fun z => -extendedSection z) (Prod.ext (add_zero _) (add_comm _ _))

variable [CompleteSpace E] (hq : IsTame e.isFrame u q)

/-- The equation depends smoothly on the parameter of a family. -/
theorem isSmoothFamilyTerm_fixedMap (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    (c : FrameFields e.isFrame SpinorPair) : IsSmoothFamilyTerm hT fun ε w =>
      fixedMap hn (isTame_add hu hu0 hq (Q.isTame ε)).isSmoothMap hχ w + c := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hq' (ε : E) := isTame_add hu hu0 hq (Q.isTame ε)
  refine isSmoothFamilyTerm_of_affine (K := fun ε => fixedTerm hn (hq' ε).isSmoothMap hχ)
    (A := fun w => -familySection Q w) (fun ε => isSmoothTerm_fixedTerm hn hχ hu hu0 (hq' ε) hT)
    (fun n _ ε w v => ?_) (fun ε w => ?_) fun n w => ?_
  · simpa only [map_add] using (hasDerivAt_fixedMap hn (hq' ε).isSmoothMap hχ h n w v).add_const
      (hT.embed n c)
  · have h1 : gradientSection hn (hq' ε).isSmoothMap w =
        gradientSection hn (hq' 0).isSmoothMap w + familySection Q w ε := FrameFields.ext' (by
      rw [FrameFields.coe_add]
      refine .trans ?_ (extendedSection.map_add _ _)
      refine congrArg extendedSection (Prod.ext (add_zero _).symm ?_)
      show gradient e.isFrame u (q + Q.map ε) _ = gradient e.isFrame u (q + Q.map 0) _ + Q.map ε _
      rw [gradient_eq_add _ _ (q + Q.map ε), gradient_eq_add _ _ (q + Q.map 0), map_zero, add_zero,
        Pi.add_apply, add_assoc])
    rw [fixedMap, fixedMap, h1, LinearMap.neg_apply]
    abel
  · obtain ⟨C₁, h1⟩ := h.exists_norm_embed_le n
    obtain ⟨C₂, h2⟩ := exists_jetNorm_extendedSection_le e.isFrame n
    have hx := (isSmoothExtended_symm w.contMDiff).2
    obtain ⟨C₃, h3⟩ := Q.exists_pathNormNat_le n _ (isSmoothFamily_const hx)
    refine ⟨|C₁| * (|C₂| * C₃), fun δ => ?_⟩
    rw [LinearMap.neg_apply, map_neg, norm_neg, mul_assoc, mul_assoc]
    exact (h1 _).trans (mul_le_mul (le_abs_self _) ((h2 _ (isSmoothField_apply (Q.isTame δ).smooth
      hx)).trans (mul_le_mul (le_abs_self _) ((pathNormNat_const n _).symm.trans_le (h3 δ))
        (Real.sqrt_nonneg _) (abs_nonneg _))) (jetNorm_nonneg _ _) (abs_nonneg _))

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] hu hu0 hχ in
include hn in
/-- Pairs in the global gauge of the spinor of another one. -/
private theorem fixingAdjoint_eq {x y : Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (h : orbitAdjoint e.isFrame u 0 (y.1 - x.1, 0) = 0)
    (h' : ∫ z, ⟪spinorSMul (direction e.isFrame u z) Complex.I (x.2 z), y.2 z⟫
      ∂frameVolume e.toFun = 0) :
    fixingAdjoint e.isFrame u x.2 y = fixingAdjoint e.isFrame u x.2 x := by
  funext z
  have h1 := orbitAdjoint_add (u := u) hn (x := 0) ⟨contMDiff_const, contMDiff_const⟩ hx
    (k := (y.1 - x.1, 0)) ⟨hy.1.sub hx.1, contMDiff_const⟩ z
  have h2 (z : Y) : ⟪spinorSMul (direction e.isFrame u z) Complex.I (x.2 z), x.2 z⟫ = 0 := by
    rw [real_inner_comm, inner_spinorSMul_I]
  rw [h, Pi.zero_apply, add_zero, orbitAdjoint_zero] at h1
  rw [fixingAdjoint, fixingAdjoint, h', ← h1, orbitAdjoint_zero]
  simp [h2]

end Equation

/-- **Non-degenerate monopoles persist** in a family, and are unique in a global gauge. -/
theorem exists_monopole_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : TameFamily he u E) (hq : IsTame he u q) (hx : IsMonopole he u q x)
    (hN : IsNondegenerate he u q (blowUp e x)) : ∃ y : E → Field Y, (∀ ε, IsSmoothField (y ε)) ∧
      (∀ k, Tendsto (fun ε => fieldNorm e k (y ε - x)) (𝓝 0) (𝓝 0)) ∧
      (∀ᶠ ε in 𝓝 0, IsMonopole he u (q + Q.map ε) (y ε) ∧
        IsNondegenerate he u (q + Q.map ε) (blowUp e (y ε))) ∧
      ∃ r > 0, ∀ ε, ‖ε‖ < r → ∀ y', IsStationary he u (q + Q.map ε) y' →
        orbitAdjoint he u 0 (y'.1 - x.1, 0) = 0 → ∫ z, ⟪spinorSMul (direction he u z) Complex.I
          (x.2 z), y'.2 z⟫ ∂frameVolume e = 0 → fieldNorm e 2 (y' - x) < r → y' = y ε := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT : SolvableOperator (freeOperator (he := e.isFrame) hn) :=
    solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hq' (ε : E) := isTame_add hu hu0 hq (Q.isTame ε)
  have hχ := hx.smooth.2
  have hQ0 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  have hx0 : IsMonopole e.isFrame u (q + Q.map 0) x := hQ0.symm ▸ hx
  have hK : HasGaugeKernel e.isFrame u (q + Q.map 0) x :=
    hQ0.symm ▸ (isNondegenerate_blowUp_iff_hasGaugeKernel hu hu0 hq hx).1 hN
  have hpos := integral_norm_sq_pos e.isFrame hχ.continuous hx.spinor_ne_zero
  have h0 : ∫ y, ⟪x.2 y, x.2 y⟫ ∂frameVolume e.toFun ≠ 0 := by
    simpa only [real_inner_self_eq_norm_sq] using hpos.ne'
  -- the equation, with a constant that makes the monopole a zero
  set w₀ := MonopoleFloer.pairSection e hx.smooth
  set c := -(freeOperator hn w₀ + fixedMap hn (hq' 0).isSmoothMap hχ w₀) with hc
  have hF (ε : E) (w : FrameFields e.isFrame SpinorPair) :
      ⇑(freeOperator hn w + (fixedMap hn (hq' ε).isSmoothMap hχ w + c)) = -extendedSection
        (fixingAdjoint e.isFrame u x.2 (extendedSection.symm ⇑w).2 -
          fixingAdjoint e.isFrame u x.2 x, gradient e.isFrame u (q + Q.map ε)
            (extendedSection.symm ⇑w).2 + fixingDirection e.isFrame u x.2
              (extendedSection.symm ⇑w).1) := by
    rw [← add_assoc, hc, ← sub_eq_add_neg, FrameFields.coe_sub, coe_add_fixedMap, coe_add_fixedMap,
      symm_pairSection, hx0.gradient_eq_zero, fixingDirection_zero, ← neg_sub', ← map_sub,
      Prod.mk_sub_mk, add_zero, sub_zero]
  have hL (ε : E) (w v : FrameFields e.isFrame SpinorPair) : HasDerivAt
      (fun s : ℝ => hT.embed 2 (fixedMap hn (hq' ε).isSmoothMap hχ (w + s • v) + c))
      (hT.embed 2 (fixedTerm hn (hq' ε).isSmoothMap hχ w v)) 0 := by
    simpa only [map_add] using (hasDerivAt_fixedMap hn (hq' ε).isSmoothMap hχ hj 2 w v).add_const
      (hT.embed 2 c)
  obtain ⟨z, hz, hz0, hz1⟩ := (isSmoothFamilyTerm_fixedMap hu hu0 Q hn hχ hq hT c).exists_zeros
    (hasSmoothCore_freeOperator hu hu0 hn hT) (z₀ := w₀) (by rw [hc]; abel) (hL 0 w₀) fun v hv => by
      have h1 := congrArg DFunLike.coe hv
      rw [coe_add_fixedTerm, symm_pairSection] at h1
      exact FrameFields.ext' ((map_eq_zero_iff _ extendedSection.symm.injective).1
        (hK.eq_zero_of_fixedHessian hu hu0 (hq' 0) hx0.toIsStationary h0
          (isSmoothExtended_symm v.contMDiff)
          ((map_eq_zero_iff _ extendedSection.injective).1 (neg_eq_zero.1 h1))))
  have hy (ε : E) := isSmoothExtended_symm (z ε).contMDiff
  have hlim (m : ℕ) := tendsto_fieldNorm_of_embed hj hx.smooth m (hz m)
  have hpair := (tendsto_integral_inner e.isFrame (fun ε => (hy ε).2) hx.smooth (hlim 0)
    hχ).eventually_ne h0
  refine ⟨fun ε => (extendedSection.symm ⇑(z ε)).2, fun ε => (hy ε).2, hlim, ?_, ?_⟩
  · filter_upwards [hz0, hpair] with ε ⟨h1, h2⟩ h3
    have h4 := congrArg DFunLike.coe h1
    rw [hF] at h4
    have h5 : gradient e.isFrame u (q + Q.map ε) (extendedSection.symm ⇑(z ε)).2 +
        fixingDirection e.isFrame u x.2 (extendedSection.symm ⇑(z ε)).1 = 0 :=
      congrArg Prod.snd ((map_eq_zero_iff _ extendedSection.injective).1 (neg_eq_zero.1 h4))
    have h6 := eq_zero_of_fieldInner_fixingDirection hu hu0 h3 (hy ε).1 fun f hf => by
      rw [eq_neg_of_add_eq_zero_right h5, ← neg_one_smul ℝ, fieldInner_smul_left,
        fieldInner_gradient_orbitDirection hf hu hu0 (hq' ε) (hy ε).2, mul_zero]
    rw [h6, fixingDirection_zero, add_zero] at h5
    have hM : IsMonopole e.isFrame u (q + Q.map ε) (extendedSection.symm ⇑(z ε)).2 :=
      ⟨⟨(hy ε).2, h5⟩, fun h => h3 (by simp [h])⟩
    refine ⟨hM, (isNondegenerate_blowUp_iff_hasGaugeKernel hu hu0 (hq' ε) hM).2
      (hasGaugeKernel_of_fixed hu hu0 (hq' ε) hχ hM h3 fun h hh hh0 hh1 => ?_)⟩
    have h7 := h2 (MonopoleFloer.pairSection e hh) _ (hL ε (z ε) _) (FrameFields.ext' (by
      rw [coe_add_fixedTerm, symm_pairSection, fixedHessian, fixingDirection_zero, add_zero, hh0,
        hh1]
      simp))
    have h8 := symm_pairSection (e := e) hh
    rw [h7] at h8
    exact (congrArg Prod.snd h8).symm.trans (congrArg Prod.snd extendedSection.symm.map_zero)
  · obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 hz1
    obtain ⟨C, hC0, hC⟩ := exists_norm_embed_pairSection_sub_le hj hx.smooth 2
    refine ⟨min r (r / (C + 1)), lt_min hr (by positivity), fun ε hε y' hy' hy0 hy1 hyr => ?_⟩
    have h2 : ‖hT.embed 2 (MonopoleFloer.pairSection e hy'.smooth) - hT.embed 2 w₀‖ < r := by
      have h3 := (lt_div_iff₀ (by positivity)).1 (hyr.trans_le (min_le_right _ _))
      have h4 : 0 ≤ fieldNorm e.toFun 2 (y' - x) := Real.sqrt_nonneg _
      linarith [hC y' hy'.smooth]
    have h3 := h1 (y := (ε, hT.embed 2 (MonopoleFloer.pairSection e hy'.smooth))) (by
      rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
      exact max_lt (hε.trans_le (min_le_left _ _)) h2) _ rfl (FrameFields.ext' (by
        rw [hF, symm_pairSection, fixingAdjoint_eq hn hx.smooth hy'.smooth hy0 hy1, sub_self,
          hy'.gradient_eq_zero, fixingDirection_zero, add_zero]
        simp))
    have h4 := symm_pairSection (e := e) hy'.smooth
    rw [h3] at h4
    exact (congrArg Prod.snd h4).symm

end MonopoleFloer

open MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E}
  (hε : Tendsto ε atTop (𝓝 0))

include hε in
/-- **Non-degenerate monopoles persist**: there are monopoles near a given non-degenerate one for
all small changes of the perturbation, and they are unique up to gauge transformations. -/
theorem IsNondegenerate.exists_tendsto {x : MonopoleFloer.Field D.Slice}
    (hx : D.IsNondegenerate x) :
    ∃ x' : ℕ → MonopoleFloer.Field D.Slice, (∀ n, IsSmoothField (x' n)) ∧
      (∀ k, Tendsto (fun n => fieldNorm D.frame k (x' n - x)) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, (D.change Q (ε n)).IsNondegenerate (x' n)) ∧
      ∀ (φ : ℕ → ℕ) (y : ℕ → MonopoleFloer.Field D.Slice), StrictMono φ →
        (∀ n, IsStationary D.isLocalFrameOn D.field (D.change Q (ε (φ n))).perturbation (y n)) →
        (∀ k, Tendsto (fun n => fieldNorm D.frame k (y n - x)) atTop (𝓝 0)) →
          ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice,
            gaugeField D.isLocalFrameOn D.field g (y n) = x' (φ n) := by
  obtain ⟨z, hz, hzx, hzN, r, hr, hzu⟩ :=
    exists_monopole_family D.contMDiff_field D.field_ne_zero Q D.isTame hx.1 hx.2
  refine ⟨fun n => z (ε n), fun n => hz _, fun k => (hzx k).comp hε, hε.eventually hzN,
    fun φ y hφ hy hyx => ?_⟩
  obtain ⟨g, hg, hg1, hg2⟩ := exists_gaugeField_fixed (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero hx.1.smooth le_rfl (fun n => (hy n).smooth) (hyx 2)
      (integral_norm_sq_pos D.isLocalFrameOn hx.1.smooth.2.continuous hx.1.spinor_ne_zero)
  filter_upwards [hg1.eventually_lt_const hr, ((tendsto_zero_iff_norm_tendsto_zero.1 hε).comp
    hφ.tendsto_atTop).eventually_lt_const hr] with n h1 h2
  exact ⟨g n, hg n, hzu _ h2 _ ((hy n).gaugeField (D.change Q (ε (φ n))).isTame D.field_ne_zero
    (contMDiff_direction _ _ D.contMDiff_field D.field_ne_zero) (hg n)) (hg2 n).1 (hg2 n).2 h1⟩

end FurtherProofs.MonopoleKnot.SliceDatum
