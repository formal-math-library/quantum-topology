/-
The levels of large perturbations along slow paths of metrics.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SolutionValue
import Canon.Lemmas.MonopoleFloer.Levels.StationaryDerivative
import Canon.Lemmas.SeibergWitten.LargeField.FormEnergy
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Levels along slow paths

Along a slow path of metrics the levels of stationary pairs with a large perturbation change slowly:
the constants depend only on the bounds of the frames and of their first derivatives.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_slope_le_of_isSlow`: the slopes of the levels.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open Set Manifold MonopoleFloer MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten
open SeibergWitten.LargeField FarTopology.InstantonClosed

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- The derivative of the value of a stationary pair is bounded by its energy. -/
private theorem exists_abs_derivative_le (K : ℝ) :
    ∃ C > 0, ∀ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (v l : Y → Fin 3 → ℝ), HasFrameBounds he u v K →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l → (∀ y, l y ⬝ᵥ v y = -1) → (∀ y k, |l y k| ≤ K) →
        ∀ r ≥ C, ∀ x, IsSmoothField x → IsPath he u v 0 r (fun _ => (x.1, (√r)⁻¹ • x.2)) →
          (∀ y, ‖((√r)⁻¹ • x.2) y‖ ^ 2 ≤ 2) →
          let I := ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e
          1 ≤ I + C ∧ -∫ y, v y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e ≤ C * (I + C) ∧
            ∀ c ≥ 0, ∀ (f : Y → Fin 3 → ℝ) (A : Y → Fin 3 → Fin 3 → ℝ), (∀ y k, |f y k| ≤ r * c) →
              (∀ y j k, |A y j k| ≤ c) →
              |1 / 4 * ∫ y, f y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y)
                  ∂frameVolume e -
                1 / 2 * ∫ y, ∑ j, ∑ k, A y j k * ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv he u y
                  (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) j⟫ ∂frameVolume e| ≤
                C * (r * c) * (I + C) := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_le_of_dotProduct_eq_neg_one (Y := Y) K
  refine ⟨5 * C + 5 * |K| + 5 * |K| ^ 3, by positivity,
    fun e he u v l h hl hlv hlK r hr x hs hx hx2 => ?_⟩
  have := isFiniteMeasure_frameVolume he
  have hK : 0 ≤ K := measureReal_nonneg.trans h.volume_le
  rw [abs_of_nonneg hK] at hr ⊢
  set B := 5 * C + 5 * K + 5 * K ^ 3 with hB
  have hK3 : 0 ≤ K ^ 3 := by positivity
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h0, h2, h3⟩ := hC e he u v l h hl hlv hlK r (by linarith) (x.1, (√r)⁻¹ • x.2) hx hx2
  set φ : Y → ℍ[ℝ] := (√r)⁻¹ • x.2
  have hφ : √r • φ = x.2 := smul_inv_smul₀ (Real.sqrt_pos.2 hr0).ne' _
  have hφs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := (isPath_const_iff.1 hx).1.2
  have hF (k : Fin 3) : Continuous fun y => starCurvature he u x.1 y k :=
    ((isSmoothFunctionFamily_starCurvature (he := he) h.contMDiff_direction
      (isSmoothFunctionFamily_const hs.1) k).contMDiff 0).continuous
  have i1 : Integrable (fun y => ∑ k, |starCurvature he u x.1 y k|) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => (hF k).abs)
  have i2 : Integrable (fun y => gradientNorm he u (fun _ => x.1) (fun _ => φ) 0 y ^ 2)
      (frameVolume e) := integrable_frameVolume he
    ((isSmoothFunctionFamily_gradientNorm_sq (he := he) h.contMDiff_direction
      (isSmoothFunctionFamily_const hs.1)
        (isSmoothFunctionFamily_const hφs)).contMDiff 0).continuous
  set I := ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e
  replace h1 : 1 ≤ I + C := h1
  replace h2 : ∫ y, ∑ k, |starCurvature he u x.1 y k| ∂frameVolume e ≤ C * (I + C) := h2
  replace h3 : ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => φ) 0 y ^ 2 ∂frameVolume e ≤
    C * (I + C) := h3
  have hCB : C * (I + C) ≤ B * (I + B) := by
    refine mul_le_mul ?_ ?_ ?_ ?_ <;> linarith
  refine ⟨by linarith, h0.trans hCB, fun c hc f A hf hA => ?_⟩
  have h4 : |∫ y, f y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e| ≤
      r * c * (C * (I + C) + 18 * K ^ 3) := by
    refine (norm_integral_le_of_norm_le ((i1.add (integrable_const (18 * K ^ 2))).const_mul (r * c))
      (ae_of_all _ fun y => (norm_sum_le_of_le _ (f := fun k => f y k * (starCurvature he u x.1 y -
        starCurvature he u 0 y) k) fun k _ => (norm_mul_le _ _).trans (mul_le_mul (hf y k)
          ((abs_sub _ _).trans (add_le_add le_rfl (h.abs_starCurvature_zero_le y k)))
            (norm_nonneg _) (by positivity))).trans_eq ?_)).trans ?_
    · rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp
      ring_nf
      simp
    · rw [integral_const_mul, integral_add' i1 (integrable_const _), integral_const, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add h2 ?_) (by positivity)
      exact (mul_le_mul_of_nonneg_right h.volume_le (by positivity)).trans_eq (by ring)
  have h5 : |∫ y, ∑ j, ∑ k, A y j k * ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv he u y (x.1 y)
      (x.2 y) (fun i => frameDeriv e i x.2 y) j⟫ ∂frameVolume e| ≤
        r * c * (9 * K + 9 / 2 * (C * (I + C))) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (((integrable_const (9 : ℝ)).add
      (i2.const_mul (9 / 2))).const_mul (r * c)) (ae_of_all _ fun y => ?_)).trans ?_
    · have h6 (j : Fin 3) : spinorDeriv he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) j =
          √r • covariantPath he u (fun _ => x.1) (some j) (fun _ => φ) 0 y := by
        rw [← hφ]
        exact (covariantPath_some (a := fun _ => x.1) (f := fun _ => √r • φ) j 0 y).symm.trans
          (congrFun (congrFun (covariantPath_const_smul _ _
            (isSmoothFunctionFamily_const hφs)) 0) y)
      set g := gradientNorm he u (fun _ => x.1) (fun _ => φ) 0 y
      have h7 (j k : Fin 3) : ‖A y j k * ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv he u y (x.1 y)
          (x.2 y) (fun i => frameDeriv e i x.2 y) j⟫‖ ≤ c * (r * (1 + 1 / 2 * g ^ 2)) := by
        rw [norm_mul]
        refine mul_le_mul (hA y j k) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) hc
        rw [h6, ← hφ, Pi.smul_apply, norm_mul, norm_smul, norm_smul, norm_imQ (by simp), one_mul,
          mul_mul_mul_comm, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.mul_self_sqrt hr0.le]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (norm_covariantPath_le _ _ _)
          (norm_nonneg _)).trans ?_) hr0.le
        linarith [hx2 y, two_mul_le_add_sq ‖φ y‖ g]
      refine (norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun k _ => h7 j k).trans_eq ?_
      simp
      ring
    · rw [integral_const_mul, integral_add' (integrable_const _) (i2.const_mul _), integral_const,
        integral_const_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [h.volume_le]
  have h6 : C * (I + C) * 5 + 5 * K + 5 * K ^ 3 ≤ B * (I + B) := by nlinarith
  have h7 : 1 / 4 * (C * (I + C) + 18 * K ^ 3) + 1 / 2 * (9 * K + 9 / 2 * (C * (I + C))) ≤
      B * (I + B) := by
    linarith [mul_nonneg hC0.le (by linarith : 0 ≤ I + C)]
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ r * c)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end SeibergWitten.LargeField

namespace FurtherProofs.MonopoleKnot.DataPath

/-- The level and its slope from the value and its derivative. -/
private theorem slope_le {r B c I V V' : ℝ} (hr : 0 < r) (hB : 0 < B) (hc : 0 ≤ c)
    (h : 1 ≤ I + B) (hV : |V - r / 4 * I| ≤ r / 8 * (I + B))
    (hV' : |V'| ≤ B * (r * c) * (I + B)) :
    |(Real.pi * r)⁻¹ * V'| ≤ 8 * B * c * ((Real.pi * r)⁻¹ * V + 8 * B) ∧
      -(8 * B) ≤ (Real.pi * r)⁻¹ * V := by
  have hπ := Real.pi_gt_three
  have hpr : 0 < Real.pi * r := by positivity
  set w := (Real.pi * r)⁻¹ * V with hw
  have hVw : V = Real.pi * r * w := (mul_inv_cancel_left₀ hpr.ne' V).symm
  have h1 : I + B ≤ 8 * Real.pi * (w + B) := by
    have h2 := (abs_le.1 hV).1
    rw [hVw] at h2
    have h3 : 0 ≤ r * (8 * Real.pi * w + B - I) := by linarith
    have h4 := nonneg_of_mul_nonneg_right h3 hr
    have h5 := mul_le_mul_of_nonneg_right hπ.le hB.le
    linarith
  have h2 : 0 < w + B :=
    (mul_pos_iff_of_pos_left (by positivity)).1 (by linarith : 0 < 8 * Real.pi * (w + B))
  refine ⟨?_, by linarith⟩
  rw [abs_mul, abs_inv, abs_of_pos hpr, inv_mul_le_iff₀ hpr]
  refine hV'.trans ?_
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B * (r * c))
  have h4 := mul_le_mul_of_nonneg_left (by linarith : w + B ≤ w + 8 * B)
    (by positivity : 0 ≤ Real.pi * r * (8 * B * c))
  linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The slopes of the levels** along a slow path, for large perturbations. -/
theorem exists_slope_le_of_isSlow (K : ℝ) : ∃ C ≥ 0, ∀ (P : DataPath Y) l c, P.IsSlow l K c →
    ∀ S : Set ℤ, S.Finite → ∃ r₀ > 0, ∀ r ≥ r₀, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x,
      IsStationary ((P.scale r).datum t).isLocalFrameOn ((P.scale r).datum t).field
        ((P.scale r).datum t).perturbation x →
      ∀ T ∈ symmOps _, ‖T - ((P.scale r).datum t).zeroPart x‖ ≤ 1 →
      ∀ m, ((P.scale r).datum t).HasFlow T m → ∀ k ∈ S,
        let w := (P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) (fun _ => 0) t x (m - k)
        |deriv w t| ≤ C * c * (w t + C) ∧ -C ≤ w t := by
  borelize Y
  obtain ⟨B, hB0, hB⟩ := LargeField.exists_abs_derivative_le (Y := Y) K
  refine ⟨8 * B, by positivity, fun P l c h S hS => ?_⟩
  obtain ⟨D, hD0, hD⟩ := P.exists_abs_chernSimonsDirac_add_le_of_isPath
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) P.contMDiff_form
    (fun t y => (h.hasFrameBounds t).dotProduct_self y) (b := fun _ _ => 0) contMDiff_const
  obtain ⟨N, hN⟩ := (hS.image fun k : ℤ => 2 * Real.pi ^ 2 * |(k : ℝ)|).bddAbove
  have hc : 0 ≤ c := (abs_nonneg _).trans (h.abs_strain_le 0 (Classical.arbitrary Y) 0 0)
  refine ⟨D + B + (16 * (D * (D + B))) ^ 2 + 16 * |N|, by positivity,
    fun r hr t ht x hx T hT hTZ m hm k hk => ?_⟩
  have h1 : 0 ≤ (16 * (D * (D + B))) ^ 2 := by positivity
  have hN0 := abs_nonneg N
  have hr0 : 0 < r := by linarith
  have hq : ((P.scale r).datum t).perturbation = LargeField.perturbation (P.form t) 0 r :=
    funext fun _ => Prod.ext
      (funext fun y => funext fun k => (sub_zero (r * P.form t y k)).symm) rfl
  have hx' := isPath_of_isStationary hr0 (hq ▸ hx)
  obtain ⟨h2, h3⟩ := hD t ht r (by linarith) (P.scale r) t rfl rfl x hx.smooth hx'
  have h4 := h3 T hT hTZ m hm
  obtain ⟨h5, h6, h7⟩ := hB _ _ _ _ (l t) (h.hasFrameBounds t) (contMDiff_slice h.contMDiff t)
    (h.dotProduct_form t) (h.abs_le t) r (by linarith) x hx.smooth hx' h2
  -- the perturbation is the curl of `r l`
  have hl : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => (r • l p.1) p.2 :=
    (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp h.contMDiff
  have hdl (s : ℝ) (k : Fin 3) (y : Y) : frameCurl ((P.scale r).isLocalFrameOn s)
      (fun k y => (r • l s) y k) k y = (P.scale r).form s y k := by
    refine (frameCurl_const_mul (P.isLocalFrameOn s) r (fun j => ((contMDiff_pi_space.1
      (contMDiff_slice h.contMDiff s) j) y).mdifferentiableAt (by simp)) k).trans ?_
    rw [h.frameCurl_eq]
    rfl
  have hDirac :
      diracOperator ((P.scale r).isLocalFrameOn t) ((P.scale r).datum t).field x.1 x.2 = 0 :=
    funext fun y => (add_zero _).symm.trans (congrFun (congrArg Prod.snd hx.gradient_eq_zero) y)
  have h8 := SliceDatum.value_eq_integral (D := (P.scale r).datum t) (c := r • P.form t)
    (l := r • l t) rfl (hl.comp (contMDiff_const.prodMk contMDiff_id)) (fun y k => hdl t k y)
      hx.smooth hDirac (m - k)
  have h9 := ((P.scale r).hasDerivAt_value_of_diracOperator_eq_zero hl hdl hx.smooth hDirac
    (m - k)).const_mul (Real.pi * r)⁻¹ |>.add_const 0
  have h10 (y : Y) (k : Fin 3) : (P.scale r).formSpeed (fun t => r • l t) t y k =
      r * P.formSpeed l t y k := by
    simp only [formSpeed, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]
    exact deriv_const_mul_field r
  have h11 := h7 c hc ((P.scale r).formSpeed (fun t => r • l t) t) (P.strain t) (fun y k => by
    rw [h10, abs_mul, abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left (h.abs_formSpeed_le t y k) hr0.le) (h.abs_strain_le t)
  set I := ∫ y, l t y ⬝ᵥ (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
    starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t)
  replace h5 : 1 ≤ I + B := h5
  replace h6 : -∫ y, P.form t y ⬝ᵥ starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y
    ∂frameVolume (P.frame t) ≤ B * (I + B) := h6
  -- the level is nearly the integral
  have h12 : ∫ y, (r • l t) y ⬝ᵥ (starCurvature (P.isLocalFrameOn t) (P.datum t).field x.1 y -
      starCurvature (P.isLocalFrameOn t) (P.datum t).field 0 y) ∂frameVolume (P.frame t) =
        r * I := by
    simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul]
    exact integral_const_mul r _
  set Z := chernSimonsDirac (P.isLocalFrameOn t) (P.datum t).field (x.1, 0)
  replace h8 : ((P.scale r).datum t).value x (m - k) =
    Z + 2 * Real.pi ^ 2 * (m - k : ℤ) + 1 / 4 * (r * I) :=
      h8.trans (congrArg (fun a => Z + 2 * Real.pi ^ 2 * (m - k : ℤ) + 1 / 4 * a) h12)
  replace h4 : |Z + 2 * Real.pi ^ 2 * m| ≤ D * (√r * (D - ∫ y, P.form t y ⬝ᵥ starCurvature
    (P.isLocalFrameOn t) (P.datum t).field x.1 y ∂frameVolume (P.frame t))) := h4
  have h13 : |((P.scale r).datum t).value x (m - k) - r / 4 * I| ≤ r / 8 * (I + B) := by
    have h14 : 2 * Real.pi ^ 2 * |(k : ℝ)| ≤ N := hN ⟨k, hk, rfl⟩
    have h15 : 16 * (D * (D + B)) ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
    have h16 : D * (√r * (D - ∫ y, P.form t y ⬝ᵥ starCurvature (P.isLocalFrameOn t)
        (P.datum t).field x.1 y ∂frameVolume (P.frame t))) ≤ r / 16 * (I + B) := by
      have h17 : D * (D + B) * √r ≤ r / 16 := by
        have := mul_le_mul_of_nonneg_right h15 (Real.sqrt_nonneg r)
        rw [Real.mul_self_sqrt hr0.le] at this
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h17 (by linarith))
      have h18 : D ≤ D * (I + B) := le_mul_of_one_le_right hD0.le h5
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith :
        _ ≤ (D + B) * (I + B)) (Real.sqrt_nonneg r)) hD0.le).trans_eq (by ring)
    have h17 : |2 * Real.pi ^ 2 * (k : ℝ)| ≤ r / 16 * (I + B) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [le_abs_self N]
    have h18 := (abs_sub _ _).trans (add_le_add (h4.trans h16) h17)
    refine (congrArg abs ?_).trans_le (h18.trans_eq ?_)
    · rw [h8]
      push_cast
      ring
    · ring
  have h14 := slope_le hr0 hB0 hc h5 h13 h11
  have h15 : (P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) (fun _ => 0) t x (m - k) t =
      (Real.pi * r)⁻¹ * ((P.scale r).datum t).value x (m - k) :=
    (add_zero _).trans (congrArg (fun z => (Real.pi * r)⁻¹ * ((P.scale r).datum t).value z (m - k))
      transfer_self)
  change |deriv _ _| ≤ _ * (_ + _) ∧ _ ≤ _
  rw [h15]
  exact ⟨(congrArg abs h9.deriv).trans_le h14.1, h14.2⟩

end FurtherProofs.MonopoleKnot.DataPath
