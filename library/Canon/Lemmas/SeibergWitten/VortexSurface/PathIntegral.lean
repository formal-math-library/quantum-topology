/-
Integration by parts on the product of the line with a closed three-manifold.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus

/-!
# Integration by parts on the product

On the product of the line with a closed framed three-manifold the integral of a derivative of a
function with compact support, and the commutators of the derivatives, are of lower order. So the
integral of a skew form on two derivatives is of lower order too.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_integral_pathDeriv_le`: integrals of derivatives.
* `SeibergWitten.VortexSurface.exists_norm_pathDerivs_sub_le`: commutators.
* `SeibergWitten.VortexSurface.exists_abs_integral_skew_le`: skew forms on two derivatives.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative in the direction of the line. -/
theorem pathDeriv_unit_zero (f : ℝ → Y → W) (t : ℝ) (y : Y) :
    pathDeriv e f t y (unit 0) = deriv (fun s => f s y) t := by
  simp [VortexSurface.pathDeriv, unit]

/-- The derivatives along the frame of the three-manifold. -/
theorem pathDeriv_unit_succ (f : ℝ → Y → W) (t : ℝ) (y : Y) (k : Fin 3) :
    pathDeriv e f t y (unit k.succ) = frameDeriv e k (f t) y := by
  fin_cases k <;> simp [VortexSurface.pathDeriv, unit]

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he in
/-- The derivatives of a smooth function are smooth. -/
theorem contMDiff_pathDeriv {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) (h : ℍ[ℝ]) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => pathDeriv e f p.1 p.2 h := by
  have h1 (i : Fin 3) := IsSmoothFunctionFamily.frameDeriv he hf i
  exact ((((IsSmoothFunctionFamily.deriv hf).const_smul h.re).add ((h1 0).const_smul h.imI)).add
    ((h1 1).const_smul h.imJ)).add ((h1 2).const_smul h.imK)

include he in
/-- The derivatives of a test field. -/
theorem IsTestField.pathDeriv {Ω : Set (ℝ × Y)} {f : ℝ → Y → W} (hf : IsTestField Ω f) (h : ℍ[ℝ]) :
    IsTestField Ω fun t y => pathDeriv e f t y h := by
  have h1 : tsupport (fun p : ℝ × Y => VortexSurface.pathDeriv e f p.1 p.2 h) ⊆
      tsupport fun p : ℝ × Y => f p.1 p.2 := by
    refine closure_minimal (fun p hp => ?_) (isClosed_tsupport _)
    by_contra h2
    refine hp ((congrFun (pathDeriv_congr (g := fun _ _ => 0)
      (notMem_tsupport_iff_eventuallyEq.1 h2)) h).trans ?_)
    simp [VortexSurface.pathDeriv, frameDeriv_fun_const]
  exact ⟨contMDiff_pathDeriv he hf.1 h, hf.2.1.mono' ((subset_tsupport _).trans h1),
    h1.trans hf.2.2⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Products of a test field and a smooth function. -/
theorem IsTestField.bilin {W' Z : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : W →L[ℝ] W' →L[ℝ] Z) {Ω : Set (ℝ × Y)}
    {f : ℝ → Y → W} {g : ℝ → Y → W'} (hf : IsTestField Ω f)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W') ∞ fun p : ℝ × Y => g p.1 p.2) :
    IsTestField Ω fun t y => B (f t y) (g t y) := by
  have h1 : Function.support (fun p : ℝ × Y => B (f p.1 p.2) (g p.1 p.2)) ⊆
      Function.support fun p : ℝ × Y => f p.1 p.2 := fun p hp h2 => hp (by
    have h3 : f p.1 p.2 = 0 := h2
    simp [h3])
  exact ⟨LargeField.isSmoothFunctionFamily_bilin B hf.1 hg, hf.2.1.mono h1,
    (closure_mono h1).trans hf.2.2⟩

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
include he in
/-- The derivatives of a function that does not depend on the time are bounded. -/
theorem exists_norm_pathDeriv_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Y → W}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f) :
    ∃ B, 0 ≤ B ∧ ∀ k t y, ‖pathDeriv e (fun _ => f) t y (unit k)‖ ≤ B := by
  have hB (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf).continuous.continuousOn
  choose B hB using hB
  refine ⟨∑ k, |B k|, by positivity, fun k t y => ?_⟩
  cases k using Fin.cases with
  | zero =>
    rw [pathDeriv_unit_zero, deriv_const, norm_zero]
    positivity
  | succ k =>
    rw [pathDeriv_unit_succ]
    exact ((hB k y trivial).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))

omit [T2Space Y] in
include he in
/-- Test fields are integrable. -/
theorem IsTestField.integrable {Ω : Set (ℝ × Y)} {f : ℝ → Y → W} (hf : IsTestField Ω f) :
    Integrable (fun p : ℝ × Y => f p.1 p.2) (volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  exact hf.1.continuous.integrable_of_hasCompactSupport hf.2.1

include he in
/-- **Integrals of derivatives** are of lower order. -/
theorem exists_abs_integral_pathDeriv_le : ∃ C, 0 ≤ C ∧ ∀ (f : ℝ → Y → ℝ) (k : Fin 4),
    IsTestField Set.univ f → |∫ p : ℝ × Y, pathDeriv e f p.1 p.2 (unit k)
      ∂(volume.prod (frameVolume e))| ≤
        C * ∫ p : ℝ × Y, |f p.1 p.2| ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have hB (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDivergence he k).continuous.continuousOn
  choose B hB using hB
  refine ⟨∑ k, |B k|, by positivity, fun f k hf => ?_⟩
  have h0 : 0 ≤ ∫ p : ℝ × Y, |f p.1 p.2| ∂(volume.prod (frameVolume e)) :=
    integral_nonneg fun _ => abs_nonneg _
  have h1 := (hf.pathDeriv he (unit k)).integrable he
  cases k using Fin.cases with
  | zero =>
    have hc {g : ℝ → Y → ℝ} (hg : IsTestField Set.univ g) (y : Y) : Integrable fun t => g t y :=
      Continuous.integrable_of_hasCompactSupport
        (hg.1.continuous.comp (continuous_id.prodMk continuous_const))
        (HasCompactSupport.intro (hg.2.1.isCompact.image continuous_fst) fun t ht => by
          by_contra h
          exact ht ⟨(t, y), subset_tsupport _ h, rfl⟩)
    have h2 (y : Y) : ∫ t, VortexSurface.pathDeriv e f t y (unit 0) = 0 :=
      integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => f t y)
        (fun t => by
          rw [pathDeriv_unit_zero]
          exact (IsSmoothFunctionFamily.differentiableAt hf.1 y t).hasDerivAt)
        (hc (hf.pathDeriv he (unit 0)) y) (hc hf y)
    rw [integral_prod_symm _ h1]
    simp only [h2, integral_zero, abs_zero]
    positivity
  | succ k =>
    have h2 : IsTestField Set.univ fun t y => frameDivergence he k y * f t y :=
      ⟨((contMDiff_frameDivergence he k).comp contMDiff_snd).mul hf.1, hf.2.1.mul_left,
        Set.subset_univ _⟩
    have h3 : ∫ p : ℝ × Y, VortexSurface.pathDeriv e f p.1 p.2 (unit k.succ)
        ∂(volume.prod (frameVolume e)) =
          -∫ p : ℝ × Y, frameDivergence he k p.2 * f p.1 p.2 ∂(volume.prod (frameVolume e)) := by
      rw [eq_neg_iff_add_eq_zero, ← integral_add h1 (h2.integrable he)]
      refine (integral_prod _ (h1.add (h2.integrable he))).trans
        (integral_eq_zero_of_ae (ae_of_all _ fun t => ?_))
      simp only [pathDeriv_unit_succ]
      exact integral_frameDeriv_add_frameDivergence_smul he k
        ((IsSmoothFunctionFamily.contMDiff hf.1 t).of_le (by simp))
        (HasCompactSupport.of_compactSpace _)
    rw [h3, abs_neg, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (h2.integrable he).abs
      ((hf.integrable he).abs.const_mul _) fun p => ?_)
    simp only [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact ((hB k p.2 trivial).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
include he in
/-- **Commutators of derivatives** are of order one. -/
theorem exists_norm_pathDerivs_sub_le (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ C, 0 ≤ C ∧ ∀ (f : ℝ → Y → W) (j k : Fin 4),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => f p.1 p.2) → ∀ t y,
        ‖pathDerivs e f [j, k] t y - pathDerivs e f [k, j] t y‖ ≤
          C * ∑ l, ‖pathDeriv e f t y (unit l)‖ := by
  have hB (i j k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_structureFunction he i j k).continuous.continuousOn
  choose B hB using hB
  have hC : 0 ≤ ∑ i, ∑ j, ∑ k, |B i j k| := by positivity
  refine ⟨∑ i, ∑ j, ∑ k, |B i j k|, hC, fun f j k hf t y => ?_⟩
  have h0 : 0 ≤ (∑ i, ∑ j, ∑ k, |B i j k|) * ∑ l, ‖VortexSurface.pathDeriv e f t y (unit l)‖ := by
    positivity
  have h1 (j : Fin 3) : pathDerivs e f [0, j.succ] t y - pathDerivs e f [j.succ, 0] t y = 0 := by
    simp only [pathDerivs, pathDeriv_unit_zero, pathDeriv_unit_succ]
    rw [sub_eq_zero]
    exact deriv_frameDeriv hf j t y
  cases j using Fin.cases with
  | zero =>
    cases k using Fin.cases with
    | zero => simpa using h0
    | succ k => rwa [h1, norm_zero]
  | succ j =>
    cases k using Fin.cases with
    | zero => rwa [← neg_sub, h1, neg_zero, norm_zero]
    | succ k =>
      have h2 : pathDerivs e f [j.succ, k.succ] t y - pathDerivs e f [k.succ, j.succ] t y =
          ∑ l, structureFunction he j k l y • frameDeriv e l (f t) y := by
        simp only [pathDerivs, pathDeriv_unit_succ]
        exact frameDeriv_frameDeriv_sub he j k (IsSmoothFunctionFamily.contMDiff hf t) y
      rw [h2, Finset.mul_sum, Fin.sum_univ_succ (n := 3)]
      refine (norm_sum_le _ _).trans ?_
      refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_smul, pathDeriv_unit_succ]
      refine mul_le_mul_of_nonneg_right (((hB j k l y trivial).trans (le_abs_self _)).trans ?_)
        (norm_nonneg _)
      calc |B j k l| ≤ ∑ l, |B j k l| :=
            Finset.single_le_sum (f := fun l => |B j k l|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ l)
        _ ≤ ∑ k, ∑ l, |B j k l| := Finset.single_le_sum (f := fun k => ∑ l, |B j k l|)
              (fun _ _ => by positivity) (Finset.mem_univ k)
        _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ k, ∑ l, |B j k l|)
              (fun _ _ => by positivity) (Finset.mem_univ j)

include he in
/-- **A skew form on two derivatives** has an integral of lower order. -/
theorem exists_abs_integral_skew_le (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ C, 0 ≤ C ∧ ∀ (B : W →L[ℝ] W →L[ℝ] ℝ) (b : ℝ) (V : ℝ → Y → W) (j k : Fin 4),
      (∀ x y, B x y = -B y x) → 0 ≤ b → (∀ x y, |B x y| ≤ b * ‖x‖ * ‖y‖) → IsTestField Set.univ V →
        |∫ p : ℝ × Y, B (pathDeriv e V p.1 p.2 (unit j)) (pathDeriv e V p.1 p.2 (unit k))
          ∂(volume.prod (frameVolume e))| ≤ C * b * ∫ p : ℝ × Y,
            ‖V p.1 p.2‖ * ∑ l, ‖pathDeriv e V p.1 p.2 (unit l)‖ ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_integral_pathDeriv_le he
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_pathDerivs_sub_le he W
  refine ⟨2 * C₁ + C₂, by positivity, fun B b V j k hB hb hBb hV => ?_⟩
  set I := ∫ p : ℝ × Y, ‖V p.1 p.2‖ * ∑ l, ‖VortexSurface.pathDeriv e V p.1 p.2 (unit l)‖
    ∂(volume.prod (frameVolume e))
  have hD (k : Fin 4) := hV.pathDeriv he (unit k)
  set F : Fin 4 → ℝ → Y → ℝ := fun k t y => B (V t y) (VortexSurface.pathDeriv e V t y (unit k))
  set R : ℝ → Y → ℝ := fun t y =>
    B (V t y) (pathDerivs e V [j, k] t y - pathDerivs e V [k, j] t y)
  have hF (k : Fin 4) : IsTestField Set.univ (F k) := hV.bilin B (hD k).1
  have hR : IsTestField Set.univ R :=
    hV.bilin B (((hD k).pathDeriv he _).1.sub ((hD j).pathDeriv he _).1)
  have hI0 : Integrable (fun p : ℝ × Y => ‖V p.1 p.2‖ *
      ∑ l, ‖VortexSurface.pathDeriv e V p.1 p.2 (unit l)‖) (volume.prod (frameVolume e)) :=
    (hV.1.continuous.norm.mul (continuous_finsetSum _ fun l _ =>
      (hD l).1.continuous.norm)).integrable_of_hasCompactSupport (hV.2.1.norm.mul_right)
  have hI (k : Fin 4) : ∫ p : ℝ × Y, |F k p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ b * I := by
    rw [← integral_const_mul]
    refine integral_mono ((hF k).integrable he).abs (hI0.const_mul _) fun p => ?_
    refine (hBb _ _).trans ?_
    rw [mul_assoc]
    gcongr
    exact Finset.single_le_sum (f := fun l => ‖VortexSurface.pathDeriv e V p.1 p.2 (unit l)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have h3 (t : ℝ) (y : Y) : 2 * B (VortexSurface.pathDeriv e V t y (unit j))
      (VortexSurface.pathDeriv e V t y (unit k)) = VortexSurface.pathDeriv e (F k) t y (unit j) -
        VortexSurface.pathDeriv e (F j) t y (unit k) - R t y := by
    rw [pathDeriv_bilin B (hV.1.mdifferentiableAt (by simp)) ((hD k).1.mdifferentiableAt (by simp)),
      pathDeriv_bilin B (hV.1.mdifferentiableAt (by simp)) ((hD j).1.mdifferentiableAt (by simp)),
      hB (VortexSurface.pathDeriv e V t y (unit k))]
    simp only [R, pathDerivs, map_sub]
    ring
  have h4 : |∫ p : ℝ × Y, R p.1 p.2 ∂(volume.prod (frameVolume e))| ≤ C₂ * b * I := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hR.integrable he).abs
      (hI0.const_mul _) fun p => ?_)
    refine (hBb _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (h2 V j k hV.1 p.1 p.2) (by positivity)).trans (le_of_eq ?_)
    ring
  have i1 := ((hF k).pathDeriv he (unit j)).integrable he
  have i2 := ((hF j).pathDeriv he (unit k)).integrable he
  have h5 := integral_sub (i1.sub i2) (hR.integrable he)
  have h5' := integral_sub i1 i2
  have h8 := integral_const_mul (μ := volume.prod (frameVolume e)) 2 fun p : ℝ × Y =>
    B (VortexSurface.pathDeriv e V p.1 p.2 (unit j)) (VortexSurface.pathDeriv e V p.1 p.2 (unit k))
  simp only [h3] at h8
  have h6 := (h1 _ j (hF k)).trans (mul_le_mul_of_nonneg_left (hI k) hC₁)
  have h7 := (h1 _ k (hF j)).trans (mul_le_mul_of_nonneg_left (hI j) hC₁)
  simp only [Pi.sub_apply] at h5
  rw [h8, h5'] at h5
  rw [abs_le] at h4 h6 h7 ⊢
  constructor <;> nlinarith

end SeibergWitten.VortexSurface
