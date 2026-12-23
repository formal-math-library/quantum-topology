/-
The rest terms of a holomorphic curve on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.SquareIntegrable
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The rest terms on a wide strip

The linearised equation of a holomorphic curve is the operator on a wide strip, up to rest terms in
the layers between the edges and the barriers. There they contain an eighth of the derivative in the
time and bounded multiples of the function. The energy of the operator bounds both.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.exists_norm_rest_le`: the bound for the rest terms.
-/

open Complex FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h : ℝ} {p q q' : Fin g → Bool → ℝ}
  {X : WideCurve Y g} {a : ℂ → EuclideanSpace ℂ (Fin g)}

/-- The layers are in the part of the strip over which the sheets are. -/
private theorem mem_stripPart (hr : 0 < r) (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hZ : X.Z ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}) {z : ℂ} {j : Fin g}
    (hz : z.re ∈ Icc (p j false) (p j true) \ Icc 0 1) : z ∈ stripPart r X.Z q' j := by
  have h1 := hX.hasBarriers.left j
  have h2 := hX.hasBarriers.right j
  exact ⟨fun h => hz.2 (Ioo_subset_Icc_self (hZ h)), by linarith [hz.1.1], by linarith [hz.1.2]⟩

/-- The rest terms at a point. -/
private theorem norm_rest_apply_le (hK : 0 ≤ K) (hX : X.IsWide he u K κ A r ℓ α β h p q q') (z : ℂ)
    (j : Fin g) : ‖X.rest p a z j‖ ≤ ‖fderiv ℝ a z I j‖ / 8 + K * ‖a z j‖ := by
  have h0 : X.rest p a z j = {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1}.indicator
    (fun z => X.operator a z j - wideOperator X.S X.m X.c a z j) z := rfl
  by_cases hz : z ∈ {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1}
  · have h2 := (hX.isWideLift.norm_layer_le hz.2 j (fderiv ℝ a z I)).1
    have h3 := (hX.isWideLift.norm_layer_le hz.2 j (a z)).2.1
    have h4 : X.rest p a z j = (X.A z (fderiv ℝ a z I) - fderiv ℝ a z I) j +
        (X.C z (a z) - wallField X.m X.c (z.re, z.im) (a z)) j := by
      rw [h0, indicator_of_mem hz]
      have h5 : wideField X.S X.m X.c z = wallField X.m X.c (z.re, z.im) := by
        rw [wideField, indicator_of_notMem (by exact hz.2), zero_add]
      rw [operator, DiscSurface.planeOperator, wideOperator, h5]
      simp
      ring
    rw [h4]
    exact (norm_add_le _ _).trans (add_le_add h2 h3)
  · rw [h0, indicator_of_notMem hz, norm_zero]
    positivity

/-- Linear maps that depend continuously on the place, at continuous functions. -/
private theorem continuousOn_apply
    {B : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {s : Set ℂ} {j : Fin g}
    (h : ∀ b, ContinuousOn (fun z => B z b j) s) {w : ℂ → EuclideanSpace ℂ (Fin g)}
    (hw : Continuous w) : ContinuousOn (fun z => B z (w z) j) s := by
  let b := Module.finBasis ℝ (EuclideanSpace ℂ (Fin g))
  have h1 (z : ℂ) : B z (w z) j = ∑ i, b.coord i (w z) • B z (b i) j := by
    let L : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
      ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin g) →L[ℂ] ℂ).restrictScalars ℝ) ∘L B z
    have h2 := congrArg L (b.sum_repr (w z)).symm
    rwa [map_sum, Finset.sum_congr rfl fun i _ => map_smul L _ _] at h2
  simp only [h1]
  exact continuousOn_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp hw).continuousOn.smul (h _)

/-- Smooth functions on the strip and their derivatives in the time are square integrable. -/
private theorem memLp_isStripTest (ha : IsStripTest α β a) :
    MemLp a 2 ∧ MemLp (fun z => fderiv ℝ a z I) 2 :=
  ⟨ha.contDiff.continuous.memLp_of_hasCompactSupport ha.hasCompactSupport,
    ((ha.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      ).memLp_of_hasCompactSupport (ha.hasCompactSupport.fderiv_apply ℝ I)⟩

/-- The rest terms are square integrable. -/
private theorem memLp_rest (hK : 0 ≤ K) (hr : 0 < r) (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hZ : X.Z ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}) (ha : IsStripTest α β a) : MemLp (X.rest p a) 2 := by
  obtain ⟨h1, h2⟩ := memLp_isStripTest ha
  have h3 : Continuous (fderiv ℝ a) := ha.contDiff.continuous_fderiv (by simp)
  refine .of_eval_piLp fun j => ((h2.norm.mul_const 8⁻¹).add (h1.norm.const_mul K)).mono ?_
    (.of_forall fun z => ?_)
  · have h4 : MeasurableSet {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1} :=
      (measurableSet_Icc.diff measurableSet_Icc).preimage measurable_re
    have h5 := fun z hz => mem_stripPart hr hX hZ (z := z) (j := j) hz
    have h6 (z : ℂ) : X.operator a z j = -(I * fderiv ℝ a z 1 j) + X.A z (fderiv ℝ a z I) j +
        X.C z (a z) j := by simp [operator, DiscSurface.planeOperator]
    have h7 := (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin g) →L[ℂ] ℂ).continuous
    refine (aestronglyMeasurable_indicator_iff h4).2 (.sub (ContinuousOn.aestronglyMeasurable ?_ h4)
      (h7.comp_aestronglyMeasurable
        (aestronglyMeasurable_wideOperator _ _ _ ha.contDiff).restrict))
    simp only [h6]
    refine .add (.add (Continuous.continuousOn (by fun_prop)) (continuousOn_apply
      (fun b => (hX.isWideLift.continuousOn b j).1.mono h5) (h3.clm_apply continuous_const)))
        (continuousOn_apply (fun b => (hX.isWideLift.continuousOn b j).2.mono h5)
          ha.contDiff.continuous)
  · refine (norm_rest_apply_le hK hX z j).trans (le_trans ?_ (le_abs_self _))
    exact add_le_add (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (by norm_num))
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hK)

/-- **The rest terms** between the edges and the barriers are bounded by the operator. -/
theorem exists_norm_rest_le (g : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ B, 0 ≤ B ∧ ∃ L₀ > 0, ∀ {Y : Type*} [TopologicalSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {r ℓ α β h : ℝ} {p q q' : Fin g → Bool → ℝ}
      {X : WideCurve Y g} {a : ℂ → EuclideanSpace ℂ (Fin g)}
      {x y : SquarePaths (IntervalFunctions g α β)}, 0 < r → α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
      X.IsWide he u K κ A r ℓ α β h p q q' → X.Z ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1} →
      IsStripTest α β a → IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y →
        ∃ b : SquarePaths (IntervalFunctions g α β), IsPlanePath (X.rest p a) b ∧
          ‖b‖ ≤ ‖y‖ / 4 + B * ‖x‖ := by
  obtain ⟨C, hC, h1⟩ := exists_integral_timeDeriv_le g hK hκ hA
  obtain ⟨L₀, hL₀, h1⟩ := h1 1 one_pos
  refine ⟨C / 4 + 2 * K, by positivity, L₀, hL₀,
    fun {Y _ _ _ _ _ e he u r ℓ α β h p q q' X a x y} hr hα hβ hX hZ ha hx hy => ?_⟩
  obtain ⟨D, m', c', hw⟩ := hX.exists_isSlowWall
  have h2 := (h1 hr le_rfl hα hβ (fun j => (hw j).1) hX.norm_le ha).1
  have h3 := memLp_rest hK.le hr hX hZ ha
  obtain ⟨b, hb⟩ := exists_isPlanePath_of_memLp (α := α) (β := β) h3
  refine ⟨b, hb, ?_⟩
  have h5 (z : ℂ) : ‖X.rest p a z‖ ^ 2 ≤ 32⁻¹ * ‖fderiv ℝ a z I‖ ^ 2 + 2 * K ^ 2 * ‖a z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _)
      (norm_rest_apply_le hK.le hX z j) 2).trans ?_
    nlinarith [sq_nonneg (‖fderiv ℝ a z I j‖ / 8 - K * ‖a z j‖)]
  obtain ⟨h6, h7⟩ := memLp_isStripTest ha
  have h6 := ((memLp_two_iff_integrable_sq_norm h6.1).1 h6).integrableOn (s := {z | z.re ∈ Icc α β})
  have h7 := ((memLp_two_iff_integrable_sq_norm h7.1).1 h7).integrableOn (s := {z | z.re ∈ Icc α β})
  have h8 : ‖b‖ ^ 2 ≤ 32⁻¹ * (∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ a z I‖ ^ 2) +
      2 * K ^ 2 * ‖x‖ ^ 2 := by
    rw [hb.norm_sq_eq h3.1, hx.norm_sq_eq ha.contDiff.continuous.aestronglyMeasurable,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h7.const_mul _) (h6.const_mul _)]
    exact setIntegral_mono ((memLp_two_iff_integrable_sq_norm h3.1).1 h3).integrableOn
      ((h7.const_mul _).add (h6.const_mul _)) h5
  rw [← hy.norm_sq_eq (aestronglyMeasurable_wideOperator _ _ _ ha.contDiff),
    ← hx.norm_sq_eq ha.contDiff.continuous.aestronglyMeasurable, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h2
  rw [← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _ : 0 ≤
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ a z I‖ ^ 2)] at h8
  set T := √(∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ a z I‖ ^ 2)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have h9 : ‖b‖ ≤ T / 4 + 2 * K * ‖x‖ := by
    refine le_of_sq_le_sq (h8.trans ?_) (by positivity)
    nlinarith [mul_nonneg hT (mul_nonneg hK.le (norm_nonneg x)), sq_nonneg (K * ‖x‖), sq_nonneg T]
  linarith

end SeibergWitten.VortexSurface.WideCurve
