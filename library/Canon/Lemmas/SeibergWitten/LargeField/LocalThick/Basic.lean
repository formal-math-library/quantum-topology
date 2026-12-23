/-
Solutions over an open set are thick curves in coordinates.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxMeasure
import Canon.Lemmas.SeibergWitten.LargeField.PathOn
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# The mass of the two-form of the zeros

* `SeibergWitten.LargeField.exists_integral_norm_boxForm_le`: the mass of the two-form of the zeros
  in coordinates is bounded by that of the path.
-/

open Complex MeasureTheory Metric Set Filter Topology Manifold
open scoped ContDiff Manifold Quaternion Matrix

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten.LargeField

open EmbeddedContact VortexSurface FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V W : Set (ℂ × ℂ)}

variable (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hV : IsOpen V)
  (hΦ : IsBox (leftMul he v) V Φ J)

include hdir hv hΦ hV in
/-- The mass of the two-form of the zeros in coordinates is bounded by that of the path. -/
theorem exists_integral_norm_boxForm_le [MeasurableSpace Y] [BorelSpace Y] (hW : IsOpen W)
    (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) {S : ℝ} (hS : 0 ≤ S) {U : Set Y}
    (hU : IsOpen U) (hΦU : MapsTo Φ V (Ioo (-S) S ×ˢ U)) (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → ∀ z τ,
      MonopoleFloer.IsSmoothFamily z → (∀ p ∈ W, ‖boxForm Φ τ p‖ ≤ K * r) →
      (∀ p ∈ W, Φ p ∉ smallSet he u v z → boxForm Φ τ p = 0) →
        ∫ p in W, ‖boxForm Φ τ p‖ ≤ C * mass he u v r z S U := by
  have := isFiniteMeasure_frameVolume he
  have hWV' := subset_closure.trans hWV
  have hd : ContinuousOn (fun p => |(boxMatrix he Φ p).det|) (closure W) :=
    ((continuousOn_det_boxMatrix he hV hΦ.contMDiffOn).mono hWV).abs
  obtain ⟨c, hc, h1⟩ := hWc.exists_forall_le' hd (a := 0) fun p hp =>
    abs_pos.2 (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p (hWV hp))).ne_zero
  refine ⟨4 * |K| / c, by positivity, fun r hr z τ hz hK h0 => ?_⟩
  let g (x : ℝ × Y) : ℝ := r * |1 - ‖alphaPath he u v z x.1 x.2‖ ^ 2|
  have hg : Continuous g := continuous_const.mul (continuous_const.sub (ContMDiff.continuous
    (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz)))).abs
  have hg0 (x) : 0 ≤ g x := by positivity
  have hs : MeasurableSet (Ioo (-S) S ×ˢ U) := measurableSet_Ioo.prod hU.measurableSet
  have h2 : IntegrableOn g (Ioo (-S) S ×ˢ U) ((volume : Measure ℝ).prod (frameVolume e)) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioo_subset_Icc_self (subset_univ _))
  have h3 : mass he u v r z S U =
      ∫ x in Ioo (-S) S ×ˢ U, g x ∂((volume : Measure ℝ).prod (frameVolume e)) := by
    rw [setIntegral_prod g h2, mass, intervalIntegral.integral_of_le (neg_le_self hS),
      integral_Ioc_eq_integral_Ioo]
  have h4 := setIntegral_image_eq (g := g) he hV hΦ.contMDiffOn hW.measurableSet hWV'
    (hΦ.injOn.mono hWV') (fun p hp => hΦ.injective_boxDeriv p (hWV' hp)) hg.aestronglyMeasurable
  have h5 : ∫ x in Φ '' W, g x ∂((volume : Measure ℝ).prod (frameVolume e)) ≤
      mass he u v r z S U := by
    rw [h3]
    exact setIntegral_mono_set h2 (ae_of_all _ hg0)
      (image_subset_iff.2 fun p hp => hΦU (hWV' hp)).eventuallyLE
  have h6 : IntegrableOn (fun p => 4 * |K| / c * (|(boxMatrix he Φ p).det| * g (Φ p))) W :=
    ((continuousOn_const.mul (hd.mul (hg.comp_continuousOn (hΦ.contMDiffOn.continuousOn.mono
      hWV)))).integrableOn_compact hWc).mono_set subset_closure
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) h6
    (ae_restrict_of_forall_mem hW.measurableSet fun p hp => ?_)).trans ?_
  · by_cases hp0 : Φ p ∈ smallSet he u v z
    · have h7 : ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 < 3 / 4 := hp0
      have h8 : r / 4 ≤ g (Φ p) := by
        have h9 := le_abs_self (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2)
        change r / 4 ≤ r * _
        nlinarith
      calc _ ≤ |K| * r := (hK p hp).trans (by gcongr; exact le_abs_self K)
        _ = 4 * |K| / c * (c * (r / 4)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (h1 p (subset_closure hp)) h8
          (by positivity) (abs_nonneg _)) (by positivity)
    · simp only [h0 p hp hp0, norm_zero]
      have := hg0 (Φ p)
      positivity
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h4.symm.trans_le h5) (by positivity)

end SeibergWitten.LargeField
