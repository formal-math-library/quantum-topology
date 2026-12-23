/-
Changes of the frame for the linearised equation of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr

/-!
# Changes of the frame

Functions on a strip are normal fields along a holomorphic curve, and the linearised equation of the
curve is an operator of order one on them. In another frame for the values of the functions we get
other coefficients. The same holds for a constant frame in coordinates on a part of the curve.

## Main results

* `SeibergWitten.VortexSurface.isPlaneTest_frame`: functions with compact support in other frames.
* `SeibergWitten.VortexSurface.IsStripLift.comp_frame`: **a change of the frame** on a strip.
* `SeibergWitten.VortexSurface.IsCurveChart.comp_const`: a constant change of the frame in
  coordinates.
-/

open Complex MeasureTheory SeibergWitten.DiscSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d K M : ℝ} {foot : ℝ × Y → ℝ × Y}

/-- Smooth linear maps take tests to tests. -/
theorem isPlaneTest_frame {W : Set ℂ} (hW : IsOpen W)
    {G : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} (hG : ContDiffOn ℝ ∞ G W)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsPlaneTest W a) (i : Fin g) :
    IsPlaneTest W fun z => G z (a z) i := by
  have h1 : tsupport (fun z => G z (a z) i) ⊆ tsupport a :=
    closure_mono fun z (hz : G z (a z) i ≠ 0) (h : a z = 0) => hz (by simp [h])
  refine ⟨(contDiff_piLp 2).1 (contDiff_iff_contDiffAt.2 fun z => ?_) i,
    ha.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) h1, h1.trans ha.tsupport_subset⟩
  by_cases hz : z ∈ tsupport a
  · exact (hG.contDiffAt (hW.mem_nhds (ha.tsupport_subset hz))).clm_apply ha.contDiff.contDiffAt
  · refine contDiffAt_const (c := 0).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
    rw [hx, Pi.zero_apply, map_zero]

/-- **A change of the frame** for functions on a strip with values in `ℂ^g`. -/
theorem IsStripLift.comp_frame {W : Set ℂ} {π : ℝ × Y → ℂ}
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C A₁ A₁' C₁ : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K (fun _ => W) π L L' A A' C) (hK : 0 ≤ K)
    (hW : IsOpen W) {G : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hG : ContDiffOn ℝ ∞ G W) (hM : ∀ z ∈ W, ‖G z‖ ≤ M)
    (hA : ∀ z ∈ W, ∀ b, G z (A₁ z b) = A z (G z b) ∧ G z (A₁' z b) = A' z (G z b) ∧
      G z (C₁ z b) = A z (fderiv ℝ G z 1 b) + A' z (fderiv ℝ G z I b) + C z (G z b)) :
    IsStripLift he u v Ω σ P B d foot (M ^ 2 * K) (fun _ => W) π
      (fun y => (L y).comp (G (π y))) (fun y => (L' y).comp (G (π y))) A₁ A₁' C₁ := by
  have h0 {a : ℂ → EuclideanSpace ℂ (Fin g)} {z : ℂ} (hz : z ∉ tsupport a) :
      (fun z => G z (a z)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
    rw [hx, Pi.zero_apply, map_zero]
  have h1 (a : ℂ → EuclideanSpace ℂ (Fin g)) : tsupport (fun z => G z (a z)) ⊆ tsupport a :=
    closure_mono fun z hz h => hz (by simp [h])
  have h2 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest W fun z => a z i) :
      IsPlaneTest W a :=
    have h2 := isPlaneTest_of_components ha
    ⟨h2.contDiff, h2.hasCompactSupport,
      h2.tsupport_subset.trans (iUnion_subset fun _ => subset_rfl)⟩
  have h3 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsPlaneTest W a) (z : ℂ) :
      planeOperator A A' C (fun z => G z (a z)) z = G z (planeOperator A₁ A₁' C₁ a z) := by
    by_cases hz : z ∈ tsupport a
    · have hz := ha.tsupport_subset hz
      have h3 := fderiv_clm_apply ((hG.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
        (ha.contDiff.differentiable (by simp) z)
      simp only [planeOperator, h3, map_add, (hA z hz _).1, (hA z hz _).2.1, (hA z hz _).2.2]
      simp
      abel
    · have h4 := notMem_tsupport_iff_eventuallyEq.1 hz
      simp [planeOperator, (h0 hz).fderiv_eq, h4.fderiv_eq, h4.eq_of_nhds]
  refine ⟨h.mem_interior, fun a ha => ?_, fun a ha => ?_, fun φ hφ a ha hφa => ?_⟩
  · obtain ⟨η, w, k1, k2, k3, k4, k5⟩ := h.exists_field _ (isPlaneTest_frame hW hG (h2 ha))
    refine ⟨η, w, k1, k2, k3, fun t y ht => ⟨(k4 t y ht).1, ?_, (k4 t y ht).2.2⟩,
      fun Ω' hΩ => k5 Ω' fun p hp hp' => hΩ p hp (h1 a hp')⟩
    rw [(k4 t y ht).2.1, h3 (h2 ha)]
    rfl
  · obtain ⟨w, k1, k2, k3, k4⟩ := h.exists_conormal _ (isPlaneTest_frame hW hG (h2 ha))
    exact ⟨w, k1, k2, k3, fun Ω' hΩ => k4 Ω' fun p hp hp' => hΩ p hp (h1 a hp')⟩
  · have ha := h2 ha
    refine (h.curveIntegral_le φ hφ _ (isPlaneTest_frame hW hG ha) hφa).trans ?_
    rw [mul_comm (M ^ 2), mul_assoc, ← integral_const_mul (M ^ 2)]
    refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      (((ha.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (ha.hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))).const_mul _)
        (.of_forall fun z => ?_)) hK
    by_cases hz : z ∈ tsupport a
    · exact (pow_le_pow_left₀ (norm_nonneg _)
        ((G z).le_of_opNorm_le (hM z (ha.tsupport_subset hz)) _) 2).trans_eq (mul_pow _ _ 2)
    · simp [image_eq_zero_of_notMem_tsupport hz]

/-- **A constant change of the frame** in coordinates on a part of a curve. -/
theorem IsCurveChart.comp_const {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C A₁ A₁' C₁ : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsCurveChart he u v σ P B d foot K U F k k' A A' C) (hK : 0 ≤ K) {a : ℂ}
    (ha : a ≠ 0) (hM : ‖a‖ ≤ M ∧ ‖a‖⁻¹ ≤ M)
    (hA : ∀ z ∈ U, ∀ b, a * A₁ z b = A z (a * b) ∧ a * A₁' z b = A' z (a * b) ∧
      a * C₁ z b = C z (a * b)) :
    IsCurveChart he u v σ P B d foot (M ^ 2 * K) U F (fun z => (k z).comp (.mul ℝ ℂ a))
      (fun z => (k' z).comp (.mul ℝ ℂ a)) A₁ A₁' C₁ := by
  have h1 (b : ℂ) (f : ℂ → ℂ) : tsupport (fun z => b * f z) ⊆ tsupport f :=
    closure_mono fun z hz h => hz (by simp [h])
  have h2 (b : ℂ) {f : ℂ → ℂ} (hf : IsPlaneTest U f) : IsPlaneTest U fun z => b * f z :=
    ⟨contDiff_const.mul hf.contDiff, hf.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (h1 b f), (h1 b f).trans hf.tsupport_subset⟩
  have h3 {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ U) (hf : DifferentiableAt ℝ f z) :
      planeOperator A A' C (fun z => a * f z) z = a * planeOperator A₁ A₁' C₁ f z := by
    simp [planeOperator, fderiv_const_mul hf, mul_add, hA z hz]
  refine ⟨fun f hf => ?_, fun η hη hηs hηv f z hz hf h => ?_, fun w hw hc X hX hXU h => ?_,
    fun f hf => ?_, fun φ hφ X hX hXU h f hf => ?_⟩
  · obtain ⟨η, w, k1, k2, k3, k4, k5, k6, k7⟩ := hF.exists_field _ (h2 a hf)
    refine ⟨η, w, k1, k2, k3, k4, fun z hz => ⟨(k5 z hz).1, ?_⟩,
      fun t y h0 h => k6 t y h0 fun h' => h (image_mono (h1 a f) h'),
      fun Ω hΩ => k7 Ω fun p hp hp' => hΩ p hp (image_mono (h1 a f) hp')⟩
    rw [(k5 z hz).2, h3 hz (hf.contDiff.differentiable (by simp) z)]
    rfl
  · rw [hF.curveOperator_eq η hη hηs hηv _ z hz (contDiffAt_const.mul hf) h,
      h3 hz (hf.differentiableAt (by simp))]
    rfl
  · obtain ⟨f, hf, k1⟩ := hF.exists_function w hw hc X hX hXU h
    refine ⟨_, h2 a⁻¹ hf, fun z hz => (k1 z hz).trans ?_⟩
    exact congrArg (k' z) (mul_inv_cancel_left₀ ha _).symm
  · obtain ⟨w, k1, k2, k3, k4⟩ := hF.exists_conormal _ (h2 a hf)
    exact ⟨w, k1, k2, k3, fun t y h0 h => k4 t y h0 fun h' => h (image_mono (h1 a f) h')⟩
  · obtain ⟨k1, k2⟩ := hF.curveIntegral_le φ hφ X hX hXU h (fun z => a * f z) hf
    simp only [norm_mul, mul_pow, integral_const_mul] at k1 k2
    have h4 : 0 ≤ ∫ z in U, ‖f z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have h5 : 0 < ‖a‖ := norm_pos_iff.2 ha
    have h6 := pow_le_pow_left₀ h5.le hM.1 2
    have h7 := pow_le_pow_left₀ (inv_pos.2 h5).le hM.2 2
    refine ⟨k1.trans ?_, ?_⟩
    · calc K * (‖a‖ ^ 2 * ∫ z in U, ‖f z‖ ^ 2) ≤ K * (M ^ 2 * ∫ z in U, ‖f z‖ ^ 2) := by gcongr
        _ = _ := by ring
    · rw [← inv_mul_cancel_left₀ (pow_pos h5 2).ne' (∫ z in U, ‖f z‖ ^ 2), ← inv_pow, mul_assoc]
      exact mul_le_mul h7 k2 (by positivity) (sq_nonneg M)

end SeibergWitten.VortexSurface
