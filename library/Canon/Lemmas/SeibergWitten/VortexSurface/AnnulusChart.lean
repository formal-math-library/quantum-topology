/-
The linearised equation along graphs over the core of a tube, in logarithmic coordinates.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.OperatorFormula
import Canon.Lemmas.SeibergWitten.VortexSurface.AnnulusIntegral

/-!
# The linearised equation along a graph

Let a part of the zeros of a normal section be a graph over the core of a tube. In logarithmic
coordinates the linearised equation is the equation on the cylinder with the linear flow along the
core as its term of order zero.

## Main results

* `SeibergWitten.VortexSurface.planeOperator_annulus`: the equation on the cylinder.
* `SeibergWitten.VortexSurface.exists_isCurveChart_annulus`: **the equation along the graph**.
-/

open Complex Filter Manifold SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open FarFloer.Taubes (IsPeriodicField cylinderOperator cylinderOperator_eq)
open EmbeddedContact (discPoint hasFDerivAt_discPoint)
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

/-- The derivative of order one in logarithmic coordinates. -/
private theorem map_mul_add (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w + I * L (w * I) = conj w * (L 1 + I * L I) := by
  have h1 (w : ℂ) : L w = w.re * L 1 + w.im * L I := by
    have h2 : w = w.re • 1 + w.im • I := by simp
    conv_lhs => rw [h2, map_add, map_smul, map_smul, real_smul, real_smul]
  have h2 : conj w = w.re - w.im * I := Complex.ext (by simp) (by simp)
  rw [h1 w, h1 (w * I), h2]
  simp
  linear_combination w.im * L I * I_mul_I

/-- **The linearised equation** in logarithmic coordinates. -/
theorem planeOperator_annulus {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) {g : ℂ → ℂ} {z : ℝ × ℝ}
    (hg : g =ᶠ[𝓝 (discPoint z)] onAnnulus T f) : 2 * Real.pi * I * conj (discPoint z) *
      planeOperator (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (annulusTerm T) g (discPoint z) =
        cylinderOperator (fun _ => coreLoop T) f z.1 z.2 := by
  have h0 : discPoint z ≠ 0 := exp_ne_zero _
  have h1 : DifferentiableAt ℝ g (discPoint z) := by
    obtain ⟨B, hB, hBf⟩ := exists_onAnnulus_eq T hf.periodic h0
    exact ((hf.smooth.contDiffAt.comp _ hB).differentiableAt (by simp)).congr_of_eventuallyEq
      (hg.trans hBf)
  have h2 := (h1.hasFDerivAt.comp z (hasFDerivAt_discPoint z)).fderiv
  have h3 : (fun q : ℝ × ℝ => f q.1 q.2) =ᶠ[𝓝 z] g ∘ discPoint := by
    filter_upwards [(hasFDerivAt_discPoint z).continuousAt.eventually hg] with q hq
    rw [Function.comp_apply, hq, onAnnulus_discPoint T hf.periodic]
  rw [← h3.fderiv_eq] at h2
  have h4 : (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (1, 0) = 1 :=
    (equivRealProdCLM_symm_apply _).trans (by simp)
  have h5 : (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (0, 1) = I :=
    (equivRealProdCLM_symm_apply _).trans (by simp)
  have h6 := map_mul_add (fderiv ℝ g (discPoint z)) (-(2 * Real.pi) * discPoint z)
  have h7 : coreLoop T ((annulusPoint T (discPoint z)).im / T.period) (g (discPoint z)) =
      coreLoop T z.2 (f z.1 z.2) := by
    obtain ⟨n, hn⟩ := annulusPoint_discPoint T z
    have h8 : (annulusPoint T (discPoint z)).im / T.period = z.2 + n := by
      rw [hn, im_ofReal_mul, mul_div_cancel_left₀ _ T.period_pos.ne']
      simp
    have h9 := (show Function.Periodic (coreLoop T) 1 from
      (isSymmetricLoop_coreLoop T).periodic).int_mul n z.2
    rw [mul_one] at h9
    rw [hg.self_of_nhds, onAnnulus_discPoint T hf.periodic, h8, h9]
  have h8 : planeOperator (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (annulusTerm T) g
      (discPoint z) = I * fderiv ℝ g (discPoint z) 1 + -fderiv ℝ g (discPoint z) I +
        -(I / (2 * Real.pi * conj (discPoint z))) * coreLoop T z.2 (f z.1 z.2) := by
    rw [← h7]
    rfl
  have h9 : conj (discPoint z) ≠ 0 := by simpa using h0
  have h10 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [cylinderOperator_eq _ hf.smooth.contDiffAt, h2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h4, h5, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', mul_one, h6, h8,
    map_mul, map_neg, map_mul, conj_ofReal, map_ofNat]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- A point of the plane in terms of its logarithmic coordinates. -/
theorem discPoint_annulusPoint {ζ : ℂ} (hζ : ζ ≠ 0) :
    discPoint ((annulusPoint T ζ).re / T.period, (annulusPoint T ζ).im / T.period) = ζ := by
  have h1 : (T.period : ℂ) ≠ 0 := by exact_mod_cast T.period_pos.ne'
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : -(2 * Real.pi * ((((annulusPoint T ζ).re / T.period : ℝ) : ℂ) +
      (((annulusPoint T ζ).im / T.period : ℝ) : ℂ) * I)) = log ζ := by
    have h4 := re_add_im (annulusPoint T ζ)
    push_cast
    field_simp
    rw [h4, annulusPoint]
    field_simp
  rw [discPoint, h3, exp_log hζ]

theorem annulusPoint_discPoint_re (z : ℝ × ℝ) :
    (annulusPoint T (discPoint z)).re = T.period * z.1 := by
  obtain ⟨n, hn⟩ := annulusPoint_discPoint T z
  rw [hn, re_ofReal_mul]
  simp

/-- Functions on the plane give fields on the cylinder. -/
theorem isPeriodicField_discPoint {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    IsPeriodicField fun s t => f (discPoint (s, t)) := by
  refine ⟨hf.comp ?_, fun s t => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => -(2 * Real.pi * (z.1 + z.2 * I)) :=
      (contDiff_const.mul ((ofRealCLM.contDiff.comp contDiff_fst).add
        ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))).neg
    exact contDiff_exp.comp h1
  · refine congrArg f (exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩)
    push_cast
    ring

/-- Fields on a part of the cylinder give functions on an annulus. -/
theorem exists_isPlaneTest_onAnnulus {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) {b c : ℝ}
    (h : ∀ s t, T.period * s ∉ Icc b c → f s t = 0) :
    ∃ g : ℂ → ℂ, IsPlaneTest univ g ∧ (∀ ζ, ζ ≠ 0 → g ζ = onAnnulus T f ζ) ∧
      tsupport g ⊆ {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Icc b c} := by
  set Q : Set ℂ := {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Icc b c} with hQ
  have hQc : IsCompact Q := isCompact_annulus T b c
  have h1 (ζ : ℂ) (hζ : ζ ∉ Q) : Q.indicator (onAnnulus T f) ζ = 0 := indicator_of_notMem hζ _
  have h2 (ζ : ℂ) (hζ : ζ ≠ 0) : Q.indicator (onAnnulus T f) ζ = onAnnulus T f ζ := by
    by_cases hζQ : ζ ∈ Q
    · exact indicator_of_mem hζQ _
    · rw [h1 ζ hζQ, onAnnulus, h]
      rw [mul_div_cancel₀ _ T.period_pos.ne']
      exact fun h3 => hζQ ⟨hζ, h3⟩
  refine ⟨Q.indicator (onAnnulus T f), ⟨contDiff_iff_contDiffAt.2 fun ζ => ?_, .intro hQc h1,
    subset_univ _⟩, h2, closure_minimal (Function.support_subset_iff'.2 h1) hQc.isClosed⟩
  by_cases hζ : ζ ∈ Q
  · obtain ⟨B, hB, hBf⟩ := exists_onAnnulus_eq T hf.periodic hζ.1
    exact (hf.smooth.contDiffAt.comp ζ hB).congr_of_eventuallyEq
      ((eventuallyEq_of_mem (isOpen_ne.mem_nhds hζ.1) h2).trans hBf)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hQc.isClosed.isOpen_compl.mem_nhds hζ) h1)

variable {T} {a : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J) (ha : ContDiffOn ℝ ∞ a (re ⁻¹' J))
  (hap : ∀ z, a (z + T.period * I) = a z) [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hS : IsCurveSetting he u v Ω σ P B d foot R)
  (haT : ∀ z, z.re ∈ J → ‖a z‖ < T.radius ∧
    ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), v p.1 p.2 = ![1, 0, 0])
  (h0 : ∀ z : ℂ, z.re ∈ J → (z.re, T (z.im, a z)) ∈ interior Ω ∧ σ z.re (T (z.im, a z)) = 0)
  {C : ℝ} (hC : 0 ≤ C) (haC : ∀ z, z.re ∈ J → ∀ γ, ‖graphTilt T a z γ‖ ≤ C * ‖γ‖)

include hJ ha hap hS haT h0 hC haC in
/-- **The linearised equation along a graph** over the core of a tube, in logarithmic
coordinates. -/
theorem exists_isCurveChart_annulus {b c : ℝ} (hbc : Ioo b c ⊆ J) : ∃ K k',
    IsCurveChart he u v σ P B d foot K {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Ioo b c}
      (annulusMap T a)
      (fun ζ => (derivMap e σ (annulusMap T a ζ)).comp (pairQuaternion.comp (.inr ℝ ℂ ℂ))) k'
      (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (annulusTerm T) ∧
    ∀ ζ, ζ ≠ 0 → (annulusPoint T ζ).re ∈ Ioo b c → ∀ β : ℂ,
      let M := (1 + C) * (1⁻¹ + (1 + C) * (1 + 1))
      let β' := 2 * Real.pi * I * conj ζ * β
      ‖derivMap e σ (annulusMap T a ζ) (pairQuaternion (0, β))‖ ≤ M * ‖β‖ ∧
        T.period * ‖k' ζ β‖ ≤ M * ‖β'‖ ∧ ‖β'‖ ≤ M * (T.period * ‖k' ζ β‖) := by
  have hp := T.period_pos
  obtain ⟨K, hK, hF⟩ := exists_isSurfaceChart_annulus (he := he) hJ ha hap haT hC haC hbc
  obtain ⟨k', hk, hk'⟩ := hF.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK
    fun ζ hζ => h0 _ (hbc hζ.2)
  refine ⟨K ^ 6, k', hk, fun ζ hζ hζb β => ?_⟩
  intro M β'
  have hζJ := hbc hζb
  obtain ⟨h1, h2⟩ := norm_derivMap_graph hJ ha hS haT h0 hC haC hζJ β
  have h3 := hk' ζ ⟨hζ, hζb⟩ β _
    ((mfderiv_annulusMap hJ ha hap (fun z hz => (haT z hz).1) hζ hζJ).2 1)
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, norm_imQ (hS.dotProduct_self _ _), one_mul] at h4
  set κ : ℂ := -(T.period / (2 * Real.pi)) / ζ * 1 with hκ
  set D : ℝ := ‖derivMap e σ (annulusMap T a ζ) (pairQuaternion (0, β))‖ with hD
  have h5 : ‖κ‖ * (2 * Real.pi * ‖ζ‖) = T.period := by
    rw [hκ, mul_one, norm_div, norm_neg, norm_div, norm_mul, norm_real, norm_real,
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have h6 := norm_ne_zero_iff.2 hζ
    field_simp
  have h6 : ‖β'‖ = 2 * Real.pi * ‖ζ‖ * ‖β‖ := by
    simp [β', Real.pi_pos.le]
  have h7 := (norm_fst_le _).trans
    (norm_le_norm_pairQuaternion (κ, graphTilt T a (annulusPoint T ζ) κ))
  have h8 := (norm_pairQuaternion_le (κ, graphTilt T a (annulusPoint T ζ) κ)).trans
    (add_le_add_right (haC _ hζJ κ) _)
  set q : ℝ := ‖pairQuaternion (κ, graphTilt T a (annulusPoint T ζ) κ)‖
  have h9 : q * ‖k' ζ β‖ = D := h4
  set M₁ : ℝ := 1⁻¹ + (1 + C) * (1 + 1)
  have hM₁ : 0 ≤ M₁ := by positivity
  have hM : M₁ ≤ M := le_mul_of_one_le_left hM₁ (by linarith)
  have hm : 0 ≤ 2 * Real.pi * ‖ζ‖ := by positivity
  have h10 : ‖β‖ ≤ M₁ * D := h1
  have h11 : D ≤ M₁ * ‖β‖ := h2
  refine ⟨h11.trans (by gcongr), ?_, ?_⟩
  · calc T.period * ‖k' ζ β‖ = 2 * Real.pi * ‖ζ‖ * (‖κ‖ * ‖k' ζ β‖) := by
          rw [← h5]
          ring
      _ ≤ 2 * Real.pi * ‖ζ‖ * (q * ‖k' ζ β‖) := by gcongr
      _ ≤ 2 * Real.pi * ‖ζ‖ * (M₁ * ‖β‖) := by
          rw [h9]
          gcongr
      _ = M₁ * ‖β'‖ := by
          rw [h6]
          ring
      _ ≤ M * ‖β'‖ := by gcongr
  · calc ‖β'‖ ≤ 2 * Real.pi * ‖ζ‖ * (M₁ * (q * ‖k' ζ β‖)) := by
          rw [h6, h9]
          gcongr
      _ ≤ 2 * Real.pi * ‖ζ‖ * (M₁ * ((‖κ‖ + C * ‖κ‖) * ‖k' ζ β‖)) := by gcongr
      _ = M * (‖κ‖ * (2 * Real.pi * ‖ζ‖) * ‖k' ζ β‖) := by
          simp only [M]
          ring
      _ = M * (T.period * ‖k' ζ β‖) := by rw [h5]

end SeibergWitten.VortexSurface
