/-
Graphs over the core of a tube in logarithmic coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.CoreLoop
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeCoordinates

/-!
# Graphs over the core of a tube in logarithmic coordinates

The product of an interval with the core of a tube is an annulus in logarithmic coordinates. So a
graph over it is a surface with one chart, and the linearised equation is the one of the linear flow
along the core.

## Main definition

* `SeibergWitten.VortexSurface.annulusMap`: the graph in logarithmic coordinates.

## Main result

* `SeibergWitten.VortexSurface.exists_isSurfaceChart_annulus`: **the chart**.
-/

open Complex Filter Manifold Set SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

/-- The product of the line with the core of a tube in logarithmic coordinates. -/
def annulusPoint (ζ : ℂ) : ℂ := -(T.period / (2 * Real.pi)) * log ζ

/-- A graph over the core of a tube in logarithmic coordinates. -/
def annulusMap (a : ℂ → ℂ) (ζ : ℂ) : ℝ × Y :=
  ((annulusPoint T ζ).re, T ((annulusPoint T ζ).im, a (annulusPoint T ζ)))

/-- Branches of the logarithm. -/
theorem exists_annulusPoint_eq {ζ₀ : ℂ} (h0 : ζ₀ ≠ 0) : ∃ (B : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧
    ζ₀ ∈ U ∧ DifferentiableOn ℂ B U ∧ B ζ₀ = annulusPoint T ζ₀ ∧ ∀ ζ ∈ U, ζ ≠ 0 ∧
      deriv B ζ = -(T.period / (2 * Real.pi)) / ζ ∧
      ∃ n : ℤ, B ζ = annulusPoint T ζ + n * (T.period * I) := by
  set c : ℂ := -(T.period / (2 * Real.pi)) with hc
  have h1 : ζ₀ / ζ₀ = 1 := div_self h0
  have h2 (ζ : ℂ) (hζ : ζ / ζ₀ ∈ slitPlane) : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  have h3 (ζ : ℂ) (hζ : ζ / ζ₀ ∈ slitPlane) :
      HasDerivAt (fun ζ => c * (log ζ₀ + log (ζ / ζ₀))) (c / ζ) ζ := by
    have h4 := ((((hasDerivAt_id ζ).div_const ζ₀).clog hζ).const_add (log ζ₀)).const_mul c
    refine h4.congr_deriv ?_
    have h5 := h2 ζ hζ
    simp only [id]
    field_simp
  refine ⟨fun ζ => c * (log ζ₀ + log (ζ / ζ₀)), {ζ | ζ / ζ₀ ∈ slitPlane},
    isOpen_slitPlane.preimage (continuous_id.div_const ζ₀), ?_,
    fun ζ hζ => (h3 ζ hζ).differentiableAt.differentiableWithinAt, ?_, fun ζ hζ => ⟨h2 ζ hζ,
      (h3 ζ hζ).deriv, ?_⟩⟩
  · show ζ₀ / ζ₀ ∈ slitPlane
    rw [h1]
    exact one_mem_slitPlane
  · simp [h1, annulusPoint, hc]
  · have h4 : exp (log ζ₀ + log (ζ / ζ₀)) = exp (log ζ) := by
      rw [exp_add, exp_log h0, exp_log (div_ne_zero (h2 ζ hζ) h0), exp_log (h2 ζ hζ),
        mul_div_cancel₀ _ h0]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h4
    refine ⟨-n, ?_⟩
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [hn, annulusPoint, hc]
    push_cast
    field_simp
    ring

variable {T} {a : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J) (ha : ContDiffOn ℝ ∞ a (re ⁻¹' J))
  (hap : ∀ z, a (z + T.period * I) = a z)

include hap in
/-- The graph in the coordinates near it. -/
theorem annulusMap_eq {B : ℂ → ℂ} {ζ : ℂ} (har : ‖a (B ζ)‖ < T.radius)
    (hB : ∃ n : ℤ, B ζ = annulusPoint T ζ + n * (T.period * I)) :
    annulusMap T a ζ = graphCoordinates T a B (ζ, 0) ∧ (B ζ).re = (annulusPoint T ζ).re ∧
      T.rotation (B ζ).im = T.rotation (annulusPoint T ζ).im ∧
      T.shear (B ζ).im = T.shear (annulusPoint T ζ).im := by
  obtain ⟨n, hn⟩ := hB
  have h1 : (B ζ).re = (annulusPoint T ζ).re := by simp [hn]
  have h2 : (B ζ).im = (annulusPoint T ζ).im + n * T.period := by simp [hn]
  have h3 : a (B ζ) = a (annulusPoint T ζ) := by
    rw [hn]
    exact (show Function.Periodic a (T.period * I) from hap).int_mul n _
  refine ⟨?_, h1, ?_, ?_⟩
  · rw [graphCoordinates, add_zero, h1, h2, h3, T.apply_add_int_mul (p := (_, _)) n (h3 ▸ har)]
    rfl
  · rw [h2]
    exact (show Function.Periodic T.rotation T.period from T.rotation_add).int_mul n _
  · rw [h2]
    exact (show Function.Periodic T.shear T.period from T.shear_add).int_mul n _

theorem norm_le_norm_pairQuaternion (x : ℂ × ℂ) : ‖x‖ ≤ ‖pairQuaternion x‖ := by
  have h := norm_pairQuaternion_sq x
  exact max_le (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖x.2‖]) (norm_nonneg _)).2
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖x.1‖]) (norm_nonneg _)).2

theorem norm_pairQuaternion_le (x : ℂ × ℂ) : ‖pairQuaternion x‖ ≤ ‖x.1‖ + ‖x.2‖ :=
  (abs_le_of_sq_le_sq' (by
    rw [norm_pairQuaternion_sq]
    nlinarith [mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)]) (by positivity)).2

/-- Lengths in the coordinates of a graph. -/
theorem norm_graph_le {κ w α b : ℂ} {m M C : ℝ} (hC : 0 ≤ C) (hm : 0 < m) (hmκ : m ≤ ‖κ‖)
    (hκM : ‖κ‖ ≤ M) (hw : ‖w‖ ≤ C * ‖κ * α‖) :
    ‖(α, b)‖ ≤ (m⁻¹ + (1 + C) * (1 + M)) * ‖pairQuaternion (κ * α, w + b)‖ ∧
      ‖pairQuaternion (κ * α, w + b)‖ ≤ (m⁻¹ + (1 + C) * (1 + M)) * ‖(α, b)‖ := by
  have hM : 0 < M := hm.trans_le (hmκ.trans hκM)
  have h1 := norm_le_norm_pairQuaternion (κ * α, w + b)
  have h2 := norm_pairQuaternion_le (κ * α, w + b)
  have h3 := norm_fst_le (κ * α, w + b)
  have h4 := norm_snd_le (κ * α, w + b)
  have h5 := norm_fst_le (α, b)
  have h6 := norm_snd_le (α, b)
  have h7 : ‖b‖ ≤ ‖w + b‖ + ‖w‖ := by
    have h8 := norm_sub_le (w + b) w
    rwa [add_sub_cancel_left] at h8
  have h8 := norm_add_le w b
  have h9 := norm_nonneg (pairQuaternion (κ * α, w + b))
  have h10 := norm_nonneg (α, b)
  rw [norm_mul] at hw
  simp only [norm_mul] at h2 h3
  constructor
  · refine max_le ?_ ?_
    · have h11 : ‖α‖ ≤ m⁻¹ * (‖κ‖ * ‖α‖) := by
        rw [le_inv_mul_iff₀ hm]
        gcongr
      refine h11.trans ((mul_le_mul_of_nonneg_left (h3.trans h1) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h9
    · have h11 : ‖b‖ ≤ (1 + C) * ‖pairQuaternion (κ * α, w + b)‖ := by
        nlinarith [mul_le_mul_of_nonneg_left (h3.trans h1) hC]
      refine h11.trans (mul_le_mul_of_nonneg_right ?_ h9)
      nlinarith [inv_pos.2 hm]
  · have h11 : ‖κ‖ * ‖α‖ ≤ M * ‖(α, b)‖ :=
      mul_le_mul hκM h5 (norm_nonneg _) hM.le
    have h12 : ‖pairQuaternion (κ * α, w + b)‖ ≤ ((1 + C) * M + 1) * ‖(α, b)‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h11 hC]
    refine h12.trans (mul_le_mul_of_nonneg_right ?_ h10)
    nlinarith [inv_pos.2 hm]

variable (T a) in
/-- The part across the core of the tangent vectors of a graph. -/
def graphTilt (z γ : ℂ) : ℂ :=
  fderiv ℝ a z γ - γ.im * flow (T.rotation z.im) (T.shear z.im) (a z)

include hJ ha hap in
/-- Tangent vectors of a graph in logarithmic coordinates. -/
theorem mfderiv_annulusMap (har : ∀ z, z.re ∈ J → ‖a z‖ < T.radius) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hζJ : (annulusPoint T ζ).re ∈ J) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (annulusMap T a) ζ ∧ ∀ α : ℂ,
      let γ := -(T.period / (2 * Real.pi)) / ζ * α
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (annulusMap T a) ζ α =
        tangentVector e (annulusMap T a ζ) (pairQuaternion (γ, graphTilt T a (annulusPoint T ζ) γ))
          := by
  obtain ⟨B, U, hU, hζU, hB, hBζ, hBU⟩ := exists_annulusPoint_eq T hζ
  have h1 : annulusMap T a =ᶠ[𝓝 ζ] fun x => ((B x).re, T ((B x).im, a (B x))) := by
    filter_upwards [hU.mem_nhds hζU, (hB.continuousOn.continuousAt (hU.mem_nhds hζU)).eventually
      ((hJ.preimage continuous_re).mem_nhds (hBζ ▸ hζJ : (B ζ).re ∈ J))] with w hw hwJ
    rw [(annulusMap_eq hap (har _ hwJ) (hBU w hw).2.2).1, graphCoordinates, add_zero]
  have h2 : ContDiffAt ℝ ∞ B ζ :=
    (((hB.contDiffOn hU).of_le le_top).restrict_scalars ℝ).contDiffAt (hU.mem_nhds hζU)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B ζ (.mul ℝ ℂ (deriv B ζ)) :=
    (((hB.differentiableAt (hU.mem_nhds hζU)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [mul_comm])).hasMFDerivAt
  have h4 : ContDiffAt ℝ ∞ a (B ζ) := by
    rw [hBζ]
    exact ha.contDiffAt ((hJ.preimage continuous_re).mem_nhds hζJ)
  have h5 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun w : ℂ => (w.re, T (w.im, a w)))
      (B ζ) := by
    have h6 : ContDiffAt ℝ ∞ (fun w : ℂ => (w.re, w.im, a w)) (B ζ) :=
      reCLM.contDiff.contDiffAt.prodMk (imCLM.contDiff.contDiffAt.prodMk h4)
    exact (contMDiffAt_tube T (q := ((B ζ).re, (B ζ).im, a (B ζ)))
      (hBζ ▸ har _ hζJ)).comp (B ζ) h6.contMDiffAt
  refine ⟨(h5.comp ζ h2.contMDiffAt).congr_of_eventuallyEq h1, fun α => ?_⟩
  have h6 := ((h5.mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ h3).mfderiv
  intro γ
  rw [h1.mfderiv_eq]
  have h7 := mfderiv_tube_graph T (g := a) (z := B ζ) (h4.differentiableAt (by simp))
    (hBζ ▸ har _ hζJ) γ
  have h8 : deriv B ζ * α = γ := by rw [(hBU ζ hζU).2.1]
  refine (congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L α) h6).trans
    (Eq.trans ?_ (h7.trans ?_))
  · rw [← h8]
    rfl
  · rw [hBζ]
    rfl

variable (T) in
/-- The term of order zero of the linearised equation in logarithmic coordinates. -/
def annulusTerm (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  (-(I / (2 * Real.pi * conj ζ))) • coreLoop T ((annulusPoint T ζ).im / T.period)

variable (T) in
theorem annulusPoint_re (ζ : ℂ) :
    (annulusPoint T ζ).re = -(T.period / (2 * Real.pi)) * Real.log ‖ζ‖ := by
  have h1 : (-(T.period / (2 * Real.pi)) : ℂ) = ((-(T.period / (2 * Real.pi)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [annulusPoint, h1, re_ofReal_mul, log_re]

variable (T) in
theorem lt_annulusPoint_re {ζ : ℂ} (hζ : ζ ≠ 0) (b : ℝ) :
    (b < (annulusPoint T ζ).re ↔ ‖ζ‖ < Real.exp (-(2 * Real.pi * (b / T.period)))) ∧
      ((annulusPoint T ζ).re < b ↔ Real.exp (-(2 * Real.pi * (b / T.period))) < ‖ζ‖) := by
  have hp := T.period_pos
  have hπ := Real.two_pi_pos
  have h1 (l : ℝ) : -(T.period / (2 * Real.pi)) * l = T.period * (-l / (2 * Real.pi)) := by ring
  rw [annulusPoint_re, ← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hζ),
    ← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hζ), h1, ← div_lt_iff₀' hp, lt_div_iff₀' hπ, lt_neg,
    ← lt_div_iff₀' hp, div_lt_iff₀' hπ, neg_lt]
  exact ⟨Iff.rfl, Iff.rfl⟩

include hJ in
theorem isOpen_annulus : IsOpen {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ J} := by
  refine ContinuousOn.isOpen_inter_preimage (s := {ζ : ℂ | ζ ≠ 0}) ?_ isOpen_ne hJ
  simp only [annulusPoint_re]
  exact continuousOn_const.mul (continuousOn_id.norm.log fun ζ hζ => norm_ne_zero_iff.2 hζ)

theorem injOn_annulusMap (har : ∀ z, z.re ∈ J → ‖a z‖ < T.radius) :
    InjOn (annulusMap T a) {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ J} := by
  intro ζ hζ ζ' hζ' h
  rw [annulusMap, annulusMap, Prod.mk.injEq, T.eq_iff _ _ (har _ hζ.2) (har _ hζ'.2)] at h
  obtain ⟨h1, -, n, h2⟩ := h
  simp only at h1 h2
  have h3 : annulusPoint T ζ' = annulusPoint T ζ + n * (T.period * I) :=
    Complex.ext (by simp [h1]) (by simp [h2])
  have h4 : log ζ = log ζ' + n * (2 * Real.pi * I) := by
    have h5 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h6 : (T.period : ℂ) ≠ 0 := by exact_mod_cast T.period_pos.ne'
    rw [annulusPoint, annulusPoint] at h3
    field_simp at h3
    linear_combination h3
  rw [← exp_log hζ.1, ← exp_log hζ'.1]
  exact exp_eq_exp_iff_exists_int.2 ⟨n, h4⟩

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {v : ℝ → Y → Fin 3 → ℝ}

include hJ ha hap in
/-- **A graph over the core of a tube** is a chart in logarithmic coordinates. -/
theorem exists_isSurfaceChart_annulus (haT : ∀ z, z.re ∈ J → ‖a z‖ < T.radius ∧
      ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), v p.1 p.2 = ![1, 0, 0]) {C : ℝ} (hC : 0 ≤ C)
    (haC : ∀ z, z.re ∈ J → ∀ γ, ‖graphTilt T a z γ‖ ≤ C * ‖γ‖) {b c : ℝ} (hbc : Ioo b c ⊆ J) :
    ∃ K, 1 ≤ K ∧ IsSurfaceChart he v K {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Ioo b c}
      (annulusMap T a) (fun _ => pairQuaternion.comp (.inr ℝ ℂ ℂ)) (fun _ => I • .id ℝ ℂ)
        (fun _ => -.id ℝ ℂ) (annulusTerm T) := by
  have hp := T.period_pos
  have har (z : ℂ) (hz : z.re ∈ J) := (haT z hz).1
  set U : Set ℂ := {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Ioo b c} with hU
  set r : ℝ → ℝ := fun b => Real.exp (-(2 * Real.pi * (b / T.period))) with hr
  have hr0 (b : ℝ) : 0 < r b := Real.exp_pos _
  have hUo : IsOpen U := isOpen_annulus isOpen_Ioo
  have hκ (ζ : ℂ) : ‖-(T.period / (2 * Real.pi)) / ζ‖ = T.period / (2 * Real.pi) / ‖ζ‖ := by
    rw [norm_div, norm_neg, norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  have hm : 0 < T.period / (2 * Real.pi) / r b := by positivity
  refine ⟨max 1 ((T.period / (2 * Real.pi) / r b)⁻¹ +
    (1 + C) * (1 + T.period / (2 * Real.pi) / r c)), le_max_left _ _, hUo, ?_, fun ζ hζ => ?_,
    fun ζ hζ α β h hα => ?_⟩
  · refine (injOn_annulusMap har).mono fun ζ hζ => ?_
    exact ⟨hζ.1, hbc hζ.2⟩
  · obtain ⟨B, U₀, hU₀, hζU₀, hB, hBζ, hBU⟩ := exists_annulusPoint_eq T hζ.1
    have h1 (x : ℂ) (hx : x ∈ U₀ ∩ U) : (B x).re = (annulusPoint T x).re := by
      obtain ⟨n, hn⟩ := (hBU x hx.1).2.2
      simp [hn]
    obtain ⟨N, hN, hN1, hN2⟩ := exists_isComplexChart_graph (he := he) hJ ha haT
      (hU₀.inter hUo) (hB.mono inter_subset_left) fun x hx => h1 x hx ▸ hbc hx.2.2
    refine ⟨N, graphCoordinates T a B, graphStructure T a B, hN, hN1 ζ ⟨hζU₀, hζ⟩, fun x hx => ?_⟩
    have hxU := hN2 _ hx
    have hxJ : (B x).re ∈ J := h1 x hxU ▸ hbc hxU.2.2
    have h2 := annulusMap_eq hap (har _ hxJ) (hBU x hxU.1).2.2
    have h3 := curveTerm_graphStructure (T := T) (a := a) (B := B) (z := x)
      ((hN.contDiffOn.contDiffAt (hN.isOpen.mem_nhds hx)).differentiableAt (by simp))
    refine ⟨hxU.2, h2.1.symm, fun b => ?_, h3.1.symm, h3.2.1.symm, ?_⟩
    · have h4 := mfderiv_graphCoordinates T a B (x := (x, 0))
        (hB.differentiableAt (hU₀.mem_nhds hxU.1))
        ((ha.contDiffAt ((hJ.preimage continuous_re).mem_nhds hxJ)).differentiableAt (by simp))
        (by simpa using har _ hxJ) (0, b)
      rw [h2.1, h4]
      simp
    · refine ContinuousLinearMap.ext fun b => ?_
      rw [h3.2.2, annulusTerm, smul_apply, coreLoop_apply, mul_div_cancel₀ _ hp.ne', h2.2.2.1,
        h2.2.2.2, (hBU x hxU.1).2.1]
      have h4 : conj x ≠ 0 := by simpa using hxU.2.1
      have h5 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [map_div₀, map_neg, map_div₀, map_mul, conj_ofReal, conj_ofReal, map_ofNat, smul_eq_mul]
      field_simp
      rw [I_sq]
      ring
  · have h1 := (mfderiv_annulusMap hJ ha hap har hζ.1 (hbc hζ.2)).2 α
    rw [injective_tangentVector he (hα.symm.trans h1), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero]
    have h2 : r c < ‖ζ‖ ∧ ‖ζ‖ < r b := ⟨((lt_annulusPoint_re T hζ.1 c).2).1 hζ.2.2,
      ((lt_annulusPoint_re T hζ.1 b).1).1 hζ.2.1⟩
    obtain ⟨h3, h4⟩ := norm_graph_le (b := β) hC hm ((div_le_div_of_nonneg_left (by positivity)
      (norm_pos_iff.2 hζ.1) h2.2.le).trans_eq (hκ ζ).symm) ((hκ ζ).trans_le
        (div_le_div_of_nonneg_left (by positivity) (hr0 c) h2.1.le)) (haC _ (hbc hζ.2) _)
    exact ⟨h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end SeibergWitten.VortexSurface
