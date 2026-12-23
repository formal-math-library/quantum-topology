/-
A contact form on the open solid tube whose axis is a negative hyperbolic orbit.
-/
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Lemmas.Manifold3.SolidTube
import Canon.Manifold3.Contact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# A half-twisted saddle on the open solid tube

Let `(X, Y)` be `(x, y)` turned by the angle `π z`.  The saddle form
`(1 + X Y) dz + (X dY - Y dX) / 2` only depends on `(X, Y)` up to sign, so it is a form on the
tube.  Its flow turns `(exp t X, exp (-t) Y)` back by the angle `π (z + t)`, so once round the
axis the linearised flow has the negative multiplier `-exp 1`.

## Main results

* `Manifold3.NegativeTube.isContactForm_negativeForm`, `reebVector_spec`, `hasMFDerivAt_flow`,
  `mfderiv_flow_axis`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3.NegativeTube

open RadialForm

/-- The first turned coordinate. -/
def turnX (p : Space3) : ℝ :=
  Real.cos (Real.pi * p 2) * p 0 - Real.sin (Real.pi * p 2) * p 1

/-- The second turned coordinate. -/
def turnY (p : Space3) : ℝ :=
  Real.sin (Real.pi * p 2) * p 0 + Real.cos (Real.pi * p 2) * p 1

/-- The coefficients of the form. -/
def coeff : Fin 3 → Space3 → ℝ :=
  ![fun p => -(p 1 / 2), fun p => p 0 / 2,
    fun p => 1 + Real.pi / 2 * (p 0 * p 0 + p 1 * p 1) + turnX p * turnY p]

/-- The form upstairs. -/
def upstairs : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ := form coeff

/-- The half-twisted saddle form on the tube. -/
def negativeForm : (q : SolidTube) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ :=
  fun q => show Space3 [⋀^Fin 1]→L[ℝ] ℝ from upstairs (SolidTube.lift q)

/-- The flow upstairs. -/
def upstairsFlow (t : ℝ) (p : Space3) : Space3 :=
  !₂[Real.cos (Real.pi * (p 2 + t)) * (Real.exp t * turnX p) +
      Real.sin (Real.pi * (p 2 + t)) * (Real.exp (-t) * turnY p),
    -Real.sin (Real.pi * (p 2 + t)) * (Real.exp t * turnX p) +
      Real.cos (Real.pi * (p 2 + t)) * (Real.exp (-t) * turnY p), p 2 + t]

/-- The flow on the tube. -/
def flow (t : ℝ) (q : SolidTube) : SolidTube :=
  SolidTube.proj (upstairsFlow t (SolidTube.lift q))

/-- The Reeb vector upstairs. -/
def reebVector (p : Space3) : Space3 :=
  !₂[Real.cos (Real.pi * p 2) * turnX p - Real.sin (Real.pi * p 2) * turnY p + Real.pi * p 1,
    -Real.sin (Real.pi * p 2) * turnX p - Real.cos (Real.pi * p 2) * turnY p - Real.pi * p 0, 1]

/-- Over one point of the tube the turn changes by a sign only. -/
theorem exists_sign {p p' : Space3} (h : SolidTube.proj p = SolidTube.proj p') :
    ∃ ε : ℝ, ε * ε = 1 ∧ p 0 = p' 0 ∧ p 1 = p' 1 ∧ ∀ t : ℝ,
      Real.cos (Real.pi * (p' 2 + t)) = ε * Real.cos (Real.pi * (p 2 + t)) ∧
      Real.sin (Real.pi * (p' 2 + t)) = ε * Real.sin (Real.pi * (p 2 + t)) := by
  obtain ⟨h0, h1, n, hn⟩ := SolidTube.proj_eq_proj_iff.1 h
  refine ⟨(-1 : ℝ) ^ n, by rw [← mul_zpow]; norm_num, h0, h1, fun t => ?_⟩
  rw [show Real.pi * (p' 2 + t) = Real.pi * (p 2 + t) + n * Real.pi by rw [← hn]; ring,
    Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  exact ⟨rfl, rfl⟩

/-- The form upstairs is periodic. -/
theorem upstairs_congr {p p' : Space3} (h : SolidTube.proj p = SolidTube.proj p') :
    upstairs p = upstairs p' := by
  obtain ⟨ε, hε, h0, h1, ht⟩ := exists_sign h
  obtain ⟨hc, hs⟩ := ht 0
  simp only [add_zero] at hc hs
  have hq : turnX p' * turnY p' = turnX p * turnY p := by
    simp only [turnX, turnY, hc, hs, ← h0, ← h1]
    linear_combination (Real.cos (Real.pi * p 2) * p 0 - Real.sin (Real.pi * p 2) * p 1) *
      (Real.sin (Real.pi * p 2) * p 0 + Real.cos (Real.pi * p 2) * p 1) * hε
  simp [upstairs, form, coeff, Fin.sum_univ_three, hq, h0, h1]

/-- The flow upstairs descends. -/
theorem upstairsFlow_congr {p p' : Space3} (h : SolidTube.proj p = SolidTube.proj p') (t : ℝ) :
    SolidTube.proj (upstairsFlow t p) = SolidTube.proj (upstairsFlow t p') := by
  obtain ⟨ε, hε, h0, h1, ht⟩ := exists_sign h
  obtain ⟨-, -, n, hn⟩ := SolidTube.proj_eq_proj_iff.1 h
  obtain ⟨hc, hs⟩ := ht 0
  simp only [add_zero] at hc hs
  have hX : turnX p' = ε * turnX p := by simp only [turnX, hc, hs, ← h0, ← h1]; ring
  have hY : turnY p' = ε * turnY p := by simp only [turnY, hc, hs, ← h0, ← h1]; ring
  refine SolidTube.proj_eq_proj_iff.2 ⟨?_, ?_, n, ?_⟩
  · simp [upstairsFlow, (ht t).1, (ht t).2, hX, hY]
    linear_combination -(Real.cos (Real.pi * (p 2 + t)) * (Real.exp t * turnX p) +
      Real.sin (Real.pi * (p 2 + t)) * (Real.exp (-t) * turnY p)) * hε
  · simp [upstairsFlow, (ht t).1, (ht t).2, hX, hY]
    linear_combination -(-Real.sin (Real.pi * (p 2 + t)) * (Real.exp t * turnX p) +
      Real.cos (Real.pi * (p 2 + t)) * (Real.exp (-t) * turnY p)) * hε
  · simp [upstairsFlow, ← hn]

/-- The flow at a projected point. -/
theorem flow_proj (t : ℝ) (p : Space3) :
    flow t (SolidTube.proj p) = SolidTube.proj (upstairsFlow t p) :=
  upstairsFlow_congr (SolidTube.proj_lift _) t

/-- The form at a projected point is the form upstairs. -/
theorem negativeForm_proj (z : Space3) :
    (negativeForm (SolidTube.proj z) : Space3 [⋀^Fin 1]→L[ℝ] ℝ) = upstairs z :=
  upstairs_congr (SolidTube.proj_lift _)

/-- The value of the form upstairs on one vector. -/
theorem upstairs_apply (p v : Space3) :
    upstairs p (fun _ => v) = -(p 1 / 2) * v 0 + p 0 / 2 * v 1 +
      (1 + Real.pi / 2 * (p 0 * p 0 + p 1 * p 1) + turnX p * turnY p) * v 2 := by
  have e : (fun _ => v) = (![v] : Fin 1 → Space3) := by funext i; fin_cases i; rfl
  rw [e, upstairs, form_apply]
  simp [coeff]

/-- The form read in a chart is the form upstairs. -/
theorem formInChart_eq (x₀ : SolidTube) {z : Space3} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    Manifold.formInChartB (𝓡 3) x₀ negativeForm z = upstairs z := by
  have hq := (extChartAt (𝓡 3) x₀).map_target hz
  have key : ∀ q : SolidTube, q = SolidTube.proj z → q ∈ (extChartAt (𝓡 3) x₀).source →
      (negativeForm q).compContinuousLinearMap (tangentCoordChange (𝓡 3) x₀ q q) =
        upstairs z := by
    rintro q rfl h
    rw [SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
    ext v
    exact congrArg (fun η : Space3 [⋀^Fin 1]→L[ℝ] ℝ => η v) (negativeForm_proj z)
  exact key _ (SolidTube.extChartAt_symm_apply x₀ z) hq

/-- The partial derivatives of the third coefficient are periodic. -/
theorem partial_congr {p p' : Space3} (h : SolidTube.proj p = SolidTube.proj p') :
    Real.cos (Real.pi * p' 2) * turnY p' + Real.sin (Real.pi * p' 2) * turnX p' =
        Real.cos (Real.pi * p 2) * turnY p + Real.sin (Real.pi * p 2) * turnX p ∧
      Real.cos (Real.pi * p' 2) * turnX p' - Real.sin (Real.pi * p' 2) * turnY p' =
        Real.cos (Real.pi * p 2) * turnX p - Real.sin (Real.pi * p 2) * turnY p := by
  obtain ⟨ε, hε, h0, h1, ht⟩ := exists_sign h
  obtain ⟨hc, hs⟩ := ht 0
  simp only [add_zero] at hc hs
  simp only [turnX, turnY, hc, hs, ← h0, ← h1]
  constructor
  · linear_combination (Real.cos (Real.pi * p 2) * (Real.sin (Real.pi * p 2) * p 0 +
      Real.cos (Real.pi * p 2) * p 1) + Real.sin (Real.pi * p 2) *
        (Real.cos (Real.pi * p 2) * p 0 - Real.sin (Real.pi * p 2) * p 1)) * hε
  · linear_combination (Real.cos (Real.pi * p 2) * (Real.cos (Real.pi * p 2) * p 0 -
      Real.sin (Real.pi * p 2) * p 1) - Real.sin (Real.pi * p 2) *
        (Real.sin (Real.pi * p 2) * p 0 + Real.cos (Real.pi * p 2) * p 1)) * hε

/-- The exterior derivative of the form. -/
theorem extDeriv_negativeForm (p u v : Space3) :
    Manifold.extDeriv (𝓡 3) negativeForm (SolidTube.proj p) ![u, v] =
      (u 0 * v 1 - u 1 * v 0) +
        (Real.pi * p 0 + (Real.cos (Real.pi * p 2) * turnY p +
          Real.sin (Real.pi * p 2) * turnX p)) * (u 0 * v 2 - u 2 * v 0) +
        (Real.pi * p 1 + (Real.cos (Real.pi * p 2) * turnX p -
          Real.sin (Real.pi * p 2) * turnY p)) * (u 1 * v 2 - u 2 * v 1) := by
  set q := SolidTube.proj p
  set z := extChartAt (𝓡 3) q q with hz
  have hq : SolidTube.proj z = q :=
    (SolidTube.extChartAt_symm_apply q z).symm.trans
      ((extChartAt (𝓡 3) q).left_inv (mem_extChartAt_source q))
  obtain ⟨k₀, k₁⟩ := partial_congr hq
  obtain ⟨z0, z1, -⟩ := SolidTube.proj_eq_proj_iff.1 hq
  rw [k₀, k₁, ← z0, ← z1]
  have hev : Manifold.formInChartB (𝓡 3) q negativeForm =ᶠ[𝓝 z] upstairs := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) q] with w hw
    exact formInChart_eq q hw
  have h12 : Manifold.extDeriv (𝓡 3) negativeForm q = _root_.extDeriv upstairs z := by
    show extDerivWithin (Manifold.formInChartB (𝓡 3) q negativeForm) (range (𝓡 3)) z = _
    rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ, hev.extDeriv_eq]
  have h0 : HasFDerivAt (fun p : Space3 => p 0)
      (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun p : Space3 => p 1)
      (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun p : Space3 => p 2)
      (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hX := ((h2.const_mul Real.pi).cos.mul h0).fun_sub ((h2.const_mul Real.pi).sin.mul h1)
  have hY := ((h2.const_mul Real.pi).sin.mul h0).fun_add ((h2.const_mul Real.pi).cos.mul h1)
  have hc0 := ((h1.mul_const (2 : ℝ)⁻¹).neg).smul_const (dx 0)
  have hc1 := (h0.mul_const (2 : ℝ)⁻¹).smul_const (dx 1)
  have hc2 := (((((h0.mul h0).fun_add (h1.mul h1)).const_mul (Real.pi / 2)).const_add
    1).fun_add (hX.mul hY)).smul_const (dx 2)
  have h : HasFDerivAt upstairs _ z := ((hc0.fun_add hc1).fun_add hc2).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by
      show form coeff w = _
      simp [form, coeff, turnX, turnY, Fin.sum_univ_three, div_eq_mul_inv]
      exact neg_smul (R := ℝ) _ (dx 0))
  refine (congrArg (fun η : Space3 [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v]) h12).trans ?_
  rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv]
  simp [dx_apply, turnX, turnY]
  ring

/-- The value of the form. -/
theorem negativeForm_apply (p v : Space3) :
    negativeForm (SolidTube.proj p) (fun _ => v) = -(p 1 / 2) * v 0 + p 0 / 2 * v 1 +
      (1 + Real.pi / 2 * (p 0 * p 0 + p 1 * p 1) + turnX p * turnY p) * v 2 :=
  (congrArg (fun η : Space3 [⋀^Fin 1]→L[ℝ] ℝ => η fun _ => v) (negativeForm_proj p)).trans
    (upstairs_apply p v)

/-- The form upstairs is smooth. -/
theorem contDiff_upstairs : ContDiff ℝ ∞ upstairs := by
  show ContDiff ℝ ∞ fun p : Space3 => ∑ i, coeff i p • dx i
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.smul (f := fun p : Space3 => coeff i p) (g := fun _ : Space3 => dx i) ?_
    contDiff_const
  fin_cases i <;> simp [coeff, turnX, turnY] <;> fun_prop

/-- **The half-twisted saddle form is a positive contact form.** -/
theorem isContactForm_negativeForm : IsContactForm SolidTube.orientation negativeForm := by
  refine ⟨fun x₀ => contDiff_upstairs.contDiffOn.congr fun _ hz => formInChart_eq x₀ hz,
    fun q b hb => ?_⟩
  obtain ⟨p, rfl⟩ := SolidTube.proj_surjective q
  have hdet := (Manifold.orientation_eq_euclidean_iff (show Module.Basis _ ℝ Space3 from b)
    (0 : Space3)).1 hb
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply] at hdet
  set i : Fin 3 → Fin (Module.finrank ℝ Space3) :=
    fun j => finCongr finrank_euclideanSpace_fin.symm j
  have hv : (fun j => b (i j)) = ![b (i 0), b (i 1), b (i 2)] := by
    funext j; fin_cases j <;> rfl
  rw [hv]
  have hw := Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := SolidTube)
    (ContinuousLinearMap.mul ℝ ℝ) negativeForm (Manifold.extDeriv (𝓡 3) negativeForm)
    (SolidTube.proj p) (b (i 0)) (b (i 1)) (b (i 2))
  simp only [ContinuousLinearMap.mul_apply'] at hw
  rw [hw]
  have h1 : ∀ d : Space3, (![d] : Fin 1 → Space3) = fun _ => d := fun d => by
    funext j; fin_cases j; rfl
  have pos : ∀ u v w : Space3,
      0 < u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 + v 0 * w 1 * u 2 +
        w 0 * u 1 * v 2 - w 0 * v 1 * u 2 →
      0 < negativeForm (SolidTube.proj p) (![u] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) negativeForm (SolidTube.proj p) ![v, w] -
        negativeForm (SolidTube.proj p) (![v] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) negativeForm (SolidTube.proj p) ![u, w] +
        negativeForm (SolidTube.proj p) (![w] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) negativeForm (SolidTube.proj p) ![u, v] := by
    intro u v w h
    rw [h1 u, h1 v, h1 w, negativeForm_apply, negativeForm_apply, negativeForm_apply,
      extDeriv_negativeForm, extDeriv_negativeForm, extDeriv_negativeForm]
    simp only [turnX, turnY] at *
    ring_nf at h ⊢
    linarith
  exact pos _ _ _ hdet

/-- **The Reeb vector.** -/
theorem reebVector_spec (p : Space3) :
    negativeForm (SolidTube.proj p) (fun _ => reebVector p) = 1 ∧
      ∀ w : Space3,
        Manifold.extDeriv (𝓡 3) negativeForm (SolidTube.proj p) ![reebVector p, w] = 0 := by
  refine ⟨(negativeForm_apply p _).trans ?_, fun w => (extDeriv_negativeForm p _ w).trans ?_⟩
  · simp [reebVector, turnX, turnY]
    ring
  · simp [reebVector, turnX, turnY]
    ring

/-- Near every point the flow is the projection of the flow upstairs in the preferred chart. -/
theorem flow_eventuallyEq (q : SolidTube) :
    ∀ᶠ q' in 𝓝 q, ∀ t, flow t q' =
      SolidTube.proj (upstairsFlow t (extChartAt (𝓡 3) q q')) := by
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) q] with q' hq' t
  rw [← flow_proj, ← SolidTube.extChartAt_symm_apply q, (extChartAt (𝓡 3) q).left_inv hq']

/-- The flow upstairs is smooth in time and point together. -/
theorem contDiff_upstairsFlow : ContDiff ℝ ∞ fun r : ℝ × Space3 => upstairsFlow r.1 r.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [upstairsFlow, turnX, turnY] <;> fun_prop

/-- The flow is smooth in time and point together. -/
theorem contMDiff_flow :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × SolidTube => flow p.1 p.2) := by
  intro p
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space3) ∞
      (fun r : ℝ × SolidTube => (r.1, extChartAt (𝓡 3) p.2 r.2)) p :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt).comp p contMDiffAt_snd)
  refine (((SolidTube.contMDiff_proj ∞).comp contDiff_upstairsFlow.contMDiff).contMDiffAt.comp
    p hc).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (flow_eventuallyEq p.2)] with r hr
  exact hr r.1

/-- The flow starts at the identity. -/
theorem flow_zero (q : SolidTube) : flow 0 q = q := by
  obtain ⟨p, rfl⟩ := SolidTube.proj_surjective q
  rw [flow_proj]
  congr 1
  have := Real.sin_sq_add_cos_sq (Real.pi * p 2)
  ext i
  fin_cases i <;> simp [upstairsFlow, turnX, turnY]
  · linear_combination p 0 * this
  · linear_combination p 1 * this

/-- The velocity of the flow is the Reeb vector. -/
theorem hasMFDerivAt_flow (p : Space3) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => flow t (SolidTube.proj p)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (reebVector (upstairsFlow t p))) := by
  have hd : HasDerivAt (fun t => upstairsFlow t p) (reebVector (upstairsFlow t p)) t := by
    have hl := ((hasDerivAt_id t).const_add (p 2)).const_mul Real.pi
    have he := (hasDerivAt_id t).exp.mul_const (turnX p)
    have he' := (hasDerivAt_id t).neg.exp.mul_const (turnY p)
    have sq := Real.sin_sq_add_cos_sq (Real.pi * (p 2 + t))
    set c := Real.cos (Real.pi * (p 2 + t))
    set σ := Real.sin (Real.pi * (p 2 + t))
    have h : HasDerivAt (fun t => ![Real.cos (Real.pi * (p 2 + t)) * (Real.exp t * turnX p) +
          Real.sin (Real.pi * (p 2 + t)) * (Real.exp (-t) * turnY p),
        -Real.sin (Real.pi * (p 2 + t)) * (Real.exp t * turnX p) +
          Real.cos (Real.pi * (p 2 + t)) * (Real.exp (-t) * turnY p), p 2 + t])
        ![-σ * Real.pi * (Real.exp t * turnX p) + c * (Real.exp t * turnX p) +
          (c * Real.pi * (Real.exp (-t) * turnY p) - σ * (Real.exp (-t) * turnY p)),
        -(c * Real.pi) * (Real.exp t * turnX p) - σ * (Real.exp t * turnX p) +
          (-σ * Real.pi * (Real.exp (-t) * turnY p) - c * (Real.exp (-t) * turnY p)), 1] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i <;> dsimp
      · exact ((hl.cos.mul he).add (hl.sin.mul he')).congr_deriv (by simp [c, σ]; ring)
      · exact (((hl.sin.neg).mul he).add (hl.cos.mul he')).congr_deriv (by simp [c, σ]; ring)
      · exact (hasDerivAt_id t).const_add (p 2)
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t h).congr_deriv ?_
    have e0 : turnX (upstairsFlow t p) = Real.exp t * turnX p := by
      simp [turnX, upstairsFlow]
      linear_combination (Real.exp t *
        (Real.cos (Real.pi * p 2) * p 0 - Real.sin (Real.pi * p 2) * p 1)) * sq
    have e1 : turnY (upstairsFlow t p) = Real.exp (-t) * turnY p := by
      simp [turnY, upstairsFlow]
      linear_combination (Real.exp (-t) *
        (Real.sin (Real.pi * p 2) * p 0 + Real.cos (Real.pi * p 2) * p 1)) * sq
    ext i
    fin_cases i <;> simp only [reebVector, e0, e1] <;> simp [upstairsFlow, c, σ] <;> ring
  refine (((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (upstairsFlow t p)).hasMFDerivAt.comp t hd.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun t => flow_proj t p) |>.congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  rw [SolidTube.mfderiv_proj]
  rfl

/-- The axis is traced by the flow. -/
theorem flow_axis (t : ℝ) : flow t (SolidTube.proj 0) = ((0, 0), (t : UnitAddCircle)) := by
  rw [flow_proj]
  simp [upstairsFlow, turnX, turnY, SolidTube.proj]
  rfl

/-- **Once round the axis the horizontal vector is stretched and reversed.** -/
theorem mfderiv_flow_axis :
    (show Space3 →L[ℝ] Space3 from mfderiv (𝓡 3) (𝓡 3) (flow 1) (SolidTube.proj 0))
        (EuclideanSpace.single 0 1) = (-Real.exp 1) • EuclideanSpace.single 0 1 := by
  set q := SolidTube.proj 0
  set z := extChartAt (𝓡 3) q q
  have hq : SolidTube.proj z = q :=
    (SolidTube.extChartAt_symm_apply q z).symm.trans
      ((extChartAt (𝓡 3) q).left_inv (mem_extChartAt_source q))
  obtain ⟨h0, h1, n, hn⟩ := SolidTube.proj_eq_proj_iff.1 hq.symm
  simp at h0 h1
  replace hn : z 2 = n := by simpa using hn
  have hd := ((contDiff_upstairsFlow.comp (f := fun p : Space3 => ((1 : ℝ), p))
    (contDiff_const.prodMk contDiff_id)).differentiable
    (by simp) z).hasFDerivAt
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (upstairsFlow 1 z)).hasMFDerivAt
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q) q (ContinuousLinearMap.id ℝ Space3) :=
    (hasMFDerivAt_extChartAt (mem_chart_source _ q)).congr_mfderiv mfderiv_extChartAt_self
  have h := ((hp.comp _ hd.hasMFDerivAt).comp q hc).congr_of_eventuallyEq
    ((flow_eventuallyEq q).mono fun q' hq' => hq' 1)
  show mfderiv (𝓡 3) (𝓡 3) (flow 1) q (EuclideanSpace.single 0 1) = _
  rw [h.mfderiv, SolidTube.mfderiv_proj]
  show fderiv ℝ (fun p => upstairsFlow 1 p) z (EuclideanSpace.single 0 1) = _
  have hl : HasDerivAt (fun r : ℝ => z + r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add z
  have hline := (show HasFDerivAt (fun p => upstairsFlow 1 p) _
    (z + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) by
      rw [zero_smul, add_zero]; exact hd).comp_hasDerivAt
      (0 : ℝ) hl
  refine hline.unique ?_
  have hcos : Real.cos (Real.pi * z 2) * Real.cos (Real.pi * z 2) = 1 := by
    rw [hn, mul_comm Real.pi, Real.cos_int_mul_pi, ← mul_zpow]; norm_num
  have hsin : Real.sin (Real.pi * z 2) = 0 := by
    rw [hn, mul_comm Real.pi, Real.sin_int_mul_pi]
  refine ((((hasDerivAt_id (0 : ℝ)).smul_const ((-Real.exp 1) •
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add (upstairsFlow 1 z)).congr_deriv
      (one_smul ℝ _)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  ext i
  fin_cases i <;> simp [upstairsFlow, turnX, turnY, hsin, mul_add, Real.cos_add_pi,
    Real.sin_add_pi]
  linear_combination -(Real.exp 1 * r) * hcos

end Manifold3.NegativeTube

end
