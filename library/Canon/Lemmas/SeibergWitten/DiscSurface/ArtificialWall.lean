/-
Operators with walls behind the edges of a part of the plane are continued.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Artificial walls

An operator with a wall behind one edge of the page is the same near this edge as an operator with
walls behind two edges.  An operator with walls for some times is the same near one of them as an
operator for all times.

## Main results

* `SeibergWitten.DiscSurface.IsWallOperator.exists_extension`: a second wall.
* `SeibergWitten.DiscSurface.IsWallOperator.comp`: all times.
-/

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

variable {K κ ℓ r τ : ℝ} {p q : ℂ} {J : Set ℝ} {B : Set ℝ} {m c : ℂ → ℝ}
  {A A' Q : ℂ → ℂ →L[ℝ] ℂ}

/-- A function of the real part that is `0` up to `ℓ` and `1` from `ℓ + r` on. -/
private def step (ℓ r : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((z.re - ℓ) / r)

private theorem contDiff_step (ℓ r : ℝ) : ContDiff ℝ ∞ (step ℓ r) :=
  Real.smoothTransition.contDiff.comp ((reCLM.contDiff.sub contDiff_const).div_const r)

private theorem step_of_le (hr : 0 < r) {z : ℂ} (hz : z.re ≤ ℓ) : step ℓ r z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hr.le)

private theorem step_of_ge (hr : 0 < r) {z : ℂ} (hz : ℓ + r ≤ z.re) : step ℓ r z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith))

private theorem step_mem (ℓ r : ℝ) (z : ℂ) : step ℓ r z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem fderiv_step (ℓ r : ℝ) (z : ℂ) : fderiv ℝ (step ℓ r) z I = 0 := by
  have h : DifferentiableAt ℝ (fun x : ℝ => Real.smoothTransition ((x - ℓ) / r)) (reCLM z) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const r)
      : ContDiff ℝ 1 _).differentiable one_ne_zero _
  rw [show step ℓ r = (fun x : ℝ => Real.smoothTransition ((x - ℓ) / r)) ∘ reCLM from rfl,
    fderiv_comp z h reCLM.differentiableAt, reCLM.fderiv, ContinuousLinearMap.comp_apply,
    show reCLM I = 0 from I_re, map_zero]

section graft

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E} {a : E} {z : ℂ}

/-- The function `f` near the left edge, and the constant `a` far from it. -/
private def graft (ℓ : ℝ) (f : ℂ → E) (a : E) (z : ℂ) : E :=
  (1 - step ℓ ℓ z) • f z + step ℓ ℓ z • a

private theorem graft_of_le (hℓ : 0 < ℓ) (hz : z.re ≤ ℓ) : graft ℓ f a z = f z := by
  rw [graft, step_of_le hℓ hz, sub_zero, one_smul, zero_smul, add_zero]

private theorem graft_of_ge (hℓ : 0 < ℓ) (hz : 2 * ℓ ≤ z.re) : graft ℓ f a z = a := by
  rw [graft, step_of_ge hℓ (by linarith), sub_self, one_smul, zero_smul, zero_add]

private theorem graft_eq (hℓ : 0 < ℓ) (hf : ∀ z : ℂ, z.im ∈ J ∧ z.re < 3 * ℓ → 0 ≤ z.re → f z = a)
    (hz : z.im ∈ J) (hz' : 0 ≤ z.re) : graft ℓ f a z = a := by
  rcases lt_or_ge z.re (3 * ℓ) with h | h
  · rw [graft, hf z ⟨hz, h⟩ hz', ← add_smul, sub_add_cancel, one_smul]
  · exact graft_of_ge hℓ (by linarith)

private theorem contDiffOn_graft (hJ : IsOpen J) (hℓ : 0 < ℓ)
    (hf : ContDiffOn ℝ ∞ f {z | z.im ∈ J ∧ z.re < 3 * ℓ}) :
    ContDiffOn ℝ ∞ (graft ℓ f a) {z | z.im ∈ J} := by
  intro z hz
  rcases lt_or_ge z.re (3 * ℓ) with h | h
  · have h1 : {z : ℂ | z.im ∈ J ∧ z.re < 3 * ℓ} ∈ 𝓝 z :=
      ((hJ.preimage continuous_im).inter (isOpen_lt continuous_re continuous_const)).mem_nhds
        ⟨hz, h⟩
    have h2 := (contDiff_step ℓ ℓ).contDiffAt (x := z)
    exact (((contDiffAt_const.sub h2).smul (hf.contDiffAt h1)).add
      (h2.smul contDiffAt_const)).contDiffWithinAt
  · refine (contDiffAt_const.congr_of_eventuallyEq (f := fun _ => a) ?_).contDiffWithinAt
    filter_upwards [continuous_re.continuousAt.eventually_const_lt
      (show 2 * ℓ < z.re by linarith)] with y hy using graft_of_ge hℓ hy.le

/-- The derivative of a function that is constant on the page. -/
private theorem fderiv_graft (hJ : IsOpen J) (hℓ : 0 < ℓ)
    (hf : ∀ z : ℂ, z.im ∈ J ∧ z.re < 3 * ℓ → 0 ≤ z.re → f z = a) (hz : z.im ∈ J) :
    fderiv ℝ (graft ℓ f a) z = if z.re < ℓ then fderiv ℝ f z else 0 := by
  split_ifs with h
  · exact Filter.EventuallyEq.fderiv_eq
      ((continuous_re.continuousAt.eventually_lt_const h).mono fun y hy => graft_of_le hℓ hy.le)
  · rw [← fderiv_const_apply (𝕜 := ℝ) (x := z) a]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(hJ.preimage continuous_im).mem_nhds hz,
      continuous_re.continuousAt.eventually_const_lt (hℓ.trans_le (not_lt.1 h))] with y hy hy'
    exact graft_eq hℓ hf hy hy'.le

end graft

/-- **An artificial wall**: an operator with one wall is continued by one with two walls. -/
theorem IsWallOperator.exists_extension (hJ : IsOpen J) (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hκK : κ ≤ K)
    (hℓ : 0 < ℓ) (hr : 0 < r)
    (h : IsWallOperator K κ (3 * ℓ) r τ p q {z | z.im ∈ J ∧ z.re < 3 * ℓ} B m c A A' Q) :
    ∃ (B₁ : Set ℝ) (m₁ c₁ : ℂ → ℝ) (A₁ A₁' Q₁ : ℂ → ℂ →L[ℝ] ℂ),
      IsWallOperator (2 * K) κ ℓ r τ p (-p) {z | z.im ∈ J} B₁ m₁ c₁ A₁ A₁' Q₁ ∧
      (∀ x < 0, x ∈ B₁ ↔ x ∈ B) ∧
      ∀ z, z.re ≤ ℓ → m₁ z = m z ∧ A₁ z = A z ∧ A₁' z = A' z ∧ Q₁ z = Q z := by
  obtain ⟨M, N, S, hM, hN, hS, hw, hf⟩ := h.exists_factors
  let W : ℂ →L[ℝ] ℂ := r⁻¹ • (ContinuousLinearMap.mul ℝ ℂ (I * -p)).comp
    conjCLE.toContinuousLinearMap
  have hpage (z : ℂ) (hz : z.im ∈ J ∧ z.re < 3 * ℓ) (hz' : 0 ≤ z.re) :=
    hw.page z hz ⟨hz', hz.2.le⟩
  have hfac (z : ℂ) (hz : z.im ∈ J ∧ z.re < 3 * ℓ) (hz' : 0 ≤ z.re) :=
    (hf z hz).2.2.2.1 ⟨hz', hz.2.le⟩
  have hcoef (z : ℂ) (hz : z.im ∈ J ∧ z.re < 3 * ℓ) (hz' : 0 ≤ z.re) :
      A z = ContinuousLinearMap.mul ℝ ℂ I ∧ A' z = ContinuousLinearMap.mul ℝ ℂ τ ∧ Q z = S z := by
    refine ⟨ContinuousLinearMap.ext fun b => ?_, ContinuousLinearMap.ext fun b => ?_,
      ContinuousLinearMap.ext fun b => ?_⟩ <;>
    simp [(hf z hz).2.2.2.2 b, hfac z hz hz']
  have hm0 {z : ℂ} (hz : z.im ∈ J) (hz' : 0 ≤ z.re) : graft ℓ m 0 z = 0 :=
    graft_eq hℓ (fun z hz hz' => (hpage z hz hz').1) hz hz'
  have hc0 {z : ℂ} (hz : z.im ∈ J) (hz' : 0 ≤ z.re) : graft ℓ c 0 z = 0 :=
    graft_eq hℓ (fun z hz hz' => (hpage z hz hz').2.1) hz hz'
  have hm {z : ℂ} (hz : z.im ∈ J) : fderiv ℝ (fun z => graft ℓ m 0 z + step ℓ r z / r) z I =
      (if z.re < ℓ then fderiv ℝ m z else 0) I := by
    have h1 := ((contDiffOn_graft (a := 0) hJ hℓ hw.contDiffOn_mass).contDiffAt
      ((hJ.preimage continuous_im).mem_nhds hz)).differentiableAt (by simp)
    have h2 := (contDiff_step ℓ r).differentiable (by simp) z
    simp only [div_eq_mul_inv]
    rw [(h1.hasFDerivAt.fun_add (h2.hasFDerivAt.mul_const r⁻¹)).fderiv, add_apply, smul_apply,
      fderiv_step, smul_zero, add_zero, fderiv_graft hJ hℓ (fun z hz hz' => (hpage z hz hz').1) hz]
  have hc {z : ℂ} (hz : z.im ∈ J) :=
    fderiv_graft hJ hℓ (fun z hz hz' => (hpage z hz hz').2.1) hz
  refine ⟨B ∩ Iic 0 ∪ Ioo ℓ (ℓ + r), fun z => graft ℓ m 0 z + step ℓ r z / r, graft ℓ c 0,
    graft ℓ A (ContinuousLinearMap.mul ℝ ℂ I), graft ℓ A' (ContinuousLinearMap.mul ℝ ℂ τ),
    fun z => graft ℓ Q 0 z + step ℓ r z • W, ⟨h.abs_sign, graft ℓ M 1, graft ℓ N τ,
      fun z => graft ℓ S 0 z + step ℓ r z • W, contDiffOn_graft hJ hℓ hM, contDiffOn_graft hJ hℓ hN,
      (contDiffOn_graft hJ hℓ hS).add ((contDiff_step ℓ r).contDiffOn.smul contDiffOn_const), ?_,
      fun z hz => ?_⟩, fun x hx => ?_, fun z hz => ?_⟩
  · exact {
      norm_left := hw.norm_left
      norm_right := (norm_neg p).trans hw.norm_left
      measurableSet := (hw.measurableSet.inter measurableSet_Iic).union measurableSet_Ioo
      volume_le := by
        refine (measure_union_le _ _).trans ((add_le_add ((measure_mono inter_subset_left).trans
          hw.volume_le) Real.volume_Ioo.le).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      contDiffOn_mass := (contDiffOn_graft hJ hℓ hw.contDiffOn_mass).add
        ((contDiff_step ℓ r).div_const r).contDiffOn
      contDiffOn_shear := contDiffOn_graft hJ hℓ hw.contDiffOn_shear
      continuousOn := ((contDiffOn_graft hJ hℓ hS).add
        ((contDiff_step ℓ r).contDiffOn.smul contDiffOn_const)).continuousOn
      page := fun z hz h => by
        have h1 := hpage z ⟨hz, by linarith [h.2]⟩ h.1
        simpa only [graft_of_le hℓ h.2, step_of_le hr h.2, zero_div, zero_smul ℝ W, add_zero]
      layer := fun z hz h => by
        rw [hm hz, hc hz]
        rcases h with h | h
        · have h1 : K / r ≤ 2 * K / r := by gcongr; linarith
          have h2 : z.re < ℓ := h.2.trans_lt hℓ
          have h3 := hw.layer z ⟨hz, by linarith⟩ h.1
          simp only [if_pos h2, graft_of_le hℓ h2.le, step_of_le hr h2.le, zero_div, add_zero]
          exact ⟨by linarith, by linarith, h3.2.2.1.trans (by gcongr), h3.2.2.2.trans (by
            rw [mul_div_assoc, mul_div_assoc]
            gcongr)⟩
        · have h2 := (hℓ.trans h.1).le
          have h3 := (step_mem ℓ r z).1
          rw [if_neg h.1.not_gt, if_neg h.1.not_gt, hm0 hz h2, hc0 hz h2, zero_apply, abs_zero,
            zero_add]
          exact ⟨(neg_nonpos.2 (by positivity)).trans (by positivity), by positivity, by positivity,
            by positivity⟩
      mass := fun z hz h h' => by
        rw [hm hz, hc hz]
        rcases lt_or_ge z.re 0 with h1 | h1
        · have h2 := h1.trans hℓ
          have h3 := hw.mass z ⟨hz, by linarith⟩ (fun h3 => h (.inl ⟨h3, h1.le⟩))
            fun h3 => h3.1.not_gt h1
          simpa only [if_pos h2, graft_of_le hℓ h2.le, step_of_le hr h2.le, zero_div, add_zero]
        · have h2 : ℓ < z.re := not_le.1 fun h2 => h' ⟨h1, h2⟩
          rw [if_neg h2.not_gt, if_neg h2.not_gt, hm0 hz h1, hc0 hz h1,
            step_of_ge hr (not_lt.1 fun h3 => h (.inr ⟨h2, h3⟩)), zero_apply, abs_zero, zero_add,
            one_div]
          exact ⟨le_rfl, rfl, by positivity, rfl⟩
      left := fun z hz h a => by
        have h1 := h.le.trans hℓ.le
        simp only [graft_of_le hℓ h1, step_of_le hr h1, zero_div, zero_smul ℝ W, add_zero]
        exact (hw.left z ⟨hz, by linarith⟩ h a).trans (by nlinarith [norm_nonneg a])
      right := fun z hz h a => by
        have h1 := (hℓ.trans h).le
        have h2 : (graft ℓ S 0 z + step ℓ r z • W) a - (((0 : ℝ) : ℂ) * (a - -p * conj a) +
            ((0 + step ℓ r z / r : ℝ) : ℂ) * I * -p * conj a) = (1 - step ℓ ℓ z) • S z a := by
          simp [graft, W]
          ring
        rw [hm0 hz h1, hc0 hz h1, h2, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 (step_mem ℓ ℓ z).2)]
        rcases lt_or_ge z.re (3 * ℓ) with h3 | h3
        · have h4 := (S z).le_of_opNorm_le ((hpage z ⟨hz, h3⟩ h1).2.2.trans hκK) a
          nlinarith [(step_mem ℓ ℓ z).1, norm_nonneg (S z a), norm_nonneg a]
        · rw [step_of_ge hℓ (by linarith), sub_self, zero_mul]
          positivity }
  · rw [fderiv_graft hJ hℓ (fun z hz hz' => (hfac z hz hz').2) hz]
    rcases lt_or_ge z.re ℓ with h1 | h1
    · have h2 := hf z ⟨hz, by linarith⟩
      simp only [if_pos h1, graft_of_le hℓ h1.le, step_of_le hr h1.le, zero_smul ℝ W, add_zero]
      exact ⟨h2.1, h2.2.1, h2.2.2.1.trans (by linarith),
        fun h3 => h2.2.2.2.1 ⟨h3.1, h3.2.trans (by linarith)⟩, h2.2.2.2.2⟩
    · have h2 := hℓ.le.trans h1
      have h3 : graft ℓ Q 0 z = graft ℓ S 0 z := by
        rcases lt_or_ge z.re (3 * ℓ) with h3 | h3
        · rw [graft, graft, (hcoef z ⟨hz, h3⟩ h2).2.2]
        · rw [graft_of_ge hℓ (by linarith), graft_of_ge hℓ (by linarith)]
      rw [if_neg h1.not_gt, graft_eq hℓ (fun z hz hz' => (hfac z hz hz').1) hz h2,
        graft_eq hℓ (fun z hz hz' => (hfac z hz hz').2) hz h2,
        graft_eq hℓ (fun z hz hz' => (hcoef z hz hz').1) hz h2,
        graft_eq hℓ (fun z hz hz' => (hcoef z hz hz').2.1) hz h2]
      simpa [h3] using zero_le_one.trans hK
  · simp [hx.le, (hx.trans hℓ).not_gt]
  · simp only [graft_of_le hℓ hz, step_of_le hr hz, zero_div, zero_smul ℝ W, add_zero, and_self]

/-- **Frozen coefficients**: an operator with walls for the times in `J` is continued to all
times. -/
theorem IsWallOperator.comp {γ : ℝ → ℝ} (hJ : IsOpen J) (hγ : ContDiff ℝ ∞ γ)
    (hγJ : ∀ x, γ x ∈ J) (hγ1 : ∀ x, |deriv γ x| ≤ 1)
    (h : IsWallOperator K κ ℓ r τ p q {z | z.im ∈ J} B m c A A' Q) :
    let Γ (z : ℂ) : ℂ := z.re + γ z.im * I
    IsWallOperator K κ ℓ r τ p q univ B (m ∘ Γ) (c ∘ Γ) (A ∘ Γ) (A' ∘ Γ) (Q ∘ Γ) := by
  intro Γ
  have hre (z : ℂ) : (Γ z).re = z.re := by simp [Γ]
  have him (z : ℂ) : (Γ z).im = γ z.im := by simp [Γ]
  have hΓJ (z : ℂ) : Γ z ∈ {z : ℂ | z.im ∈ J} := by
    show (Γ z).im ∈ J
    rw [him]
    exact hγJ _
  have hΓ : ContDiff ℝ ∞ Γ := (ofRealCLM.contDiff.comp reCLM.contDiff).add
    ((ofRealCLM.contDiff.comp (hγ.comp imCLM.contDiff)).mul contDiff_const)
  have hcomp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
      (hf : ContDiffOn ℝ ∞ f {z | z.im ∈ J}) : ContDiffOn ℝ ∞ (f ∘ Γ) univ :=
    hf.comp hΓ.contDiffOn fun z _ => hΓJ z
  have hderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
      (hf : ContDiffOn ℝ ∞ f {z | z.im ∈ J}) (z : ℂ) :
      ‖fderiv ℝ (f ∘ Γ) z I‖ ≤ ‖fderiv ℝ f (Γ z) I‖ := by
    have h1 := (hf.contDiffAt ((hJ.preimage continuous_im).mem_nhds (hΓJ z))).differentiableAt
      (by simp)
    have h2 : fderiv ℝ Γ z I = deriv γ z.im • I := by
      have h3 := (hγ.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z
        imCLM.hasFDerivAt
      have h4 := (ofRealCLM.comp reCLM).hasFDerivAt.add
        ((ofRealCLM.hasFDerivAt.comp z h3).mul_const I)
      rw [show fderiv ℝ Γ z = _ from h4.fderiv]
      simp [mul_comm I]
    rw [fderiv_comp z h1 (hΓ.differentiable (by simp) z), ContinuousLinearMap.comp_apply, h2,
      map_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hγ1 _)
  obtain ⟨M, N, S, hM, hN, hS, hw, hf⟩ := h.exists_factors
  refine ⟨h.abs_sign, M ∘ Γ, N ∘ Γ, S ∘ Γ, hcomp hM, hcomp hN, hcomp hS, ?_, fun z _ => ?_⟩
  · exact {
      hw with
      contDiffOn_mass := hcomp hw.contDiffOn_mass
      contDiffOn_shear := hcomp hw.contDiffOn_shear
      continuousOn := (hcomp hS).continuousOn
      page := fun z _ hz => hw.page (Γ z) (hΓJ z) (by rwa [hre])
      layer := fun z _ hz => by
        have h1 := hw.layer (Γ z) (hΓJ z) (by rwa [hre])
        exact ⟨h1.1, h1.2.1, (hderiv hw.contDiffOn_mass z).trans h1.2.2.1,
          (hderiv hw.contDiffOn_shear z).trans h1.2.2.2⟩
      mass := fun z _ hz hz' => by
        have h1 := hw.mass (Γ z) (hΓJ z) (by rwa [hre]) (by rwa [hre])
        exact ⟨h1.1, h1.2.1, (hderiv hw.contDiffOn_mass z).trans h1.2.2.1,
          norm_le_zero_iff.1 ((hderiv hw.contDiffOn_shear z).trans (norm_le_zero_iff.2 h1.2.2.2))⟩
      left := fun z _ hz => hw.left (Γ z) (hΓJ z) (by rwa [hre])
      right := fun z _ hz => hw.right (Γ z) (hΓJ z) (by rwa [hre]) }
  · have h1 := hf (Γ z) (hΓJ z)
    rw [hre] at h1
    exact ⟨h1.1, h1.2.1, (hderiv hN z).trans h1.2.2.1, h1.2.2.2⟩

end SeibergWitten.DiscSurface
