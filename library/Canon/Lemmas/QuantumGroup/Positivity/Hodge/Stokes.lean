/-
Change of variables and Stokes' theorem for global forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Calculus
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Integration of global forms

* `HodgeRiemann.ChartAtlas.setIntegral_dom`: change of variables between two charts.
* `HodgeRiemann.ChartAtlas.integral_eq_of_support`: a global form with compact support in one
  chart is integrated in that chart.
* `HodgeRiemann.ChartAtlas.integral_extD`: Stokes' theorem.
-/

open MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann

namespace Form

theorem continuous_top {d : ℕ} : Continuous (top d) :=
  (top d).continuous_of_finiteDimensional

/-- The derivative of a field of forms with compact support has integral zero. -/
theorem integral_top_extD {d : ℕ} {f : (Fin d → ℂ) → Form d} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) : ∫ z, top d (extD f z) = 0 := by
  have key : ∀ a, Integrable (fun z => top d (coordForm a * fderiv ℝ f z (coordVec a))) ∧
      ∫ z, top d (coordForm a * fderiv ℝ f z (coordVec a)) = 0 := by
    intro a
    set L : Form d →L[ℝ] ℝ :=
      (LinearMap.toContinuousLinearMap (top d)).comp (mulCLM d (coordForm a))
    set u : (Fin d → ℂ) → ℝ := fun z => L (f z)
    have hu : ContDiff ℝ 1 u := L.contDiff.comp hf
    have hus : HasCompactSupport u := hs.comp_left L.map_zero
    have hd : ∀ z, fderiv ℝ u z (coordVec a) =
        top d (coordForm a * fderiv ℝ f z (coordVec a)) := fun z => by
      rw [show fderiv ℝ u z = _ from
        (L.hasFDerivAt.comp z (hf.differentiable one_ne_zero z).hasFDerivAt).fderiv]
      rfl
    have hi : Integrable (fun z => fderiv ℝ u z (coordVec a)) :=
      ((hu.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport
        (hus.fderiv_apply ℝ (coordVec a))
    refine ⟨by simpa only [hd] using hi, ?_⟩
    simp only [← hd]
    have h0 : Integrable (fun z => fderiv ℝ (fun _ => (1 : ℝ)) z (coordVec a) * u z) := by simp
    have h1 : Integrable (fun z => (1 : ℝ) * fderiv ℝ u z (coordVec a)) := by simpa using hi
    have h2 : Integrable (fun z => (1 : ℝ) * u z) := by
      simpa using hu.continuous.integrable_of_hasCompactSupport hus
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) h0 h1 h2
      (fun _ _ => differentiableAt_const _) fun z _ => hu.differentiable one_ne_zero z
  simp only [extD, map_sum]
  rw [integral_finsetSum _ fun a _ => (key a).1, Finset.sum_eq_zero fun a _ => (key a).2]

end Form

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d) {f g : ι → (Fin d → ℂ) → Form d}
  {σ τ : ι}

theorem fderiv_trans {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    fderiv ℝ (X.trans σ τ) z = (fderiv ℂ (X.trans σ τ) z).restrictScalars ℝ :=
  (((X.holomorphic σ τ).contDiffAt ((X.isOpen_dom σ τ).mem_nhds hz)).differentiableAt
    (by simp)).fderiv_restrictScalars ℝ

/-- The transitions preserve the orientation. -/
theorem det_fderiv_trans_nonneg {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    0 ≤ LinearMap.det (fderiv ℝ (X.trans σ τ) z).toLinearMap := by
  rw [X.fderiv_trans hz]
  exact (Complex.normSq_nonneg _).trans_eq (Form.det_restrictScalars_complex _).symm

/-- Pullback along a transition commutes with `J`. -/
theorem J_pullback_trans {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) (a : Form d) :
    Form.J d (Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap a) =
      Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap (Form.J d a) := by
  rw [X.fderiv_trans hz]
  exact Form.J_pullback (fderiv ℂ (X.trans σ τ) z).toLinearMap a

theorem image_trans (σ τ : ι) : X.trans σ τ '' X.dom σ τ = X.dom τ σ := by
  refine (X.mapsTo σ τ).image_subset.antisymm fun z hz => ?_
  exact ⟨X.trans τ σ z, X.mapsTo τ σ hz, X.inverse τ σ z hz⟩

theorem injOn_trans (σ τ : ι) : Set.InjOn (X.trans σ τ) (X.dom σ τ) := fun z hz w hw h => by
  rw [← X.inverse σ τ z hz, h, X.inverse σ τ w hw]

/-- Change of variables between two charts. -/
theorem setIntegral_dom (hf : X.IsGlobal f) (u : (Fin d → ℂ) → ℝ) (σ τ : ι) :
    ∫ z in X.dom σ τ, u (X.trans σ τ z) * Form.top d (f σ z) =
      ∫ z in X.dom τ σ, u z * Form.top d (f τ z) := by
  rw [← X.image_trans σ τ, integral_image_eq_integral_abs_det_fderiv_smul volume
    (X.isOpen_dom σ τ).measurableSet
    (fun z hz => ((X.contDiffAt_trans hz).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) (X.injOn_trans σ τ)]
  refine setIntegral_congr_fun (X.isOpen_dom σ τ).measurableSet fun z hz => ?_
  simp only [← hf.2 σ τ z hz, Form.top_pullback, ContinuousLinearMap.det,
    abs_of_nonneg (X.det_fderiv_trans_nonneg hz), smul_eq_mul]
  ring

theorem continuous_top_apply (hf : X.IsGlobal f) (σ : ι) :
    Continuous fun z => Form.top d (f σ z) :=
  Form.continuous_top.comp (hf.1 σ).continuous

theorem integrable_bump_mul_top (hf : X.IsGlobal f) (σ : ι) :
    Integrable fun z => X.bump σ σ z * Form.top d (f σ z) :=
  ((X.bump_smooth σ σ).continuous.mul (X.continuous_top_apply hf σ)).integrable_of_hasCompactSupport
    (X.bump_compact σ).mul_right

theorem integral_add (hf : X.IsGlobal f) (hg : X.IsGlobal g) :
    X.integral (f + g) = X.integral f + X.integral g := by
  simp only [integral, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← MeasureTheory.integral_add (X.integrable_bump_mul_top hf σ)
    (X.integrable_bump_mul_top hg σ)]
  simp only [Pi.add_apply, map_add, mul_add]

theorem integral_smul (r : ℝ) (f : ι → (Fin d → ℂ) → Form d) :
    X.integral (r • f) = r * X.integral f := by
  simp only [integral, Finset.mul_sum, ← MeasureTheory.integral_const_mul]
  refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Pi.smul_apply, map_smul, smul_eq_mul]
  ring

theorem integral_sum {κ : Type*} (t : Finset κ) {F : κ → ι → (Fin d → ℂ) → Form d}
    (hF : ∀ i ∈ t, X.IsGlobal (F i)) : X.integral (∑ i ∈ t, F i) = ∑ i ∈ t, X.integral (F i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [integral]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, X.integral_add (hF a (s.mem_insert_self a))
      (X.globalForms.sum_mem fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- A global form with compact support in the chart `σ` is integrated in that chart. -/
theorem integral_eq_of_support (hf : X.IsGlobal f) (σ : ι) {K : Set (Fin d → ℂ)}
    (hK : IsCompact K) (hsupp : ∀ τ z, f τ z ≠ 0 → z ∈ X.dom τ σ ∧ X.trans τ σ z ∈ K) :
    X.integral f = ∫ z, Form.top d (f σ z) := by
  have hfσ : HasCompactSupport fun z => Form.top d (f σ z) := by
    refine HasCompactSupport.intro hK fun z hz => ?_
    by_contra h
    refine hz ?_
    have := (hsupp σ z fun h0 => h (by simp only [h0, map_zero])).2
    rwa [X.trans_self] at this
  have hterm : ∀ τ, ∫ z, X.bump τ τ z * Form.top d (f τ z) =
      ∫ z, X.bump τ σ z * Form.top d (f σ z) := by
    intro τ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X.dom τ σ) fun z hz => ?_,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := X.dom σ τ)
        (f := fun z => X.bump τ σ z * Form.top d (f σ z)) fun z hz => ?_,
      ← X.setIntegral_dom hf (X.bump τ σ) τ σ]
    · refine setIntegral_congr_fun (X.isOpen_dom τ σ).measurableSet fun z hz => ?_
      simp only [X.bump_trans τ τ σ z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (X.tsupport_bump τ σ h)), zero_mul]
    · by_contra h
      exact hz (hsupp τ z fun h0 => h (by simp [h0])).1
  rw [integral, Finset.sum_congr rfl fun τ _ => hterm τ, ← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ∑ τ, _ = _
    rw [← Finset.sum_mul, X.sum_bump σ z, one_mul]
  · intro τ _
    exact ((X.bump_smooth τ σ).continuous.mul
      (X.continuous_top_apply hf σ)).integrable_of_hasCompactSupport hfσ.mul_left

/-- The part of a family of fields of forms cut out by the bump function of the chart `σ`. -/
def cut (σ : ι) (f : ι → (Fin d → ℂ) → Form d) : ι → (Fin d → ℂ) → Form d :=
  fun τ z => X.bump σ τ z • f τ z

theorem isGlobal_cut (hf : X.IsGlobal f) (σ : ι) : X.IsGlobal (X.cut σ f) := by
  refine ⟨fun τ => (X.bump_smooth σ τ).smul (hf.1 τ), fun τ υ z hz => ?_⟩
  simp only [cut, map_smul, X.bump_trans σ τ υ z hz, hf.2 τ υ z hz]

theorem sum_cut (f : ι → (Fin d → ℂ) → Form d) : ∑ σ, X.cut σ f = f := by
  funext τ z
  simp only [Finset.sum_apply, cut, ← Finset.sum_smul, X.sum_bump, one_smul]

/-- Stokes' theorem. -/
theorem integral_extD (hf : X.IsGlobal f) : X.integral (extD f) = 0 := by
  have hext : extD f = ∑ σ, extD (X.cut σ f) := by
    funext τ z
    conv_lhs => rw [← X.sum_cut f]
    simp only [extD, Finset.sum_apply, Finset.sum_fn]
    exact Form.extD_sum _ fun σ _ => ((X.isGlobal_cut hf σ).1 τ).differentiable (by simp) z
  rw [hext, X.integral_sum _ fun σ _ => X.isGlobal_extD (X.isGlobal_cut hf σ)]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [X.integral_eq_of_support (X.isGlobal_extD (X.isGlobal_cut hf σ)) σ (X.bump_compact σ)]
  · exact Form.integral_top_extD
      (((X.isGlobal_cut hf σ).1 σ).of_le (WithTop.coe_le_coe.mpr le_top))
      (X.bump_compact σ).smul_right
  · intro τ z hne
    have hev : ¬ X.cut σ f τ =ᶠ[𝓝 z] fun _ => 0 := fun h =>
      hne ((Form.extD_congr h).trans (Form.extD_const 0))
    have hz : z ∈ X.dom τ σ := X.tsupport_bump σ τ <| by
      by_contra h
      refine hev ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with w hw
      simp only [cut, hw, Pi.zero_apply, zero_smul]
    refine ⟨hz, ?_⟩
    by_contra h
    refine hev ?_
    filter_upwards [(X.isOpen_dom τ σ).mem_nhds hz,
      (X.contDiffAt_trans hz).continuousAt.eventually_mem
        ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with w hw hw'
    simp only [cut, ← X.bump_trans σ τ σ w hw, image_eq_zero_of_notMem_tsupport hw', zero_smul]

end ChartAtlas

end HodgeRiemann
