/-
The exterior derivative of fields of forms on `ℂ^d`.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FormBasic
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold

/-!
# Calculus of forms

* `HodgeRiemann.Form.extD_mul`: the Leibniz rule.
* `HodgeRiemann.Form.extD_extD`: the derivative squares to zero.
* `HodgeRiemann.Form.extD_pullField`: the derivative commutes with pullback along a map of
  class `C^2`.
* `HodgeRiemann.ChartAtlas.isGlobal_extD`: the derivative of a global form is global.
-/

open Module Filter
open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d e : ℕ}

/-- The product of forms as a continuous bilinear map. -/
def mulCLM (d : ℕ) : Form d →L[ℝ] Form d →L[ℝ] Form d :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Form d →ₗ[ℝ] Form d) ≃ₗ[ℝ] Form d →L[ℝ] Form d).toLinearMap
      ∘ₗ LinearMap.mul ℝ (Form d))

@[simp]
theorem mulCLM_apply (a b : Form d) : mulCLM d a b = a * b :=
  rfl

/-- The coefficient at a set of coordinates as a continuous linear map. -/
def coeffCLM (s : Finset (Coord d)) : Form d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => f s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp]
theorem coeffCLM_apply (s : Finset (Coord d)) (f : Form d) : coeffCLM s f = f s :=
  rfl

variable {f g : (Fin d → ℂ) → Form d} {φ : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}

theorem contDiffAt_mul {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f z) (hg : ContDiffAt ℝ n g z) :
    ContDiffAt ℝ n (fun w => f w * g w) z :=
  ((mulCLM d).contDiff.contDiffAt.comp z hf).clm_apply hg

theorem differentiableAt_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun w => f w * g w) z :=
  ((mulCLM d).hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

theorem fderiv_mul_apply (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (v : Fin d → ℂ) :
    fderiv ℝ (fun w => f w * g w) z v = f z * fderiv ℝ g z v + fderiv ℝ f z v * g z := by
  rw [show fderiv ℝ (fun w => f w * g w) z = _ from
    ((mulCLM d).hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv]
  rfl

theorem extD_congr (h : f =ᶠ[𝓝 z] g) : extD f z = extD g z := by
  simp only [extD, h.fderiv_eq]

theorem extD_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    extD (fun w => f w + g w) z = extD f z + extD g z := by
  simp only [extD, fderiv_fun_add hf hg, _root_.add_apply, mul_add, Finset.sum_add_distrib]

theorem extD_const_smul (r : ℝ) (hf : DifferentiableAt ℝ f z) :
    extD (fun w => r • f w) z = r • extD f z := by
  simp only [extD, fderiv_fun_const_smul hf r, _root_.smul_apply, mul_smul_comm, Finset.smul_sum]

theorem extD_const (c : Form d) : extD (fun _ => c) z = 0 := by
  simp [extD]

theorem extD_sum {κ : Type*} (t : Finset κ) {F : κ → (Fin d → ℂ) → Form d}
    (hF : ∀ i ∈ t, DifferentiableAt ℝ (F i) z) :
    extD (fun w => ∑ i ∈ t, F i w) z = ∑ i ∈ t, extD (F i) z := by
  simp only [extD, fderiv_fun_sum hF, FunLike.coe_sum, Finset.sum_apply,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem extD_mem_gr {k : ℕ} (hf : ∀ w, f w ∈ gr d k) : extD f z ∈ gr d (k + 1) := by
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [add_comm k 1]
  refine mul_mem_gr (coordForm_mem_gr a) fun s hs => ?_
  by_cases h : DifferentiableAt ℝ f z
  · have hc : (fun w => coeffCLM s (f w)) = fun _ => (0 : ℝ) := funext fun w => hf w s hs
    have := (coeffCLM s).hasFDerivAt.comp z h.hasFDerivAt
    have h0 := this.fderiv
    rw [Function.comp_def, hc, fderiv_fun_const] at h0
    exact (DFunLike.congr_fun h0 (coordVec a)).symm
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

/-- The derivative of a function times a field of forms. -/
theorem extD_smul (hφ : DifferentiableAt ℝ φ z) (hf : DifferentiableAt ℝ f z) :
    extD (fun w => φ w • f w) z =
      (∑ a, fderiv ℝ φ z (coordVec a) • coordForm a) * f z + φ z • extD f z := by
  simp only [extD, fderiv_fun_smul hφ hf, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, mul_add, mul_smul_comm, Finset.sum_add_distrib,
    Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact add_comm _ _

theorem extD_smul_const (hφ : DifferentiableAt ℝ φ z) (c : Form d) :
    extD (fun w => φ w • c) z = (∑ a, fderiv ℝ φ z (coordVec a) • coordForm a) * c := by
  rw [extD_smul hφ (differentiableAt_const c), extD_const, smul_zero, add_zero]

/-- The Leibniz rule. -/
theorem extD_mul {k : ℕ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hk : f z ∈ gr d k) :
    extD (fun w => f w * g w) z = extD f z * g z + (-1 : ℝ) ^ k • (f z * extD g z) := by
  simp only [extD, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_mul_apply hf hg, mul_add, ← mul_assoc (coordForm a) (f z), coordForm_mul a hk,
    smul_mul_assoc, mul_assoc (f z), mul_assoc (coordForm a) (fderiv ℝ f z (coordVec a)), add_comm]

theorem contDiffAt_extD {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (extD f) z :=
  ContDiffAt.sum fun a _ => ((mulCLM d (coordForm a)).contDiff.contDiffAt.comp z
    ((hf.fderiv_right hmn).clm_apply contDiffAt_const))

/-- The exterior derivative squares to zero. -/
theorem extD_extD (hf : ContDiffAt ℝ 2 f z) : extD (extD f) z = 0 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  set T := fderiv ℝ (fderiv ℝ f) z
  have hT : ∀ v w, T v w = T w v := hf.isSymmSndFDerivAt (by simp)
  have hd : ∀ v, fderiv ℝ (extD f) z v = ∑ b, coordForm b * T v (coordVec b) := by
    intro v
    have := HasFDerivAt.fun_sum (u := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
      (mulCLM d (coordForm b)).hasFDerivAt.comp z
        ((ContinuousLinearMap.apply ℝ (Form d) (coordVec b)).hasFDerivAt.comp z h1.hasFDerivAt)
    rw [show fderiv ℝ (extD f) z = _ from this.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    rfl
  simp only [extD, hd, Finset.mul_sum, ← mul_assoc]
  have hs : ∀ F : Coord d → Coord d → Form d, (∀ a b, F a b = -F b a) →
      ∑ a, ∑ b, F a b = 0 := by
    intro F hF
    have h : ∑ a, ∑ b, F a b = -∑ a, ∑ b, F a b := by
      conv_rhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hF a b
    have h2 : (2 : ℝ) • ∑ a, ∑ b, F a b = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine hs _ fun a b => ?_
  rw [coordForm_mul_coordForm a b, neg_mul, hT]

theorem exteriorAlgEquiv_ι (m : Coord d → ℝ) :
    exteriorAlgEquiv d (ExteriorAlgebra.ι ℝ m) = ∑ a, m a • coordForm a := by
  conv_lhs => rw [pi_eq_sum_univ' m]
  simp only [map_sum, map_smul, coordForm_eq]

variable {h : (Fin d → ℂ) → (Fin e → ℂ)}

/-- The pullback of a field of forms along a map. -/
def pullField (h : (Fin d → ℂ) → (Fin e → ℂ)) (F : (Fin e → ℂ) → Form e) (z : Fin d → ℂ) :
    Form d :=
  pullback (fderiv ℝ h z).toLinearMap (F (h z))

/-- Constant forms pull back to closed forms. -/
theorem extD_pullField_const (hh : ContDiffAt ℝ 2 h z) (x : Form e) :
    DifferentiableAt ℝ (pullField h fun _ => x) z ∧ extD (pullField h fun _ => x) z = 0 := by
  obtain ⟨u, rfl⟩ := (exteriorAlgEquiv e).surjective x
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have : (pullField h fun _ => exteriorAlgEquiv e (algebraMap ℝ _ r)) =
        fun _ => algebraMap ℝ (Form d) r := funext fun w => by
      simp only [pullField, AlgEquiv.commutes, AlgHom.commutes]
    rw [this]
    exact ⟨differentiableAt_const _, extD_const _⟩
  | add u v hu hv =>
    have : (pullField h fun _ => exteriorAlgEquiv e (u + v)) = fun w =>
        pullField h (fun _ => exteriorAlgEquiv e u) w +
          pullField h (fun _ => exteriorAlgEquiv e v) w := funext fun w => by
      simp only [pullField, map_add]
    rw [this]
    exact ⟨hu.1.fun_add hv.1, by rw [extD_add hu.1 hv.1, hu.2, hv.2, add_zero]⟩
  | ι_mul u m hu =>
    set P : (Fin d → ℂ) → Form d := fun w =>
      pullback (fderiv ℝ h w).toLinearMap (exteriorAlgEquiv e (ExteriorAlgebra.ι ℝ m))
    have hP : (pullField h fun _ => exteriorAlgEquiv e (CliffordAlgebra.ι _ m * u)) =
        fun w => P w * pullField h (fun _ => exteriorAlgEquiv e u) w := funext fun w => by
      set p := pullback (fderiv ℝ h w).toLinearMap with hp
      have h1 := map_mul (exteriorAlgEquiv e) (ExteriorAlgebra.ι ℝ m) u
      have h2 := map_mul p (exteriorAlgEquiv e (ExteriorAlgebra.ι ℝ m)) (exteriorAlgEquiv e u)
      simp only [pullField, P, ← hp]
      rw [← h2, ← h1]
    set L : (Fin e → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (∑ a, m a • coordFun a)
    have hev : P =ᶠ[𝓝 z] extD fun w => L (h w) • (1 : Form d) := by
      filter_upwards [hh.eventually fun h2 => ENat.natCast_ne_top 2 (WithTop.coe_injective h2)]
        with w hw
      have hd := hw.differentiableAt two_ne_zero
      have hφ : HasFDerivAt (fun y => L (h y)) (L.comp (fderiv ℝ h w)) w :=
        L.hasFDerivAt.comp w hd.hasFDerivAt
      rw [extD_smul_const hφ.differentiableAt, mul_one, hφ.fderiv]
      simp only [P, exteriorAlgEquiv_ι, map_sum, map_smul, pullback_coordForm, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [L, Finset.sum_smul]
    have hψ : ContDiffAt ℝ 2 (fun w => L (h w) • (1 : Form d)) z :=
      (L.contDiff.contDiffAt.comp z hh).smul contDiffAt_const
    have hPd : DifferentiableAt ℝ P z :=
      ((contDiffAt_extD (m := 1) hψ le_rfl).differentiableAt one_ne_zero).congr_of_eventuallyEq hev
    have hPc : extD P z = 0 := by rw [extD_congr hev, extD_extD hψ]
    have hP1 : P z ∈ gr d 1 := pullback_mem_gr _ <| by
      rw [exteriorAlgEquiv_ι]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (coordForm_mem_gr a)
    rw [hP]
    exact ⟨differentiableAt_mul hPd hu.1,
      by rw [extD_mul hPd hu.1 hP1, hPc, hu.2, zero_mul, mul_zero, smul_zero, add_zero]⟩

/-- The exterior derivative commutes with pullback along maps of class `C^2`. -/
theorem extD_pullField {F : (Fin e → ℂ) → Form e} (hh : ContDiffAt ℝ 2 h z)
    (hF : DifferentiableAt ℝ F (h z)) :
    extD (pullField h F) z = pullback (fderiv ℝ h z).toLinearMap (extD F (h z)) := by
  have hd := hh.differentiableAt two_ne_zero
  have hc : ∀ s, HasFDerivAt (fun y => F y s) ((coeffCLM s).comp (fderiv ℝ F (h z))) (h z) :=
    fun s => (coeffCLM s).hasFDerivAt.comp (h z) hF.hasFDerivAt
  have hφ : ∀ s, HasFDerivAt (fun w => F (h w) s)
      (((coeffCLM s).comp (fderiv ℝ F (h z))).comp (fderiv ℝ h z)) z :=
    fun s => (hc s).comp z hd.hasFDerivAt
  have hexp : pullField h F =
      fun w => ∑ s, F (h w) s • pullField h (fun _ => monomial s) w := funext fun w => by
    simp only [pullField]
    conv_lhs => rw [← sum_smul_monomial (F (h w))]
    simp only [map_sum, map_smul]
  rw [hexp, extD_sum _ (F := fun s w => F (h w) s • pullField h (fun _ => monomial s) w)
    fun s _ => (hφ s).differentiableAt.fun_smul (extD_pullField_const hh (monomial s)).1]
  have hterm : ∀ s, extD (fun w => F (h w) s • pullField h (fun _ => monomial s) w) z =
      pullback (fderiv ℝ h z).toLinearMap
        (∑ b, (fderiv ℝ F (h z) (coordVec b) s) • (coordForm b * monomial s)) := by
    intro s
    rw [extD_smul (hφ s).differentiableAt (extD_pullField_const hh (monomial s)).1,
      (extD_pullField_const hh (monomial s)).2, smul_zero, add_zero, (hφ s).fderiv]
    simp only [← smul_mul_assoc, ← Finset.sum_mul, map_mul]
    congr 1
    simp only [map_sum, map_smul, pullback_coordForm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe, coeffCLM_apply]
    conv_lhs => rw [← sum_coordFun (fderiv ℝ h z (coordVec a))]
    simp only [map_sum, map_smul, sum_apply, smul_apply, mul_comm]
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← map_sum]
  congr 1
  rw [extD, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [← sum_smul_monomial (fderiv ℝ F (h z) (coordVec b))]
  simp only [Finset.mul_sum, mul_smul_comm]

end Form

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d) {f g : ι → (Fin d → ℂ) → Form d}

theorem contDiffAt_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    ContDiffAt ℝ ∞ (X.trans σ τ) z :=
  ((X.holomorphic σ τ).restrict_scalars ℝ).contDiffAt ((X.isOpen_dom σ τ).mem_nhds hz)

/-- The exterior derivative of a global form is global. -/
theorem isGlobal_extD (hf : X.IsGlobal f) : X.IsGlobal (extD f) := by
  refine ⟨fun σ => contDiff_iff_contDiffAt.mpr fun z =>
    Form.contDiffAt_extD (hf.1 σ).contDiffAt le_rfl, fun σ τ z hz => ?_⟩
  have hev : Form.pullField (X.trans σ τ) (f τ) =ᶠ[𝓝 z] f σ :=
    eventually_of_mem ((X.isOpen_dom σ τ).mem_nhds hz) (hf.2 σ τ)
  change _ = Form.extD (f σ) z
  rw [← Form.extD_congr hev, Form.extD_pullField
    ((X.contDiffAt_trans hz).of_le (WithTop.coe_le_coe.mpr le_top))
    (((hf.1 τ).differentiable (by simp)) _)]
  rfl

omit [Fintype ι] in
theorem extD_mem_gr {k : ℕ} (hf : f ∈ gr k) : extD f ∈ gr (ι := ι) (d := d) (k + 1) :=
  fun σ _ => Form.extD_mem_gr (hf σ)

theorem extD_extD (hf : X.IsGlobal f) : extD (extD f) = 0 :=
  funext fun σ => funext fun _ =>
    Form.extD_extD ((hf.1 σ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

theorem extD_add (hf : X.IsGlobal f) (hg : X.IsGlobal g) : extD (f + g) = extD f + extD g :=
  funext fun σ => funext fun z => Form.extD_add ((hf.1 σ).differentiable (by simp) z)
    ((hg.1 σ).differentiable (by simp) z)

theorem extD_smul (r : ℝ) (hf : X.IsGlobal f) : extD (r • f) = r • extD f :=
  funext fun σ => funext fun z => Form.extD_const_smul r ((hf.1 σ).differentiable (by simp) z)

/-- The Leibniz rule for global forms. -/
theorem extD_mul {k : ℕ} (hf : X.IsGlobal f) (hg : X.IsGlobal g) (hk : f ∈ gr k) :
    extD (f * g) = extD f * g + (-1 : ℝ) ^ k • (f * extD g) :=
  funext fun σ => funext fun z => Form.extD_mul ((hf.1 σ).differentiable (by simp) z)
    ((hg.1 σ).differentiable (by simp) z) (hk σ z)

end ChartAtlas

end HodgeRiemann
