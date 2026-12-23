/-
The form `dd^c φ` of a function on `ℂ^d`.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.TwoForm
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The form `dd^c φ` of a function

For a function `φ` on `ℂ^d` the form `d^c φ` is `v ↦ -Dφ (i v)` and `dd^c φ` is its exterior
derivative: the two-form of the bilinear form `(u, v) ↦ -D²φ (u) (i v)`.  It commutes with
pullbacks along holomorphic maps, so it vanishes on pluriharmonic functions, and on a complex line
it is the Laplacian.

* `HodgeRiemann.dcForm`, `HodgeRiemann.ddForm`: the forms `d^c φ` and `dd^c φ`.
* `HodgeRiemann.ddForm_comp`: naturality along holomorphic maps.
* `HodgeRiemann.ddForm_log_normSq_eq_zero`: `dd^c log |g|² = 0` for `g` holomorphic without zero.
-/

open Module Filter
open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann

open Form

variable {d e : ℕ} {φ ψ : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}

/-- The form `v ↦ -l (i v)` of a linear functional `l`. -/
def dcMap (d : ℕ) : ((Fin d → ℂ) →L[ℝ] ℝ) →L[ℝ] Form d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun l => covForm fun a => -l (Complex.I • coordVec a)
      map_add' := fun l m => by
        rw [← map_add]
        congr 1
        funext a
        simp [add_comm]
      map_smul' := fun r l => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        funext a
        simp }

theorem dcMap_apply (l : (Fin d → ℂ) →L[ℝ] ℝ) :
    dcMap d l = covForm fun a => -l (Complex.I • coordVec a) := rfl

/-- The form `d^c φ`. -/
def dcForm (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ) : Form d := dcMap d (fderiv ℝ φ z)

/-- The form `dd^c φ`. -/
def ddForm (φ : (Fin d → ℂ) → ℝ) : (Fin d → ℂ) → Form d := extD (dcForm φ)

/-- The bilinear form `(u, v) ↦ -D²φ (u) (i v)` at a point. -/
def leviBilin (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ) :
    (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => -fderiv ℝ (fderiv ℝ φ) z u (Complex.I • v))
    (fun u u' v => by simp [add_comm])
    (fun r u v => by simp)
    (fun u v v' => by simp [add_comm])
    (fun r u v => by simp [smul_comm Complex.I r v])

theorem leviBilin_apply (u v : Fin d → ℂ) :
    leviBilin φ z u v = -fderiv ℝ (fderiv ℝ φ) z u (Complex.I • v) := rfl

theorem differentiableAt_fderiv_of_contDiffAt (h : ContDiffAt ℝ 2 φ z) :
    DifferentiableAt ℝ (fderiv ℝ φ) z :=
  (h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

theorem ddForm_eq_twoForm (h : ContDiffAt ℝ 2 φ z) : ddForm φ z = twoForm (leviBilin φ z) := by
  rw [ddForm, Form.extD, twoForm_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h' : fderiv ℝ (dcForm φ) z = (dcMap d).comp (fderiv ℝ (fderiv ℝ φ) z) :=
    ((dcMap d).hasFDerivAt.comp z
      (differentiableAt_fderiv_of_contDiffAt h).hasFDerivAt).fderiv
  rw [h']
  rfl

theorem ddForm_congr (h : φ =ᶠ[𝓝 z] ψ) : ddForm φ z = ddForm ψ z := by
  have h' : dcForm φ =ᶠ[𝓝 z] dcForm ψ := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [dcForm, dcForm, hw.fderiv_eq]
  simp only [ddForm, Form.extD, h'.fderiv_eq]

theorem leviBilin_add (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    leviBilin (fun w => φ w + ψ w) z = leviBilin φ z + leviBilin ψ z := by
  have h : fderiv ℝ (fun w => φ w + ψ w) =ᶠ[𝓝 z]
      fun w => fderiv ℝ φ w + fderiv ℝ ψ w := by
    filter_upwards [hφ.eventually (by simp), hψ.eventually (by simp)] with w hw hw'
    exact fderiv_fun_add (hw.differentiableAt (by norm_num)) (hw'.differentiableAt (by norm_num))
  refine LinearMap.ext₂ fun u v => ?_
  simp only [leviBilin_apply, LinearMap.add_apply]
  rw [h.fderiv_eq, fderiv_fun_add (differentiableAt_fderiv_of_contDiffAt hφ)
    (differentiableAt_fderiv_of_contDiffAt hψ)]
  simp [add_comm]

theorem ddForm_add (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    ddForm (fun w => φ w + ψ w) z = ddForm φ z + ddForm ψ z := by
  rw [ddForm_eq_twoForm (hφ.add hψ), ddForm_eq_twoForm hφ, ddForm_eq_twoForm hψ,
    leviBilin_add hφ hψ, map_add]

theorem contDiffAt_dcForm {n : ℕ∞ω} (h : ContDiffAt ℝ (n + 1) φ z) :
    ContDiffAt ℝ n (dcForm φ) z :=
  (dcMap d).contDiff.contDiffAt.comp z (h.fderiv_right le_rfl)

theorem contDiffAt_ddForm {n : ℕ∞ω} (h : ContDiffAt ℝ (n + 1 + 1) φ z) :
    ContDiffAt ℝ n (ddForm φ) z := by
  have hd : ContDiffAt ℝ n (fderiv ℝ (dcForm φ)) z :=
    (contDiffAt_dcForm h).fderiv_right le_rfl
  refine ContDiffAt.sum fun a _ => ?_
  exact (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ (coordForm a))).contDiff.contDiffAt
    |>.comp z (hd.clm_apply contDiffAt_const)

theorem ddForm_mem_gr (h : ContDiffAt ℝ 2 φ z) : ddForm φ z ∈ gr d 2 := by
  rw [ddForm_eq_twoForm h]
  exact twoForm_mem_gr _

/-- The derivative of a holomorphic map commutes with multiplication by `i`. -/
theorem fderiv_smul_I {f : (Fin d → ℂ) → (Fin e → ℂ)} (h : DifferentiableAt ℂ f z)
    (v : Fin d → ℂ) :
    fderiv ℝ f z (Complex.I • v) = Complex.I • fderiv ℝ f z v := by
  rw [h.fderiv_restrictScalars ℝ]
  simp

theorem ddForm_comp {χ : (Fin e → ℂ) → ℝ} {f : (Fin d → ℂ) → (Fin e → ℂ)}
    (hχ : ContDiffAt ℝ 2 χ (f z)) (hf : ContDiffAt ℂ 2 f z) :
    ddForm (χ ∘ f) z = pullback (fderiv ℝ f z).toLinearMap (ddForm χ (f z)) := by
  have hfℝ : ContDiffAt ℝ 2 f z := hf.restrict_scalars ℝ
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hfℝ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfd : DifferentiableAt ℝ f z := hfℝ.differentiableAt (by norm_num)
  have hχ' := differentiableAt_fderiv_of_contDiffAt hχ
  have he : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 z] fun w => (fderiv ℝ χ (f w)).comp (fderiv ℝ f w) := by
    filter_upwards [hfℝ.eventually (by simp),
      hfd.continuousAt.eventually (hχ.eventually (by simp))] with w hw hw'
    exact fderiv_comp w (hw'.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num))
  have hI : ∀ᶠ w in 𝓝 z, ∀ v, fderiv ℝ f w (Complex.I • v) = Complex.I • fderiv ℝ f w v := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact fderiv_smul_I (hw.differentiableAt (by norm_num))
  have hS : ∀ u v, fderiv ℝ (fderiv ℝ f) z u (Complex.I • v) =
      Complex.I • fderiv ℝ (fderiv ℝ f) z u v := by
    intro u v
    have e : (fun w => fderiv ℝ f w (Complex.I • v)) =ᶠ[𝓝 z]
        fun w => Complex.I • fderiv ℝ f w v := by
      filter_upwards [hI] with w hw
      exact hw v
    have h1 := congrArg (fun A => A u) (e.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_fun_const_smul (hf'.clm_apply (differentiableAt_const v)) Complex.I] at h1
    simpa [fderiv_clm_apply hf' (differentiableAt_const _)] using h1
  rw [ddForm_eq_twoForm (hχ.comp z hfℝ), ddForm_eq_twoForm hχ, pullback_twoForm,
    ← sub_eq_zero, ← map_sub]
  refine twoForm_eq_zero_of_symm fun u v => ?_
  have hsym := hfℝ.isSymmSndFDerivAt (by simp)
  have hG : ∀ u v, leviBilin (χ ∘ f) z u v -
      leviBilin χ (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) =
      -fderiv ℝ χ (f z) (Complex.I • fderiv ℝ (fderiv ℝ f) z u v) := by
    intro u v
    simp only [leviBilin_apply]
    have hH : HasFDerivAt (fun w => (fderiv ℝ χ (f w)).comp (fderiv ℝ f w)) _ z :=
      (hχ'.hasFDerivAt.comp z hfd.hasFDerivAt).clm_comp hf'.hasFDerivAt
    rw [he.fderiv_eq, hH.fderiv]
    simp [fderiv_smul_I (hf.differentiableAt (by norm_num)), hS]
  simp only [LinearMap.sub_apply, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe]
  rw [hG, hG, hsym u v]

theorem ddForm_re_comp {g : (Fin d → ℂ) → ℂ} (hg : ContDiffAt ℂ 2 g z) :
    ddForm (fun w => (g w).re) z = 0 := by
  have hf : ContDiffAt ℂ 2 (fun w (_ : Fin 1) => g w) z := contDiffAt_pi.2 fun _ => hg
  let χ : (Fin 1 → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj 0)
  have h0 : ddForm χ (fun _ : Fin 1 => g z) = 0 := by
    rw [ddForm_eq_twoForm χ.contDiff.contDiffAt]
    refine twoForm_eq_zero_of_symm fun u v => ?_
    have hd : fderiv ℝ (χ : (Fin 1 → ℂ) → ℝ) = fun _ => χ := funext fun _ => χ.fderiv
    simp [leviBilin_apply, hd]
  have h := ddForm_comp (χ := χ) χ.contDiff.contDiffAt hf
  rw [h0, map_zero] at h
  exact h

theorem ddForm_log_normSq_eq_zero {g : (Fin d → ℂ) → ℂ} (hg : ContDiffAt ℂ 2 g z)
    (h0 : g z ≠ 0) : ddForm (fun w => Real.log (Complex.normSq (g w))) z = 0 := by
  let c : ℂ := Real.log (Complex.normSq (g z))
  have hq : ContDiffAt ℂ 2 (fun w => g w / g z) z := hg.div_const _
  have hs : g z / g z ∈ Complex.slitPlane := by
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  have hG : ContDiffAt ℂ 2 (fun w => 2 * Complex.log (g w / g z) + c) z :=
    (contDiffAt_const.mul ((Complex.contDiffAt_log hs).comp z hq)).add contDiffAt_const
  have e : (fun w => Real.log (Complex.normSq (g w))) =ᶠ[𝓝 z]
      fun w => (2 * Complex.log (g w / g z) + c).re := by
    filter_upwards [hg.continuousAt.eventually_ne h0] with w hw
    have hn : ∀ x : ℂ, x ≠ 0 → Real.log (Complex.normSq x) = 2 * Real.log ‖x‖ := fun x _ => by
      rw [Complex.normSq_eq_norm_sq, Real.log_pow]
      norm_num
    simp only [c, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.log_re, Complex.ofReal_re, norm_div]
    rw [hn _ hw, hn _ h0, Real.log_div (norm_ne_zero_iff.2 hw) (norm_ne_zero_iff.2 h0)]
    ring
  rw [ddForm_congr e]
  exact ddForm_re_comp hG

theorem J_ddForm (h : ContDiffAt ℝ 2 φ z) : Form.J d (ddForm φ z) = ddForm φ z := by
  rw [Form.J, ddForm_eq_twoForm h, pullback_twoForm, ← neg_inj, ← twoForm_flip, ← sub_eq_zero,
    sub_neg_eq_add, ← map_add]
  refine twoForm_eq_zero_of_symm fun u v => ?_
  have hsym := h.isSymmSndFDerivAt (by simp)
  simp [leviBilin_apply, smul_smul, hsym _ _]

end HodgeRiemann
