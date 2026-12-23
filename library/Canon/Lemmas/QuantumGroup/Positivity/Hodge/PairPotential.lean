/-
A primitive of the difference of two forms `dd^c φ`.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.LinePotential
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Levi

/-!
# A primitive of `dd^c φ - dd^c ψ` from a function without zero

For real functions `φ`, `ψ` and a complex function `h` without zero the form
`d^c φ - d^c ψ + 2 d arg h` has exterior derivative `dd^c φ - dd^c ψ`.  It does not change when
`φ`, `ψ`, `h` change to `φ + log |a|²`, `ψ + log |b|²`, `conj a * b * h` with `a`, `b`
holomorphic, and it is pulled back by holomorphic maps.

## Main definitions and results

* `HodgeRiemann.pairPotential`: the form.
* `HodgeRiemann.extD_pairPotential`: its exterior derivative.
* `HodgeRiemann.pairPotential_eq_pullback`: its behaviour under holomorphic maps.
-/

open Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace HodgeRiemann

open Form

variable {d e : ℕ}

/-- The form of degree one of a real functional. -/
def covecMap (d : ℕ) : ((Fin d → ℂ) →L[ℝ] ℝ) →L[ℝ] Form d :=
  LinearMap.toContinuousLinearMap <| covForm ∘ₗ
    { toFun := fun l a => l (coordVec a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem covecMap_apply (l : (Fin d → ℂ) →L[ℝ] ℝ) :
    covecMap d l = covForm fun a => l (coordVec a) := rfl

theorem covecMap_dc (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ) :
    covecMap d (dc φ z) = dcForm φ z := by
  simp only [covecMap_apply, dcForm, dcMap_apply, dc_apply]

theorem pullback_covecMap (f : (Fin d → ℂ) →L[ℝ] (Fin e → ℂ)) (l : (Fin e → ℂ) →L[ℝ] ℝ) :
    pullback f.toLinearMap (covecMap e l) = covecMap d (l.comp f) := by
  rw [covecMap_apply, pullback_covForm, covecMap_apply]
  exact congrArg covForm (dualMap_apply_linear f.toLinearMap l.toLinearMap)

theorem covecMap_mem_gr (l : (Fin d → ℂ) →L[ℝ] ℝ) : covecMap d l ∈ gr d 1 := by
  rw [covecMap_apply, covForm_eq_sum]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (coordForm_mem_gr a)

variable {θ : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] ℝ} {z : Fin d → ℂ}

/-- The derivative of a field of functionals as a bilinear form. -/
def derivBilin (θ : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] ℝ) (z : Fin d → ℂ) :
    (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => fderiv ℝ θ z u v) (fun u u' v => by simp) (fun r u v => by simp)
    (fun u v v' => by simp) (fun r u v => by simp)

theorem extD_covecMap (h : DifferentiableAt ℝ θ z) :
    extD (fun y => covecMap d (θ y)) z = twoForm (derivBilin θ z) := by
  have h' : fderiv ℝ (fun y => covecMap d (θ y)) z = (covecMap d).comp (fderiv ℝ θ z) :=
    ((covecMap d).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [extD, twoForm_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [h']; rfl

theorem twoForm_derivBilin_argDeriv {g : (Fin d → ℂ) → ℂ} (h : ContDiffAt ℝ 2 g z)
    (hz : g z ≠ 0) : twoForm (derivBilin (argDeriv g) z) = 0 :=
  twoForm_eq_zero_of_symm fun u v => sub_eq_zero.1 (antiDeriv_argDeriv h hz u v)

theorem dc_add {φ ψ : (Fin d → ℂ) → ℝ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) : dc (fun y => φ y + ψ y) z = dc φ z + dc ψ z := by
  ext u
  simp [dc_apply, fderiv_fun_add hφ hψ, add_comm]

theorem dc_comp {φ : (Fin e → ℂ) → ℝ} {f : (Fin d → ℂ) → (Fin e → ℂ)}
    (hφ : DifferentiableAt ℝ φ (f z)) (hf : DifferentiableAt ℂ f z) :
    dc (φ ∘ f) z = (dc φ (f z)).comp (fderiv ℝ f z) := by
  ext u
  simp only [dc_apply, ContinuousLinearMap.comp_apply, fderiv_comp z hφ (hf.restrictScalars ℝ),
    fderiv_smul_I hf]

theorem argDeriv_comp {g : (Fin e → ℂ) → ℂ} {f : (Fin d → ℂ) → (Fin e → ℂ)}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    argDeriv (g ∘ f) z = (argDeriv g (f z)).comp (fderiv ℝ f z) := by
  ext u
  simp only [argDeriv_apply, ContinuousLinearMap.comp_apply, fderiv_comp z hg hf,
    Function.comp_apply]

/-- The form `d^c φ - d^c ψ + 2 d arg h`. -/
def pairPotential (φ ψ : (Fin d → ℂ) → ℝ) (h : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : Form d :=
  covecMap d (dc φ z - dc ψ z + (2 : ℝ) • argDeriv h z)

variable {φ ψ : (Fin d → ℂ) → ℝ} {h : (Fin d → ℂ) → ℂ}

theorem pairPotential_mem_gr (φ ψ : (Fin d → ℂ) → ℝ) (h : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    pairPotential φ ψ h z ∈ gr d 1 :=
  covecMap_mem_gr _

theorem contDiffAt_pairPotential {n : ℕ∞ω} (hφ : ContDiffAt ℝ (n + 1) φ z)
    (hψ : ContDiffAt ℝ (n + 1) ψ z) (hh : ContDiffAt ℝ (n + 1) h z) (hz : h z ≠ 0) :
    ContDiffAt ℝ n (pairPotential φ ψ h) z := by
  have hdc : ∀ {f : (Fin d → ℂ) → ℝ}, ContDiffAt ℝ (n + 1) f z → ContDiffAt ℝ n (dc f) z :=
    fun hf => (((ContinuousLinearMap.compL ℝ _ _ ℝ).flip
      (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))).contDiff.contDiffAt.comp z
        (hf.fderiv_right le_rfl)).neg
  have harg : ContDiffAt ℝ n (argDeriv h) z := by
    have hL : ContDiff ℝ n (ContinuousLinearMap.compL ℝ (Fin d → ℂ) ℂ ℝ Complex.imCLM) :=
      (ContinuousLinearMap.compL ℝ (Fin d → ℂ) ℂ ℝ Complex.imCLM).contDiff
    exact hL.contDiffAt.comp z (f := fun y => (h y)⁻¹ • fderiv ℝ h y)
      (((hh.of_le le_self_add).inv hz).smul (hh.fderiv_right le_rfl))
  exact (covecMap d).contDiff.contDiffAt.comp z
    (((hdc hφ).sub (hdc hψ)).add (harg.const_smul (2 : ℝ)))

/-- **The exterior derivative of the potential.** -/
theorem extD_pairPotential (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z)
    (hh : ContDiffAt ℝ 2 h z) (hz : h z ≠ 0) :
    extD (pairPotential φ ψ h) z = ddForm φ z - ddForm ψ z := by
  have h1 := differentiableAt_dc hφ
  have h2 := differentiableAt_dc hψ
  have h3 := differentiableAt_argDeriv hh hz
  have e : ∀ f : (Fin d → ℂ) → ℝ, ddForm f = extD fun y => covecMap d (dc f y) := fun f => by
    simp only [covecMap_dc]
    rfl
  simp only [e]
  rw [show extD (pairPotential φ ψ h) z = extD (fun y => covecMap d
      ((fun y => dc φ y - dc ψ y + (2 : ℝ) • argDeriv h y) y)) z from rfl,
    extD_covecMap ((h1.fun_sub h2).fun_add (h3.fun_const_smul (2 : ℝ))),
    extD_covecMap h1, extD_covecMap h2, ← map_sub]
  have hB : derivBilin (fun y => dc φ y - dc ψ y + (2 : ℝ) • argDeriv h y) z =
      derivBilin (dc φ) z - derivBilin (dc ψ) z + (2 : ℝ) • derivBilin (argDeriv h) z := by
    refine LinearMap.ext₂ fun u v => ?_
    simp [derivBilin, fderiv_fun_add (h1.fun_sub h2) (h3.fun_const_smul (2 : ℝ)),
      fderiv_fun_sub h1 h2, fderiv_fun_const_smul h3]
  rw [hB, map_add, map_smul, twoForm_derivBilin_argDeriv hh hz, smul_zero, add_zero]

/-- The potential of changed data is the pullback along a holomorphic map. -/
theorem pairPotential_eq_pullback {φ' ψ' : (Fin e → ℂ) → ℝ} {h' : (Fin e → ℂ) → ℂ}
    {f : (Fin d → ℂ) → (Fin e → ℂ)} {a b : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableAt ℂ f z) (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z)
    (haz : a z ≠ 0) (hbz : b z ≠ 0) (hz : h z ≠ 0)
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) (hh : DifferentiableAt ℝ h z)
    (hφ' : DifferentiableAt ℝ φ' (f z)) (hψ' : DifferentiableAt ℝ ψ' (f z))
    (hh' : DifferentiableAt ℝ h' (f z))
    (eφ : φ' ∘ f =ᶠ[𝓝 z] fun y => φ y + Real.log (‖a y‖ ^ 2))
    (eψ : ψ' ∘ f =ᶠ[𝓝 z] fun y => ψ y + Real.log (‖b y‖ ^ 2))
    (eh : h' ∘ f =ᶠ[𝓝 z] fun y => conj (a y) * b y * h y) :
    pullback (fderiv ℝ f z).toLinearMap (pairPotential φ' ψ' h' (f z)) =
      pairPotential φ ψ h z := by
  have hlog : ∀ {c : (Fin d → ℂ) → ℂ}, DifferentiableAt ℂ c z → c z ≠ 0 →
      DifferentiableAt ℝ (fun y => Real.log (‖c y‖ ^ 2)) z := fun hc hcz =>
    ((hc.restrictScalars ℝ).norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hcz))
  have hca : DifferentiableAt ℝ (fun y => conj (a y)) z :=
    Complex.conjCLE.differentiableAt.comp z (ha.restrictScalars ℝ)
  rw [pairPotential, pairPotential, pullback_covecMap]
  congr 1
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ← dc_comp hφ' hf, ← dc_comp hψ' hf, ← argDeriv_comp hh' (hf.restrictScalars ℝ)]
  rw [show dc (φ' ∘ f) z = dc (fun y => φ y + Real.log (‖a y‖ ^ 2)) z by
      simp only [dc, eφ.fderiv_eq],
    show dc (ψ' ∘ f) z = dc (fun y => ψ y + Real.log (‖b y‖ ^ 2)) z by
      simp only [dc, eψ.fderiv_eq],
    show argDeriv (h' ∘ f) z = argDeriv (fun y => conj (a y) * b y * h y) z by
      simp only [argDeriv, eh.fderiv_eq, eh.self_of_nhds],
    dc_add hφ (hlog ha haz), dc_add hψ (hlog hb hbz), dc_log_norm_sq ha haz,
    dc_log_norm_sq hb hbz, argDeriv_mul (hca.fun_mul (hb.restrictScalars ℝ)) hh
      (by simp [haz, hbz]) hz, argDeriv_mul hca (hb.restrictScalars ℝ) (by simp [haz]) hbz,
    argDeriv_conj (ha.restrictScalars ℝ)]
  module

end HodgeRiemann
