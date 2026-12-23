/-
The connection form of a smooth line and its curvature.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineField
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The connection form of a line field

The metric connection of the line of a smooth vector `v` has in a chart the real one-form
`θ = Im ⟪v, dv⟫ / ‖v‖²`.  The form `d^c log ‖v‖² - 2 θ` does not change when `v` is multiplied by
a holomorphic factor, so it is global and the curvature of the line differs from `2 dθ` by an
exact form.

* `HodgeRiemann.ChartAtlas.LineField.connection`: the form `θ`.
* `HodgeRiemann.ChartAtlas.LineField.connectionDefect`: the global form `d^c log ‖v‖² - 2 θ`.
-/

open Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann

variable {d e : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The connection form of the line of a vector. -/
def connectionOneForm (v : (Fin d → ℂ) → F) (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  (‖v z‖ ^ 2)⁻¹ •
    (Complex.imCLM.comp (((innerSL ℂ (v z)).restrictScalars ℝ).comp (fderiv ℝ v z)))

theorem connectionOneForm_apply (v : (Fin d → ℂ) → F) (z u : Fin d → ℂ) :
    connectionOneForm v z u = (‖v z‖ ^ 2)⁻¹ * (⟪v z, fderiv ℝ v z u⟫_ℂ).im :=
  rfl

theorem connectionOneForm_comp {v : (Fin e → ℂ) → F} {f : (Fin d → ℂ) → (Fin e → ℂ)}
    {z : Fin d → ℂ} (hv : DifferentiableAt ℝ v (f z)) (hf : DifferentiableAt ℝ f z) :
    connectionOneForm (v ∘ f) z = (connectionOneForm v (f z)).comp (fderiv ℝ f z) := by
  ext u
  simp only [connectionOneForm_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    fderiv_comp z hv hf]

theorem connectionOneForm_smul {v : (Fin d → ℂ) → F} {a : (Fin d → ℂ) → ℂ} {z : Fin d → ℂ}
    (hv : DifferentiableAt ℝ v z) (ha : DifferentiableAt ℝ a z) (hv0 : v z ≠ 0) (ha0 : a z ≠ 0) :
    connectionOneForm (fun y => a y • v y) z = connectionOneForm v z + argDeriv a z := by
  ext u
  have hq : ⟪v z, v z⟫_ℂ = Complex.ofReal (‖v z‖ ^ 2) :=
    (inner_self_eq_norm_sq_to_K (v z)).trans (Complex.ofReal_pow _ _).symm
  simp only [connectionOneForm_apply, argDeriv_apply, add_apply, fderiv_fun_smul ha hv,
    ContinuousLinearMap.smulRight_apply, smul_apply, inner_add_right, inner_smul_left,
    inner_smul_right, norm_smul, mul_pow, hq]
  have h1 : ‖v z‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have h2 : Complex.normSq (a z) ≠ 0 := (Complex.normSq_pos.2 ha0).ne'
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.inv_re, Complex.inv_im]
  rw [Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  rw [Complex.normSq_apply]
  ring

namespace ChartAtlas.LineField

variable {ι : Type} [Fintype ι] {X : ChartAtlas ι d} (L : X.LineField F)

/-- The connection form in a chart. -/
def connection (σ : ι) (z : Fin d → ℂ) : Form d :=
  covecMap d (connectionOneForm (L.vec σ) z)

theorem contDiff_connection (σ : ι) : ContDiff ℝ ∞ (L.connection σ) := by
  refine (covecMap d).contDiff.comp (contDiff_clm_apply_iff.2 fun u => ?_)
  simp only [connectionOneForm_apply]
  exact (((L.contDiff_vec σ).norm_sq ℂ).inv fun z =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (L.ne_zero σ z))).mul
    (Complex.imCLM.contDiff.comp ((L.contDiff_vec σ).inner ℂ
      (((L.contDiff_vec σ).fderiv_right le_rfl).clm_apply contDiff_const)))

/-- The form `d^c log ‖v‖² - 2 θ`. -/
def connectionDefect (σ : ι) (z : Fin d → ℂ) : Form d :=
  dcForm (L.logNormSq σ) z - (2 : ℝ) • L.connection σ z

theorem isGlobal_connectionDefect : X.IsGlobal L.connectionDefect := by
  refine ⟨fun σ => ((contDiff_iff_contDiffAt.2 fun z => contDiffAt_dcForm
    (L.contDiff_logNormSq σ).contDiffAt)).sub ((L.contDiff_connection σ).const_smul (2 : ℝ)),
    fun σ τ z hz => ?_⟩
  obtain ⟨a, ha, he⟩ := L.exists_factor σ τ z hz
  have ha0 := L.factor_ne_zero he
  have hT := contDiffAt_two_trans hz
  have hTd : DifferentiableAt ℂ (X.trans σ τ) z := hT.differentiableAt two_ne_zero
  have had : DifferentiableAt ℂ a z := ha.differentiableAt two_ne_zero
  simp only [connectionDefect, connection, ← covecMap_dc, ← map_smul, ← map_sub]
  rw [pullback_covecMap]
  congr 1
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ← dc_comp ((L.contDiff_logNormSq τ).differentiable (by simp) _) hTd,
    ← connectionOneForm_comp ((L.contDiff_vec τ).differentiable (by simp) _)
      (hTd.restrictScalars ℝ)]
  have h1 : dc (L.logNormSq τ ∘ X.trans σ τ) z =
      dc (fun y => L.logNormSq σ y + Real.log (‖a y‖ ^ 2)) z := by
    simp only [dc, (L.logNormSq_trans ha.continuousAt he).fderiv_eq]
  have h2 : connectionOneForm (L.vec τ ∘ X.trans σ τ) z =
      connectionOneForm (fun y => a y • L.vec σ y) z := by
    simp only [connectionOneForm, he.fderiv_eq, he.self_of_nhds]
  rw [h1, h2, dc_add ((L.contDiff_logNormSq σ).differentiable (by simp) z)
      (((had.restrictScalars ℝ).norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.2 ha0))),
    dc_log_norm_sq had ha0, connectionOneForm_smul ((L.contDiff_vec σ).differentiable (by simp) z)
      (had.restrictScalars ℝ) (L.ne_zero σ z) ha0]
  module

end ChartAtlas.LineField

end HodgeRiemann
