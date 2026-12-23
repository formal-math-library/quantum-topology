/-
The traces of the powers of the curvature of the projection on a line field.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.Fields
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.LineProjector
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.RankOne
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ConnectionForm

/-!
# The projection on a line field

The projection `P` on a line field of `ℂ^Y` is a global matrix of functions and `J`, the
multiplication by `i`, is constant.  The traces of the powers of `J P dP dP` are multiples of the
powers of the closed two-form `2 dθ`, `θ` the connection form, which differs from the curvature by
the derivative of the connection defect.

* `HodgeRiemann.ChartAtlas.LineField.projForms`: the projection.
* `HodgeRiemann.ChartAtlas.LineField.coe_trace_pow_mul_projForms`: the formula.
-/

open Filter Matrix
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]

variable (Y) in
/-- Multiplication by `i` as a matrix of global forms. -/
def rotationForms (X : ChartAtlas ι d) : Matrix (Y × Fin 2) (Y × Fin 2) X.globalForms :=
  formMatrix (fun _ _ => rotation Y) fun _ _ =>
    X.scalarForms_mem_globalForms (fun _ => contDiff_const) fun _ _ _ _ => rfl

theorem isMatHom_rotationForms (X : ChartAtlas ι d) :
    X.globalDifferential.IsMatHom 0 (rotationForms Y X) :=
  isMatHom_formMatrix _

omit [Fintype Y] in
theorem matD_rotationForms (X : ChartAtlas ι d) :
    X.globalDifferential.matD (rotationForms Y X) = 0 := by
  refine Matrix.ext fun i l => Subtype.ext (funext fun σ => funext fun z => ?_)
  change extD (scalarForms ι d fun _ _ => rotation Y i l) σ z = 0
  rw [extD_scalarForms (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply, map_zero]

namespace LineField

variable {X : ChartAtlas ι d} (L : X.LineField (EuclideanSpace ℂ Y))

omit [DecidableEq Y] in
theorem contDiff_realFrame (σ : ι) (i : Y × Fin 2) (a : Fin 2) :
    ContDiff ℝ ∞ fun z => realFrame (L.vec σ z) i a :=
  (((L.contDiff_vec σ).norm ℂ (L.ne_zero σ)).inv fun z => norm_ne_zero_iff.2 (L.ne_zero σ z)).mul
    ((realCoord i).contDiff.comp ((L.contDiff_vec σ).const_smul (Complex.I ^ (a : ℕ))))

omit [DecidableEq Y] in
theorem contDiff_lineProjector (σ : ι) (i l : Y × Fin 2) :
    ContDiff ℝ ∞ fun z => lineProjector (L.vec σ z) i l := by
  simp only [lineProjector, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiff.sum fun a _ => (L.contDiff_realFrame σ i a).mul (L.contDiff_realFrame σ l a)

omit [DecidableEq Y] in
theorem lineProjector_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    lineProjector (L.vec τ (X.trans σ τ z)) = lineProjector (L.vec σ z) := by
  obtain ⟨a, -, he⟩ := L.exists_factor σ τ z hz
  rw [show L.vec τ (X.trans σ τ z) = a z • L.vec σ z from he.self_of_nhds,
    lineProjector_smul (L.factor_ne_zero he)]

/-- The projection on the line as a matrix of global forms. -/
def projForms : Matrix (Y × Fin 2) (Y × Fin 2) X.globalForms :=
  formMatrix (fun σ z => lineProjector (L.vec σ z)) fun i l =>
    X.scalarForms_mem_globalForms (fun σ => L.contDiff_lineProjector σ i l) fun _ _ _ hz => by
      rw [L.lineProjector_trans hz]

/-- The columns of the normalised vector as a matrix of families of forms. -/
def frameForms : Matrix (Y × Fin 2) (Fin 2) (smoothForms ι d) :=
  formMatrix (fun σ z => realFrame (L.vec σ z)) fun i a =>
    scalarForms_mem_smoothForms fun σ => L.contDiff_realFrame σ i a

omit [DecidableEq Y] in
theorem isMatHom_frameForms : (smoothDifferential ι d).IsMatHom 0 L.frameForms :=
  isMatHom_formMatrix _

omit [DecidableEq Y] in
theorem transpose_mul_frameForms : L.frameFormsᵀ * L.frameForms = 1 := by
  rw [frameForms, formMatrix_transpose]
  refine (formMatrix_mul _ _ ?_ fun σ z => transpose_realFrame_mul_self (L.ne_zero σ z)).trans
    (formMatrix_eq_one (M := fun _ _ => 1) ?_ fun _ _ => rfl) <;>
  exact fun _ _ => scalarForms_mem_smoothForms fun _ => contDiff_const

omit [DecidableEq Y] in
theorem map_projForms :
    L.projForms.map X.globalToSmooth = L.frameForms * L.frameFormsᵀ := by
  exact (formMatrix_mul (M := fun σ z => realFrame (L.vec σ z))
    (N := fun σ z => (realFrame (L.vec σ z))ᵀ) (P := fun σ z => lineProjector (L.vec σ z))
    (fun i a => scalarForms_mem_smoothForms fun σ => L.contDiff_realFrame σ i a)
    (fun a i => scalarForms_mem_smoothForms fun σ => L.contDiff_realFrame σ i a)
    (fun i l => scalarForms_mem_smoothForms fun σ => L.contDiff_lineProjector σ i l)
    fun _ _ => rfl).symm

theorem map_rotationForms_mul_frameForms :
    (rotationForms Y X).map X.globalToSmooth * L.frameForms =
      L.frameForms * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (smoothForms ι d)) := by
  have hj : formMatrix (S := smoothForms ι d) (fun _ _ => (!![0, -1; 1, 0] :
      Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ => scalarForms_mem_smoothForms fun _ => contDiff_const) =
      !![0, -1; 1, 0] := by
    refine Matrix.ext fun a b => Subtype.ext (funext fun σ => funext fun z => ?_)
    fin_cases a <;> fin_cases b <;> simp [formMatrix, scalarForms_apply]
  have hmem : ∀ i a, scalarForms ι d (fun σ z => (rotation Y * realFrame (L.vec σ z)) i a) ∈
      smoothForms ι d := fun i a => scalarForms_mem_smoothForms fun σ => by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => contDiff_const.mul (L.contDiff_realFrame σ l a)
  rw [← hj, frameForms, show (rotationForms Y X).map X.globalToSmooth =
      formMatrix (fun _ _ => rotation Y)
        (fun _ _ => scalarForms_mem_smoothForms fun _ => contDiff_const) from rfl,
    formMatrix_mul _ _ hmem fun _ _ => rfl,
    formMatrix_mul _ _ hmem fun σ z => (rotation_mul_realFrame (L.vec σ z)).symm]

omit [DecidableEq Y] in
theorem sum_realFrame_smul_fderiv (σ : ι) (z : Fin d → ℂ) :
    ∑ i, realFrame (L.vec σ z) i 1 • fderiv ℝ (fun y => realFrame (L.vec σ y) i 0) z =
      connectionOneForm (L.vec σ) z := by
  ext u
  have hn : DifferentiableAt ℝ (fun y => ‖L.vec σ y‖⁻¹) z :=
    ((((L.contDiff_vec σ).norm ℂ (L.ne_zero σ)).inv
      fun y => norm_ne_zero_iff.2 (L.ne_zero σ y))).differentiable (by simp) z
  have hv : DifferentiableAt ℝ (L.vec σ) z := (L.contDiff_vec σ).differentiable (by simp) z
  have hd : ∀ i, fderiv ℝ (fun y => realFrame (L.vec σ y) i 0) z u =
      fderiv ℝ (fun y => ‖L.vec σ y‖⁻¹) z u * realCoord i (L.vec σ z) +
        ‖L.vec σ z‖⁻¹ * realCoord i (fderiv ℝ (L.vec σ) z u) := fun i => by
    have hc : HasFDerivAt (fun y => realCoord i (L.vec σ y))
        ((realCoord i).comp (fderiv ℝ (L.vec σ) z)) z :=
      (realCoord i).hasFDerivAt.comp z hv.hasFDerivAt
    simp only [realFrame, Matrix.of_apply, Fin.val_zero, pow_zero, one_smul]
    rw [fderiv_fun_mul hn hc.differentiableAt, hc.fderiv]
    simp [mul_comm, add_comm]
  simp only [connectionOneForm_apply, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, hd]
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, realFrame, Matrix.of_apply,
    Fin.val_one, pow_one]
  have h1 : ∀ c : ℝ, ∀ x, ∑ i, ‖L.vec σ z‖⁻¹ * realCoord i (Complex.I • L.vec σ z) *
      (c * realCoord i x) = ‖L.vec σ z‖⁻¹ * c * (⟪Complex.I • L.vec σ z, x⟫_ℂ).re :=
    fun c x => by
      rw [← sum_realCoord_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h1]
  simp only [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_I, neg_mul, Complex.neg_re,
    Complex.I_mul_re, neg_neg]
  simp [sq]

omit [DecidableEq Y] in
theorem coe_transpose_mul_matD_frameForms (σ : ι) (z : Fin d → ℂ) :
    ((L.frameFormsᵀ * (smoothDifferential ι d).matD L.frameForms) 1 0).1 σ z =
      L.connection σ z := by
  rw [connection, ← sum_realFrame_smul_fderiv, map_sum, Matrix.mul_apply,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (L.frameFormsᵀ 1 i).1 =
      scalarForms ι d fun σ z => realFrame (L.vec σ z) i 1 := rfl
  have h2 : ((smoothDifferential ι d).matD L.frameForms i 0).1 =
      extD (scalarForms ι d fun σ z => realFrame (L.vec σ z) i 0) := rfl
  rw [map_smul, MulMemClass.coe_mul, h1, h2, Pi.mul_apply, Pi.mul_apply, scalarForms_apply,
    extD_scalarForms ((L.contDiff_realFrame σ i 0).differentiable (by simp) z),
    ← Algebra.smul_def]

omit [DecidableEq Y] in
theorem connectionDefect_mem_gr : L.connectionDefect ∈ gr (ι := ι) (d := d) 1 := fun σ z => by
  rw [connectionDefect, connection, ← covecMap_dc, ← map_smul, ← map_sub]
  exact covecMap_mem_gr _

omit [DecidableEq Y] in
theorem curvature_sub_extD_connectionDefect :
    L.curvature - extD L.connectionDefect = (2 : ℝ) •
      extD ((L.frameFormsᵀ * (smoothDifferential ι d).matD L.frameForms) 1 0).1 := by
  funext σ z
  have h1 : DifferentiableAt ℝ (dcForm (L.logNormSq σ)) z :=
    (contDiffAt_dcForm (n := 1) (L.contDiffAt_logNormSq_two σ z)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (L.connection σ) z :=
    (L.contDiff_connection σ).differentiable (by simp) z
  rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, extD, extD,
    show ((L.frameFormsᵀ * (smoothDifferential ι d).matD L.frameForms) 1 0).1 σ = L.connection σ
      from funext (L.coe_transpose_mul_matD_frameForms σ),
    show L.connectionDefect σ =
      fun y => dcForm (L.logNormSq σ) y - (2 : ℝ) • L.connection σ y from rfl]
  simp only [sub_eq_add_neg, ← neg_smul]
  rw [Form.extD_add h1 (h2.fun_const_smul _), Form.extD_const_smul _ h2, curvature, ddForm]
  module

/-- **The traces of the powers of the curvature of the projection.** -/
theorem coe_trace_pow_mul_projForms (e : ℕ) :
    ((((rotationForms Y X) * (L.projForms *
        (X.globalDifferential.matD L.projForms * X.globalDifferential.matD L.projForms))) ^
          (e + 1)).trace : ι → (Fin d → ℂ) → Form d) =
      (2 * (-(1 / 2)) ^ (e + 1) : ℝ) • (L.curvature - extD L.connectionDefect) ^ (e + 1) := by
  have hmatD : (X.globalDifferential.matD L.projForms).map X.globalToSmooth =
      (smoothDifferential ι d).matD (L.projForms.map X.globalToSmooth) := rfl
  have key : X.globalToSmooth (((rotationForms Y X) * (L.projForms *
      (X.globalDifferential.matD L.projForms * X.globalDifferential.matD L.projForms))) ^
        (e + 1)).trace = 2 • (-(smoothDifferential ι d).d
          ((L.frameFormsᵀ * (smoothDifferential ι d).matD L.frameForms) 1 0)) ^ (e + 1) := by
    rw [AddMonoidHom.map_trace, ← AlgHom.mapMatrix_apply, map_pow, map_mul, map_mul, map_mul,
      AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, hmatD, map_projForms]
    exact GradedDifferential.trace_pow_mul_rankOne L.isMatHom_frameForms
      L.transpose_mul_frameForms L.map_rotationForms_mul_frameForms e
  have hx : ∀ x : ι → (Fin d → ℂ) → Form d,
      2 • (-x) ^ (e + 1) = (2 * (-(1 / 2)) ^ (e + 1) : ℝ) • ((2 : ℝ) • x) ^ (e + 1) := fun x => by
    rw [← neg_one_smul ℝ x, smul_pow, smul_pow, smul_smul, mul_assoc, ← mul_pow]
    norm_num [two_smul, two_nsmul, mul_smul]
  refine (congrArg Subtype.val key).trans ?_
  rw [curvature_sub_extD_connectionDefect]
  exact hx _

end LineField

end HodgeRiemann.ChartAtlas
