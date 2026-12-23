/-
The frames and connection forms of a complex line bundle with unitary connection.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Canon.Lemmas.StatementNotions.Manifold.CovectorForm

/-!
# Line bundles with unitary connection as frames with connection forms

Near each point a Hermitian line bundle has smooth sections `σ` of norm one.  A unitary connection
`∇` takes them to `∇σ = √-1 θ ⊗ σ` for the real one-form `θ = Im ⟪σ, ∇σ⟫`, with `dθ = -Ω` if the
curvature of `∇` is `-√-1 Ω`.

* `Manifold.PrequantumConnection.lineConnection`: the frames and forms.
* `Manifold.PrequantumConnection.exists_hasCurvature_lineConnection`: their curvature.
* `Manifold.PrequantumConnection.inner_cov_eq`: covariant derivatives in a frame.
-/

open Bundle Set StatementNotions
open scoped Manifold ContDiff Topology ComplexConjugate InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- A vector of a line is a multiple of each unit vector. -/
theorem inner_smul_eq_of_finrank_eq_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (h : Module.finrank ℂ W = 1) {s : W} (hs : ‖s‖ = 1) (u : W) : ⟪s, u⟫_ℂ • s = u := by
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' s
    (norm_ne_zero_iff.1 (by rw [hs]; exact one_ne_zero))).1 h u
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hs]
  simp

namespace PrequantumConnection

variable {E H M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  (D : PrequantumConnection I V Ω)

/-- Covariant derivatives along smooth fields are smooth. -/
theorem contMDiff_cov_apply {σ : Π x, V x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (D.cov σ x (X x)) :=
  (contMDiffOn_univ.1
    (D.contMDiff_cov.contMDiff.contMDiff (σ := σ) hσ.contMDiffOn)).clm_bundle_apply hX

/-- The real connection form `Im ⟪σ, ∇σ⟫` of a section. -/
def sectionCovector (σ : Π x, V x) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (Complex.imCLM.comp ((innerSL ℂ (σ x)).restrictScalars ℝ)).comp (D.cov σ x)

variable {D} {σ τ : Π x, V x} {x : M}

/-- The connection form of a smooth section is smooth. -/
theorem contMDiff_sectionCovector
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => D.sectionCovector σ x (X x) :=
  Complex.imCLM.contDiff.contMDiff.comp (D.contMDiff_inner _ _ hσ (D.contMDiff_cov_apply hσ hX))

/-- The covariant derivative of a section of unit vectors. -/
theorem cov_eq_smul (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    (h1 : ∀ᶠ y in 𝓝 x, ‖σ y‖ = 1) (v : TangentSpace I x) :
    D.cov σ x v = (Complex.I * (D.sectionCovector σ x v : ℝ)) • σ x := by
  have h2 : (fun y => ⟪σ y, σ y⟫_ℂ) =ᶠ[𝓝 x] fun _ => 1 := h1.mono fun y hy => by
    change ⟪σ y, σ y⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hy]
    simp
  have h3 : (0 : ℂ) = ⟪D.cov σ x v, σ x⟫_ℂ + ⟪σ x, D.cov σ x v⟫_ℂ :=
    (congrArg (fun T : E →L[ℝ] ℂ => T v) (h2.mfderiv_eq.trans mfderiv_const)).symm.trans
      (D.cov_inner σ σ hσ hσ x v)
  rw [← inner_conj_symm] at h3
  have h4 : ⟪σ x, D.cov σ x v⟫_ℂ = Complex.I * (D.sectionCovector σ x v : ℝ) := by
    have h5 := congrArg Complex.re h3
    simp only [Complex.zero_re, Complex.add_re, Complex.conj_re] at h5
    change _ = Complex.I * ((⟪σ x, D.cov σ x v⟫_ℂ).im : ℝ)
    refine Complex.ext ?_ (by simp)
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  rw [← h4, inner_smul_eq_of_finrank_eq_one (D.finrank_eq_one x) h1.self_of_nhds]

/-- The covariant derivative of a section, in a frame of unit vectors. -/
theorem inner_cov_eq (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (τ x))
    (h1 : ∀ᶠ y in 𝓝 x, ‖τ y‖ = 1) (v : TangentSpace I x) : ⟪τ x, D.cov σ x v⟫_ℂ =
      (id (mfderiv I 𝓘(ℝ, ℂ) (fun y => ⟪τ y, σ y⟫_ℂ) x v) : ℂ) +
        Complex.I * (D.sectionCovector τ x v : ℝ) * ⟪τ x, σ x⟫_ℂ := by
  have h2 : (id (mfderiv I 𝓘(ℝ, ℂ) (fun y => ⟪τ y, σ y⟫_ℂ) x v) : ℂ) = _ :=
    D.cov_inner τ σ hτ hσ x v
  rw [h2, cov_eq_smul hτ h1, inner_smul_left, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The derivative of the inner product of two sections of unit vectors. -/
theorem mfderiv_inner_eq
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (τ x))
    (h1 : ∀ᶠ y in 𝓝 x, ‖σ y‖ = 1) (h2 : ∀ᶠ y in 𝓝 x, ‖τ y‖ = 1) (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, ℂ) (fun y => ⟪σ y, τ y⟫_ℂ) x v : ℂ) =
      Complex.I * ((D.sectionCovector τ x v - D.sectionCovector σ x v : ℝ) : ℂ) * ⟪σ x, τ x⟫_ℂ := by
  have h3 := D.inner_cov_eq hτ hσ h1 v
  rw [cov_eq_smul hτ h2, inner_smul_right] at h3
  have h4 : (id (mfderiv I 𝓘(ℝ, ℂ) (fun y => ⟪σ y, τ y⟫_ℂ) x v) : ℂ) = Complex.I *
      ((D.sectionCovector τ x v - D.sectionCovector σ x v : ℝ) : ℂ) * ⟪σ x, τ x⟫_ℂ := by
    push_cast
    linear_combination -h3
  exact h4

variable [FiniteDimensional ℝ E] [T2Space M]

variable (D) in
include D in
/-- Near each point there is a smooth section of unit vectors. -/
theorem exists_section_norm_eq_one (x : M) :
    ∃ σ : Π x, V x, (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) ∧
      ∀ᶠ y in 𝓝 x, ‖σ y‖ = 1 := by
  have : Nontrivial (V x) := Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [D.finrank_eq_one]; exact one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : V x)
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I ℂ v
  have h1 : ContMDiff I 𝓘(ℝ) ∞ fun y => ‖σ y‖ ^ 2 :=
    (Complex.reCLM.contDiff.contMDiff.comp (D.contMDiff_inner σ σ hσ hσ)).congr fun y =>
      (inner_self_eq_norm_sq (𝕜 := ℂ) (σ y)).symm
  have h2 : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => ‖σ y‖⁻¹) {y | ‖σ y‖ ^ 2 ≠ 0} := fun y hy => by
    have h3 : ContDiffAt ℝ ∞ (fun r : ℝ => (√r)⁻¹) (‖σ y‖ ^ 2) :=
      (Real.contDiffAt_sqrt hy).inv (by simpa using hy)
    refine ((h3.contMDiffAt.comp y h1.contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_)).contMDiffWithinAt
    rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  have hU : IsOpen {y | ‖σ y‖ ^ 2 ≠ 0} := isOpen_ne_fun h1.continuous continuous_const
  have hx : x ∈ {y | ‖σ y‖ ^ 2 ≠ 0} := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  obtain ⟨τ, hτ, hτσ⟩ := FiberBundle.exists_contMDiff_section_eventuallyEq I ℂ hU
    (h2.smul_section hσ.contMDiffOn) hx
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hτσ, hU.mem_nhds hx] with y hy hy'
  have h3 : τ y = ‖σ y‖⁻¹ • σ y := hy
  rw [h3, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (pow_ne_zero_iff two_ne_zero |>.1 hy')]

variable [I.Boundaryless]

variable (D) in
/-- **The frames and connection forms of a line bundle with unitary connection.** -/
def lineConnection : HermitianLineConnection I M where
  Line := V
  finrank_line := D.finrank_eq_one
  Index := {σ : Π x, V x // ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)}
  domain σ := interior {x | ‖σ.1 x‖ = 1}
  isOpen_domain _ := isOpen_interior
  exists_mem_domain x := by
    obtain ⟨σ, hσ, h⟩ := D.exists_section_norm_eq_one x
    exact ⟨⟨σ, hσ⟩, mem_interior_iff_mem_nhds.2 h⟩
  frame σ := σ.1
  norm_frame σ x hx := (interior_subset hx : x ∈ {x | ‖σ.1 x‖ = 1})
  contMDiffOn_transition σ τ := (D.contMDiff_inner _ _ σ.2 τ.2).contMDiffOn
  form σ := covectorForm (D.sectionCovector σ.1)
  contDiffOn_form σ x₀ := (isSmoothForm_covectorForm (fun _ hX =>
    contMDiff_sectionCovector σ.2 hX) x₀).mono inter_subset_left
  mfderiv_transition σ τ x hx v := mfderiv_inner_eq σ.2 τ.2 (mem_interior_iff_mem_nhds.1 hx.1)
    (mem_interior_iff_mem_nhds.1 hx.2) v

/-- The exterior derivative of the connection form of a section of unit vectors. -/
theorem extDeriv_sectionCovector
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x))
    (h1 : ∀ᶠ y in 𝓝 x, ‖σ y‖ = 1) (u v : TangentSpace I x) :
    extDeriv I (covectorForm (D.sectionCovector σ)) x ![u, v] = -Ω x u v := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_eq I u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_eq I v
  have h2 := extDeriv_apply_vectorFields (isSmoothForm_covectorForm fun _ hX =>
    contMDiff_sectionCovector (D := D) hσ hX) (X := ![X, Y])
      (fun i => by fin_cases i; exacts [hX, hY]) 0 1 x
  have h3 (Z W : Π x : M, TangentSpace I x) (hZ : CMDiff ∞ (T% Z)) :
      (id (mfderiv I 𝓘(ℝ) (fun y => D.sectionCovector σ y (Z y)) x (W x)) : ℝ) =
        (⟪D.cov σ x (W x), D.cov σ x (Z x)⟫_ℂ +
          ⟪σ x, D.cov (fun y => D.cov σ y (Z y)) x (W x)⟫_ℂ).im := by
    have h4 := D.contMDiff_cov_apply hσ hZ
    have h5 := Complex.imCLM.hasMFDerivAt.comp x
      (((D.contMDiff_inner _ _ hσ h4) x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (fun T : E →L[ℝ] ℝ => T (W x)) h5.mfderiv).trans
      (congrArg Complex.im (D.cov_inner _ _ hσ h4 x (W x)))
  have h6 (a b : ℝ) : (⟪(Complex.I * (a : ℂ)) • σ x, (Complex.I * (b : ℂ)) • σ x⟫_ℂ).im = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, h1.self_of_nhds]
    simp
  have h7 := congrArg (fun z => (⟪σ x, z⟫_ℂ).im) (D.curvature σ X Y hσ hX hY x)
  simp only [inner_sub_right, Complex.sub_im, inner_smul_right, inner_self_eq_norm_sq_to_K,
    h1.self_of_nhds] at h7
  refine h2.trans ?_
  change (id (mfderiv I 𝓘(ℝ) (fun y => D.sectionCovector σ y (Y y)) x (X x)) : ℝ) -
    (id (mfderiv I 𝓘(ℝ) (fun y => D.sectionCovector σ y (X y)) x (Y x)) : ℝ) -
      (⟪σ x, D.cov σ x (VectorField.mlieBracket I X Y x)⟫_ℂ).im = _
  rw [h3 Y X hY, h3 X Y hX, cov_eq_smul hσ h1, cov_eq_smul hσ h1, Complex.add_im, Complex.add_im,
    h6, h6]
  have h8 : (-(Complex.I * (Ω x (X x) (Y x) : ℝ)) * ((1 : ℝ) : ℂ) ^ 2).im = -Ω x (X x) (Y x) := by
    simp
  linarith [h7.trans h8]

variable (D) in
/-- **The curvature** of the connection forms. -/
theorem exists_hasCurvature_lineConnection : ∃ w, D.lineConnection.HasCurvature w ∧
    ∀ x u v, w x ![u, v] = Ω x u v / (2 * Real.pi) := by
  obtain ⟨w, hw⟩ := D.lineConnection.exists_hasCurvature
  refine ⟨w, hw, fun x u v => ?_⟩
  obtain ⟨σ, hσ, h⟩ := D.exists_section_norm_eq_one x
  have h1 := congrArg (fun α => α ![u, v]) (hw ⟨σ, hσ⟩ x (mem_interior_iff_mem_nhds.2 h))
  have h2 : -Ω x u v = -(2 * Real.pi * w x ![u, v]) :=
    (extDeriv_sectionCovector hσ h u v).symm.trans h1
  have := Real.pi_ne_zero
  field_simp
  linarith

variable (D) in
/-- A section is smooth if and only if its inner products with the frames are. -/
theorem contMDiff_section_iff :
    (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) ↔
      ∀ i : D.lineConnection.Index, ContMDiffOn I 𝓘(ℝ, ℂ) ∞
        (fun x => ⟪D.lineConnection.frame i x, σ x⟫_ℂ) (D.lineConnection.domain i) := by
  refine ⟨fun h i => (D.contMDiff_inner i.1 σ i.2 h).contMDiffOn, fun h x => ?_⟩
  obtain ⟨τ, hτ, h1⟩ := D.exists_section_norm_eq_one x
  have h2 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => ⟪τ x, σ x⟫_ℂ) x :=
    (h ⟨τ, hτ⟩).contMDiffAt (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 h1))
  have h3 : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => (⟪τ x, σ x⟫_ℂ).re) x :=
    Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp x h2
  have h4 : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => (⟪τ x, σ x⟫_ℂ).im) x :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x h2
  refine ((h3.smul_section (hτ x)).add_section
    (h4.smul_section (D.contMDiff_smul Complex.I τ hτ x))).congr_of_eventuallyEq ?_
  filter_upwards [h1] with y hy
  refine congrArg (TotalSpace.mk' ℂ y) ?_
  change σ y = (⟪τ y, σ y⟫_ℂ).re • τ y + (⟪τ y, σ y⟫_ℂ).im • Complex.I • τ y
  conv_lhs => rw [← inner_smul_eq_of_finrank_eq_one (D.finrank_eq_one y) hy (σ y),
    ← Complex.re_add_im ⟪τ y, σ y⟫_ℂ, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

end PrequantumConnection

end Manifold
