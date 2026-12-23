/-
Existence and invariance of complex Chern-Weil classes.
-/
import Canon.Geometry.Manifold.VectorBundle.ChernCharacterClass
import Canon.Lemmas.Manifold.ChernWeil.Transgression
import Canon.Lemmas.Manifold.VectorBundle.ChernWeilForm

/-!
# Complex Chern-Weil classes exist and do not depend on the connection

* `ComplexVectorBundle.Connection.exists_isComplexChernWeilClass`: every connection on a complex
  vector bundle of finite rank has a class, for every invariant polynomial.
* `ComplexVectorBundle.Connection.IsComplexChernWeilClass.congr_connection`: all connections have
  the same class.
-/

open Bundle Module
open scoped Manifold ContDiff IsMulCommutative TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComplexVectorBundle.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] {cov : ComplexVectorBundle.Connection I F V}
  {P : MvPolynomial (ι × ι) ℂ}
  {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)}

omit [FiniteDimensional ℝ E] in
/-- A connection on a complex vector bundle satisfies the Leibniz rule for complex functions. -/
theorem hasLeibniz (cov : ComplexVectorBundle.Connection I F V) :
    ChernWeil.HasLeibniz ℂ cov.toCovariantDerivative :=
  fun hσ hf v => congrArg (fun L => L v) (cov.leibniz_complex hσ hf)

/-- The curvature tensor of a connection. -/
theorem isCurvatureTensor_iff_isCurvature [T2Space M] :
    cov.IsCurvatureTensor K ↔ ChernWeil.IsCurvature cov.toCovariantDerivative K :=
  ⟨fun h U X Y s hX hY hs => (h U X Y s hX hY hs).2, fun h U X Y s hX hY hs =>
    ⟨h.contMDiffOn_apply cov.contMDiff U hX hY hs, h U X Y s hX hY hs⟩⟩

/-- The values of the Chern-Weil form, in one basis at each point. -/
theorem IsCurvatureTensor.formValue_eq [T2Space M] (hK : cov.IsCurvatureTensor K)
    (hP : Matrix.IsInvariantPolynomial P) {κ : Type*} [Fintype κ]
    {θ : (x : M) → ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)}
    (hθ : cov.IsChernWeilForm P θ)
    (e : ∀ x, Basis κ ℝ (TangentSpace I x)) (s : ∀ x, Basis ι ℂ (V x)) {q : ℕ} (x : M)
    (v : Fin q → TangentSpace I x) :
    ExteriorAlgebra.formValue v (θ x) = ChernWeil.chernWeilValue P (e x) (s x) (K x) v := by
  rw [(hK.isChernWeilForm_iff hP e s).1 hθ x]
  have h : ∀ ij : ι × ι, ((e x).evenOfTwoForm fun v w =>
      (s x).repr (K x ![v, w] (s x ij.1)) ij.2) = ChernWeil.twoFormElement (e x) fun v w =>
        2⁻¹ * (s x).repr (K x ![v, w] (s x ij.1)) ij.2 := by
    intro ij
    have hc : ∀ p, (ChernWeil.coordForm (e x) p : TangentSpace I x →ₗ[ℝ] ℂ) =
        Complex.ofRealCLM.toLinearMap ∘ₗ (e x).coord p := fun _ => rfl
    simp only [Basis.evenOfTwoForm, ChernWeil.twoFormElement, Fintype.sum_prod_type, hc,
      Finset.smul_sum, smul_smul]
  simp only [h]
  rfl

variable [T2Space M] [I.Boundaryless]

/-- The real forms `L ∘ η` are smooth and closed if the complex form `η` is. -/
def closedPart {q : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ}
    (h : Manifold.IsSmoothForm I η ∧ Manifold.extDeriv I η = 0) (L : ℂ →L[ℝ] ℝ) :
    LinearMap.ker (Manifold.extDerivLinear I M q) :=
  ⟨⟨fun x => L.compContinuousAlternatingMap (η x),
    Manifold.IsSmoothForm.clm_comp contMDiff_const h.1⟩, funext fun x => by
      refine (Manifold.extDeriv_comp_continuousLinearMap L h.1 x).trans ?_
      rw [h.2]
      ext v
      exact map_zero L⟩

variable [FiniteDimensional ℂ F]

/-- **Every connection has a Chern-Weil class**: the form is closed. -/
theorem exists_isComplexChernWeilClass (cov : ComplexVectorBundle.Connection I F V)
    (hP : Matrix.IsInvariantPolynomial P) (s : ∀ x, Basis ι ℂ (V x)) :
    ∃ c, cov.IsComplexChernWeilClass P c := by
  obtain ⟨K, hK⟩ := ChernWeil.exists_isCurvature cov.hasLeibniz cov.contMDiff
  have hK' := isCurvatureTensor_iff_isCurvature.2 hK
  obtain ⟨θ, hθ⟩ := hK'.exists_isChernWeilForm hP fun x => ⟨s x⟩
  let e : ∀ x : M, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := fun _ => finBasis ℝ E
  have h : ∀ q (x : M), ∃ a : TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ,
      ∀ v, a v = ChernWeil.chernWeilValue P (e x) (s x) (K x) v := fun q x =>
    ChernWeil.exists_polynomialForm (T := E) P _ q
  choose η hη using h
  have hη' : ∀ q, Manifold.IsSmoothForm I (η q) ∧ Manifold.extDeriv I (η q) = 0 := fun q =>
    ChernWeil.isSmoothForm_and_extDeriv_eq_zero cov.hasLeibniz cov.contMDiff hK hP fun x =>
      ⟨e x, s x, hη q x⟩
  refine ⟨_, θ, hθ, fun q => closedPart (hη' q) Complex.reCLM,
    fun q => closedPart (hη' q) Complex.imCLM, fun q x v => ?_, fun _ => rfl⟩
  rw [hK'.formValue_eq hP hθ e s, ← hη]
  exact (Complex.re_add_im (η q x v)).symm.trans (congrArg _ (mul_comm _ _))

/-- **The Chern-Weil class does not depend on the connection.** -/
theorem IsComplexChernWeilClass.congr_connection {cov₀ : ComplexVectorBundle.Connection I F V}
    {c : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q}
    (h : cov₀.IsComplexChernWeilClass P c) (cov₁ : ComplexVectorBundle.Connection I F V) :
    cov₁.IsComplexChernWeilClass P c := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  obtain ⟨θ₀, hθ₀, α₀, β₀, h₀, hc₀⟩ := h
  obtain ⟨hP, hs, K₀, hK₀, -⟩ := id hθ₀
  let s : ∀ x, Basis ι ℂ (V x) := fun x => (hs x).some
  let e : ∀ x : M, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := fun _ => finBasis ℝ E
  obtain ⟨c₁, θ₁, hθ₁, α₁, β₁, h₁, hc₁⟩ := exists_isComplexChernWeilClass cov₁ hP s
  obtain ⟨-, -, K₁, hK₁, -⟩ := id hθ₁
  have hex : ∀ (K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)) q (x : M),
      ∃ a : TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ,
        ∀ v, a v = ChernWeil.chernWeilValue P (e x) (s x) (K x) v := fun K q x =>
    ChernWeil.exists_polynomialForm (T := E) P _ q
  choose η hη using hex
  have key : ∀ q (L : ℂ →L[ℝ] ℝ), ((fun x => L.compContinuousAlternatingMap (η K₁ q x)) -
      fun x => L.compContinuousAlternatingMap (η K₀ q x)) ∈ Manifold.exactForms I M q := fun q L =>
    ChernWeil.sub_mem_exactForms hP cov₀.hasLeibniz cov₁.hasLeibniz cov₀.contMDiff cov₁.contMDiff
      (isCurvatureTensor_iff_isCurvature.1 hK₀) (isCurvatureTensor_iff_isCurvature.1 hK₁) e s
      (hη K₀ q) (hη K₁ q) L
  have hparts : ∀ {cov : ComplexVectorBundle.Connection I F V} {θ} {K}
      {α β : (q : ℕ) → LinearMap.ker (Manifold.extDerivLinear I M q)}, cov.IsCurvatureTensor K →
      cov.IsChernWeilForm P θ → (∀ (q : ℕ) (x : M) (v : Fin q → TangentSpace I x),
        ExteriorAlgebra.formValue v (θ x) = (α q).1.1 x v + Complex.I * (β q).1.1 x v) → ∀ q,
          (α q).1.1 = (fun x => Complex.reCLM.compContinuousAlternatingMap (η K q x)) ∧
            (β q).1.1 = fun x => Complex.imCLM.compContinuousAlternatingMap (η K q x) := by
    intro cov θ K α β hK hθ h q
    have hv : ∀ x v, η K q x v = (α q).1.1 x v + Complex.I * (β q).1.1 x v := fun x v =>
      (hη K q x v).trans ((hK.formValue_eq hP hθ e s x v).symm.trans (h q x v))
    constructor <;> funext x <;> ext v
    · exact (by simp : _ = Complex.re _).trans (congrArg Complex.re (hv x v)).symm
    · exact (by simp : _ = Complex.im _).trans (congrArg Complex.im (hv x v)).symm
  refine ⟨θ₁, hθ₁, α₁, β₁, h₁, fun q => ?_⟩
  have hα : (Submodule.Quotient.mk (α₁ q) : Manifold.deRhamCohomology I M q) =
      Submodule.Quotient.mk (α₀ q) := by
    refine (Submodule.Quotient.eq _).2 ?_
    have h2 := key q Complex.reCLM
    rwa [← (hparts hK₁ hθ₁ h₁ q).1, ← (hparts hK₀ hθ₀ h₀ q).1] at h2
  have hβ : (Submodule.Quotient.mk (β₁ q) : Manifold.deRhamCohomology I M q) =
      Submodule.Quotient.mk (β₀ q) := by
    refine (Submodule.Quotient.eq _).2 ?_
    have h2 := key q Complex.imCLM
    rwa [← (hparts hK₁ hθ₁ h₁ q).2, ← (hparts hK₀ hθ₀ h₀ q).2] at h2
  rw [hc₀ q, hα, hβ]

end ComplexVectorBundle.Connection

end
