/-
Existence and invariance of real Chern-Weil classes.
-/
import Canon.Lemmas.Manifold.ChernWeil.Transgression
import Canon.Lemmas.Manifold.VectorBundle.RealChernWeil

/-!
# Real Chern-Weil classes exist and do not depend on the connection

* `CovariantDerivative.exists_isRealChernWeilClass`: every smooth connection on a real vector bundle
  of finite rank has a class, for every invariant polynomial.
* `CovariantDerivative.IsRealChernWeilClass.congr_connection`: all connections have the same class.
-/

open Bundle Module
open scoped Manifold ContDiff IsMulCommutative

set_option maxSynthPendingDepth 3

noncomputable section

/-- The values of a component of an element of the exterior algebra. -/
theorem ExteriorAlgebra.formComponent_apply {T : Type*} [AddCommGroup T] [Module ℝ T] {q : ℕ}
    (a : ExteriorAlgebra ℝ (Dual ℝ T)) (v : Fin q → T) :
    formComponent q a v = ChernWeil.formValue v a := by
  let L : ExteriorAlgebra ℝ (Dual ℝ T) →ₗ[ℝ] ℝ :=
    { toFun := fun a => formComponent q a v
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun r a => by rw [map_smul]; rfl }
  have h : L = ChernWeil.formValue v := by
    refine lhom_ext fun r => AlternatingMap.ext fun ψ => ?_
    change formComponent q (ιMulti ℝ r ψ) v = ChernWeil.formValue v (ιMulti ℝ r ψ)
    rw [formComponent, liftAlternating_apply_ιMulti]
    rcases eq_or_ne r q with rfl | hr
    · rw [Function.update_self, ChernWeil.formValue_ιMulti]
      refine Eq.trans ?_ (Matrix.det_transpose _)
      simp [exteriorPower.alternatingMapLinearEquiv_symm_apply, Matrix.transpose]
    · rw [Function.update_of_ne hr, ChernWeil.formValue_ιMulti_of_ne hr]
      rfl
  exact LinearMap.congr_fun h a

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] {cov : CovariantDerivative I F V} {P : MvPolynomial (ι × ι) ℝ}
  {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℝ] V x)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] in
/-- A connection satisfies the Leibniz rule. -/
theorem hasLeibniz (cov : CovariantDerivative I F V) : ChernWeil.HasLeibniz ℝ cov :=
  fun hσ hf v => by
    rw [cov.isCovariantDerivativeOnUniv.leibniz hσ hf]
    rfl

/-- The curvature tensor of a smooth connection. -/
theorem isRealCurvatureTensor_iff_isCurvature [T2Space M]
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    cov.IsRealCurvatureTensor K ↔ ChernWeil.IsCurvature cov K :=
  ⟨fun h U X Y s hX hY hs => (h U X Y s hX hY hs).2, fun h U X Y s hX hY hs =>
    ⟨h.contMDiffOn_apply hc U hX hY hs, h U X Y s hX hY hs⟩⟩

/-- The values of the Chern-Weil form, in one basis at each point. -/
theorem IsRealCurvatureTensor.isRealChernWeilForm_iff_apply (hK : cov.IsRealCurvatureTensor K)
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} {κ : Type*} [Fintype κ]
    (e : ∀ x, Basis κ ℝ (TangentSpace I x)) (s : ∀ x, Basis ι ℝ (V x)) :
    cov.IsRealChernWeilForm P η ↔ Matrix.IsInvariantPolynomial P ∧
      ∀ q x v, η q x v = ChernWeil.chernWeilValue P (e x) (s x) (K x) v := by
  rw [hK.isRealChernWeilForm_iff e s]
  have h : ∀ x (ij : ι × ι), ((e x).realEvenOfTwoForm fun v w =>
      (s x).repr (K x ![v, w] (s x ij.1)) ij.2) = ChernWeil.twoFormElement (e x) fun v w =>
        2⁻¹ * (s x).repr (K x ![v, w] (s x ij.1)) ij.2 := by
    intro x ij
    have hc : ∀ p, (ChernWeil.coordForm (e x) p : TangentSpace I x →ₗ[ℝ] ℝ) = (e x).coord p :=
      fun _ => rfl
    simp only [Basis.realEvenOfTwoForm, ChernWeil.twoFormElement, Fintype.sum_prod_type, hc,
      Finset.smul_sum, smul_smul]
  simp only [h]
  refine and_congr_right fun _ => forall₂_congr fun q x => ⟨fun h2 v => ?_, fun h2 => ?_⟩
  · exact (DFunLike.congr_fun h2 v).trans (ExteriorAlgebra.formComponent_apply _ v)
  · exact AlternatingMap.ext fun v => (h2 v).trans (ExteriorAlgebra.formComponent_apply _ v).symm

variable [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ F]

/-- **Every smooth connection has a Chern-Weil class**: the form is closed. -/
theorem exists_isRealChernWeilClass
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hP : Matrix.IsInvariantPolynomial P) (s : ∀ x, Basis ι ℝ (V x)) :
    ∃ c, cov.IsRealChernWeilClass P c := by
  obtain ⟨K, hK⟩ := ChernWeil.exists_isCurvature (hasLeibniz cov) hc
  have hK' := (isRealCurvatureTensor_iff_isCurvature hc).2 hK
  let e : ∀ x : M, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := fun _ => finBasis ℝ E
  have h : ∀ q (x : M), ∃ a : TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ,
      ∀ v, a v = ChernWeil.chernWeilValue P (e x) (s x) (K x) v := fun q x =>
    ChernWeil.exists_polynomialForm (T := E) P _ q
  choose η hη using h
  have hη' : ∀ q, Manifold.IsSmoothForm I (η q) ∧ Manifold.extDeriv I (η q) = 0 := fun q =>
    ChernWeil.isSmoothForm_and_extDeriv_eq_zero (hasLeibniz cov) hc hK hP fun x =>
      ⟨e x, s x, hη q x⟩
  exact ⟨_, fun q => ⟨⟨η q, (hη' q).1⟩, (hη' q).2⟩,
    (hK'.isRealChernWeilForm_iff_apply hc e s).2 ⟨hP, hη⟩, fun _ => rfl⟩

/-- **The Chern-Weil class does not depend on the connection.** -/
theorem IsRealChernWeilClass.congr_connection {cov₀ cov₁ : CovariantDerivative I F V}
    {c : (q : ℕ) → Manifold.deRhamCohomology I M q} (h : cov₀.IsRealChernWeilClass P c)
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞) :
    cov₁.IsRealChernWeilClass P c := by
  obtain ⟨η₀, hη₀, hc₀⟩ := h
  have hη := hη₀
  obtain ⟨h₀, hP, hs, K₀, hK₀, -⟩ := hη
  let s : ∀ x, Basis ι ℝ (V x) := fun x => (hs x).some
  let e : ∀ x : M, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := fun _ => finBasis ℝ E
  obtain ⟨c₁, η₁, hη₁, hc₁⟩ := exists_isRealChernWeilClass hc hP s
  have hη := hη₁
  obtain ⟨-, -, -, K₁, hK₁, -⟩ := hη
  refine ⟨η₁, hη₁, fun q => ?_⟩
  rw [hc₀ q]
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  have h := ChernWeil.sub_mem_exactForms hP (hasLeibniz cov₀) (hasLeibniz cov₁) h₀ hc
    ((isRealCurvatureTensor_iff_isCurvature h₀).1 hK₀)
    ((isRealCurvatureTensor_iff_isCurvature hc).1 hK₁) e s
    (((hK₀.isRealChernWeilForm_iff_apply h₀ e s).1 hη₀).2 q)
    (((hK₁.isRealChernWeilForm_iff_apply hc e s).1 hη₁).2 q) (ContinuousLinearMap.id ℝ ℝ)
  exact h

end CovariantDerivative

end
