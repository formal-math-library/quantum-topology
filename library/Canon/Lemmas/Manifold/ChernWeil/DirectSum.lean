/-
The Chern character and the Todd class of a direct sum.
-/
import Canon.Lemmas.Manifold.ChernWeil.SumConnection

/-!
# The Chern character and the Todd class of a direct sum

* `ComplexVectorBundle.Connection.directSum`: the direct sum of two connections.
* `ComplexVectorBundle.Connection.isChernWeilForm_directSum`: its Chern-Weil forms, computed with a
  matrix of two blocks.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology TensorProduct IsMulCommutative

set_option maxSynthPendingDepth 3

noncomputable section

namespace Matrix

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The values of the powers of the generic matrix. -/
theorem aeval_mvPolynomialX_pow (W : Matrix ι ι A) (k : ℕ) (i j : ι) :
    MvPolynomial.aeval (fun ij : ι × ι => W ij.1 ij.2) ((mvPolynomialX ι ι ℂ ^ k) i j) =
      (W ^ k) i j := by
  have h : (MvPolynomial.aeval (R := ℂ) fun ij : ι × ι => W ij.1 ij.2).mapMatrix
      (mvPolynomialX ι ι ℂ ^ k) = W ^ k := by
    rw [map_pow, mvPolynomialX_mapMatrix_aeval]
  exact congrFun (congrFun h i) j

/-- The Chern character series at a matrix over a commutative algebra. -/
theorem aeval_chernCharacterPolynomial (W : Matrix ι ι A) (d : ℕ) :
    MvPolynomial.aeval (fun ij : ι × ι => W ij.1 ij.2) (chernCharacterPolynomial ι d) =
      ∑ k ∈ Finset.range (d + 1),
        ((Complex.I / (2 * Real.pi)) ^ k / k.factorial) • (W ^ k).trace := by
  rw [chernCharacterPolynomial, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Matrix.trace, map_sum]
  simp only [diag_apply, aeval_mvPolynomialX_pow]
  rfl

/-- The Todd series at a matrix over a commutative algebra. -/
theorem aeval_toddPolynomial (W : Matrix ι ι A) (d : ℕ) :
    MvPolynomial.aeval (fun ij : ι × ι => W ij.1 ij.2) (toddPolynomial ι d) =
      (∑ k ∈ Finset.range (d + 1),
        ((bernoulli' k : ℂ) * (Complex.I / (2 * Real.pi)) ^ k / k.factorial) • W ^ k).det := by
  rw [toddPolynomial, AlgHom.map_det]
  refine congrArg det (Matrix.ext fun i j => ?_)
  simp only [AlgHom.mapMatrix_apply, map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum,
    map_smul, aeval_mvPolynomialX_pow]

/-- **The Chern character is additive**: at a matrix of two blocks its series is a sum. -/
theorem aeval_chernCharacterPolynomial_fromBlocks (W₁ : Matrix ι₁ ι₁ A) (W₂ : Matrix ι₂ ι₂ A)
    (d : ℕ) :
    MvPolynomial.aeval (fun ij : (ι₁ ⊕ ι₂) × (ι₁ ⊕ ι₂) => fromBlocks W₁ 0 0 W₂ ij.1 ij.2)
        (chernCharacterPolynomial (ι₁ ⊕ ι₂) d) =
      MvPolynomial.aeval (fun ij : ι₁ × ι₁ => W₁ ij.1 ij.2) (chernCharacterPolynomial ι₁ d) +
        MvPolynomial.aeval (fun ij : ι₂ × ι₂ => W₂ ij.1 ij.2) (chernCharacterPolynomial ι₂ d) := by
  have h : ∀ (A₁ : Matrix ι₁ ι₁ A) (A₂ : Matrix ι₂ ι₂ A),
      (fromBlocks A₁ 0 0 A₂).trace = A₁.trace + A₂.trace := fun _ _ => Fintype.sum_sum_type _
  simp only [aeval_chernCharacterPolynomial, fromBlocks_diagonal_pow, h, smul_add,
    Finset.sum_add_distrib]

/-- **The Todd class is multiplicative**: at a matrix of two blocks its series is a product. -/
theorem aeval_toddPolynomial_fromBlocks (W₁ : Matrix ι₁ ι₁ A) (W₂ : Matrix ι₂ ι₂ A) (d : ℕ) :
    MvPolynomial.aeval (fun ij : (ι₁ ⊕ ι₂) × (ι₁ ⊕ ι₂) => fromBlocks W₁ 0 0 W₂ ij.1 ij.2)
        (toddPolynomial (ι₁ ⊕ ι₂) d) =
      MvPolynomial.aeval (fun ij : ι₁ × ι₁ => W₁ ij.1 ij.2) (toddPolynomial ι₁ d) *
        MvPolynomial.aeval (fun ij : ι₂ × ι₂ => W₂ ij.1 ij.2) (toddPolynomial ι₂ d) := by
  simp only [aeval_toddPolynomial, fromBlocks_diagonal_pow, fromBlocks_smul, smul_zero]
  rw [← det_fromBlocks_zero₂₁ _ 0]
  congr 1
  refine Finset.induction_on (Finset.range (d + 1)) ?_ fun k s hk ih => ?_
  · simp
  · rw [Finset.sum_insert hk, ih, fromBlocks_add, Finset.sum_insert hk, Finset.sum_insert hk,
      add_zero, add_zero]

end Matrix

namespace ComplexVectorBundle.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] {V₁ V₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₁ x)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, Module ℂ (V₂ x)]
  [∀ x, IsScalarTower ℝ ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₁ x)]
  [∀ x, ContinuousSMul ℂ (V₂ x)] [FiberBundle F₁ V₁] [FiberBundle F₂ V₂] [VectorBundle ℝ F₁ V₁]
  [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₁ V₁] [VectorBundle ℂ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]

/-- The direct sum of two connections on complex vector bundles. -/
def directSum (cov₁ : ComplexVectorBundle.Connection I F₁ V₁)
    (cov₂ : ComplexVectorBundle.Connection I F₂ V₂) :
    ComplexVectorBundle.Connection I (F₁ × F₂) (V₁ ×ᵇ V₂) where
  toCovariantDerivative :=
    ChernWeil.sumConnection cov₁.toCovariantDerivative cov₂.toCovariantDerivative
  leibniz_complex hσ hf := by
    obtain ⟨h₁, h₂⟩ := ChernWeil.mdifferentiableAt_prod_section.1 hσ
    refine (congrArg₂ ContinuousLinearMap.prod (cov₁.leibniz_complex h₁ hf)
      (cov₂.leibniz_complex h₂ hf)).trans ?_
    rfl
  contMDiff := ChernWeil.contMDiff_sumConnection cov₁.contMDiff cov₂.contMDiff

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {P₁ : MvPolynomial (ι₁ × ι₁) ℂ}
  {P₂ : MvPolynomial (ι₂ × ι₂) ℂ} {P : MvPolynomial ((ι₁ ⊕ ι₂) × (ι₁ ⊕ ι₂)) ℂ}
  {cov₁ : ComplexVectorBundle.Connection I F₁ V₁} {cov₂ : ComplexVectorBundle.Connection I F₂ V₂}
  [T2Space M] [I.Boundaryless] [FiniteDimensional ℂ F₁] [FiniteDimensional ℂ F₂]
  {θ₁ θ₂ : (x : M) → ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)}

/-- **The Chern-Weil forms of a direct sum** are the values of the polynomial at a matrix of two
blocks, the curvature matrices of the two bundles. -/
theorem isChernWeilForm_directSum (h₁ : cov₁.IsChernWeilForm P₁ θ₁)
    (h₂ : cov₂.IsChernWeilForm P₂ θ₂) (hP : Matrix.IsInvariantPolynomial P) :
    ∃ (W₁ : (x : M) → Matrix ι₁ ι₁
        (CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ))))
      (W₂ : (x : M) → Matrix ι₂ ι₂
        (CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ)))),
      (∀ x, θ₁ x = (MvPolynomial.aeval (fun ij : ι₁ × ι₁ => W₁ x ij.1 ij.2) P₁ :
        CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ)))) ∧
      (∀ x, θ₂ x = (MvPolynomial.aeval (fun ij : ι₂ × ι₂ => W₂ x ij.1 ij.2) P₂ :
        CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ)))) ∧
      (cov₁.directSum cov₂).IsChernWeilForm P fun x =>
        (MvPolynomial.aeval (fun ij : (ι₁ ⊕ ι₂) × (ι₁ ⊕ ι₂) =>
          Matrix.fromBlocks (W₁ x) 0 0 (W₂ x) ij.1 ij.2) P :
        CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ))) := by
  obtain ⟨hP₁, hs₁, K₁, hK₁, -⟩ := id h₁
  obtain ⟨hP₂, hs₂, K₂, hK₂, -⟩ := id h₂
  obtain ⟨K, hK⟩ := ChernWeil.exists_isCurvature (cov₁.directSum cov₂).hasLeibniz
    (cov₁.directSum cov₂).contMDiff
  have hsum := (isCurvatureTensor_iff_isCurvature.1 hK₁).apply_sumConnection
    (isCurvatureTensor_iff_isCurvature.1 hK₂) hK
  let e : ∀ x : M, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := fun _ => finBasis ℝ E
  let s₁ : ∀ x, Basis ι₁ ℂ (V₁ x) := fun x => (hs₁ x).some
  let s₂ : ∀ x, Basis ι₂ ℂ (V₂ x) := fun x => (hs₂ x).some
  refine ⟨fun x i j => (e x).evenOfTwoForm fun v w => (s₁ x).repr (K₁ x ![v, w] (s₁ x i)) j,
    fun x i j => (e x).evenOfTwoForm fun v w => (s₂ x).repr (K₂ x ![v, w] (s₂ x i)) j,
    (hK₁.isChernWeilForm_iff hP₁ e s₁).1 h₁, (hK₂.isChernWeilForm_iff hP₂ e s₂).1 h₂,
    ((isCurvatureTensor_iff_isCurvature.2 hK).isChernWeilForm_iff hP e
      fun x => (s₁ x).prod (s₂ x)).2 fun x => ?_⟩
  refine congrArg Subtype.val (congrArg (fun W => MvPolynomial.aeval W P) (funext fun ij => ?_))
  have hK' : ∀ v w z, K x ![v, w] z = (K₁ x ![v, w] z.1, K₂ x ![v, w] z.2) := hsum x
  obtain ⟨i | i, j | j⟩ := ij
  all_goals simp only [Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, hK', map_zero, Basis.prod_repr_inl, Basis.prod_repr_inr,
    Finsupp.coe_zero, Pi.zero_apply]
  exacts [rfl, (Basis.evenOfTwoForm_zero (e x)).symm, (Basis.evenOfTwoForm_zero (e x)).symm, rfl]

variable [DecidableEq ι₁] [DecidableEq ι₂] {d : ℕ}

/-- **The Chern character form of a direct sum** is the sum of the two forms. -/
theorem isChernWeilForm_directSum_chernCharacterPolynomial
    (hP : Matrix.IsInvariantPolynomial (Matrix.chernCharacterPolynomial (ι₁ ⊕ ι₂) d))
    (h₁ : cov₁.IsChernWeilForm (Matrix.chernCharacterPolynomial ι₁ d) θ₁)
    (h₂ : cov₂.IsChernWeilForm (Matrix.chernCharacterPolynomial ι₂ d) θ₂) :
    (cov₁.directSum cov₂).IsChernWeilForm (Matrix.chernCharacterPolynomial (ι₁ ⊕ ι₂) d)
      fun x => θ₁ x + θ₂ x := by
  obtain ⟨W₁, W₂, hW₁, hW₂, h⟩ := isChernWeilForm_directSum h₁ h₂ hP
  simp only [Matrix.aeval_chernCharacterPolynomial_fromBlocks] at h
  convert h using 2 with x
  rw [hW₁, hW₂]
  rfl

/-- **The Todd form of a direct sum** is the product of the two forms. -/
theorem isChernWeilForm_directSum_toddPolynomial
    (hP : Matrix.IsInvariantPolynomial (Matrix.toddPolynomial (ι₁ ⊕ ι₂) d))
    (h₁ : cov₁.IsChernWeilForm (Matrix.toddPolynomial ι₁ d) θ₁)
    (h₂ : cov₂.IsChernWeilForm (Matrix.toddPolynomial ι₂ d) θ₂) :
    (cov₁.directSum cov₂).IsChernWeilForm (Matrix.toddPolynomial (ι₁ ⊕ ι₂) d)
      fun x => θ₁ x * θ₂ x := by
  obtain ⟨W₁, W₂, hW₁, hW₂, h⟩ := isChernWeilForm_directSum h₁ h₂ hP
  simp only [Matrix.aeval_toddPolynomial_fromBlocks] at h
  convert h using 2 with x
  rw [hW₁, hW₂]
  rfl

/-- **The Chern character is additive.** -/
theorem IsChernCharacter.directSum {c₁ c₂ : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q}
    (hP : ∀ d, Matrix.IsInvariantPolynomial (Matrix.chernCharacterPolynomial (ι₁ ⊕ ι₂) d))
    (h₁ : cov₁.IsChernCharacter ι₁ c₁) (h₂ : cov₂.IsChernCharacter ι₂ c₂) :
    (cov₁.directSum cov₂).IsChernCharacter (ι₁ ⊕ ι₂) (c₁ + c₂) := by
  obtain ⟨θ₁, hθ₁, α₁, β₁, hv₁, hc₁⟩ := h₁
  obtain ⟨θ₂, hθ₂, α₂, β₂, hv₂, hc₂⟩ := h₂
  refine ⟨_, isChernWeilForm_directSum_chernCharacterPolynomial (hP _) hθ₁ hθ₂, α₁ + α₂, β₁ + β₂,
    fun q x v => ?_, fun q => ?_⟩
  · rw [map_add, hv₁, hv₂]
    change _ = (((α₁ q).1.1 x v + (α₂ q).1.1 x v : ℝ) : ℂ) +
      Complex.I * (((β₁ q).1.1 x v + (β₂ q).1.1 x v : ℝ) : ℂ)
    push_cast
    ring
  · have hz : ∀ (z : ℂ) (a b : LinearMap.ker (Manifold.extDerivLinear I M q)),
        z ⊗ₜ[ℝ] (Submodule.Quotient.mk (a + b) : Manifold.deRhamCohomology I M q) =
          z ⊗ₜ[ℝ] (Submodule.Quotient.mk a : Manifold.deRhamCohomology I M q) +
            z ⊗ₜ[ℝ] (Submodule.Quotient.mk b : Manifold.deRhamCohomology I M q) :=
      fun z a b => TensorProduct.tmul_add z
        (Submodule.Quotient.mk a : Manifold.deRhamCohomology I M q) (Submodule.Quotient.mk b)
    exact (congrArg₂ (· + ·) (hc₁ q) (hc₂ q)).trans ((add_add_add_comm _ _ _ _).trans
      (congrArg₂ (· + ·) (hz 1 (α₁ q) (α₂ q)).symm (hz Complex.I (β₁ q) (β₂ q)).symm))

end ComplexVectorBundle.Connection
