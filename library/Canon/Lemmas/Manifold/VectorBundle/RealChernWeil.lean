/-
Uniqueness and examples of the curvature tensors and Chern-Weil forms of real connections.
-/
import Canon.Geometry.Manifold.VectorBundle.RealChernWeilClass
import Canon.Lemmas.Manifold.VectorBundle.CurvatureTensor
import Canon.Lemmas.Manifold.VectorBundle.RealEvenTwoForm
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Real curvature tensors and Chern-Weil forms

* `ExteriorAlgebra.formComponent_two_ι_mul_ι`, `ExteriorAlgebra.formComponent_ι_mul_ι_of_ne`:
  a product of two one-forms is their wedge in degree two and has no other component.
* `CovariantDerivative.IsRealCurvatureTensor.unique`: a connection has at most one curvature
  tensor.
* `CovariantDerivative.isRealCurvatureTensor_connectionOfForm_iff`: the curvature of `d + A` is
  `dA + A ∧ A`.
* `CovariantDerivative.IsRealCurvatureTensor.isRealChernWeilForm_iff`: the Chern-Weil form
  read in one chosen basis at each point.
-/

open Bundle
open scoped Manifold ContDiff IsMulCommutative

set_option maxSynthPendingDepth 3

noncomputable section

namespace ExteriorAlgebra

variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- In degree zero the component of a scalar is the constant function at it. -/
theorem formComponent_zero_algebraMap (r : ℝ) (v : Fin 0 → T) :
    formComponent 0 (algebraMap ℝ (ExteriorAlgebra ℝ (Module.Dual ℝ T)) r) v = r := by
  simp [formComponent, exteriorPower.alternatingMapLinearEquiv_symm_apply]

/-- A scalar has no component of positive degree. -/
theorem formComponent_algebraMap_of_ne {q : ℕ} (hq : q ≠ 0) (r : ℝ) :
    formComponent q (algebraMap ℝ (ExteriorAlgebra ℝ (Module.Dual ℝ T)) r) = 0 := by
  simp [formComponent, Function.update_of_ne (Ne.symm hq)]

/-- A product of two one-forms is their wedge in degree two. -/
theorem formComponent_two_ι_mul_ι (φ ψ : Module.Dual ℝ T) (v : Fin 2 → T) :
    formComponent 2 (ι ℝ φ * ι ℝ ψ) v = φ (v 0) * ψ (v 1) - φ (v 1) * ψ (v 0) := by
  have h : ι ℝ φ * ι ℝ ψ = ιMulti ℝ 2 ![φ, ψ] := by simp [ιMulti_apply]
  rw [h, formComponent, liftAlternating_apply_ιMulti]
  simp [exteriorPower.alternatingMapLinearEquiv_symm_apply, Matrix.det_fin_two, mul_comm]

/-- A product of two one-forms has no component of another degree. -/
theorem formComponent_ι_mul_ι_of_ne {q : ℕ} (hq : q ≠ 2) (φ ψ : Module.Dual ℝ T) :
    formComponent q (ι ℝ φ * ι ℝ ψ) = 0 := by
  have h : ι ℝ φ * ι ℝ ψ = ιMulti ℝ 2 ![φ, ψ] := by simp [ιMulti_apply]
  rw [h, formComponent, liftAlternating_apply_ιMulti]
  simp [Function.update_of_ne (Ne.symm hq)]

end ExteriorAlgebra

namespace CovariantDerivative

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : CovariantDerivative I F V}
  {K K' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℝ] V x)}

/-- **A connection has at most one curvature tensor**: every vector is the value of a field which
is smooth near its point. -/
theorem IsRealCurvatureTensor.unique (h : cov.IsRealCurvatureTensor K)
    (h' : cov.IsRealCurvatureTensor K') : K = K' := by
  funext x
  refine ContinuousAlternatingMap.ext fun m => ContinuousLinearMap.ext fun z => ?_
  obtain ⟨a, ha, hX⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E (m 0)
  obtain ⟨b, hb, hY⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E (m 1)
  obtain ⟨c, hc, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I F z
  let U : TopologicalSpace.Opens M := ⟨interior (a ∩ b ∩ c), isOpen_interior⟩
  have hxU : x ∈ U := mem_interior_iff_mem_nhds.2 (Filter.inter_mem (Filter.inter_mem ha hb) hc)
  have hUa : (U : Set M) ⊆ a := fun y hy => (interior_subset hy).1.1
  have hUb : (U : Set M) ⊆ b := fun y hy => (interior_subset hy).1.2
  have hUc : (U : Set M) ⊆ c := fun y hy => (interior_subset hy).2
  have e1 := (h U _ _ _ (hX.mono hUa) (hY.mono hUb) (hs.mono hUc)).2 x hxU
  have e2 := (h' U _ _ _ (hX.mono hUa) (hY.mono hUb) (hs.mono hUc)).2 x hxU
  simp only [FiberBundle.extend_apply_self] at e1 e2
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hm]
  exact e1.trans e2.symm

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {P : MvPolynomial (ι × ι) ℝ}
  {η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}

/-- **The form can be read in one basis at each point.**  With `K` the curvature tensor of a
smooth connection and `e`, `s` chosen bases at each point, the Chern-Weil form of an invariant
polynomial is the value of the polynomial at the curvature matrices in these bases. -/
theorem IsRealCurvatureTensor.isRealChernWeilForm_iff (hK : cov.IsRealCurvatureTensor K)
    [ContMDiffCovariantDerivative cov ∞] {κ : Type*} [Fintype κ]
    (e : ∀ x, Module.Basis κ ℝ (TangentSpace I x)) (s : ∀ x, Module.Basis ι ℝ (V x)) :
    cov.IsRealChernWeilForm P η ↔ Matrix.IsInvariantPolynomial P ∧ ∀ q x,
      (η q x).toAlternatingMap = ExteriorAlgebra.formComponent q
        ((MvPolynomial.aeval (fun ij : ι × ι =>
          (e x).realEvenOfTwoForm fun v w => (s x).repr (K x ![v, w] (s x ij.1)) ij.2) P :
            CliffordAlgebra.even (0 : QuadraticForm ℝ (Module.Dual ℝ (TangentSpace I x)))) :
          ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace I x))) := by
  constructor
  · rintro ⟨-, hP, -, K', hK', h⟩
    obtain rfl := hK.unique hK'
    refine ⟨hP, fun q x => ?_⟩
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    have he := hP.aeval_realEvenOfTwoForm_eq (K x) (e x)
      (Module.finBasis ℝ (TangentSpace I x)) (s x) (s x)
    rw [← he, h q x _ (Module.finBasis ℝ (TangentSpace I x)) (s x)]
    simp only [Module.Basis.realEvenOfTwoForm]
  · rintro ⟨hP, h⟩
    refine ⟨inferInstance, hP, fun x => ⟨s x⟩, K, hK, fun q x d e' s' => ?_⟩
    have he := hP.aeval_realEvenOfTwoForm_eq (K x) (e x) e' (s x) s'
    rw [h q x, ← he]
    simp only [Module.Basis.realEvenOfTwoForm]

end General

section Product

open Bundle.Trivial ComplexVectorBundle.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The curvature tensors of the real connections `d + A`.**  For a smooth `A`, a two-form `K`
with values in the endomorphisms of `F` is the curvature tensor of `d + A` exactly when
`K = dA + A ∧ A`. -/
theorem isRealCurvatureTensor_connectionOfForm_iff {A : E → E →L[ℝ] F →L[ℝ] F}
    (hAs : ContDiff ℝ ∞ A)
    (K : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] (Trivial E F x →L[ℝ] Trivial E F x)) :
    (connectionOfForm A).IsRealCurvatureTensor K ↔
      ∀ (x v w : E) (z : F), K x ![v, w] z =
        fderiv ℝ (fun y => A y w z) x v - fderiv ℝ (fun y => A y v z) x w
          + A x v (A x w z) - A x w (A x v z) := by
  have hAd : ∀ x, DifferentiableAt ℝ A x := fun x =>
    (hAs.differentiable (by simp)).differentiableAt
  constructor
  · intro h x v w z
    have h1 := (h ⊤ (fun _ => v) (fun _ => w) (fun _ => z)
      (contMDiff_vectorField_iff.2 contDiff_const).contMDiffOn
      (contMDiff_vectorField_iff.2 contDiff_const).contMDiffOn
      (contMDiff_section_iff.2 contDiff_const).contMDiffOn).2 x trivial
    rw [h1]
    exact connectionOfForm_curvature (X := fun _ => v) (Y := fun _ => w)
      (σ := fun _ => z) (hAd x) (differentiableAt_const _) (differentiableAt_const _)
      contDiffAt_const
  · intro h U X Y s hX hY hs
    have hX' := contMDiffOn_vectorField_iff_forall_contDiffAt.1 hX
    have hY' := contMDiffOn_vectorField_iff_forall_contDiffAt.1 hY
    have hs' := contMDiffOn_section_iff_forall_contDiffAt.1 hs
    refine ⟨?_, fun x hx => ?_⟩
    · rw [contMDiffOn_section_iff_forall_contDiffAt]
      intro x hx
      have h2 := contDiffAt_connectionOfForm_commutator hAs (hX' x hx) (hY' x hx) (hs' x hx)
      have he : (fun x => (K x ![X x, Y x] (s x) : F)) = _ :=
        funext fun x => h x (X x) (Y x) (s x)
      exact he ▸ h2
    · rw [h x (X x) (Y x) (s x)]
      exact (connectionOfForm_curvature (hAd x)
        ((hX' x hx).differentiableAt (by simp))
        ((hY' x hx).differentiableAt (by simp))
        ((hs' x hx).of_le (WithTop.coe_le_coe.2 le_top))).symm

set_option maxHeartbeats 1400000 in
-- unifying `TangentSpace 𝓘(ℝ, E) x` with `E` inside the exterior algebras is slow
/-- **The form of `d + A` in fixed bases.**  With `K` the curvature of `d + A`, read as a map on
the normed space, the Chern-Weil form is the value of the polynomial at the matrices of `K` in a
basis of the space and a basis of the fibre. -/
theorem isRealChernWeilForm_connectionOfForm_iff [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] F →L[ℝ] F} (hAs : ContDiff ℝ ∞ A)
    {K : E → E [⋀^Fin 2]→L[ℝ] (F →L[ℝ] F)}
    (hK : (connectionOfForm A).IsRealCurvatureTensor K) {κ ι : Type*} [Fintype κ] [Fintype ι]
    {P : MvPolynomial (ι × ι) ℝ} (e : Module.Basis κ ℝ E) (s : Module.Basis ι ℝ F)
    (η : (q : ℕ) → E → E [⋀^Fin q]→L[ℝ] ℝ) :
    (connectionOfForm A).IsRealChernWeilForm P η ↔ Matrix.IsInvariantPolynomial P ∧ ∀ q x,
      (η q x).toAlternatingMap = ExteriorAlgebra.formComponent q
        ((MvPolynomial.aeval (fun ij : ι × ι =>
          e.realEvenOfTwoForm fun v w => s.repr (K x ![v, w] (s ij.1)) ij.2) P :
            CliffordAlgebra.even (0 : QuadraticForm ℝ (Module.Dual ℝ E))) :
          ExteriorAlgebra ℝ (Module.Dual ℝ E)) := by
  have := contMDiffCovariantDerivative_connectionOfForm (n := ∞) hAs
  exact hK.isRealChernWeilForm_iff (P := P) (η := η) (fun _ => e) fun _ => s

end Product

end CovariantDerivative
