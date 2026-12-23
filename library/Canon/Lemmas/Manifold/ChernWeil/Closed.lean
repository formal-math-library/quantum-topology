/-
The Chern-Weil forms of a connection are closed.
-/
import Canon.Lemmas.Manifold.ChernWeil.CurvatureTensor
import Canon.Manifold.DifferentialForm

/-!
# The forms of an invariant polynomial in the curvature are closed

Let `K` be the curvature tensor of a smooth connection and `P` an invariant polynomial.  In a chart
and a frame the form `P(K)` is the polynomial in the curvature of a matrix of one-forms.

* `ChernWeil.repr_apply_frameSection`: the curvature tensor in a chart and a frame.
* `ChernWeil.isSmoothForm_and_extDeriv_eq_zero`: the components of `P(K)` are smooth and closed.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

/-- The values of a two-form on two vectors, as a bilinear map. -/
def bilinearForm {𝕂 T A : Type*} [Field 𝕂] [Algebra ℝ 𝕂] [AddCommGroup T] [Module ℝ T]
    [TopologicalSpace T] [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    (K : T [⋀^Fin 2]→L[ℝ] A) (f : A →ₗ[ℝ] 𝕂) : T →ₗ[ℝ] T →ₗ[ℝ] 𝕂 :=
  have hu : ∀ v w z : T, Function.update ![v, w] 1 z = ![v, z] := fun v w z => by
    ext i
    fin_cases i <;> rfl
  LinearMap.mk₂ ℝ (fun v w => f (K ![v, w]))
    (fun v v' w => by rw [← map_add]; exact congrArg f (K.vecCons_add ![w] v v'))
    (fun r v w => by rw [← map_smul]; exact congrArg f (K.vecCons_smul ![w] r v))
    (fun v w w' => by
      rw [← map_add]
      exact congrArg f (by simpa only [hu] using K.map_update_add ![v, w] 1 w w'))
    (fun r v w => by
      rw [← map_smul]
      exact congrArg f (by simpa only [hu] using K.map_update_smul ![v, w] 1 r w))

/-- The value on vectors of the form `P (K)`, for a two-form `K` on `T` with values in the
endomorphisms of `A`: the polynomial is evaluated at the entries of the matrix of `K` in a basis `s`
of `A`, each being the sum of `½ K_ij (e_p, e_q) e^p e^q` for a basis `e` of `T`. -/
def chernWeilValue {𝕂 T A ι κ : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [AddCommGroup A] [Module 𝕂 A] [Module ℝ A]
    [IsScalarTower ℝ 𝕂 A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul ℝ A]
    [ContinuousConstSMul 𝕂 A] [Fintype ι] [Fintype κ] (P : MvPolynomial (ι × ι) 𝕂)
    (e : Basis κ ℝ T) (s : Basis ι 𝕂 A) (K : T [⋀^Fin 2]→L[ℝ] (A →L[𝕂] A)) {q : ℕ}
    (v : Fin q → T) : 𝕂 :=
  polynomialValue P (fun ij => twoFormElement e fun v w =>
    2⁻¹ * s.repr (K ![v, w] (s ij.1)) ij.2) v

section Local

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂] [FiniteDimensional ℝ 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {P : MvPolynomial (ι × ι) 𝕂} {r : ℕ}
  {η : (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] 𝕂}

/-- A form is smooth and closed if near each point, in a chart, it is an invariant polynomial in the
curvature of a smooth matrix of one-forms. -/
theorem isSmoothForm_and_extDeriv_eq_zero_of_local (hP : Matrix.IsInvariantPolynomial P)
    (h : ∀ x₀ : M, ∀ y ∈ (extChartAt I x₀).target, ∃ (N : Set E) (θ : ι → ι → E → E →L[ℝ] 𝕂),
      IsOpen N ∧ y ∈ N ∧ (∀ i j, ContDiffOn ℝ ∞ (θ i j) N) ∧
        ∀ z ∈ N, ∀ v, Manifold.formInChartB I x₀ η z v = polynomialValue P
          (fun ij => twoFormElement (finBasis ℝ E) (curvatureEntry θ ij z)) v) :
    Manifold.IsSmoothForm I η ∧ Manifold.extDeriv I η = 0 := by
  refine ⟨fun x₀ y hy => ?_, funext fun x => ?_⟩
  · obtain ⟨N, θ, hN, hyN, hθ, h⟩ := h x₀ y hy
    exact ((contDiffOn_of_eq_polynomialValue hN hθ (finBasis ℝ E) h).contDiffAt
      (hN.mem_nhds hyN)).contDiffWithinAt
  · obtain ⟨N, θ, hN, hyN, hθ, h⟩ := h x _ (mem_extChartAt_target x)
    have h1 := extDeriv_eq_zero_of_eq_polynomialValue hP hN hθ (finBasis ℝ E) h hyN
    rw [← extDerivWithin_univ, ← I.range_eq_univ] at h1
    exact h1

end Local

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕂 F] [IsScalarTower ℝ 𝕂 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕂 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕂 F V]
  [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul 𝕂 (V x)] [∀ x, IsScalarTower ℝ 𝕂 (V x)]
  {cov : CovariantDerivative I F V}
  {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[𝕂] V x)} {ι : Type*} [Fintype ι]
  {P : MvPolynomial (ι × ι) 𝕂} [I.Boundaryless] [FiniteDimensional ℝ 𝕂]

omit [∀ (x : M), ContinuousSMul 𝕂 (V x)] in
/-- The curvature tensor on a frame, in a chart. -/
theorem repr_apply_frameSection (hL : HasLeibniz 𝕂 cov)
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hK : IsCurvature cov K)
    (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (b : Basis ι 𝕂 F) {x₀ q : M}
    (hs : q ∈ (extChartAt I x₀).source) (hq : q ∈ t.baseSet) (i j : ι) (v w : E) :
    (frameBasis t b hq).repr (K q ![chartField I x₀ v q, chartField I x₀ w q]
        (frameBasis t b hq i)) j =
      curvatureEntry (connectionMatrix cov t b x₀) (i, j) (extChartAt I x₀ q) v w -
        curvatureEntry (connectionMatrix cov t b x₀) (i, j) (extChartAt I x₀ q) w v := by
  let U : TopologicalSpace.Opens M :=
    ⟨(extChartAt I x₀).source ∩ t.baseSet, (isOpen_extChartAt_source x₀).inter t.open_baseSet⟩
  have h := hK U (chartField I x₀ v) (chartField I x₀ w) (frameSection t b i)
    ((contMDiffOn_chartField x₀ v).mono inter_subset_left)
    ((contMDiffOn_chartField x₀ w).mono inter_subset_left)
    ((contMDiffOn_frameSection t b i).mono inter_subset_right) q ⟨hs, hq⟩
  rw [frameBasis_apply, h, extDerivOneForm_frameSection t b hL hc hs hq]
  simp only [← frameBasis_apply t b hq, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- An entry of the matrix of an endomorphism, as a linear map. -/
def entryMap {A : Type*} [AddCommGroup A] [Module 𝕂 A] [Module ℝ A] [IsScalarTower ℝ 𝕂 A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul ℝ A]
    [ContinuousConstSMul 𝕂 A] (s : Basis ι 𝕂 A) (i j : ι) : (A →L[𝕂] A) →ₗ[ℝ] 𝕂 :=
  (s.coord j ∘ₗ LinearMap.applyₗ (s i) ∘ₗ ContinuousLinearMap.coeLM 𝕂).restrictScalars ℝ

/-- **The Chern-Weil forms are smooth and closed.** -/
theorem isSmoothForm_and_extDeriv_eq_zero {r : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] 𝕂}
    (hL : HasLeibniz 𝕂 cov) (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hK : IsCurvature cov K)
    (hP : Matrix.IsInvariantPolynomial P)
    (hη : ∀ x, ∃ (e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (s : Basis ι 𝕂 (V x)),
      ∀ v, η x v = chernWeilValue P e s (K x) v) :
    Manifold.IsSmoothForm I η ∧ Manifold.extDeriv I η = 0 := by
  refine isSmoothForm_and_extDeriv_eq_zero_of_local hP fun x₀ y hy => ?_
  let q := (extChartAt I x₀).symm y
  let t := trivializationAt F V q
  have hq : q ∈ t.baseSet := mem_baseSet_trivializationAt F V q
  obtain ⟨-, s₀, -⟩ := hη q
  let b : Basis ι 𝕂 F := s₀.map (t.linearEquivAt 𝕂 q hq)
  refine ⟨frameDomain t x₀ I, connectionMatrix cov t b x₀, isOpen_frameDomain t x₀, ⟨hy, hq⟩,
    contDiffOn_connectionMatrix cov t b x₀ hc, fun z hz v => ?_⟩
  let p := (extChartAt I x₀).symm z
  obtain ⟨e, s, h⟩ := hη p
  have h1 := repr_apply_frameSection hL hc hK t b ((extChartAt I x₀).map_target hz.1) hz.2
  rw [(extChartAt I x₀).right_inv hz.1] at h1
  exact (h _).trans (polynomialValue_endomorphisms hP (tangentCoordChange I x₀ p p).toLinearMap e
    (finBasis ℝ E) s (frameBasis t b hz.2) (B := fun v w => (K p ![v, w]).toLinearMap)
    (β := fun ij => bilinearForm (K p) (entryMap s ij.1 ij.2)) (fun i j v w => rfl)
    (Ω := fun ij => curvatureEntry (connectionMatrix cov t b x₀) ij z) h1 v)

end ChernWeil
