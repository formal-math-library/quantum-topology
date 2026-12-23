/-
Connection matrices and curvature matrices: existence, uniqueness, smoothness, and the identity
`K(s_i) = Σ_j Ω_ij ⊗ s_j`.
-/
import Canon.Geometry.Manifold.VectorBundle.CurvatureMatrix
import Canon.Geometry.Manifold.VectorBundle.CurvatureTensor
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.VectorBundle.ComplexSMul
import Canon.Lemmas.Manifold.VectorBundle.ConnectionOfForm
import Canon.Lemmas.Manifold.VectorBundle.FrameCoefficients
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Connection matrices and curvature matrices

Let `∇` be a connection on a smooth complex vector bundle and `s_1, …, s_n` sections which are
smooth on an open set `U` and form a basis of the fibre at every point of `U`
(`ComplexVectorBundle.Connection.IsCurvatureMatrix`).

* `ComplexVectorBundle.Connection.exists_isCurvatureMatrix`: the connection matrix `ω` and the
  curvature matrix `Ω = dω - ω ∧ ω` exist.
* `ComplexVectorBundle.Connection.IsCurvatureMatrix.connectionMatrix_eq`, `.curvatureMatrix_eq`:
  they are determined on `U`.
* `ComplexVectorBundle.Connection.IsCurvatureMatrix.card_eq_finrank`: `n` is the fibre
  dimension.
* `ComplexVectorBundle.Connection.IsCurvatureMatrix.contDiffOn`: over a finite-dimensional
  vector space the one-forms `ω_ij` are smooth on `U`.
* `ComplexVectorBundle.Connection.IsCurvatureMatrix.extDerivOneForm_apply`: over a
  finite-dimensional vector space, `(∇(∇ s_i))(v, w) = Σ_j Ω_ij(v, w) s_j` on `U`, and
  `ComplexVectorBundle.Connection.IsCurvatureTensor.apply_eq_sum`: a curvature tensor `K` of `∇`
  satisfies `K(v, w) s_i = Σ_j Ω_ij(v, w) s_j` on `U`.
-/

open Bundle
open scoped Manifold Topology

noncomputable section

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- A covariant derivative is additive over finite sums of sections which are differentiable at
the point. -/
theorem CovariantDerivative.sum_apply (cov : CovariantDerivative I F V) {ι : Type*}
    (t : Finset ι) {σ : ι → (x : M) → V x} {x : M} (hσ : ∀ j ∈ t, MDiffAt (T% (σ j)) x) :
    cov (∑ j ∈ t, σ j) x = ∑ j ∈ t, cov (σ j) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cov.zero]
  | insert a t ha ih =>
    have h1 : MDiffAt (T% (∑ j ∈ t, σ j)) x := by
      have h2 := MDifferentiableAt.sum_section (s := t) (t := σ)
        (fun j hj => hσ j (Finset.mem_insert_of_mem hj))
      have h3 : (∑ j ∈ t, σ j) = fun y => ∑ j ∈ t, σ j y := by
        funext y
        simp
      rw [h3]
      exact h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      cov.isCovariantDerivativeOnUniv.add (hσ a (Finset.mem_insert_self a t)) h1,
      ih fun j hj => hσ j (Finset.mem_insert_of_mem hj)]

end Sum

namespace ComplexVectorBundle.Connection

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle (⊤ : ℕ∞) F V I]
  {ι : Type*} [Fintype ι] {cov : ComplexVectorBundle.Connection I F V}
  {U : TopologicalSpace.Opens M} {s : ι → (x : M) → V x}
  {ω ω' : Matrix ι ι ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ)}
  {Ω Ω' : Matrix ι ι ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)}

/-- The number of sections in a local basis is the fibre dimension of the bundle. -/
theorem IsCurvatureMatrix.card_eq_finrank (h : cov.IsCurvatureMatrix U s ω Ω) {x : M}
    (hx : x ∈ U) : Fintype.card ι = Module.finrank ℂ F := by
  have hb := h.2.1 x hx
  have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hb.1 hb.2.ge)
  have h2 := ((trivializationAt F V x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt F V x)).toLinearEquiv.finrank_eq
  rw [← h1, h2]

/-- The entries of the connection matrix are the coordinates of the covariant derivatives of
the sections in the basis which the sections form. -/
theorem IsCurvatureMatrix.apply_eq_repr (h : cov.IsCurvatureMatrix U s ω Ω) {x : M}
    (hx : x ∈ U) (i j : ι) (v : TangentSpace I x) :
    ω i j x ![v] = (Module.Basis.mk (h.2.1 x hx).1 (h.2.1 x hx).2.ge).repr
      (cov.toCovariantDerivative (s i) x v) j := by
  rw [h.2.2.1 i x hx v]
  have h1 : ∑ j, ω i j x ![v] • s j x =
      ∑ j, ω i j x ![v] • (Module.Basis.mk (h.2.1 x hx).1 (h.2.1 x hx).2.ge) j := by
    simp [Module.Basis.mk_apply]
  rw [h1, Module.Basis.repr_sum_self]

/-- **The connection matrix is determined on `U`.** -/
theorem IsCurvatureMatrix.connectionMatrix_eq (h : cov.IsCurvatureMatrix U s ω Ω)
    (h' : cov.IsCurvatureMatrix U s ω' Ω') {x : M} (hx : x ∈ U) (i j : ι) :
    ω i j x = ω' i j x := by
  refine ContinuousAlternatingMap.ext fun m => ?_
  have hm : m = ![m 0] := by
    funext k
    fin_cases k
    rfl
  rw [hm, h.apply_eq_repr hx, h'.apply_eq_repr hx]

/-- The curvature matrix is determined on `U` by the connection matrix on `U`. -/
theorem IsCurvatureMatrix.eq_of_eqOn (h : cov.IsCurvatureMatrix U s ω Ω)
    (h' : cov.IsCurvatureMatrix U s ω' Ω') (hω : ∀ i j, ∀ x ∈ U, ω i j x = ω' i j x) {x : M}
    (hx : x ∈ U) (i j : ι) : Ω i j x = Ω' i j x := by
  rw [h.2.2.2 i j x hx, h'.2.2.2 i j x hx,
    Manifold.extDeriv_congr_of_eqOn U.isOpen (hω i j) hx]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Manifold.wedgeOne_congr _ (hω i a x hx) (hω a j x hx)

/-- **The curvature matrix is determined on `U`.** -/
theorem IsCurvatureMatrix.curvatureMatrix_eq (h : cov.IsCurvatureMatrix U s ω Ω)
    (h' : cov.IsCurvatureMatrix U s ω' Ω') {x : M} (hx : x ∈ U) (i j : ι) :
    Ω i j x = Ω' i j x :=
  h.eq_of_eqOn h' (fun i j _ hy => h.connectionMatrix_eq h' hy i j) hx i j

/-- Matrices of forms which agree on `U` with the connection matrix and the curvature matrix
are a connection matrix and a curvature matrix. -/
theorem IsCurvatureMatrix.congr (h : cov.IsCurvatureMatrix U s ω Ω)
    (hω : ∀ i j, ∀ x ∈ U, ω' i j x = ω i j x) (hΩ : ∀ i j, ∀ x ∈ U, Ω' i j x = Ω i j x) :
    cov.IsCurvatureMatrix U s ω' Ω' := by
  refine ⟨h.1, h.2.1, fun i x hx v => ?_, fun i j x hx => ?_⟩
  · rw [h.2.2.1 i x hx v]
    simp only [hω i _ x hx]
  · rw [hΩ i j x hx, h.2.2.2 i j x hx, Manifold.extDeriv_congr_of_eqOn U.isOpen (hω i j) hx]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Manifold.wedgeOne_congr _ (hω i a x hx).symm (hω a j x hx).symm

/-- The connection matrix and the curvature matrix over `U` depend only on the values of the
sections on `U`. -/
theorem IsCurvatureMatrix.congr_section (h : cov.IsCurvatureMatrix U s ω Ω)
    {s' : ι → (x : M) → V x} (hs : ∀ i, ∀ x ∈ U, s' i x = s i x) :
    cov.IsCurvatureMatrix U s' ω Ω := by
  refine ⟨fun i => ?_, fun x hx => ?_, fun i x hx v => ?_, h.2.2.2⟩
  · exact (h.1 i).congr fun x hx => by rw [hs i x hx]
  · have h1 : (fun i => s' i x) = fun i => s i x := funext fun i => hs i x hx
    rw [h1]
    exact h.2.1 x hx
  · have hev : ∀ᶠ y in 𝓝 x, s' i y = s i y := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy using hs i y hy
    have hd : MDiffAt (T% (s i)) x :=
      ((h.1 i).contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have hd' : MDiffAt (T% (s' i)) x := hd.congr_of_eventuallyEq (by
      filter_upwards [hev] with y hy
      rw [hy])
    rw [cov.toCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd' hd
      Filter.univ_mem hev, h.2.2.1 i x hx v]
    simp only [hs _ x hx]

omit [IsManifold I (⊤ : ℕ∞) M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle (⊤ : ℕ∞) F V I] in
/-- The coordinates in a basis of a fibre of a complex vector bundle are continuous real linear
forms on the fibre. -/
theorem exists_coord_continuousLinearMap [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] {x : M}
    (b : Module.Basis ι ℂ (V x)) :
    ∃ ℓ : ι → V x →L[ℝ] ℂ, ∀ j v, ℓ j v = b.repr v j := by
  let ε := (trivializationAt F V x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt F V x)
  let b' : Module.Basis ι ℂ F := b.map ε.toLinearEquiv
  have : FiniteDimensional ℂ F := Module.Finite.of_basis b'
  refine ⟨fun j => ((LinearMap.toContinuousLinearMap (b'.coord j)).restrictScalars ℝ).comp
    ((ε : V x →L[ℂ] F).restrictScalars ℝ), fun j v => ?_⟩
  simp [b']

/-- **Existence of the connection matrix and of the curvature matrix.**  Sections which are
smooth on an open set `U` and form a basis of the fibre at every point of `U` have a connection
matrix and a curvature matrix on `U`. -/
theorem exists_isCurvatureMatrix (cov : ComplexVectorBundle.Connection I F V)
    (U : TopologicalSpace.Opens M) {s : ι → (x : M) → V x}
    (hs : ∀ i, CMDiff[(U : Set M)] (⊤ : ℕ∞) (T% (s i)))
    (hb : ∀ x ∈ U, LinearIndependent ℂ (fun i => s i x) ∧
      Submodule.span ℂ (Set.range fun i => s i x) = ⊤) :
    ∃ ω Ω, cov.IsCurvatureMatrix U s ω Ω := by
  classical
  have key : ∀ x, ∀ hx : x ∈ U, ∃ ℓ : ι → V x →L[ℝ] ℂ,
      ∀ j v, ℓ j v = (Module.Basis.mk (hb x hx).1 (hb x hx).2.ge).repr v j := fun x hx =>
    exists_coord_continuousLinearMap (F := F) _
  choose ℓ hℓ using key
  let ω : Matrix ι ι ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) := fun i j x =>
    if hx : x ∈ U then
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
        ((ℓ x hx j).comp (cov.toCovariantDerivative (s i) x))
    else 0
  refine ⟨ω, fun i j x => Manifold.extDeriv I (ω i j) x
    - ∑ a, Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℂ) (ω i a) (ω a j) x,
    hs, hb, fun i x hx v => ?_, fun _ _ _ _ => rfl⟩
  have h1 : ∀ j, ω i j x ![v] = (Module.Basis.mk (hb x hx).1 (hb x hx).2.ge).repr
      (cov.toCovariantDerivative (s i) x v) j := by
    intro j
    simp only [ω, dif_pos hx]
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    exact hℓ x hx j _
  simp only [h1]
  have h2 := (Module.Basis.mk (hb x hx).1 (hb x hx).2.ge).sum_repr
    (cov.toCovariantDerivative (s i) x v)
  simp only [Module.Basis.mk_apply] at h2
  exact h2.symm

/-- **`∇(∇ σ)` is local in `σ`.**  If a section `σ` agrees near `x` with a smooth section `σ'`,
then `(∇(∇ σ))(X, Y) = (∇(∇ σ'))(X, Y)` at `x`, for smooth vector fields `X` and `Y`. -/
theorem extDerivOneForm_congr_of_eventuallyEq (cov : ComplexVectorBundle.Connection I F V)
    {σ σ' : (x : M) → V x} {x : M} (hσ' : CMDiff (⊤ : ℕ∞) (T% σ'))
    (hev : ∀ᶠ y in 𝓝 x, σ y = σ' y) {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff (⊤ : ℕ∞) (T% X)) (hY : CMDiff (⊤ : ℕ∞) (T% Y)) :
    cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative σ) X Y x =
      cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative σ') X Y x := by
  have hd' : ∀ y, MDiffAt (T% σ') y := fun y => (hσ' y).mdifferentiableAt (by simp)
  have hcov : ∀ᶠ y in 𝓝 x, cov.toCovariantDerivative σ y = cov.toCovariantDerivative σ' y := by
    filter_upwards [hev.eventually_nhds] with y hy
    have hd : MDiffAt (T% σ) y := (hd' y).congr_of_eventuallyEq (by
      filter_upwards [hy] with z hz
      rw [hz])
    exact cov.toCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd (hd' y)
      Filter.univ_mem hy
  have hsm : ∀ {Z : (x : M) → TangentSpace I x}, CMDiff (⊤ : ℕ∞) (T% Z) →
      cov.toCovariantDerivative (fun y => cov.toCovariantDerivative σ y (Z y)) x =
        cov.toCovariantDerivative (fun y => cov.toCovariantDerivative σ' y (Z y)) x := by
    intro Z hZ
    have h1 : CMDiff (⊤ : ℕ∞) (T% (fun y => cov.toCovariantDerivative σ' y (Z y))) :=
      (contMDiffOn_univ.1 (cov.contMDiff.contMDiff.contMDiff (σ := σ')
        hσ'.contMDiffOn)).clm_bundle_apply hZ
    have h2 : ∀ᶠ y in 𝓝 x, cov.toCovariantDerivative σ y (Z y) =
        cov.toCovariantDerivative σ' y (Z y) := by
      filter_upwards [hcov] with y hy
      rw [hy]
    have h3 : MDiffAt (T% (fun y => cov.toCovariantDerivative σ' y (Z y))) x :=
      (h1 x).mdifferentiableAt (by simp)
    have h4 : MDiffAt (T% (fun y => cov.toCovariantDerivative σ y (Z y))) x :=
      h3.congr_of_eventuallyEq (by
        filter_upwards [h2] with y hy
        rw [hy])
    exact cov.toCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq h4 h3
      Filter.univ_mem h2
  unfold CovariantDerivative.extDerivOneForm
  rw [hsm hX, hsm hY, hcov.self_of_nhds]

end General

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle (⊤ : ℕ∞) F V 𝓘(ℝ, E)]
  {ι : Type*} [Fintype ι] {cov : ComplexVectorBundle.Connection 𝓘(ℝ, E) F V}
  {U : TopologicalSpace.Opens E} {s : ι → (x : E) → V x}
  {ω : Matrix ι ι ((x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ)}
  {Ω : Matrix ι ι ((x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ)}

/-- Over a vector space, the covariant derivative along a constant vector field of a section
which is smooth on an open set is smooth at the points of this set. -/
theorem contMDiffAt_apply_const (cov : ComplexVectorBundle.Connection 𝓘(ℝ, E) F V)
    {U : Set E} (hU : IsOpen U) {σ : (x : E) → V x}
    (hσ : CMDiff[U] (⊤ : ℕ∞) (T% σ)) {x : E} (hx : x ∈ U) (u : E) :
    CMDiffAt (⊤ : ℕ∞) (T% (fun y => cov.toCovariantDerivative σ y u)) x := by
  obtain ⟨σ', hσ', hev⟩ :=
    FiberBundle.exists_contMDiff_section_eventuallyEq 𝓘(ℝ, E) F hU hσ hx
  let X : (y : E) → TangentSpace 𝓘(ℝ, E) y := fun _ => u
  have hX : CMDiff (⊤ : ℕ∞) (T% X) := Bundle.Trivial.contMDiff_vectorField_iff.2 contDiff_const
  have hsm : CMDiff (⊤ : ℕ∞) (T% (fun y => cov.toCovariantDerivative σ' y (X y))) :=
    (contMDiffOn_univ.1 (cov.contMDiff.contMDiff.contMDiff (σ := σ')
      hσ'.contMDiffOn)).clm_bundle_apply hX
  have hev2 : ∀ᶠ y in 𝓝 x, cov.toCovariantDerivative σ' y u = cov.toCovariantDerivative σ y u := by
    filter_upwards [hev.eventually_nhds, hU.mem_nhds hx] with y hy hyU
    have h1 := cov.toCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hσ' y).mdifferentiableAt (by simp))
      (((hσ y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp))
      Filter.univ_mem hy
    rw [h1]
  refine (hsm x).congr_of_eventuallyEq ?_
  filter_upwards [hev2] with y hy
  rw [hy]

/-- Over a vector space, the entries of a connection matrix, evaluated on a vector, are smooth
functions on `U`. -/
theorem IsCurvatureMatrix.contDiffAt_apply (h : cov.IsCurvatureMatrix U s ω Ω) {x : E}
    (hx : x ∈ U) (i j : ι) (u : E) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ω i j y ![u]) x := by
  have hU : (U : Set E) ∈ 𝓝 x := U.isOpen.mem_nhds hx
  have h1 := Bundle.contMDiffAt_coeff_of_basis (I := 𝓘(ℝ, E)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
    (s := s) (σ := fun y => cov.toCovariantDerivative (s i) y u)
    (c := fun j y => ω i j y ![u]) (fun k => (h.1 k x hx).contMDiffAt hU)
    (Filter.eventually_of_mem hU h.2.1)
    (contMDiffAt_apply_const cov U.isOpen (h.1 i) hx u)
    (Filter.eventually_of_mem hU fun y hy => h.2.2.1 i y hy u) j
  exact contMDiffAt_iff_contDiffAt.1 h1

/-- **The connection forms are smooth.**  Over a finite-dimensional vector space, the entries
of a connection matrix are smooth one-forms on `U`. -/
theorem IsCurvatureMatrix.contDiffOn (h : cov.IsCurvatureMatrix U s ω Ω) (i j : ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (F := E [⋀^Fin 1]→L[ℝ] ℂ) (ω i j) (U : Set E) := by
  set Λ := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
    with hΛ
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : E => Λ.symm (ω i j y)) (U : Set E) := by
    refine contDiffOn_clm_apply.2 fun u => ?_
    have h2 : ∀ y, (Λ.symm (ω i j y)) u = ω i j y ![u] := by
      intro y
      have h3 : ω i j y = Λ (Λ.symm (ω i j y)) := (Λ.apply_symm_apply _).symm
      conv_rhs => rw [h3]
      rfl
    simp only [h2]
    exact fun y hy => (h.contDiffAt_apply hy i j u).contDiffWithinAt
  have h4 := Λ.contDiff.comp_contDiffOn (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) h1
  refine h4.congr fun y _ => ?_
  exact (Λ.apply_symm_apply _).symm

/-- The second covariant derivative of a section of the basis along two vectors, in terms of
the connection matrix. -/
theorem IsCurvatureMatrix.toCovariantDerivative_apply_apply (h : cov.IsCurvatureMatrix U s ω Ω)
    {x : E} (hx : x ∈ U) (i : ι) (u u' : E) :
    cov.toCovariantDerivative (fun y => cov.toCovariantDerivative (s i) y u) x u' =
      ∑ j, (fderiv ℝ (fun y => ω i j y ![u]) x u' • s j x
        + ω i j x ![u] • ∑ a, ω j a x ![u'] • s a x) := by
  have hU : (U : Set E) ∈ 𝓝 x := U.isOpen.mem_nhds hx
  have hsx : ∀ j, MDiffAt (T% (s j)) x := fun j =>
    ((h.1 j x hx).contMDiffAt hU).mdifferentiableAt (by simp)
  have hf : ∀ j, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => ω i j y ![u]) x := fun j =>
    ((h.contDiffAt_apply hx i j u).differentiableAt (by simp)).mdifferentiableAt
  have hterm : ∀ j ∈ Finset.univ, MDiffAt (T% ((fun y => ω i j y ![u]) • s j)) x :=
    fun j _ => (hf j).complex_smul_section (hsx j)
  have hsum : MDiffAt (T% (∑ j, (fun y => ω i j y ![u]) • s j)) x := by
    have h2 := MDifferentiableAt.sum_section hterm
    have h3 : (∑ j, (fun y => ω i j y ![u]) • s j) =
        fun y => ∑ j, ((fun y => ω i j y ![u]) • s j) y := by
      funext y
      simp
    rw [h3]
    exact h2
  have hev : ∀ᶠ y in 𝓝 x, cov.toCovariantDerivative (s i) y u =
      (∑ j, (fun y => ω i j y ![u]) • s j) y := by
    filter_upwards [hU] with y hy
    rw [h.2.2.1 i y hy u]
    simp
  have hg : MDiffAt (T% (fun y => cov.toCovariantDerivative (s i) y u)) x :=
    (contMDiffAt_apply_const cov U.isOpen (h.1 i) hx u).mdifferentiableAt (by simp)
  have hsplit : ∀ (G : ι → (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x)) (t : TangentSpace 𝓘(ℝ, E) x),
      (∑ j, G j) t = ∑ j, G j t := fun G t => by
    simp
  rw [cov.toCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hg hsum
    Filter.univ_mem hev, cov.toCovariantDerivative.sum_apply _ hterm]
  refine (hsplit _ u').trans (Finset.sum_congr rfl fun j _ => ?_)
  have hl := cov.leibniz_complex (hsx j) (hf j)
  change cov.toCovariantDerivative ((fun y => ω i j y ![u]) • s j) x = _ at hl
  have hl2 : ∀ t : TangentSpace 𝓘(ℝ, E) x,
      cov.toCovariantDerivative ((fun y => ω i j y ![u]) • s j) x t =
        ω i j x ![u] • cov.toCovariantDerivative (s j) x t
          + mvfderiv 𝓘(ℝ, E) (fun y => ω i j y ![u]) x t • s j x := fun t => by
    rw [hl]
    rfl
  refine (hl2 u').trans ?_
  rw [h.2.2.1 j x hx u', Bundle.Trivial.mvfderiv_eq_fderiv, add_comm]
  rfl

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
/-- The algebra behind the formula `Ω = dω - ω ∧ ω`. -/
theorem sum_smul_sub_sum_smul_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A B c c' : ι → ℂ) (d d' : ι → ι → ℂ) (S : ι → W) :
    (∑ j, (A j • S j + c j • ∑ a, d j a • S a)) - ∑ j, (B j • S j + c' j • ∑ a, d' j a • S a) =
      ∑ j, (A j - B j - ∑ a, (c' a * d' a j - c a * d a j)) • S j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_add_distrib, sub_smul, Finset.sum_smul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j a => (c j * d j a) • S a),
    Finset.sum_comm (f := fun j a => (c' j * d' j a) • S a)]
  abel

/-- The entries of a curvature matrix on two vectors, in terms of the connection matrix. -/
theorem IsCurvatureMatrix.apply_eq_fderiv_sub (h : cov.IsCurvatureMatrix U s ω Ω) {x : E}
    (hx : x ∈ U) (i j : ι) (v w : E) :
    Ω i j x ![v, w] =
      fderiv ℝ (fun y => ω i j y ![w]) x v - fderiv ℝ (fun y => ω i j y ![v]) x w
        - ∑ a, (ω i a x ![v] * ω a j x ![w] - ω i a x ![w] * ω a j x ![v]) := by
  have hd : DifferentiableAt ℝ (F := E [⋀^Fin 1]→L[ℝ] ℂ) (ω i j) x :=
    ((h.contDiffOn i j).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hsplit : ∀ (A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ)
      (B : ι → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℂ) (m : Fin 2 → TangentSpace 𝓘(ℝ, E) x),
      (A - ∑ a, B a) m = A m - ∑ a, B a m := fun A B m => by
    simp [ContinuousAlternatingMap.sum_apply]
  rw [h.2.2.2 i j x hx]
  refine (hsplit _ _ ![v, w]).trans ?_
  refine congrArg₂ (· - ·) (Manifold.extDeriv_oneForm_apply hd v w)
    (Finset.sum_congr rfl fun a _ => ?_)
  exact Manifold.wedgeOne_apply_one _ _ _ x v w

/-- **The curvature matrix describes `∇ ∘ ∇` on the basis.**  Over a finite-dimensional vector
space, for the sections `s_i` of a local basis with curvature matrix `Ω` and vectors `v`, `w`,
`(∇(∇ s_i))(v, w) = Σ_j Ω_ij(v, w) s_j` on `U`, where the vectors are extended to constant
vector fields. -/
theorem IsCurvatureMatrix.extDerivOneForm_apply (h : cov.IsCurvatureMatrix U s ω Ω) {x : E}
    (hx : x ∈ U) (i : ι) (v w : E) :
    cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative (s i))
      (fun _ => v) (fun _ => w) x = ∑ j, Ω i j x ![v, w] • s j x := by
  have hbr : VectorField.mlieBracket 𝓘(ℝ, E) (fun _ : E => v) (fun _ : E => w) x = 0 :=
    (Bundle.Trivial.mlieBracket_eq (fun _ : E => v) (fun _ : E => w) x).trans
      (by rw [fderiv_fun_const, fderiv_fun_const]; exact sub_self _)
  have h0 : cov.toCovariantDerivative (s i) x
      (VectorField.mlieBracket 𝓘(ℝ, E) (fun _ : E => v) (fun _ : E => w) x) = 0 := by
    rw [hbr, map_zero]
  unfold CovariantDerivative.extDerivOneForm
  rw [h0, sub_zero]
  refine ((congrArg₂ (· - ·) (h.toCovariantDerivative_apply_apply hx i w v)
    (h.toCovariantDerivative_apply_apply hx i v w)).trans
    (sum_smul_sub_sum_smul_eq _ _ _ _ _ _ _)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.apply_eq_fderiv_sub hx i j v w]

/-- **The curvature matrix describes the curvature tensor.**  Over a finite-dimensional vector
space, if `K` is the curvature tensor of the connection and `Ω` the curvature matrix relative to
a local basis `s_1, …, s_n` over `U`, then `K(v, w) s_i = Σ_j Ω_ij(v, w) s_j` on `U`. -/
theorem IsCurvatureTensor.apply_eq_sum
    {K : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)}
    (hK : cov.IsCurvatureTensor K) (h : cov.IsCurvatureMatrix U s ω Ω) {x : E} (hx : x ∈ U)
    (i : ι) (v w : E) : K x ![v, w] (s i x) = ∑ j, Ω i j x ![v, w] • s j x := by
  obtain ⟨σ', hσ', hev⟩ :=
    FiberBundle.exists_contMDiff_section_eventuallyEq 𝓘(ℝ, E) F U.isOpen (h.1 i) hx
  let X : (y : E) → TangentSpace 𝓘(ℝ, E) y := fun _ => v
  let Y : (y : E) → TangentSpace 𝓘(ℝ, E) y := fun _ => w
  have hX : CMDiff (⊤ : ℕ∞) (T% X) := Bundle.Trivial.contMDiff_vectorField_iff.2 contDiff_const
  have hY : CMDiff (⊤ : ℕ∞) (T% Y) := Bundle.Trivial.contMDiff_vectorField_iff.2 contDiff_const
  have h1 := (hK ⊤ X Y σ' hX.contMDiffOn hY.contMDiffOn hσ'.contMDiffOn).2 x trivial
  rw [hev.self_of_nhds] at h1
  refine h1.trans (Eq.trans ?_ (h.extDerivOneForm_apply hx i v w))
  exact (extDerivOneForm_congr_of_eventuallyEq cov hσ'
    (hev.mono fun y hy => hy.symm) hX hY).symm

end Space

end ComplexVectorBundle.Connection
