/-
The matrix of a connection in a chart and a trivialisation.
-/
import Canon.Lemmas.Manifold.ChernWeil.ChartField
import Canon.Lemmas.Manifold.ChernWeil.Local
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Canon.Geometry.Manifold.VectorBundle.CurvatureTensor

/-!
# The matrix of a connection

A trivialisation of a vector bundle and a basis of its fibre give a frame.  In this frame, and in a
chart, a connection is a matrix `θ` of one-forms.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [TopologicalSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] (t : Trivialization F (π F V)) (x₀ : M)

/-- The domain of the coordinates given by a chart and a trivialisation. -/
def frameDomain (I : ModelWithCorners ℝ E H) : Set E :=
  (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' t.baseSet

/-- The domain is open if the manifold has no boundary. -/
theorem isOpen_frameDomain {I : ModelWithCorners ℝ E H} [I.Boundaryless] :
    IsOpen (frameDomain t x₀ I) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    t.open_baseSet

end Domain

section Frame

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕂 (V x)] {ι : Type*} (t : Trivialization F (π F V)) (b : Basis ι 𝕂 F)

/-- The sections with constant coordinates in a trivialisation. -/
def frameSection (i : ι) (q : M) : V q := t.symm q (b i)

variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕂 F V]
  [MemTrivializationAtlas t]

/-- The vectors of the frame form a basis. -/
def frameBasis {q : M} (hq : q ∈ t.baseSet) : Basis ι 𝕂 (V q) :=
  b.map (t.linearEquivAt 𝕂 q hq).symm

/-- The basis consists of the values of the sections. -/
theorem frameBasis_apply {q : M} (hq : q ∈ t.baseSet) (i : ι) :
    frameBasis t b hq i = frameSection t b i q := by
  simp [frameBasis, frameSection]

/-- The coordinates in the basis. -/
theorem frameBasis_repr {q : M} (hq : q ∈ t.baseSet) (v : V q) (j : ι) :
    (frameBasis t b hq).repr v j = b.repr (t ⟨q, v⟩).2 j := by
  simp [frameBasis]

end Frame

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕂 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕂 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  {ι : Type*}

omit [∀ x, Module ℝ (V x)] in
/-- The product of a differentiable function and a differentiable section. -/
theorem mdifferentiableAt_smul_section [VectorBundle 𝕂 F V] [IsScalarTower ℝ 𝕂 F] {f : M → 𝕂}
    {σ : (x : M) → V x} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, 𝕂) f x) (hσ : MDiffAt (T% σ) x) :
    MDiffAt (T% (f • σ)) x := by
  rw [mdifferentiableAt_section] at hσ ⊢
  set e := trivializationAt F V x
  have h0 : ContMDiff (𝓘(ℝ, 𝕂).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 1 (fun p : 𝕂 × F => p.1 • p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := 𝕂) (F := F) (n := 1)).contMDiff
  have h1 := (h0.mdifferentiableAt one_ne_zero (x := (f x, (e (σ x)).2))).comp x (hf.prodMk hσ)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)] with y hy
  exact (e.linear 𝕂 hy).2 (f y) (σ y)

section Matrix

variable [VectorBundle ℝ F V]

omit [NormedAlgebra ℝ 𝕂] [∀ x, Module 𝕂 (V x)] in
/-- The sections of the frame are smooth. -/
theorem contMDiffOn_frameSection [ContMDiffVectorBundle ∞ F V I] (t : Trivialization F (π F V))
    [MemTrivializationAtlas t] (b : Basis ι 𝕂 F) (i : ι) :
    CMDiff[t.baseSet] ∞ (T% (frameSection t b i)) := by
  refine t.contMDiffOn_section_baseSet_iff.2 ((contMDiffOn_const (c := b i)).congr fun q hq => ?_)
  exact congrArg Prod.snd (t.apply_mk_symm hq (b i))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] {cov : CovariantDerivative I F V}

/-- A smooth connection takes a section and a field that are smooth near a point to a section that
is smooth there. -/
theorem contMDiffAt_cov_apply [T2Space M]
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {U : Set M} (hU : IsOpen U) {σ : (x : M) → V x} (hσ : CMDiff[U] ∞ (T% σ)) {x : M} (hx : x ∈ U)
    {X : (x : M) → TangentSpace I x} (hX : CMDiffAt ∞ (T% X) x) :
    CMDiffAt ∞ (T% (fun y => cov σ y (X y))) x := by
  obtain ⟨σ', hσ', hev⟩ := FiberBundle.exists_contMDiff_section_eventuallyEq I F hU hσ hx
  have h1 : CMDiffAt ∞ (T% (fun y => cov σ' y (X y))) x :=
    (contMDiffOn_univ.1 (hc.contMDiff.contMDiff (σ := σ') hσ'.contMDiffOn) x).clm_bundle_apply hX
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev.eventually_nhds, hU.mem_nhds hx] with y hy hyU
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq ((hσ' y).mdifferentiableAt (by simp))
    (((hσ y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)) Filter.univ_mem hy]

variable (cov) (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (b : Basis ι 𝕂 F) (x₀ : M)

variable [IsScalarTower ℝ 𝕂 F]

/-- The entries of the matrix of a connection in the frame of a trivialisation, at a point of the
manifold and on vectors with given coordinates in a chart. -/
def connectionForm (i j : ι) (q : M) : E →L[ℝ] 𝕂 :=
  LinearMap.toContinuousLinearMap ((b.coord j).restrictScalars ℝ ∘ₗ t.linearMapAt ℝ q ∘ₗ
    (cov (frameSection t b i) q).toLinearMap ∘ₗ (tangentCoordChange I x₀ q q).toLinearMap)

/-- The entries are the coordinates of the covariant derivatives of the frame. -/
theorem connectionForm_apply [VectorBundle 𝕂 F V] (i j : ι) {q : M} (hq : q ∈ t.baseSet) (v : E) :
    connectionForm cov t b x₀ i j q v =
      (frameBasis t b hq).repr (cov (frameSection t b i) q (chartField I x₀ v q)) j := by
  rw [frameBasis_repr]
  exact congrArg (fun z => b.repr z j) (congrFun (t.coe_linearMapAt_of_mem (R := ℝ) hq) _)

/-- The values of the entries are smooth functions. -/
theorem contMDiffAt_connectionForm_apply [VectorBundle 𝕂 F V] [T2Space M] [Finite ι]
    [FiniteDimensional ℝ 𝕂] [ContMDiffVectorBundle ∞ F V I]
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (i j : ι) {q : M}
    (hs : q ∈ (extChartAt I x₀).source) (hq : q ∈ t.baseSet) (v : E) :
    ContMDiffAt I 𝓘(ℝ, 𝕂) ∞ (fun q => connectionForm cov t b x₀ i j q v) q := by
  have : Module.Finite 𝕂 F := Module.Finite.of_basis b
  have : FiniteDimensional ℝ F := Module.Finite.trans 𝕂 F
  let f : F →L[ℝ] 𝕂 := LinearMap.toContinuousLinearMap ((b.coord j).restrictScalars ℝ)
  have h1 : CMDiffAt ∞ (T% (fun q => cov (frameSection t b i) q (chartField I x₀ v q))) q :=
    contMDiffAt_cov_apply hc t.open_baseSet (contMDiffOn_frameSection t b i) hq
      ((contMDiffOn_chartField x₀ v).contMDiffAt ((isOpen_extChartAt_source x₀).mem_nhds hs))
  refine ((f.contDiff (n := ∞)).contMDiff.contMDiffAt.comp q
    ((t.contMDiffAt_section_iff hq).1 h1)).congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds hq] with y hy
  rw [connectionForm_apply cov t b x₀ i j hy v, frameBasis_repr]
  rfl

/-- The entries of the matrix of a connection, as one-forms in a chart. -/
def connectionMatrix (i j : ι) (y : E) : E →L[ℝ] 𝕂 :=
  connectionForm cov t b x₀ i j ((extChartAt I x₀).symm y)

/-- **The matrix of a smooth connection is smooth.** -/
theorem contDiffOn_connectionMatrix [VectorBundle 𝕂 F V] [T2Space M] [Finite ι]
    [FiniteDimensional ℝ 𝕂] [ContMDiffVectorBundle ∞ F V I]
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (i j : ι) :
    ContDiffOn ℝ ∞ (connectionMatrix cov t b x₀ i j) (frameDomain t x₀ I) :=
  contDiffOn_clm_apply.2 fun v y hy => contMDiffWithinAt_iff_contDiffWithinAt.1
    ((contMDiffAt_connectionForm_apply cov t b x₀ hc i j ((extChartAt I x₀).map_target hy.1) hy.2
      v).comp_contMDiffWithinAt y
        ((contMDiffOn_extChartAt_symm x₀ y hy.1).mono fun z (hz : z ∈ frameDomain t x₀ I) => hz.1))

end Matrix

section Curvature

variable [VectorBundle ℝ F V] [VectorBundle 𝕂 F V] [IsScalarTower ℝ 𝕂 F] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

variable (𝕂) in
/-- The Leibniz rule of a connection for functions with values in `𝕂`. -/
def HasLeibniz (cov : CovariantDerivative I F V) : Prop :=
  ∀ {σ : (x : M) → V x} {f : M → 𝕂} {x : M}, MDiffAt (T% σ) x →
    MDifferentiableAt I 𝓘(ℝ, 𝕂) f x → ∀ v : TangentSpace I x,
      cov (f • σ) x v = f x • cov σ x v + mvfderiv I f x v • σ x

variable {cov : CovariantDerivative I F V}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
/-- A sum of products of differentiable functions and sections is differentiable. -/
theorem mdifferentiableAt_sum_smul_section {J : Type*} (s : Finset J) {σ : J → (x : M) → V x}
    {f : J → M → 𝕂} {x : M} (hσ : ∀ j, MDiffAt (T% (σ j ·)) x)
    (hf : ∀ j, MDifferentiableAt I 𝓘(ℝ, 𝕂) (f j) x) : MDiffAt (T% (∑ j ∈ s, f j • σ j)) x := by
  have h3 : ∑ j ∈ s, f j • σ j = fun x => ∑ j ∈ s, (f j • σ j) x :=
    funext fun x => Finset.sum_apply x s _
  rw [h3]
  exact MDifferentiableAt.sum_section fun j _ => mdifferentiableAt_smul_section (hf j) (hσ j)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The Leibniz rule for a sum of products of functions and sections. -/
theorem HasLeibniz.sum (h : HasLeibniz 𝕂 cov) {J : Type*} (s : Finset J) {σ : J → (x : M) → V x}
    {f : J → M → 𝕂} {x : M} (hσ : ∀ j, MDiffAt (T% (σ j ·)) x)
    (hf : ∀ j, MDifferentiableAt I 𝓘(ℝ, 𝕂) (f j) x) (v : TangentSpace I x) :
    cov (∑ j ∈ s, f j • σ j) x v =
      ∑ j ∈ s, (f j x • cov (σ j) x v + mvfderiv I (f j) x v • σ j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih, ← h (hσ j) (hf j),
      cov.isCovariantDerivativeOnUniv.add (mdifferentiableAt_smul_section (hf j) (hσ j))
        (mdifferentiableAt_sum_smul_section s hσ hf)]
    rfl

variable [T2Space M] [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ 𝕂] [Fintype ι]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (b : Basis ι 𝕂 F) {x₀ q : M}

omit [T2Space M] [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ 𝕂] in
/-- The covariant derivatives of the frame. -/
theorem cov_frameSection (hq : q ∈ t.baseSet) (i : ι) (v : E) :
    cov (frameSection t b i) q (chartField I x₀ v q) =
      ∑ j, connectionForm cov t b x₀ i j q v • frameSection t b j q := by
  simp only [connectionForm_apply cov t b x₀ i _ hq, ← frameBasis_apply t b hq]
  exact ((frameBasis t b hq).sum_repr _).symm

/-- The derivative of the values of an entry. -/
theorem mvfderiv_connectionForm [I.Boundaryless]
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hs : q ∈ (extChartAt I x₀).source) (hq : q ∈ t.baseSet) (i j : ι) (v w : E) :
    mvfderiv I (fun q => connectionForm cov t b x₀ i j q w) q (chartField I x₀ v q) =
      fderiv ℝ (connectionMatrix cov t b x₀ i j) (extChartAt I x₀ q) v w := by
  have hy : extChartAt I x₀ q ∈ frameDomain t x₀ I :=
    ⟨(extChartAt I x₀).map_source hs, by rwa [mem_preimage, (extChartAt I x₀).left_inv hs]⟩
  have h1 : DifferentiableAt ℝ (connectionMatrix cov t b x₀ i j) (extChartAt I x₀ q) :=
    ((contDiffOn_connectionMatrix cov t b x₀ hc i j).contDiffAt
      ((isOpen_frameDomain t x₀).mem_nhds hy)).differentiableAt (by simp)
  have h2 := mvfderiv_comp_extChartAt hs (h1.clm_apply (differentiableAt_const w)) v
  have h3 : (fun q => connectionForm cov t b x₀ i j q w) =ᶠ[𝓝 q]
      fun z => connectionMatrix cov t b x₀ i j (extChartAt I x₀ z) w := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hs] with z hz
    exact (congrArg (fun z => connectionForm cov t b x₀ i j z w)
      ((extChartAt I x₀).left_inv hz)).symm
  have h4 : mvfderiv I (fun q => connectionForm cov t b x₀ i j q w) q =
      mvfderiv I (fun z => connectionMatrix cov t b x₀ i j (extChartAt I x₀ z) w) q := h3.mfderiv_eq
  rw [h4, h2]
  rw [fderiv_clm_apply h1 (differentiableAt_const w)]
  simp

/-- The second covariant derivatives of the frame. -/
theorem cov_cov_frameSection [I.Boundaryless] (hL : HasLeibniz 𝕂 cov)
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hs : q ∈ (extChartAt I x₀).source) (hq : q ∈ t.baseSet) (i : ι) (v w : E) :
    cov (fun z => cov (frameSection t b i) z (chartField I x₀ w z)) q (chartField I x₀ v q) =
      ∑ j, (fderiv ℝ (connectionMatrix cov t b x₀ i j) (extChartAt I x₀ q) v w +
        ∑ k, connectionMatrix cov t b x₀ i k (extChartAt I x₀ q) w *
          connectionMatrix cov t b x₀ k j (extChartAt I x₀ q) v) • frameSection t b j q := by
  set f : ι → M → 𝕂 := fun j z => connectionForm cov t b x₀ i j z w with hf
  have hfd : ∀ j, MDifferentiableAt I 𝓘(ℝ, 𝕂) (f j) q := fun j =>
    (contMDiffAt_connectionForm_apply cov t b x₀ hc i j hs hq w).mdifferentiableAt (by simp)
  have hsd : ∀ j, MDiffAt (T% (frameSection t b j ·)) q := fun j =>
    ((contMDiffOn_frameSection t b j).contMDiffAt (t.open_baseSet.mem_nhds hq)).mdifferentiableAt
      (by simp)
  have h1 : MDiffAt (T% (fun z => cov (frameSection t b i) z (chartField I x₀ w z))) q :=
    (contMDiffAt_cov_apply hc t.open_baseSet (contMDiffOn_frameSection t b i) hq
      ((contMDiffOn_chartField x₀ w).contMDiffAt
        ((isOpen_extChartAt_source x₀).mem_nhds hs))).mdifferentiableAt (by simp)
  have h2 : MDiffAt (T% (∑ j, f j • frameSection t b j)) q :=
    mdifferentiableAt_sum_smul_section _ hsd hfd
  have h3 : ∀ᶠ z in 𝓝 q, cov (frameSection t b i) z (chartField I x₀ w z) =
      (∑ j, f j • frameSection t b j) z := by
    filter_upwards [t.open_baseSet.mem_nhds hq] with z hz
    rw [cov_frameSection t b hz, Finset.sum_apply]
    rfl
  have h4 : ∀ i j v, connectionMatrix cov t b x₀ i j (extChartAt I x₀ q) v =
      connectionForm cov t b x₀ i j q v := fun i j v =>
    congrArg (fun z => connectionForm cov t b x₀ i j z v) ((extChartAt I x₀).left_inv hs)
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq h1 h2 Filter.univ_mem h3,
    hL.sum _ hsd hfd]
  simp only [hf, mvfderiv_connectionForm t b hc hs hq, cov_frameSection t b hq, h4, add_smul,
    Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [add_comm, Finset.sum_comm]

/-- **The curvature on the frame** is given by the curvature of the matrix of the connection. -/
theorem extDerivOneForm_frameSection [I.Boundaryless] (hL : HasLeibniz 𝕂 cov)
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hs : q ∈ (extChartAt I x₀).source) (hq : q ∈ t.baseSet) (i : ι) (v w : E) :
    cov.extDerivOneForm (cov (frameSection t b i)) (chartField I x₀ v) (chartField I x₀ w) q =
      ∑ j, (curvatureEntry (connectionMatrix cov t b x₀) (i, j) (extChartAt I x₀ q) v w -
        curvatureEntry (connectionMatrix cov t b x₀) (i, j) (extChartAt I x₀ q) w v) •
          frameSection t b j q := by
  rw [CovariantDerivative.extDerivOneForm, mlieBracket_chartField hs, map_zero, sub_zero,
    cov_cov_frameSection t b hL hc hs hq, cov_cov_frameSection t b hL hc hs hq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_smul]
  congr 1
  simp only [curvatureEntry]
  ring

end Curvature

end ChernWeil
