/-
Existence of the curvature tensor of a connection.
-/
import Canon.Lemmas.Manifold.ChernWeil.Tensor

/-!
# Existence of the curvature tensor

* `ChernWeil.exists_isCurvature`: on a Hausdorff manifold without boundary every smooth
  connection on a vector bundle of finite rank has a curvature tensor.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

/-- The alternating form `(v, w) ↦ B v w - B w v` of a bilinear form on a space of finite dimension,
with values in a topological vector space. -/
def alternateForm {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul ℝ A] (B : E →ₗ[ℝ] E →ₗ[ℝ] A) : E [⋀^Fin 2]→L[ℝ] A where
  toFun m := B (m 0) (m 1) - B (m 1) (m 0)
  map_update_add' m i x y := by
    fin_cases i <;> simp [Function.update] <;> abel
  map_update_smul' m i c x := by
    fin_cases i <;> simp [Function.update, smul_sub]
  map_eq_zero_of_eq' m i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  cont := by
    have h : ∀ v w, B v w = ∑ p, ∑ q, ((finBasis ℝ E).repr v p * (finBasis ℝ E).repr w q) •
        B (finBasis ℝ E p) (finBasis ℝ E q) := fun v w => by
      conv_lhs => rw [← (finBasis ℝ E).sum_repr v, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      conv_lhs => rw [← (finBasis ℝ E).sum_repr w, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    have hc : ∀ p, Continuous fun v : E => (finBasis ℝ E).repr v p := fun p =>
      LinearMap.continuous_of_finiteDimensional ((finBasis ℝ E).coord p)
    have h2 : ∀ i j : Fin 2, Continuous fun m : Fin 2 → E => B (m i) (m j) := fun i j => by
      have h3 : (fun m : Fin 2 → E => B (m i) (m j)) = fun m => ∑ p, ∑ q,
          ((finBasis ℝ E).repr (m i) p * (finBasis ℝ E).repr (m j) q) •
            B (finBasis ℝ E p) (finBasis ℝ E q) := funext fun m => h (m i) (m j)
      rw [h3]
      exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        (((hc p).comp (continuous_apply i)).mul ((hc q).comp (continuous_apply j))).smul
          continuous_const
    exact (h2 0 1).sub (h2 1 0)

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂] [CompleteSpace 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕂 F] [IsScalarTower ℝ 𝕂 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕂 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕂 F V]
  [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul 𝕂 (V x)] [∀ x, IsScalarTower ℝ 𝕂 (V x)]
  {cov : CovariantDerivative I F V} {ι : Type*} [Fintype ι]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- The expression `∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s` is smooth where the fields and the section
are. -/
theorem contMDiffOn_extDerivOneForm
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) {U : Set M} (hU : IsOpen U)
    {X Y : (x : M) → TangentSpace I x} {s : (x : M) → V x} (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) (hs : CMDiff[U] ∞ (T% s)) :
    CMDiff[U] ∞ (T% (fun x => cov.extDerivOneForm (cov s) X Y x)) := by
  have h1 : ∀ {X Y : (x : M) → TangentSpace I x}, CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) →
      CMDiff[U] ∞ (T% (fun x => cov (fun y => cov s y (Y y)) x (X x))) := fun hX hY x hx =>
    (contMDiffAt_cov_apply hc hU (fun y hy => (contMDiffAt_cov_apply hc hU hs hy
      (hY.contMDiffAt (hU.mem_nhds hy))).contMDiffWithinAt) hx
      (hX.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  have h2 : CMDiff[U] ∞ (T% (fun x => cov s x (VectorField.mlieBracket I X Y x))) := fun x hx => by
    have h3 : minSmoothness ℝ ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      simp
    have : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M := by simpa
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
    exact (contMDiffAt_cov_apply hc hU hs hx (ContMDiffAt.mlieBracket_vectorField
      (hX.contMDiffAt (hU.mem_nhds hx)) (hY.contMDiffAt (hU.mem_nhds hx)) h3)).contMDiffWithinAt
  exact ((h1 hX hY).sub_section (h1 hY hX)).sub_section h2

/-- The two-form `K` with values in the endomorphisms of the fibres is the curvature of the
connection: `K (X, Y) s = ∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s` where the fields and the section are
smooth. -/
def IsCurvature (cov : CovariantDerivative I F V)
    (K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[𝕂] V x)) : Prop :=
  ∀ (U : TopologicalSpace.Opens M) (X Y : (x : M) → TangentSpace I x) (s : (x : M) → V x),
    CMDiff[(U : Set M)] ∞ (T% X) → CMDiff[(U : Set M)] ∞ (T% Y) → CMDiff[(U : Set M)] ∞ (T% s) →
      ∀ x ∈ U, K x ![X x, Y x] (s x) = cov.extDerivOneForm (cov s) X Y x

omit [CompleteSpace 𝕂] [NormedSpace 𝕂 F] [IsScalarTower ℝ 𝕂 F] [VectorBundle 𝕂 F V]
  [∀ (x : M), ContinuousSMul 𝕂 (V x)] in
omit [ContMDiffVectorBundle ∞ F V I] in
/-- The values of the curvature are smooth. -/
theorem IsCurvature.contMDiffOn_apply
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[𝕂] V x)}
    (hK : IsCurvature cov K) (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (U : TopologicalSpace.Opens M) {X Y : (x : M) → TangentSpace I x} {s : (x : M) → V x}
    (hX : CMDiff[(U : Set M)] ∞ (T% X)) (hY : CMDiff[(U : Set M)] ∞ (T% Y))
    (hs : CMDiff[(U : Set M)] ∞ (T% s)) :
    CMDiff[(U : Set M)] ∞ (T% (fun x => K x ![X x, Y x] (s x))) :=
  (contMDiffOn_extDerivOneForm hc U.isOpen hX hY hs).congr fun x hx => by
    rw [hK U X Y s hX hY hs x hx]

/-- **A smooth connection has a curvature tensor.** -/
theorem exists_isCurvature [I.Boundaryless] [FiniteDimensional ℝ 𝕂] [FiniteDimensional 𝕂 F]
    (hL : HasLeibniz 𝕂 cov) (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    ∃ K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[𝕂] V x), IsCurvature cov K := by
  have : FiniteDimensional ℝ F := Module.Finite.trans 𝕂 F
  let b := finBasis 𝕂 F
  let t : (x : M) → Trivialization F (π F V) := fun x => trivializationAt F V x
  have ht : ∀ x, x ∈ (t x).baseSet := fun x => mem_baseSet_trivializationAt F V x
  let θ : (x : M) → _ := fun x => connectionMatrix cov (t x) b x
  let e : (x : M) → Fin (finrank 𝕂 F) → Fin (finrank 𝕂 F) → (V x →L[𝕂] V x) := fun x i j =>
    ((LinearMap.toContinuousLinearMap (b.coord i)) ∘L
      ((t x).continuousLinearEquivAt 𝕂 x (ht x) : V x →L[𝕂] F)).smulRight
        (frameSection (t x) b j x)
  let B : (x : M) → E →ₗ[ℝ] E →ₗ[ℝ] (V x →L[𝕂] V x) := fun x =>
    ∑ i, ∑ j, (curvatureForm (θ x) (i, j) (extChartAt I x x)).compr₂
      ((LinearMap.toSpanSingleton 𝕂 (V x →L[𝕂] V x) (e x i j)).restrictScalars ℝ)
  have hcs : ∀ x, ContinuousSMul ℝ (V x →L[𝕂] V x) := fun x =>
    IsScalarTower.continuousSMul (M := ℝ) 𝕂
  let K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[𝕂] V x) := fun x =>
    alternateForm (E := E) (B x)
  have hK : ∀ x (v w : E) (z : V x), K x ![v, w] z =
      ∑ i, b.repr (t x ⟨x, z⟩).2 i • cov.extDerivOneForm (cov (frameSection (t x) b i))
        (chartField I x v) (chartField I x w) x := by
    intro x v w z
    have h1 : ∀ v w : E, B x v w z = ∑ i, ∑ j,
        curvatureEntry (θ x) (i, j) (extChartAt I x x) v w • b.repr (t x ⟨x, z⟩).2 i •
          frameSection (t x) b j x := fun v w => by
      simp [B, e]
      rfl
    have h2 : K x ![v, w] z = B x v w z - B x w v z := rfl
    rw [h2, h1, h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [extDerivOneForm_frameSection (t x) b hL hc (mem_extChartAt_source x) (ht x),
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_smul, smul_sub]
    exact congrArg₂ (· - ·) (smul_comm _ _ _) (smul_comm _ _ _)
  have hK2 : IsCurvature cov K := by
    intro U X Y s hX hY hs x hx
    let W : Set M := U ∩ ((t x).baseSet ∩ (extChartAt I x).source)
    have hW : IsOpen W := U.isOpen.inter ((t x).open_baseSet.inter (isOpen_extChartAt_source x))
    have hxs := mem_extChartAt_source (I := I) x
    have hxW : x ∈ W := ⟨hx, ht x, hxs⟩
    let a : Fin (finrank 𝕂 F) → E → 𝕂 := fun i y =>
      b.repr (t x ⟨(extChartAt I x).symm y, s ((extChartAt I x).symm y)⟩).2 i
    have ha : ∀ i, ContDiffAt ℝ ∞ (a i) (extChartAt I x x) := fun i => by
      let f : F →L[ℝ] 𝕂 := LinearMap.toContinuousLinearMap ((b.coord i).restrictScalars ℝ)
      have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x x) :=
        (contMDiffOn_extChartAt_symm x).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
      have h2 : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => (t x ⟨y, s y⟩).2)
          ((extChartAt I x).symm (extChartAt I x x)) := by
        rw [extChartAt_to_inv]
        exact ((t x).contMDiffAt_section_iff (ht x)).1 (hs.contMDiffAt (U.isOpen.mem_nhds hx))
      exact ((f.contDiff (n := ∞)).contMDiff.contMDiffAt.comp _ (h2.comp _ h1)).contDiffAt
    have hfield : ∀ v : E, MDiffAt (T% (chartField I x v)) x := fun v =>
      ((contMDiffOn_chartField x v).contMDiffAt
        ((isOpen_extChartAt_source x).mem_nhds hxs)).mdifferentiableAt (by simp)
    let v : E := X x
    let w : E := Y x
    have h1 : cov.extDerivOneForm (cov s) X Y x =
        cov.extDerivOneForm (cov s) (chartField I x v) (chartField I x w) x :=
      extDerivOneForm_congr_fields hc U.isOpen hs hx
        ((hX.contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) (hfield v)
        ((hY.contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) (hfield w)
        (tangentCoordChange_self hxs).symm (tangentCoordChange_self hxs).symm
    have hval : ∀ i z, z ∈ (extChartAt I x).source →
        a i (extChartAt I x z) = b.repr (t x ⟨z, s z⟩).2 i := fun i z hz =>
      congrArg (fun y => b.repr (t x ⟨y, s y⟩).2 i) ((extChartAt I x).left_inv hz)
    have h2 := extDerivOneForm_sum_smul hL hc hW (s := frameSection (t x) b) (a := a)
      (fun j => (contMDiffOn_frameSection (t x) b j).mono fun z hz => hz.2.1) hxW hxs ha
      (hs.mono inter_subset_left) (fun z hz => by
        simp only [hval _ z hz.2.2, ← frameBasis_apply (t x) b hz.2.1,
          ← frameBasis_repr (t x) b hz.2.1]
        exact ((frameBasis (t x) b hz.2.1).sum_repr (s z)).symm) v w
    refine (hK x v w (s x)).trans (Eq.trans ?_ (h1.trans h2).symm)
    simp only [hval _ x hxs]
  exact ⟨K, hK2⟩

end ChernWeil
