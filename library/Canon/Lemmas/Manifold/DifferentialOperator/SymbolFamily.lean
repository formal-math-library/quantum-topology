/-
Continuous families of symbols through their values on differentials and smooth sections.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.SymbolLift
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Continuous families of symbols

A family of homogeneous polynomial symbols is continuous in the parameter, the point and the
vectors together exactly when its values on the differentials of smooth functions and on smooth
sections are continuous in the parameter and the point.

## Main results

* `Manifold.IsContinuousSymbolFamily.continuous_apply`: the values on a differential and a section.
* `Manifold.isContinuousSymbolFamily_iff`: these values suffice for smooth bundles of finite rank.
-/

open Bundle Set EllipticPatch EllipticTorus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The differential of a smooth function is a continuous section of the cotangent bundle. -/
theorem continuous_mk_mvfderiv (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    Continuous fun x => (⟨x, mvfderiv I f x⟩ : TotalSpace (E →L[ℝ] ℝ)
      fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) := by
  refine ContMDiff.continuous (I := I) (I' := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (n := ∞) fun x₀ =>
    (contMDiffAt_hom_bundle _).2 ⟨contMDiff_id.contMDiffAt, ?_⟩
  refine ((f.contMDiff x₀).mfderiv_const (m := ∞) le_rfl).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ?_)
  ext v
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  rfl

variable {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  {Q : Type*} [TopologicalSpace Q] {m : ℕ}
  {σ : Q → ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}

/-- The values of a continuous family of symbols on the differential of a smooth function and on a
smooth section are continuous. -/
theorem IsContinuousSymbolFamily.continuous_apply
    (h : IsContinuousSymbolFamily (F := F) (F' := F') m σ) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (s : contMDiffSections I 𝕜 F V) : Continuous fun q : Q × M =>
      TotalSpace.mk' F' q.2 (σ q.1 q.2 (mvfderiv I f q.2) (s.1 q.2)) := by
  have h1 : Continuous fun x => (⟨x, (mvfderiv I f x, s.1 x)⟩ : TotalSpace ((E →L[ℝ] ℝ) × F)
      ((fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) ×ᵇ V)) :=
    (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous_iff.2
      ((continuous_mk_mvfderiv f).prodMk s.2.continuous)
  exact h.2.comp (continuous_fst.prodMk (h1.comp continuous_snd))

end General

section Patch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The coordinate vectors of a patch are a smooth vector field. -/
theorem contMDiffAt_patchVec (P : Patch n M) (i : Fin n) {x : M} (hx : x ∈ P.chart.source) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, patchVec P i y⟩ : TangentBundle (𝓡 n) M)) x := by
  have hy := P.chart.map_source hx
  have h1 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n).tangent ∞
      (fun y => (⟨P.chart.symm y, mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm y
        (Pi.single i 1)⟩ : TangentBundle (𝓡 n) M)) (P.chart x) := by
    have h2 := (P.contMDiffOn_symm.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      P.chart.open_target.uniqueMDiffOn).contMDiffAt (x := ⟨P.chart x, Pi.single i 1⟩)
      ((P.chart.open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hy)
    have h3 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent ∞
        (fun y => (⟨y, Pi.single i 1⟩ : TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)))
        (P.chart x) := contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
    refine (ContMDiffAt.comp (g := tangentMapWithin 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm
      P.chart.target) (P.chart x) h2 h3).congr_of_eventuallyEq ?_
    filter_upwards [P.chart.open_target.mem_nhds hy] with y hy'
    simp only [Function.comp_apply, tangentMapWithin,
      mfderivWithin_of_isOpen P.chart.open_target hy']
  refine (h1.comp x (P.contMDiffOn_chart.contMDiffAt
    (P.chart.open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
  filter_upwards [P.chart.open_source.mem_nhds hx] with y hy'
  exact congrArg (fun z => (⟨z, patchVec P i y⟩ : TangentBundle (𝓡 n) M))
    (P.chart.left_inv hy').symm

/-- The value of a covector at a coordinate vector is continuous. -/
theorem continuousAt_apply_patchVec (P : Patch n M) (i : Fin n)
    {p : TotalSpace (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      fun x : M => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial M ℝ x} (hp : p.1 ∈ P.chart.source) :
    ContinuousAt (fun q : TotalSpace (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      fun x : M => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial M ℝ x =>
        (q.2 (patchVec P i q.1) : ℝ)) p := by
  have h := (contMDiffAt_id (x := p) (I := (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (n := ∞)).clm_bundle_apply ((contMDiffAt_patchVec P i hp).comp p
      (Bundle.contMDiff_proj _ p))
  exact ((Bundle.Trivial.homeomorphProd M ℝ).continuous.continuousAt.comp h.continuousAt).snd

variable {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]

/-- For smooth bundles of finite rank a family of homogeneous polynomial symbols is continuous
exactly when its values on differentials and smooth sections are. -/
theorem isContinuousSymbolFamily_iff [T2Space M] {Q : Type*} [TopologicalSpace Q] {m : ℕ}
    {σ : Q → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)} :
    IsContinuousSymbolFamily (F := F) (F' := F') m σ ↔
      (∀ q x, ∃ T : MultilinearMap ℝ (fun _ : Fin m => TangentSpace (𝓡 n) x →L[ℝ] ℝ)
        (V x →ₗ[𝕜] W x), ∀ ξ, σ q x ξ = T fun _ => ξ) ∧
      ∀ (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : contMDiffSections (𝓡 n) 𝕜 F V),
        Continuous fun q : Q × M =>
          TotalSpace.mk' F' q.2 (σ q.1 q.2 (mvfderiv (𝓡 n) f q.2) (s.1 q.2)) := by
  refine ⟨fun h => ⟨h.1, h.continuous_apply⟩, fun h => ⟨h.1, continuous_iff_continuousAt.2
    fun q => ?_⟩⟩
  let e := trivializationAt F V q.2.1
  let e' := trivializationAt F' W q.2.1
  obtain ⟨P, hx, hP⟩ := EllipticPatch.exists_patch (n := n) q.2.1 (Filter.inter_mem
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V q.2.1))
    (e'.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' W q.2.1)))
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) q.2.1).mem_iff.1
    (P.chart.open_source.mem_nhds hx)
  obtain ⟨r, -, hr⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) q.2.1).mem_iff.1
    (Filter.inter_mem (eventually_eventually_nhds.2 b.eventuallyEq_one)
      (P.chart.open_source.mem_nhds hx))
  let bF := Module.finBasis 𝕜 F
  let bF' := Module.finBasis 𝕜 F'
  have heV : P.chart.source ⊆ e.baseSet := hP.trans inter_subset_left
  have heW : P.chart.source ⊆ e'.baseSet := hP.trans inter_subset_right
  let θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨b, b.contMDiff⟩
  let ρ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨r, r.contMDiff⟩
  obtain ⟨c, hc⟩ := exists_patch_coefficients θ P hb e e' heV heW bF bF' ρ (fun y hy => (hr hy).2)
    (fun y hy => (hr hy).1) h.1 h.2
  have hpr := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial M ℝ x) F V).continuous
  let B := Q × TotalSpace ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) × F)
    ((fun x : M => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial M ℝ x) ×ᵇ V)
  have hbase : Continuous fun q : B => q.2.1 := (FiberBundle.continuous_proj _ _).comp continuous_snd
  let cov : B → TotalSpace (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      fun x : M => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial M ℝ x := fun q => ⟨q.2.1, q.2.2.1⟩
  have hcov : Continuous cov := (continuous_fst.comp hpr).comp continuous_snd
  have hvec : Continuous fun q : B => (⟨q.2.1, q.2.2.2⟩ : TotalSpace F V) :=
    (continuous_snd.comp hpr).comp continuous_snd
  have hb' := b.continuous.comp hbase
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hbase.continuousAt, ?_⟩
  refine (?_ : ContinuousAt (fun z : B => ∑ α : degreeIndices n m, ∑ i, ∑ i',
    (c α i i' (z.1, z.2.1) * (((b z.2.1 * b z.2.1 * ((indexList (α : Fin n → ℕ)).map fun k =>
      b z.2.1 * ((cov z).2 (patchVec P k z.2.1) : ℝ)).prod : ℝ) : 𝕜) *
        bF.coord i (e ⟨z.2.1, z.2.2.2⟩).2)) • bF' i') q).congr ?_
  · refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun i _ => tendsto_finsetSum _
      fun i' _ => Filter.Tendsto.smul_const ?_ _
    refine ((c α i i').continuous.comp (continuous_fst.prodMk hbase)).continuousAt.mul
      ((RCLike.continuous_ofReal.continuousAt.comp ?_).mul
        ((LinearMap.toContinuousLinearMap (bF.coord i)).continuous.continuousAt.comp ?_))
    · exact (hb'.mul hb').continuousAt.mul (tendsto_list_prod _ fun k _ => hb'.continuousAt.mul
        (ContinuousAt.comp (f := cov) (x := q) (continuousAt_apply_patchVec P k hx)
          hcov.continuousAt))
    · exact ((e.continuousAt (e.mem_source.2 (heV hx))).comp hvec.continuousAt).snd
  · filter_upwards [hbase.continuousAt ((P.chart.open_source.eventually_mem hx).and
      r.eventuallyEq_one)] with z hz
    have h1 := congrArg (e'.linearMapAt 𝕜 z.2.1) (hc (z.1, z.2.1) z.2.2.1 z.2.2.2)
    have h2 : (ρ z.2.1 : ℝ) = 1 := hz.2
    have h3 : ∀ w, e'.linearMapAt 𝕜 z.2.1 (e'.symm z.2.1 w) = w := fun w => by
      rw [← e'.symmₗ_apply (R := 𝕜) (heW hz.1), e'.linearMapAt_symmₗ (heW hz.1)]
    simp only [map_sum, map_smul, patchSymbol_apply θ P e e' _ _ _ (heV hz.1), h3, h2,
      RCLike.ofReal_one, one_smul] at h1
    rw [e'.coe_linearMapAt_of_mem (heW hz.1)] at h1
    refine Eq.trans ?_ h1
    simp only [smul_smul]
    rfl

end Patch

end Manifold
