/-
Finite products of manifolds modelled on Euclidean spaces.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite products of manifolds modelled on Euclidean spaces

Let `M c` be finitely many manifolds, the one of index `c` modelled on `ℝ^(d c)`, and let
`e : X → Π c, M c` be an open embedding. A linear equivalence `L` of the product of the model
spaces with `ℝⁿ` gives charts of `X` with values in `ℝⁿ`: the products of the charts of the
factors, composed with `e` and with `L`. With them `X` is a manifold, a map into it is of class
`Cᵏ` exactly when all its components are, and the derivatives of the components identify a tangent
space of `X` with the product of the tangent spaces of the factors.

## Main definitions

* `Manifold.FiniteProduct.chartedSpace L he`: these charts. Not an instance: it depends on `e`.

## Main results

* `Manifold.FiniteProduct.isManifold`: `X` is a manifold.
* `Manifold.FiniteProduct.contMDiff_iff`: a map into `X` is smooth iff its components are.
* `Manifold.FiniteProduct.bijective_mfderiv`: the tangent map into the product is bijective.
* `Manifold.FiniteProduct.exists_manifold`: all of this for an injection with open range, with
  `n` the sum of the dimensions.
-/

open Set Topology Filter
open scoped Manifold ContDiff

namespace Manifold.FiniteProduct

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {M : ι → Type*} [∀ c, TopologicalSpace (M c)]
  [∀ c, ChartedSpace (EuclideanSpace ℝ (Fin (d c))) (M c)] {n : ℕ}
  (L : (Π c, EuclideanSpace ℝ (Fin (d c))) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
  {X : Type*} [TopologicalSpace X] {e : X → Π c, M c} (he : IsOpenEmbedding e)

/-- The chart of `X` at `x`: the product of the charts of the factors at the components of `e x`,
composed with `e` and read through `L`. -/
noncomputable def chart (x : X) : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)) :=
  haveI : Nonempty X := ⟨x⟩
  (he.toOpenPartialHomeomorph e).trans
    ((OpenPartialHomeomorph.pi fun c =>
        chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c)).transHomeomorph
      L.toHomeomorph)

theorem mem_chart_source {x y : X} : y ∈ (chart L he x).source ↔
    ∀ c, e y c ∈ (chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c)).source := by
  simp [chart, OpenPartialHomeomorph.transHomeomorph, Set.mem_pi]

theorem chart_apply (x y : X) : chart L he x y =
    L fun c => chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c) (e y c) := rfl

/-- The charts of `X` obtained from the charts of the factors. -/
@[reducible] noncomputable def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) X where
  atlas := range (chart L he)
  chartAt := chart L he
  mem_chart_source x := (mem_chart_source L he).2 fun c => ChartedSpace.mem_chart_source (e x c)
  chart_mem_atlas x := mem_range_self x

theorem apply_chart_symm {x : X} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (chart L he x).target) (c : ι) :
    L.symm z c ∈ (chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c)).target ∧
      e ((chart L he x).symm z) c =
        (chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c)).symm (L.symm z c) := by
  have hy := (chart L he x).map_target hz
  have h1 := congrArg L.symm ((chart L he x).right_inv hz)
  rw [chart_apply, L.symm_apply_apply] at h1
  rw [← congrFun h1 c]
  exact ⟨OpenPartialHomeomorph.map_source _ ((mem_chart_source L he).1 hy c),
    (OpenPartialHomeomorph.left_inv _ ((mem_chart_source L he).1 hy c)).symm⟩

/-- With the product charts, `X` is a smooth manifold. -/
theorem isManifold [∀ c, IsManifold (𝓡 (d c)) ∞ (M c)] :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ X _ (chartedSpace L he) := by
  let _ := chartedSpace L he
  refine isManifold_of_contDiffOn (𝓡 n) ∞ X ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  have hcomp : ∀ c, ContDiffOn ℝ ∞
      (fun w => chartAt (EuclideanSpace ℝ (Fin (d c))) (e x' c)
        ((chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c)).symm w))
      ((chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c)).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin (d c))) (e x' c)).source := by
    intro c
    have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 (d c)))
      (chart_mem_atlas (EuclideanSpace ℝ (Fin (d c))) (e x c))
      (chart_mem_atlas (EuclideanSpace ℝ (Fin (d c))) (e x' c))).1
    simpa [contDiffPregroupoid, Function.comp_def] using h
  refine (L.contDiff.comp_contDiffOn (f := fun z c =>
      chartAt (EuclideanSpace ℝ (Fin (d c))) (e x' c)
        ((chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c)).symm (L.symm z c))) ?_).congr ?_
  · refine contDiffOn_pi.2 fun c => (hcomp c).comp
      (((ContinuousLinearMap.proj c).contDiff.comp L.symm.contDiff).contDiffOn) fun z hz => ?_
    obtain ⟨h1, h2⟩ := apply_chart_symm L he hz.1 c
    exact ⟨h1, mem_preimage.2 (h2 ▸ (mem_chart_source L he).1 hz.2 c)⟩
  · intro z hz
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, chart_apply]
    exact congrArg L (funext fun c => by rw [(apply_chart_symm L he hz.1 c).2])

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {k : ℕ∞ω} {f : N → X} {s : Set N} {a : N}

/-- A map into `X` is of class `Cᵏ` within a set at a point iff all its components are. -/
theorem contMDiffWithinAt_iff :
    letI := chartedSpace L he
    ContMDiffWithinAt J (𝓡 n) k f s a ↔
      ∀ c, ContMDiffWithinAt J (𝓡 (d c)) k (fun y => e (f y) c) s a := by
  let _ := chartedSpace L he
  simp only [_root_.contMDiffWithinAt_iff, forall_and]
  refine and_congr (he.isInducing.continuousWithinAt_iff.trans continuousWithinAt_pi) ?_
  rw [← contDiffWithinAt_pi, ← L.comp_contDiffWithinAt_iff]
  exact Iff.rfl

/-- A map into `X` is of class `Cᵏ` at a point iff all its components are. -/
theorem contMDiffAt_iff :
    letI := chartedSpace L he
    ContMDiffAt J (𝓡 n) k f a ↔ ∀ c, ContMDiffAt J (𝓡 (d c)) k (fun y => e (f y) c) a :=
  contMDiffWithinAt_iff L he

/-- A map into `X` is of class `Cᵏ` on a set iff all its components are. -/
theorem contMDiffOn_iff :
    letI := chartedSpace L he
    ContMDiffOn J (𝓡 n) k f s ↔ ∀ c, ContMDiffOn J (𝓡 (d c)) k (fun y => e (f y) c) s :=
  ⟨fun h c y hy => (contMDiffWithinAt_iff L he).1 (h y hy) c,
    fun h y hy => (contMDiffWithinAt_iff L he).2 fun c => h c y hy⟩

/-- A map into `X` is of class `Cᵏ` iff all its components are. -/
theorem contMDiff_iff :
    letI := chartedSpace L he
    ContMDiff J (𝓡 n) k f ↔ ∀ c, ContMDiff J (𝓡 (d c)) k (fun y => e (f y) c) :=
  ⟨fun h c y => (contMDiffAt_iff L he).1 (h y) c,
    fun h y => (contMDiffAt_iff L he).2 fun c => h c y⟩

end Maps

/-- The components of `e` are of class `Cᵏ`. -/
theorem contMDiff_apply {k : ℕ∞ω} (c : ι) :
    letI := chartedSpace L he
    ContMDiff (𝓡 n) (𝓡 (d c)) k fun x => e x c := by
  let _ := chartedSpace L he
  exact (contMDiff_iff L he).1 contMDiff_id c

/-- The derivative of a component of `e` is the corresponding projection of the model space. -/
theorem hasMFDerivAt_apply (x : X) (c : ι) :
    letI := chartedSpace L he
    HasMFDerivAt (𝓡 n) (𝓡 (d c)) (fun y => e y c) x
      ((ContinuousLinearMap.proj c).comp
        (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] Π c, EuclideanSpace ℝ (Fin (d c)))) := by
  let _ := chartedSpace L he
  refine ⟨(continuous_apply c).continuousAt.comp he.continuous.continuousAt,
    HasFDerivAt.hasFDerivWithinAt ?_⟩
  refine (((ContinuousLinearMap.proj c).comp
    (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] Π c, EuclideanSpace ℝ (Fin (d c)))).hasFDerivAt
      ).congr_of_eventuallyEq ?_
  filter_upwards [(chart L he x).open_target.mem_nhds
    ((chart L he x).map_source ((mem_chart_source L he).2
      fun c => ChartedSpace.mem_chart_source (e x c)))] with z hz
  show chartAt (EuclideanSpace ℝ (Fin (d c))) (e x c) (e ((chart L he x).symm z) c) = L.symm z c
  obtain ⟨h1, h2⟩ := apply_chart_symm L he hz c
  rw [h2]
  exact OpenPartialHomeomorph.right_inv _ h1

theorem mfderiv_apply (x : X) (c : ι) (v : EuclideanSpace ℝ (Fin n)) :
    letI := chartedSpace L he
    mfderiv (𝓡 n) (𝓡 (d c)) (fun y => e y c) x v = L.symm v c := by
  let _ := chartedSpace L he
  rw [(hasMFDerivAt_apply L he x c).mfderiv]
  rfl

/-- The derivatives of the components of `e` identify the tangent space of `X` at `x` with the
product of the tangent spaces of the factors. -/
theorem bijective_mfderiv (x : X) :
    letI := chartedSpace L he
    Function.Bijective fun (v : TangentSpace (𝓡 n) x) c =>
      mfderiv (𝓡 n) (𝓡 (d c)) (fun y => e y c) x v := by
  let _ := chartedSpace L he
  have : (fun (v : TangentSpace (𝓡 n) x) c => mfderiv (𝓡 n) (𝓡 (d c)) (fun y => e y c) x v) =
      fun (v : EuclideanSpace ℝ (Fin n)) => L.symm v := by
    funext v c
    exact mfderiv_apply L he x c v
  rw [this]
  exact L.symm.bijective

omit [∀ c, TopologicalSpace (M c)] [∀ c, ChartedSpace (EuclideanSpace ℝ (Fin (d c))) (M c)] in
variable (d) in
/-- The product of Euclidean spaces is Euclidean space of the sum of the dimensions. -/
theorem nonempty_equiv :
    Nonempty ((Π c, EuclideanSpace ℝ (Fin (d c))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (∑ c, d c))) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_pi_fintype])⟩

/-- An injection with open range into a finite product of manifolds modelled on Euclidean spaces
makes its source a manifold modelled on Euclidean space of the sum of the dimensions, with which
a map is smooth iff its components are and tangent spaces are products. -/
theorem exists_manifold {Y : Type*} [∀ c, IsManifold (𝓡 (d c)) ∞ (M c)] [∀ c, T2Space (M c)]
    [∀ c, SecondCountableTopology (M c)] (g : Y → Π c, M c) (hinj : Function.Injective g)
    (hopen : IsOpen (range g)) :
    ∃ (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (∑ c, d c))) Y)
      (_ : IsManifold (𝓡 (∑ c, d c)) ∞ Y),
      IsOpenEmbedding g ∧
      (∀ c, ContMDiff (𝓡 (∑ c, d c)) (𝓡 (d c)) ∞ fun y => g y c) ∧
      (∀ y, Function.Bijective fun (v : TangentSpace (𝓡 (∑ c, d c)) y) c =>
        mfderiv (𝓡 (∑ c, d c)) (𝓡 (d c)) (fun y => g y c) y v) ∧
      ∀ (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → Y) (s : Set (EuclideanSpace ℝ (Fin m))),
        ContMDiffOn (𝓡 m) (𝓡 (∑ c, d c)) ∞ f s ↔
          ∀ c, ContMDiffOn (𝓡 m) (𝓡 (d c)) ∞ (fun v => g (f v) c) s := by
  let tY : TopologicalSpace Y := TopologicalSpace.induced g inferInstance
  have hg : IsOpenEmbedding g := ⟨⟨⟨rfl⟩, hinj⟩, hopen⟩
  obtain ⟨L⟩ := nonempty_equiv d
  exact ⟨tY, hg.isEmbedding.t2Space, hg.isInducing.secondCountableTopology, chartedSpace L hg,
    isManifold L hg, hg, fun c => contMDiff_apply L hg c, fun y => bijective_mfderiv L hg y,
    fun m f s => contMDiffOn_iff L hg⟩

end Manifold.FiniteProduct
