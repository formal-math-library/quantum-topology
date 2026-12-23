import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The vector bundle with inner product of a principal bundle and a homomorphism to `O(n)`

A principal `G`-bundle `pr : P → X` and a continuous homomorphism `χ : G → O(n)` give a vector
bundle of rank `n` with inner product on `X`: two trivialisations of `pr` that differ by the
translation by `c` give trivialisations of the vector bundle that differ by the isometry of the
matrix `χ c`.  A point of `P` gives the frame whose vectors are the rows of `χ` of its
coordinate, and this is an equivariant map from `P` to the orthonormal frames.

## Main results

* `CobordismGeneral.StructureGroup.exists_frameMap`: the bundle and the equivariant map.
-/

open Bundle Set Topology Matrix
open scoped Matrix

namespace CobordismGeneral.StructureGroup

variable {n : ℕ}

/-- The operator on `ℝⁿ` that sends the `j`th standard vector to the `j`th row of a matrix. -/
noncomputable def rowMap (M : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M : Matrix (Fin n) (Fin n) ℝ)ᵀ

/-- The operator of the identity matrix is the identity. -/
theorem rowMap_one_apply (v : EuclideanSpace ℝ (Fin n)) :
    rowMap (1 : Matrix.orthogonalGroup (Fin n) ℝ) v = v := by
  simp [rowMap]

/-- The operator of a product is the composite, the first factor acting first. -/
theorem rowMap_mul_apply (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : rowMap (A * B) v = rowMap B (rowMap A v) := by
  simp [rowMap, transpose_mul]

/-- The operator depends continuously on the matrix. -/
theorem continuous_rowMap : Continuous (rowMap (n := n)) :=
  (toEuclideanCLM
      (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp
    continuous_subtype_val.matrix_transpose

/-- The operator of an orthogonal matrix preserves inner products. -/
theorem inner_rowMap (M : Matrix.orthogonalGroup (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rowMap M v) (rowMap M w) = inner ℝ v w := by
  have h : star (rowMap M) * rowMap M = 1 := by
    rw [rowMap, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    exact (congrArg (toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
      ((mem_orthogonalGroup_iff (Fin n) ℝ).1 M.2)).trans (map_one _)
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, h, one_apply_eq_self]

/-- The operator of a matrix sends the standard vectors to its rows. -/
theorem rowMap_basisFun (M : Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    rowMap M (EuclideanSpace.basisFun (Fin n) ℝ j) =
      rotateBasis M (EuclideanSpace.basisFun (Fin n) ℝ) j := by
  ext i
  simp [rowMap, rotateBasis_apply, Pi.single_apply]

/-- A family of charts of a principal bundle, one around each point, in which the group acts by
left multiplication. -/
structure LeftCharts (G : Type*) [Group G] [TopologicalSpace G] {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [MulAction G P] (pr : P → X) where
  /-- The chart around a point. -/
  chart : X → Trivialization G pr
  /-- The chart around a point contains it. -/
  mem : ∀ x, x ∈ (chart x).baseSet
  /-- The charts are equivariant. -/
  smul : ∀ x, ∀ p ∈ (chart x).source, ∀ g : G, g • p ∈ (chart x).source ∧
    chart x (g • p) = ((chart x p).1, g * (chart x p).2)

namespace LeftCharts

variable {G P X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace X]
  [MulAction G P] {pr : P → X} (T : LeftCharts G pr)

/-- The change of charts at a point of the base. -/
noncomputable def change (i j x : X) : G :=
  (T.chart j ((T.chart i).toOpenPartialHomeomorph.symm (x, 1))).2

/-- Two charts of a point differ by the change of charts. -/
theorem chart_snd_eq {i j : X} {p : P} (hi : pr p ∈ (T.chart i).baseSet)
    (hj : pr p ∈ (T.chart j).baseSet) :
    (T.chart j p).2 = (T.chart i p).2 * T.change i j (pr p) := by
  have hp : p ∈ (T.chart i).source := (T.chart i).mem_source.2 hi
  have ht : ((pr p, (1 : G))) ∈ (T.chart i).target := (T.chart i).mem_target.2 hi
  set q := (T.chart i).toOpenPartialHomeomorph.symm (pr p, (1 : G))
  have hqi : q ∈ (T.chart i).source := (T.chart i).map_target ht
  have hq' : T.chart i q = (pr p, 1) := (T.chart i).apply_symm_apply ht
  have hprq : pr q = pr p := (T.chart i).proj_symm_apply ht
  obtain ⟨hg, he⟩ := T.smul i q hqi (T.chart i p).2
  have hpq : (T.chart i p).2 • q = p := (T.chart i).toOpenPartialHomeomorph.injOn hg hp <| by
    change T.chart i _ = T.chart i p
    rw [he, hq', mul_one, ← (T.chart i).coe_fst hp]
  have h := congrArg Prod.snd
    (T.smul j q ((T.chart j).mem_source.2 (hprq ▸ hj)) (T.chart i p).2).2
  rw [hpq] at h
  exact h

/-- A chart changes to itself by the unit. -/
theorem change_self {i x : X} (hx : x ∈ (T.chart i).baseSet) : T.change i i x = 1 := by
  rw [change, (T.chart i).apply_symm_apply ((T.chart i).mem_target.2 hx)]

/-- The changes of charts compose. -/
theorem change_mul {i j k x : X} (hi : x ∈ (T.chart i).baseSet) (hj : x ∈ (T.chart j).baseSet)
    (hk : x ∈ (T.chart k).baseSet) : T.change i j x * T.change j k x = T.change i k x := by
  have h := T.chart_snd_eq (i := j) (j := k)
    (p := (T.chart i).toOpenPartialHomeomorph.symm (x, 1))
  rw [(T.chart i).proj_symm_apply ((T.chart i).mem_target.2 hi)] at h
  exact (h hj hk).symm

/-- The change of charts is continuous. -/
theorem continuousOn_change (i j : X) :
    ContinuousOn (T.change i j) ((T.chart i).baseSet ∩ (T.chart j).baseSet) := by
  have h : ContinuousOn (fun x : X => (T.chart i).toOpenPartialHomeomorph.symm (x, 1))
      ((T.chart i).baseSet ∩ (T.chart j).baseSet) :=
    (T.chart i).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk (continuous_const (y := (1 : G)))).continuousOn
      fun x hx => (T.chart i).mem_target.2 hx.1
  refine continuous_snd.comp_continuousOn
    ((T.chart j).toOpenPartialHomeomorph.continuousOn.comp h fun x hx => ?_)
  have ht : (x, (1 : G)) ∈ (T.chart i).target := (T.chart i).mem_target.2 hx.1
  exact (T.chart j).mem_source.2 (((T.chart i).proj_symm_apply ht).symm ▸ hx.2)

variable (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The vector bundle core of the charts and a homomorphism to the orthogonal group. -/
noncomputable def core : VectorBundleCore ℝ X (EuclideanSpace ℝ (Fin n)) X where
  baseSet i := (T.chart i).baseSet
  isOpen_baseSet i := (T.chart i).open_baseSet
  indexAt := id
  mem_baseSet_at := T.mem
  coordChange i j x := rowMap (χ (T.change i j x))
  coordChange_self i x hx v := by rw [T.change_self hx, map_one, rowMap_one_apply]
  continuousOn_coordChange i j :=
    (continuous_rowMap.comp χ.continuous_toFun).comp_continuousOn (T.continuousOn_change i j)
  coordChange_comp i j k x hx v := by
    rw [← T.change_mul hx.1.1 hx.1.2 hx.2, map_mul, rowMap_mul_apply]

/-- The norm of the fibres of the bundle of the charts. -/
noncomputable instance instNormedAddCommGroupFiber (x : X) :
    NormedAddCommGroup ((T.core χ).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))

/-- The inner product of the fibres of the bundle of the charts. -/
noncomputable instance instInnerProductSpaceFiber (x : X) :
    InnerProductSpace ℝ ((T.core χ).Fiber x) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin n)))

/-- The inner products of the fibres vary continuously. -/
instance isContinuousRiemannianBundle_core :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (T.core χ).Fiber := by
  refine ⟨fun x => (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _), ?_, fun x v w => rfl⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, continuousAt_const.congr (f := fun _ => innerSL ℝ) ?_⟩
  filter_upwards [(T.chart x₀).open_baseSet.mem_nhds (T.mem x₀)] with x hx
  ext v w
  rw [hom_trivializationAt_apply,
    inCoordinates_apply_eq₂ hx hx (by exact Set.mem_univ x)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  rw [show trivializationAt (EuclideanSpace ℝ (Fin n)) (T.core χ).Fiber x₀
    = (T.core χ).localTriv x₀ from rfl, (T.core χ).localTriv_symm_apply x₀ hx,
    (T.core χ).localTriv_symm_apply x₀ hx]
  exact (inner_rowMap _ _ _).symm

/-- The frame at a point of the total space: the rows of `χ` of its coordinate in the chart at
its base point. -/
noncomputable def frame (p : P) : OrthonormalFrameB n (T.core χ).Fiber :=
  ⟨pr p, rotateBasis (χ (T.chart (pr p) p).2)
    (EuclideanSpace.basisFun (Fin n) ℝ)⟩

/-- The frame commutes with the actions. -/
theorem frame_smul (g : G) (p : P) : T.frame χ (g • p) = χ g • T.frame χ p := by
  have hp := (T.chart (pr p)).mem_source.2 (T.mem (pr p))
  obtain ⟨hg, he⟩ := T.smul (pr p) p hp g
  have hpr : pr (g • p) = pr p := by
    rw [← (T.chart (pr p)).coe_fst hg, he, (T.chart (pr p)).coe_fst hp]
  change (⟨pr (g • p), rotateBasis (χ (T.chart (pr (g • p)) (g • p)).2) _⟩ :
    OrthonormalFrameB n (T.core χ).Fiber) = ⟨pr p, rotateBasis (χ g) (T.frame χ p).basis⟩
  rw [hpr, he, map_mul]
  exact congrArg (OrthonormalFrameB.mk (pr p)) (rotateBasis_mul _ _ _)

/-- The frame is continuous. -/
theorem continuous_frame (hpr : Continuous pr) : Continuous (T.frame χ) := by
  refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2
    (hpr.prodMk (continuous_pi fun j => ?_))
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hpr.continuousAt, ?_⟩
  set i := pr p₀
  have hs : (T.chart i).source ∈ 𝓝 p₀ :=
    (T.chart i).open_source.mem_nhds ((T.chart i).mem_source.2 (T.mem i))
  refine ContinuousAt.congr (f := fun p => rowMap (χ (T.chart i p).2)
    (EuclideanSpace.basisFun (Fin n) ℝ j)) ?_ ?_
  · exact ((continuous_rowMap.comp χ.continuous_toFun).clm_apply
      continuous_const).continuousAt.comp (continuous_snd.continuousAt.comp
        ((T.chart i).toOpenPartialHomeomorph.continuousOn.continuousAt hs))
  · filter_upwards [hs] with p hp
    change _ = (T.core χ).coordChange (pr p) i (pr p)
      (rotateBasis (χ (T.chart (pr p) p).2)
        (EuclideanSpace.basisFun (Fin n) ℝ) j)
    rw [← rowMap_basisFun, T.chart_snd_eq (T.mem (pr p)) ((T.chart i).mem_source.1 hp), map_mul,
      rowMap_mul_apply]
    rfl

end LeftCharts

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [TopologicalSpace X] [MulAction G P] {pr : P → X}

/-- A principal bundle and a continuous homomorphism to the orthogonal group give a vector bundle
with inner product whose orthonormal frames receive an equivariant map over the base. -/
theorem exists_frameMap (h : IsPrincipalBundle G pr)
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
      (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace),
      Continuous φ ∧ (∀ p, (Bundle.orthonormalFrameBundle n E).proj (φ p) = pr p) ∧
        ∀ (g : G) (p : P), φ (g • p) = χ g • φ p := by
  choose e hx he using h.exists_leftChart
  let T : LeftCharts G pr := ⟨e, hx, he⟩
  exact ⟨(T.core χ).Fiber, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, T.frame χ, T.continuous_frame χ h.continuous,
    fun p => rfl, T.frame_smul χ⟩

end CobordismGeneral.StructureGroup
