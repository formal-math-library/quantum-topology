/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Manifold.ModelChange
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Manifolds without boundary over the model `ℝⁿ × [0, ∞)`

The oriented cobordisms of this library are charted over the product model
`ℝⁿ × [0, ∞)`, while a manifold of dimension `n + 1` without boundary, such as the sphere
`Sⁿ⁺¹`, is charted over `ℝⁿ⁺¹`.  This file moves a manifold from the second model to the first
with `Manifold.ModelChange`: every chart is followed by the open embedding
`(u₀, u₁, …, uₙ) ↦ ((u₁, …, uₙ), exp u₀)` of `ℝⁿ⁺¹` onto `ℝⁿ × (0, ∞)`.

## Main definitions

* `Manifold.euclideanProdHalf n`: the open embedding of `ℝⁿ⁺¹` into `ℝⁿ × [0, ∞)`.
* `Manifold.euclideanProdLine n`: the linear isomorphism of `ℝⁿ⁺¹` with `ℝⁿ × ℝ¹` of the same
  shape, without the exponential.
* `Manifold.OverProdHalf n M`: a space charted over `ℝⁿ⁺¹`, charted instead over
  `ℝⁿ × [0, ∞)`.

## Main statements

* `Manifold.OverProdHalf.instIsManifold`: the new charts make a manifold of the same class.
* `Manifold.OverProdHalf.boundary_eq_empty`: it has no boundary.
* `Manifold.OverProdHalf.contMDiff_equiv`, `Manifold.OverProdHalf.contMDiff_equiv_symm`: the
  identity map is smooth in both directions.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

/-- The open embedding of `ℝⁿ⁺¹` into the product model `ℝⁿ × [0, ∞)`, onto `ℝⁿ × (0, ∞)`, that
applies the exponential to the coordinate `0` and makes it the half-line coordinate:
`(u₀, u₁, …, uₙ) ↦ ((u₁, …, uₙ), exp u₀)`. -/
def euclideanProdHalf (n : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) where
  toFun u := (WithLp.toLp 2 (Fin.tail u.ofLp),
    ⟨WithLp.toLp 2 fun _ => Real.exp (u.ofLp 0), by simpa using (Real.exp_pos _).le⟩)
  invFun p := WithLp.toLp 2 (Fin.cons (Real.log (p.2.val 0)) p.1.ofLp)
  source := univ
  target := {p | 0 < p.2.val 0}
  map_source' u _ := by
    simpa using Real.exp_pos (u.ofLp 0)
  map_target' _ _ := mem_univ _
  left_inv' u _ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.tail]
  right_inv' p hp := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext j
      simp [Fin.tail]
    · ext i
      rw [Subsingleton.elim i 0]
      simpa using Real.exp_log hp
  open_source := isOpen_univ
  open_target :=
    isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd))
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _))
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j => PiLp.continuous_apply 2 _ j.succ)
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0))
  continuousOn_invFun := by
    have h0 : ContinuousOn
        (fun p : ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1) =>
          Real.log (p.2.val 0)) {p | 0 < p.2.val 0} :=
      Real.continuousOn_log.comp
        ((PiLp.continuous_apply 2 _ 0).comp
          (continuous_subtype_val.comp continuous_snd)).continuousOn
        fun p hp => ne_of_gt hp
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · simp only [Fin.cons_succ]
      exact ((PiLp.continuous_apply 2 _ j).comp continuous_fst).continuousOn

/-- The half-line coordinate of `euclideanProdHalf n u` is `exp (u 0)`. -/
theorem euclideanProdHalf_apply_snd (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (euclideanProdHalf n u).2.val 0 = Real.exp (u 0) :=
  rfl

/-- The `ℝⁿ` coordinates of `euclideanProdHalf n u` are the later coordinates of `u`. -/
theorem euclideanProdHalf_apply_fst (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    (euclideanProdHalf n u).1 j = u j.succ :=
  rfl

/-- `euclideanProdHalf n` is smooth from the model `ℝⁿ⁺¹` to the product model. -/
theorem contMDiffOn_euclideanProdHalf (n : ℕ) (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k (euclideanProdHalf n)
      (euclideanProdHalf n).source := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun u : EuclideanSpace ℝ (Fin (n + 1)) =>
      ((WithLp.toLp 2 (Fin.tail u.ofLp) : EuclideanSpace ℝ (Fin n)),
        (WithLp.toLp 2 fun _ => Real.exp (u.ofLp 0) : EuclideanSpace ℝ (Fin 1))))
    (euclideanProdHalf n).continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk ?_ ?_)
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  · exact contDiff_piLp' 2 fun _ => Real.contDiff_exp.comp (contDiff_piLp_apply 2)

/-- The inverse of `euclideanProdHalf n` is smooth on the open set `ℝⁿ × (0, ∞)`. -/
theorem contMDiffOn_euclideanProdHalf_symm (n : ℕ) (k : WithTop ℕ∞) :
    ContMDiffOn ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1)) k (euclideanProdHalf n).symm
      (euclideanProdHalf n).target := by
  refine contMDiffOn_of_model_eq
    (U := {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) | 0 < q.2 0})
    (Φ := fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) =>
      (WithLp.toLp 2 (Fin.cons (Real.log (q.2.ofLp 0)) q.1.ofLp) :
        EuclideanSpace ℝ (Fin (n + 1))))
    (euclideanProdHalf n).symm.continuousOn ?_ ?_ fun x _ => rfl
  · refine contDiffOn_piLp' 2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact ((contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_snd).contDiffOn.log
        fun q hq => ne_of_gt hq
    · simp only [Fin.cons_succ]
      exact ((contDiff_piLp_apply 2 (i := j)).comp contDiff_fst).contDiffOn
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

/-- The linear isomorphism of `ℝⁿ⁺¹` with the model vector space `ℝⁿ × ℝ¹` that makes the
coordinate `0` the second factor: `(u₀, u₁, …, uₙ) ↦ ((u₁, …, uₙ), u₀)`. -/
def euclideanProdLine (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun u := (WithLp.toLp 2 (Fin.tail u.ofLp), WithLp.toLp 2 fun _ => u.ofLp 0)
      invFun p := WithLp.toLp 2 (Fin.cons (p.2.ofLp 0) p.1.ofLp)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv u := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp [Fin.tail]
      right_inv p := by
        refine Prod.ext ?_ ?_
        · ext j
          simp [Fin.tail]
        · ext i
          rw [Subsingleton.elim i 0]
          simp }

/-- The value of `euclideanProdLine n`. -/
theorem euclideanProdLine_apply (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanProdLine n u =
      (WithLp.toLp 2 (Fin.tail u.ofLp), WithLp.toLp 2 fun _ => u.ofLp 0) :=
  rfl

/-- The hypothesis of `ModelChange` for `euclideanProdHalf n`, which is defined everywhere. -/
theorem chartAt_mem_source_euclideanProdHalf (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] (x : M) :
    chartAt (EuclideanSpace ℝ (Fin (n + 1))) x x ∈ (euclideanProdHalf n).source :=
  mem_univ _

/-- A space charted over `ℝⁿ⁺¹`, charted instead over the product model `ℝⁿ × [0, ∞)`: each
chart is followed by `euclideanProdHalf n`, which takes values in `ℝⁿ × (0, ∞)`. -/
abbrev OverProdHalf (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] : Type _ :=
  ModelChange (euclideanProdHalf n) M (chartAt_mem_source_euclideanProdHalf n M)

namespace OverProdHalf

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]

/-- If `M` is a manifold of class `C^k` over `ℝⁿ⁺¹`, then `OverProdHalf n M` is a manifold of class
`C^k` over the product model `ℝⁿ × [0, ∞)`. -/
instance instIsManifold {k : WithTop ℕ∞} [IsManifold (𝓡 (n + 1)) k M] :
    IsManifold ((𝓡 n).prod (𝓡∂ 1)) k (OverProdHalf n M) :=
  ModelChange.isManifold (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (contMDiffOn_euclideanProdHalf n k)
    (contMDiffOn_euclideanProdHalf_symm n k) M _

/-- The identity of `M`, as a bijection onto `OverProdHalf n M`. -/
abbrev equiv : M ≃ OverProdHalf n M :=
  ModelChange.equiv (euclideanProdHalf n) M (chartAt_mem_source_euclideanProdHalf n M)

/-- The identity of `M` is smooth as a map onto `OverProdHalf n M`. -/
theorem contMDiff_equiv {k : WithTop ℕ∞} [IsManifold (𝓡 (n + 1)) k M] :
    ContMDiff (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k (equiv n M) :=
  (ModelChange.contMDiff_equiv (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1))
    (contMDiffOn_euclideanProdHalf n k) (contMDiffOn_euclideanProdHalf_symm n k) M _).1

/-- The identity of `M` is smooth as a map from `OverProdHalf n M`. -/
theorem contMDiff_equiv_symm {k : WithTop ℕ∞} [IsManifold (𝓡 (n + 1)) k M] :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡 (n + 1)) k (equiv n M).symm :=
  (ModelChange.contMDiff_equiv (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1))
    (contMDiffOn_euclideanProdHalf n k) (contMDiffOn_euclideanProdHalf_symm n k) M _).2

/-- `OverProdHalf n M` has no boundary: the boundary of `M` over `ℝⁿ⁺¹` is empty, and the
change of model keeps the boundary. -/
theorem boundary_eq_empty [IsManifold (𝓡 (n + 1)) 1 M] :
    ((𝓡 n).prod (𝓡∂ 1)).boundary (OverProdHalf n M) = ∅ := by
  rw [ModelChange.boundary_eq (contMDiffOn_euclideanProdHalf n 1)
    (contMDiffOn_euclideanProdHalf_symm n 1) one_ne_zero M _,
    ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]

end OverProdHalf

end Manifold
