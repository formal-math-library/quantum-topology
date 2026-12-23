import Canon.Manifold.ModelChange
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Changing between the Euclidean models of a manifold

Mathlib's manifolds are charted over a fixed model space, and three model spaces serve for
real manifolds of dimension `m + 1`: the half-space `EuclideanHalfSpace (m + 1)` (manifolds with
boundary), `EuclideanSpace ℝ (Fin (m + 1))` (manifolds without boundary) and the products
`EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin m)` and `ℝ × EuclideanSpace ℝ (Fin m)` (products
such as `[0, 1] × M` and `ℝ × M`). This file moves a manifold from one to another with
`Manifold.ModelChange`:

* `Manifold.ProdOverHalfSpace m P`: a space charted over `[0, ∞) × ℝ^m`, charted over the
  half-space of dimension `m + 1`, through `Manifold.halfSpaceProdHomeomorph m`;
* `Manifold.RealProdOverHalfSpace m P`: a space charted over `ℝ × ℝ^m`, charted over the
  half-space of dimension `m + 1`, through `Manifold.realProdHalfSpace m`;
* `Manifold.OverEuclidean m M`: a manifold without boundary charted over the half-space of
  dimension `m`, charted over `ℝ^m`, through `Manifold.halfSpaceInterior m`;
* `Manifold.OverHalfSpace m M`: a space charted over `ℝ^m`, charted over the half-space of
  dimension `m`, through `EuclideanHalfSpace.expChart m`.

Each comes with its smooth structure and with the identity map as a diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Manifold

/-! ### The product of the half-line with `ℝ^m`, as the half-space of dimension `m + 1` -/

/-- The homeomorphism `[0, ∞) × ℝ^m ≃ₜ {x ∈ ℝ^(m+1) | 0 ≤ x 0}` that puts the half-line
coordinate first: `(t, v) ↦ (t, v 0, …, v (m - 1))`. -/
noncomputable def halfSpaceProdHomeomorph (m : ℕ) :
    ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m)) ≃ₜ EuclideanHalfSpace (m + 1) where
  toFun p := ⟨WithLp.toLp 2 (Fin.cons (p.1.val 0) p.2.ofLp), by simpa using p.1.property⟩
  invFun x := (⟨WithLp.toLp 2 fun _ => x.val 0, x.property⟩, WithLp.toLp 2 (Fin.tail x.val.ofLp))
  left_inv p := Prod.ext (Subtype.ext (by ext i; simp [Subsingleton.elim i 0])) (by simp)
  right_inv x := Subtype.ext (by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first coordinate of `halfSpaceProdHomeomorph m (t, v)` is the half-line coordinate. -/
theorem halfSpaceProdHomeomorph_apply_zero (m : ℕ)
    (p : ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) :
    (halfSpaceProdHomeomorph m p).val 0 = p.1.val 0 := by
  simp [halfSpaceProdHomeomorph]

/-- The later coordinates of `halfSpaceProdHomeomorph m (t, v)` are those of `v`. -/
theorem halfSpaceProdHomeomorph_apply_succ (m : ℕ)
    (p : ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) (j : Fin m) :
    (halfSpaceProdHomeomorph m p).val j.succ = p.2 j := by
  simp [halfSpaceProdHomeomorph]

/-- `halfSpaceProdHomeomorph m` is smooth from the product model to the half-space model. -/
theorem contMDiffOn_halfSpaceProdHomeomorph (m : ℕ) (k : WithTop ℕ∞)
    (s : Set (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m)))) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) k (halfSpaceProdHomeomorph m) s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) =>
      WithLp.toLp 2 (Fin.cons (p.1.ofLp 0) p.2.ofLp : Fin (m + 1) → ℝ))
    (halfSpaceProdHomeomorph m).continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_fst
  · simp only [Fin.cons_succ]
    exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_snd

/-- The inverse of `halfSpaceProdHomeomorph m` is smooth from the half-space model to the
product model. -/
theorem contMDiffOn_halfSpaceProdHomeomorph_symm (m : ℕ) (k : WithTop ℕ∞)
    (s : Set (EuclideanHalfSpace (m + 1))) :
    ContMDiffOn (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) k (halfSpaceProdHomeomorph m).symm s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      ((WithLp.toLp 2 fun _ => y.ofLp 0 : EuclideanSpace ℝ (Fin 1)),
        (WithLp.toLp 2 (Fin.tail y.ofLp) : EuclideanSpace ℝ (Fin m))))
    (halfSpaceProdHomeomorph m).symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk ?_ ?_)
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2

/-- The hypothesis of `ModelChange` for `halfSpaceProdHomeomorph m`, which is defined
everywhere. -/
theorem chartAt_mem_source_halfSpaceProdHomeomorph (m : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) P] (x : P) :
    chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) x x ∈
      (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A space charted over `[0, ∞) × ℝ^m` (such as `[0, 1] × M` or `[0, ∞) × M` for an
`m`-manifold `M` without boundary), charted instead over the half-space of dimension `m + 1`
through `halfSpaceProdHomeomorph m`. -/
abbrev ProdOverHalfSpace (m : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) P] : Type _ :=
  ModelChange (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph P
    (chartAt_mem_source_halfSpaceProdHomeomorph m P)

namespace ProdOverHalfSpace

variable (m : ℕ) (P : Type*) [TopologicalSpace P]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) P]

instance instIsManifold {k : WithTop ℕ∞} [IsManifold ((𝓡∂ 1).prod (𝓡 m)) k P] :
    IsManifold (𝓡∂ (m + 1)) k (ProdOverHalfSpace m P) :=
  ModelChange.isManifold ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
    (ψ := (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdHomeomorph m k _) (contMDiffOn_halfSpaceProdHomeomorph_symm m k _)
    P _

/-- The identity of `P`, as a diffeomorphism onto `ProdOverHalfSpace m P`. -/
noncomputable def diffeomorph (k : WithTop ℕ∞) [IsManifold ((𝓡∂ 1).prod (𝓡 m)) k P] :
    P ≃ₘ^k⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ ProdOverHalfSpace m P :=
  ModelChange.diffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
    (ψ := (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdHomeomorph m k _) (contMDiffOn_halfSpaceProdHomeomorph_symm m k _)
    P _

/-- The boundary of `ProdOverHalfSpace m P` is the boundary of `P`. -/
theorem boundary_eq [IsManifold ((𝓡∂ 1).prod (𝓡 m)) 1 P] :
    (𝓡∂ (m + 1)).boundary (ProdOverHalfSpace m P) =
      ModelChange.equiv _ P _ '' ((𝓡∂ 1).prod (𝓡 m)).boundary P :=
  ModelChange.boundary_eq (ψ := (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdHomeomorph m 1 _)
    (contMDiffOn_halfSpaceProdHomeomorph_symm m 1 _) one_ne_zero P _

end ProdOverHalfSpace

/-! ### The product of the line with `ℝ^m`, as the open half-space of dimension `m + 1` -/

/-- The open embedding of `ℝ × ℝ^m` into the half-space of dimension `m + 1`, onto the open
half-space, that applies the exponential to the line coordinate and puts it first:
`(s, v) ↦ (exp s, v 0, …, v (m - 1))`. -/
noncomputable def realProdHalfSpace (m : ℕ) :
    OpenPartialHomeomorph (ModelProd ℝ (EuclideanSpace ℝ (Fin m)))
      (EuclideanHalfSpace (m + 1)) where
  toFun p := ⟨WithLp.toLp 2 (Fin.cons (Real.exp p.1) p.2.ofLp), by
    simpa using (Real.exp_pos p.1).le⟩
  invFun x := (Real.log (x.val 0), WithLp.toLp 2 (Fin.tail x.val.ofLp))
  source := univ
  target := {x | 0 < x.val 0}
  map_source' p _ := by
    simpa using Real.exp_pos p.1
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  right_inv' x hx := by
    refine Subtype.ext ?_
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using Real.exp_log hx
    · simp [Fin.tail]
  open_source := isOpen_univ
  open_target :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact Real.continuous_exp.comp continuous_fst
    · simp only [Fin.cons_succ]
      exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine Real.continuousOn_log.comp
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousOn ?_
      intro x hx
      exact ne_of_gt hx
    · refine Continuous.continuousOn ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

/-- The coordinate `0` of `realProdHalfSpace m (s, v)` is `exp s`. -/
theorem realProdHalfSpace_apply_zero (m : ℕ) (p : ModelProd ℝ (EuclideanSpace ℝ (Fin m))) :
    (realProdHalfSpace m p).val 0 = Real.exp p.1 := by
  simp [realProdHalfSpace]

/-- The later coordinates of `realProdHalfSpace m (s, v)` are those of `v`. -/
theorem realProdHalfSpace_apply_succ (m : ℕ) (p : ModelProd ℝ (EuclideanSpace ℝ (Fin m)))
    (j : Fin m) : (realProdHalfSpace m p).val j.succ = p.2 j := by
  simp [realProdHalfSpace]

/-- `realProdHalfSpace m` is smooth from the product model to the half-space model. -/
theorem contMDiffOn_realProdHalfSpace (m : ℕ) (k : WithTop ℕ∞) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) k (realProdHalfSpace m)
      (realProdHalfSpace m).source := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      WithLp.toLp 2 (Fin.cons (Real.exp p.1) p.2.ofLp : Fin (m + 1) → ℝ))
    (realProdHalfSpace m).continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact Real.contDiff_exp.comp contDiff_fst
  · simp only [Fin.cons_succ]
    exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_snd

/-- The inverse of `realProdHalfSpace m` is smooth on the open half-space. -/
theorem contMDiffOn_realProdHalfSpace_symm (m : ℕ) (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) k (realProdHalfSpace m).symm
      (realProdHalfSpace m).target := by
  refine contMDiffOn_of_model_eq (U := {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0})
    (Φ := fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      (Real.log (y.ofLp 0), (WithLp.toLp 2 (Fin.tail y.ofLp) : EuclideanSpace ℝ (Fin m))))
    (realProdHalfSpace m).symm.continuousOn ?_ ?_ fun x _ => rfl
  · refine ContDiffOn.prodMk ?_ ?_
    · exact (contDiff_piLp_apply 2 (i := (0 : Fin (m + 1)))).contDiffOn.log
        fun y hy => ne_of_gt hy
    · exact ContDiff.contDiffOn (contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

/-- The hypothesis of `ModelChange` for `realProdHalfSpace m`, which is defined everywhere. -/
theorem chartAt_mem_source_realProdHalfSpace (m : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) P] (x : P) :
    chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) x x ∈ (realProdHalfSpace m).source :=
  mem_univ _

/-- A space charted over `ℝ × ℝ^m` (such as `ℝ × M` for an `m`-manifold `M` without boundary),
charted instead over the half-space of dimension `m + 1` through `realProdHalfSpace m`. Its
charts take values in the open half-space, so it has no boundary. -/
abbrev RealProdOverHalfSpace (m : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) P] : Type _ :=
  ModelChange (realProdHalfSpace m) P (chartAt_mem_source_realProdHalfSpace m P)

namespace RealProdOverHalfSpace

variable (m : ℕ) (P : Type*) [TopologicalSpace P]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) P]

instance instIsManifold {k : WithTop ℕ∞} [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) k P] :
    IsManifold (𝓡∂ (m + 1)) k (RealProdOverHalfSpace m P) :=
  ModelChange.isManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) (contMDiffOn_realProdHalfSpace m k)
    (contMDiffOn_realProdHalfSpace_symm m k) P _

/-- The identity of `P`, as a diffeomorphism onto `RealProdOverHalfSpace m P`. -/
noncomputable def diffeomorph (k : WithTop ℕ∞) [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) k P] :
    P ≃ₘ^k⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓡∂ (m + 1)⟯ RealProdOverHalfSpace m P :=
  ModelChange.diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) (contMDiffOn_realProdHalfSpace m k)
    (contMDiffOn_realProdHalfSpace_symm m k) P _

/-- `RealProdOverHalfSpace m P` has no boundary: its charts take values in the open
half-space. -/
instance instBoundarylessManifold :
    BoundarylessManifold (𝓡∂ (m + 1)) (RealProdOverHalfSpace m P) where
  isInteriorPoint' x := by
    change extChartAt (𝓡∂ (m + 1)) x x ∈ interior (range (𝓡∂ (m + 1)))
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    have h : chartAt (EuclideanHalfSpace (m + 1)) x x ∈ (realProdHalfSpace m).target :=
      (realProdHalfSpace m).map_source (mem_univ _)
    exact h

end RealProdOverHalfSpace

/-! ### Manifolds without boundary over the half-space, as manifolds over `ℝ^m` -/

/-- The inclusion of the open half-space `{x | 0 < x 0}` of `EuclideanHalfSpace m` into `ℝ^m`,
as a partial homeomorphism defined on the open half-space. -/
noncomputable def halfSpaceInterior (m : ℕ) [NeZero m] :
    OpenPartialHomeomorph (EuclideanHalfSpace m) (EuclideanSpace ℝ (Fin m)) where
  toFun := Subtype.val
  invFun := (𝓡∂ m).symm
  source := {x | 0 < x.val 0}
  target := {y | 0 < y 0}
  map_source' _ hx := hx
  map_target' y hy := by
    have hy' : y ∈ range (𝓡∂ m) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact le_of_lt (show 0 < y 0 from hy)
    have : ((𝓡∂ m).symm y).val = y := (𝓡∂ m).right_inv hy'
    simpa [this] using hy
  left_inv' x _ := (𝓡∂ m).left_inv x
  right_inv' y hy := by
    have hy' : y ∈ range (𝓡∂ m) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact le_of_lt (show 0 < y 0 from hy)
    exact (𝓡∂ m).right_inv hy'
  open_source :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := (𝓡∂ m).continuous_symm.continuousOn

/-- `halfSpaceInterior m` is smooth on the open half-space. -/
theorem contMDiffOn_halfSpaceInterior (m : ℕ) [NeZero m] (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ m) (𝓡 m) k (halfSpaceInterior m) (halfSpaceInterior m).source :=
  contMDiffOn_of_model_eq (U := univ) (Φ := id) (halfSpaceInterior m).continuousOn
    contDiff_id.contDiffOn (subset_univ _) fun _ _ => rfl

/-- The inverse of `halfSpaceInterior m` is smooth on its domain `{y | 0 < y 0}`. -/
theorem contMDiffOn_halfSpaceInterior_symm (m : ℕ) [NeZero m] (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡 m) (𝓡∂ m) k (halfSpaceInterior m).symm (halfSpaceInterior m).target :=
  contMDiffOn_of_model_eq (U := univ) (Φ := id) (halfSpaceInterior m).symm.continuousOn
    contDiff_id.contDiffOn (subset_univ _) fun _ hy => (halfSpaceInterior m).right_inv hy

/-- On a manifold without boundary over the half-space, the preferred chart at a point sends it
into the open half-space. -/
theorem chartAt_mem_source_halfSpaceInterior (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace m) M] [BoundarylessManifold (𝓡∂ m) M] (x : M) :
    chartAt (EuclideanHalfSpace m) x x ∈ (halfSpaceInterior m).source := by
  have h : extChartAt (𝓡∂ m) x x ∈ interior (range (𝓡∂ m)) :=
    BoundarylessManifold.isInteriorPoint (I := 𝓡∂ m) (x := x)
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
  exact h

/-- A manifold without boundary charted over the half-space of dimension `m`, charted instead
over `ℝ^m`: each chart is followed by the inclusion of the open half-space. -/
abbrev OverEuclidean (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace m) M] [BoundarylessManifold (𝓡∂ m) M] : Type _ :=
  ModelChange (halfSpaceInterior m) M (chartAt_mem_source_halfSpaceInterior m M)

namespace OverEuclidean

variable (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M] [BoundarylessManifold (𝓡∂ m) M]

instance instIsManifold {k : WithTop ℕ∞} [IsManifold (𝓡∂ m) k M] :
    IsManifold (𝓡 m) k (OverEuclidean m M) :=
  ModelChange.isManifold (𝓡∂ m) (𝓡 m) (contMDiffOn_halfSpaceInterior m k)
    (contMDiffOn_halfSpaceInterior_symm m k) M _

/-- The identity of `M`, as a diffeomorphism onto `OverEuclidean m M`. -/
noncomputable def diffeomorph (k : WithTop ℕ∞) [IsManifold (𝓡∂ m) k M] :
    M ≃ₘ^k⟮𝓡∂ m, 𝓡 m⟯ OverEuclidean m M :=
  ModelChange.diffeomorph (𝓡∂ m) (𝓡 m) (contMDiffOn_halfSpaceInterior m k)
    (contMDiffOn_halfSpaceInterior_symm m k) M _

end OverEuclidean

/-! ### Manifolds over `ℝ^m`, as manifolds without boundary over the half-space -/

/-- `EuclideanHalfSpace.expChart m` is smooth from the model `ℝ^m` to the half-space model. -/
theorem contMDiffOn_expChart (m : ℕ) [NeZero m] (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡 m) (𝓡∂ m) k (EuclideanHalfSpace.expChart m)
      (EuclideanHalfSpace.expChart m).source :=
  contMDiffOn_of_contDiffOn_model (EuclideanHalfSpace.expChart m).continuousOn
    ((EuclideanHalfSpace.contDiffOn_expChart m k).mono inter_subset_right)

/-- The inverse of `EuclideanHalfSpace.expChart m` is smooth on the open half-space. -/
theorem contMDiffOn_expChart_symm (m : ℕ) [NeZero m] (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ m) (𝓡 m) k (EuclideanHalfSpace.expChart m).symm
      (EuclideanHalfSpace.expChart m).target :=
  contMDiffOn_of_contDiffOn_model (EuclideanHalfSpace.expChart m).symm.continuousOn
    (EuclideanHalfSpace.contDiffOn_expChart_symm m k)

/-- The hypothesis of `ModelChange` for `EuclideanHalfSpace.expChart m`, which is defined
everywhere. -/
theorem chartAt_mem_source_expChart (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (x : M) :
    chartAt (EuclideanSpace ℝ (Fin m)) x x ∈ (EuclideanHalfSpace.expChart m).source :=
  mem_univ _

/-- A space charted over `ℝ^m`, `m ≠ 0`, charted instead over the half-space of dimension `m`:
each chart is followed by `EuclideanHalfSpace.expChart m`, which applies the exponential to the
coordinate `0`, so that it takes values in the open half-space. -/
abbrev OverHalfSpace (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] : Type _ :=
  ModelChange (EuclideanHalfSpace.expChart m) M (chartAt_mem_source_expChart m M)

namespace OverHalfSpace

variable (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

instance instIsManifold {k : WithTop ℕ∞} [IsManifold (𝓡 m) k M] :
    IsManifold (𝓡∂ m) k (OverHalfSpace m M) :=
  ModelChange.isManifold (𝓡 m) (𝓡∂ m) (contMDiffOn_expChart m k)
    (contMDiffOn_expChart_symm m k) M _

/-- The identity of `M`, as a diffeomorphism onto `OverHalfSpace m M`. -/
noncomputable def diffeomorph (k : WithTop ℕ∞) [IsManifold (𝓡 m) k M] :
    M ≃ₘ^k⟮𝓡 m, 𝓡∂ m⟯ OverHalfSpace m M :=
  ModelChange.diffeomorph (𝓡 m) (𝓡∂ m) (contMDiffOn_expChart m k)
    (contMDiffOn_expChart_symm m k) M _

/-- `OverHalfSpace m M` has no boundary: its charts take values in the open half-space. -/
instance instBoundarylessManifold : BoundarylessManifold (𝓡∂ m) (OverHalfSpace m M) where
  isInteriorPoint' x := by
    change extChartAt (𝓡∂ m) x x ∈ interior (range (𝓡∂ m))
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    have h : chartAt (EuclideanHalfSpace m) x x ∈ (EuclideanHalfSpace.expChart m).target :=
      (EuclideanHalfSpace.expChart m).map_source (mem_univ _)
    exact h

end OverHalfSpace

end Manifold
