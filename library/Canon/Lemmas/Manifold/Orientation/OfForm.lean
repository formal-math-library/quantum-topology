/-
Orientations of manifolds from continuous nowhere-vanishing forms of top degree.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.LinearAlgebra.Orientation.TopForm

/-!
# Locally constant rays of top-degree forms on a manifold

A field of nonzero alternating forms of top degree on the tangent spaces of a manifold, which
is continuous when read in charts, spans a field of orientations of the tangent spaces that is
locally constant when read in charts (`Manifold.eventually_map_tangentCoordChange_rayOfNeZero`).
This is the standard way to orient a manifold by a volume form.

The file also records the continuity, in charts, of the derivative of a continuously
differentiable map into a normed space (`Manifold.continuousAt_mvfderiv_comp_tangentCoordChange`)
and the continuity of the determinant with respect to a basis, which together give the
continuity of forms such as `(v₁, …, vₙ) ↦ det (ν x, df v₁, …, df vₙ)`.

## Contracting a top-degree form of `ℝⁿ⁺¹` to the unit sphere

Let `D` be an alternating `(n + 1)`-form on `ℝⁿ⁺¹` and `ν` a vector.  Inserting `ν` in the first
slot of `D` and the images under the derivative `dι` of the inclusion of the unit sphere in the
other slots gives an alternating `n`-form `(v₁, …, vₙ) ↦ D (ν, dι v₁, …, dι vₙ)` on the tangent
space of the sphere at `x`.  It is nonzero when `D` is nonzero and `ν` is not orthogonal to `x`
(`Manifold.curryLeft_compLinearMap_mvfderiv_coe_sphere_ne_zero`), and it is continuous in
charts when `ν` depends continuously on `x`
(`Manifold.continuousAt_curryLeft_compLinearMap_mvfderiv_coe_sphere`).
-/

open scoped Manifold Topology
open Module Filter

/-- The determinant with respect to a basis of a finite-dimensional real normed space is a
continuous function of the family of vectors. -/
theorem Module.Basis.continuous_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ V) :
    Continuous fun v : ι → V => e.det v := by
  have h : (fun v : ι → V => e.det v) = fun v : ι → V => (e.toMatrix v).det := by
    funext v
    rw [Basis.det_apply]
  rw [h]
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j => ?_
  have h1 : Continuous fun w : V => e.repr w i :=
    (LinearMap.continuous_of_finiteDimensional
      ((Finsupp.lapply i : (ι →₀ ℝ) →ₗ[ℝ] ℝ).comp (e.repr : V →ₗ[ℝ] ι →₀ ℝ)))
  exact h1.comp (continuous_apply j)

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A field of nonzero alternating forms of top degree on the tangent spaces of a manifold
that is continuous when read in charts spans a locally constant field of orientations: near
every point `x₀`, the derivative of the change of coordinates from the preferred chart at `x`
to the preferred chart at `x₀` carries the ray of the form at `x` to the ray of the form at
`x₀`.  Continuity is required of the values on constant tuples of vectors of the model space,
transported to the tangent space at `x` by the coordinate change. -/
theorem eventually_map_tangentCoordChange_rayOfNeZero [FiniteDimensional ℝ E]
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ) (hω : ∀ x, ω x ≠ 0)
    (hcont : ∀ (x₀ : M) (v : Fin (finrank ℝ E) → E),
      ContinuousAt (fun x => ω x fun i => tangentCoordChange I x₀ x x (v i)) x₀) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        Orientation.map (Fin (finrank ℝ E)) A (rayOfNeZero ℝ (ω x) (hω x)) =
          rayOfNeZero ℝ (ω x₀) (hω x₀) := by
  classical
  let e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀) := Module.finBasis ℝ E
  have he0 : ω x₀ e ≠ 0 := AlternatingMap.apply_basis_ne_zero e (ω x₀) (hω x₀)
  have hval : (ω x₀ fun i => tangentCoordChange I x₀ x₀ x₀ (e i)) = ω x₀ e :=
    congrArg (ω x₀) (funext fun i => tangentCoordChange_self (mem_extChartAt_source x₀))
  have hpos : ∀ᶠ x in 𝓝 x₀,
      0 < (ω x fun i => tangentCoordChange I x₀ x x (e i)) * ω x₀ e := by
    have hc : ContinuousAt
        (fun x => (ω x fun i => tangentCoordChange I x₀ x x (e i)) * ω x₀ e) x₀ :=
      (hcont x₀ e).mul continuousAt_const
    refine hc.eventually (lt_mem_nhds ?_)
    change 0 < (ω x₀ fun i => tangentCoordChange I x₀ x₀ x₀ (e i)) * ω x₀ e
    rw [hval]
    exact mul_self_pos.2 he0
  filter_upwards [hpos, extChartAt_source_mem_nhds (I := I) x₀] with x hx hxs
  have hx0 : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source ∩ (extChartAt I x₀).source :=
    ⟨⟨hxs, mem_extChartAt_source x⟩, hxs⟩
  have hx1 : x ∈ (extChartAt I x).source ∩ (extChartAt I x₀).source ∩ (extChartAt I x).source :=
    ⟨⟨mem_extChartAt_source x, hxs⟩, mem_extChartAt_source x⟩
  let A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀ :=
    LinearEquiv.ofLinearMap (f := (tangentCoordChange I x x₀ x : E →ₗ[ℝ] E))
      (g := (tangentCoordChange I x₀ x x : E →ₗ[ℝ] E))
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp hx0).trans (tangentCoordChange_self hxs))
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp hx1).trans (tangentCoordChange_self (mem_extChartAt_source x)))
  refine ⟨A, fun v => rfl, ?_⟩
  rw [Orientation.map_apply]
  exact (AlternatingMap.rayOfNeZero_eq_iff_mul_pos e _ _ _ _).2 hx

/-- The derivative of a continuously differentiable map from a manifold into a normed space is
continuous when read in charts: precomposed with the derivative of the change of coordinates
from the preferred chart at `x₀` to the preferred chart at `x`, it is a continuous function of
`x` at `x₀` with values in the continuous linear maps from the model vector space. -/
theorem continuousAt_mvfderiv_comp_tangentCoordChange {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → F} {x₀ : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 1 f x₀) :
    ContinuousAt (fun x => (mvfderiv I f x).comp (tangentCoordChange I x₀ x x)) x₀ := by
  have h1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) 0
      (inTangentCoordinates I 𝓘(ℝ, F) id f (mfderiv I 𝓘(ℝ, F) f) x₀) x₀ :=
    hf.mfderiv_const (m := 0) le_rfl
  refine h1.continuousAt.congr ?_
  filter_upwards [chart_source_mem_nhds H x₀] with x hx
  have hy : f x ∈ (chartAt F (f x₀)).source := by
    rw [chartAt_self_eq]
    exact Set.mem_univ _
  have h2 := inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, F)) (id : M → M) f
    (fun x => (mfderiv I 𝓘(ℝ, F) f x : E →L[ℝ] F)) (x₀ := x₀) (x := x) hx hy
  have h3 : (tangentBundleCore 𝓘(ℝ, F) F).coordChange (achart F (f x)) (achart F (f x₀)) (f x) =
      ContinuousLinearMap.id ℝ F := tangentBundleCore_coordChange_model_space _ _ _
  rw [h3] at h2
  exact h2

end Manifold

namespace Manifold

/-- For a nonzero alternating `(n + 1)`-form `D` on `ℝⁿ⁺¹`, a point `x` of the unit sphere and a
vector `ν` not orthogonal to `x`, the `n`-form `(v₁, …, vₙ) ↦ D (ν, dι v₁, …, dι vₙ)` on the
tangent space of the sphere at `x` is nonzero, for any indexing of its arguments. -/
theorem curryLeft_compLinearMap_mvfderiv_coe_sphere_ne_zero (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (D : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) (hD : D ≠ 0)
    (ν : EuclideanSpace ℝ (Fin (n + 1)))
    (hν : inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) ν ≠ 0)
    (σ : Fin n ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    ((D.curryLeft ν).compLinearMap
      (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x).toLinearMap).domDomCongr σ ≠ 0 := by
  classical
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  intro h0
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x) :=
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))
  have h1 : D (Fin.cons ν fun j : Fin n =>
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x (b (σ j))) = 0 := by
    have h2 := congrArg (fun f : TangentSpace (𝓡 n) x
      [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))]→ₗ[ℝ] ℝ => f b) h0
    exact h2
  have hinj : Function.Injective (mvfderiv (𝓡 n) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x) :=
    injective_mvfderiv_subtypeVal_sphere x
  have hrange : (mvfderiv (𝓡 n) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x).range =
      (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ :=
    range_mvfderiv_subtypeVal x
  have hli : LinearIndependent ℝ (Fin.cons ν fun j : Fin n =>
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x (b (σ j))) := by
    rw [linearIndependent_finCons]
    constructor
    · exact (b.linearIndependent.comp _ σ.injective).map'
        (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    · intro hx
      have hsub : Submodule.span ℝ (Set.range fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x (b (σ j))) ≤
          (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [← hrange]
        exact ⟨_, rfl⟩
      exact hν (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hsub hx))
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  have hne := AlternatingMap.apply_basis_ne_zero
    (basisOfLinearIndependentOfCardEqFinrank hli hcard) D hD
  rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hne
  exact hne h1

/-- For an alternating `(n + 1)`-form `D` on `ℝⁿ⁺¹` and a continuous field `ν` of vectors of
`ℝⁿ⁺¹` along the unit sphere, the `n`-forms `(v₁, …, vₙ) ↦ D (ν x, dι v₁, …, dι vₙ)` on the
tangent spaces of the sphere are continuous when read in charts. -/
theorem continuousAt_curryLeft_compLinearMap_mvfderiv_coe_sphere (n : ℕ)
    (D : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ)
    (ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
    (hν : Continuous ν) (σ : Fin n ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (((D.curryLeft (ν x)).compLinearMap
        (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x).toLinearMap).domDomCongr σ)
        fun i => tangentCoordChange (𝓡 n) x₀ x x (v i)) x₀ := by
  classical
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hι : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x₀ :=
    contMDiff_coe_sphere x₀
  have hL := continuousAt_mvfderiv_comp_tangentCoordChange hι
  have hfam : ContinuousAt (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (Fin.cons (ν x) fun j : Fin n =>
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x (tangentCoordChange (𝓡 n) x₀ x x (v (σ j))) :
        Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))) x₀ := by
    rw [continuousAt_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact hν.continuousAt
    · simp only [Fin.cons_succ]
      exact hL.clm_apply continuousAt_const
  have hD : Continuous fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) => D w := by
    have h1 : (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) => D w) = fun w =>
        D (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis *
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det w := by
      funext w
      conv_lhs => rw [D.eq_smul_basis_det (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis]
      rfl
    rw [h1]
    exact continuous_const.mul (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.continuous_det
  exact hD.continuousAt.comp hfam

end Manifold
