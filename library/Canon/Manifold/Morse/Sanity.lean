import Canon.Manifold.Morse
import Canon.Geometry.Manifold.Jet.Transversality
import Canon.Lemmas.Manifold.BoundaryChart
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Analysis.SecondDerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Tests for non-degenerate critical points and the index

Examples: the origin for `t²`, for `x² + y²` and for the saddle `x² - y²`; on the closed
half-plane `{y | 0 ≤ y 0}`, the interior point `(1, 0)` for `(y₀ - 1)² - y₁²`.
Non-examples: `t³` at the origin (critical, degenerate), `t²` at `1` (not critical), `x²` and
`± x² + y³` as functions on the plane (degenerate), constant functions; every point of the
boundary, for instance the origin of the half-plane for `y₀² + y₁²` and for `± y₀ ± y₁²`.
Properties: on a normed space the notion is the one of multivariable calculus; in one variable
it reads `f' = 0`, `f'' ≠ 0`; for a function of class `C²` it does not depend on the chart; for
smooth functions it is the notion `Manifold.IsNondegenerateCriticalPoint` of the jet spaces at
interior points; the notion is invariant under adding a constant and under `f ↦ -f`; a
non-degenerate critical point is isolated among the critical points, so that on a compact manifold
without boundary a smooth function with non-degenerate critical points has finitely many of them;
the Hessian of a `C²` function is symmetric at interior points, and non-degeneracy is the
non-vanishing of its determinant in a basis; the Morse lemma in the plane; on a compact surface
without boundary every smooth function is a limit of functions with non-degenerate critical
points; in dimension one a non-degenerate critical point is a local minimum, of index `0`, or a
local maximum, of index `1`.

The index: the index of `a x² + b y²` at the origin of the plane is the number of negative
coefficients (`0` for the minimum `x² + y²`, `1` for the saddle `x² - y²`, `2` for the maximum
`-x² - y²`, `1` for the degenerate `-x²`); on the line `-t²` has index `1` at the origin, where its
Hessian is `-2`; the birth–death form `ε x² + y³` has index `1` or `0` at the origin according to
the sign of `ε`; in every dimension the normal form of the Morse lemma
`c - x₁² - … - x_m² + x_{m+1}² + … + x_n²` has a non-degenerate critical point of index `m` at the
origin; the squared norm of a Euclidean space has index `0`; the index is at most the dimension; at
an interior point it is Mathlib's `sigNeg` of the Hessian, the number of negative coefficients in
any diagonalisation, the number of negative eigenvalues of a self-adjoint operator `A` for the
function `v ↦ ⟪A v, v⟫ / 2`, and on a finite-dimensional model space the largest dimension of a
negative definite subspace; it is computed in any local parametrisation, and the indices of `f` and
of `c - f` at a non-degenerate critical point in the interior add up to the dimension.  At a
boundary point the index is that of the restriction to the boundary: on the closed half-plane the
origin has index `0` for `± y₀ + y₁²` and `1` for `± y₀ - y₁²` (the four types `0±`, `1±`), and
index `1` for `y₀ - y₀² - y₁²`, whose Hessian is negative definite on the plane; for a polynomial of
degree two it is `1` or `0` according to the sign of the coefficient of `y₁²`, and reversing the
function exchanges the two values; in every dimension the index at the origin of
`a y₀ + ε₀ y₀² + … + ε_{n-1} y_{n-1}²` is the number of negative `ε_i` with `i ≠ 0`; on the closed
half-space it is the index of the restriction of the function to the boundary hyperplane, the
largest dimension of a negative definite subspace of this hyperplane; on a manifold modelled on the
closed half-space it is at most the dimension of the boundary and, where the restriction to the
boundary is critical, it does not depend on the chart, for functions of class `C²`; the Hessian of
such a function is symmetric at boundary points too, and where it is non-degenerate on the tangent
directions of the boundary the indices of `f` and of `c - f` add up to the dimension of the boundary.  Outside the
domain of the notions: the index is `0` on an infinite-dimensional model space and where the second
derivative does not exist, and such a point is not a non-degenerate critical point.
-/

namespace Manifold

namespace MorseSanity

open scoped Manifold ContDiff
open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Normed spaces -/

/-- On a normed space, with its identity chart, a non-degenerate critical point is a point where
the function is differentiable, its derivative vanishes and its second derivative is a
non-degenerate bilinear form. -/
theorem isNondegenerateCriticalPoint_normedSpace_iff [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} :
    IsNondegenerateCriticalPointB 𝓘(ℝ, E) f x ↔
      (DifferentiableAt ℝ f x ∧ fderiv ℝ f x = 0) ∧
        ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ f) x u v ≠ 0 :=
  isNondegenerateCriticalPoint_iff_fderiv

/-- In one variable: `f' (x) = 0` and `f'' (x) ≠ 0`. -/
theorem isNondegenerateCriticalPoint_real_iff {f : ℝ → ℝ} {x : ℝ} :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) f x ↔
      (DifferentiableAt ℝ f x ∧ deriv f x = 0) ∧ deriv (deriv f) x ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_fderiv]
  have h1 : fderiv ℝ f x = 0 ↔ deriv f x = 0 := by
    constructor
    · intro h; simp [← fderiv_apply_one_eq_deriv, h]
    · intro h; ext; simp [fderiv_eq_smul_deriv, h]
  rw [h1]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h 1 one_ne_zero
    rw [SecondDerivative.fderiv_fderiv_real] at hv
    exact fun h0 => hv (by rw [h0, mul_zero])
  · intro h u hu
    exact ⟨1, by rw [SecondDerivative.fderiv_fderiv_real]; simp [hu, h]⟩

/-- The origin is a non-degenerate critical point of the quadratic function `v ↦ B v v` exactly
when the symmetric bilinear form `(u, v) ↦ B u v + B v u` is non-degenerate. -/
theorem isNondegenerateCriticalPoint_bilin_self_iff [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    IsNondegenerateCriticalPointB 𝓘(ℝ, E) (fun v => B v v) 0 ↔
      ∀ u : E, u ≠ 0 → ∃ v : E, B u v + B v u ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_fderiv, SecondDerivative.fderiv_fderiv_bilin_self,
    SecondDerivative.fderiv_bilin_self]
  have hd : DifferentiableAt ℝ (fun v => B v v) 0 :=
    (SecondDerivative.hasFDerivAt_bilin_self B 0).differentiableAt
  simp [hd]

/-! ### Examples and non-examples -/

/-- Example. The origin is a non-degenerate critical point of `t ↦ t²`. -/
theorem isNondegenerateCriticalPoint_sq :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 0 := by
  rw [isNondegenerateCriticalPoint_real_iff]
  have h1 : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
    funext t; simp
  rw [h1]
  have h2 : deriv (fun t : ℝ => 2 * t) = fun _ => 2 := by
    funext t; simp
  rw [h2]
  exact ⟨⟨by fun_prop, by simp⟩, by norm_num⟩

/-- Non-example. The point `1` is not a critical point of `t ↦ t²`. -/
theorem not_isNondegenerateCriticalPoint_sq_one :
    ¬ IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 1 := by
  rw [isNondegenerateCriticalPoint_real_iff]
  have h1 : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
    funext t; simp
  rw [h1]
  rintro ⟨⟨-, h⟩, -⟩
  norm_num at h

/-- Non-example. The origin is a critical point of `t ↦ t³`, but a degenerate one. -/
theorem not_isNondegenerateCriticalPoint_cube :
    IsCriticalPoint 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 3) 0 ∧
      ¬ IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 3) 0 := by
  have h1 : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have h2 : deriv (fun t : ℝ => 3 * t ^ 2) = fun t => 6 * t := by
    funext t
    have : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))
    rw [this.deriv]; ring
  constructor
  · rw [isCriticalPoint_iff_fderiv]
    refine ⟨by fun_prop, ?_⟩
    ext
    simp [fderiv_eq_smul_deriv]
  · rw [isNondegenerateCriticalPoint_real_iff, h1, h2]
    rintro ⟨-, h⟩
    norm_num at h

/-- Non-example. A constant function has only degenerate critical points. -/
theorem not_isNondegenerateCriticalPoint_const (c x : ℝ) :
    ¬ IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (fun _ : ℝ => c) x := by
  rw [isNondegenerateCriticalPoint_real_iff]
  rintro ⟨-, h⟩
  simp at h

/-- Example. The origin is a non-degenerate critical point (a minimum) of `x² + y²`. -/
theorem isNondegenerateCriticalPoint_sq_add_sq :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) 0 := by
  have h : (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) = fun v =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) v v := by
    funext p; simp [sq]
  rw [h, isNondegenerateCriticalPoint_bilin_self_iff]
  intro u hu
  refine ⟨u, ?_⟩
  have h2 : 0 < u.1 * u.1 + u.2 * u.2 := by
    rcases ne_or_eq u.1 0 with h1 | h1
    · linarith [mul_self_pos.2 h1, mul_self_nonneg u.2]
    · have h3 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
      linarith [mul_self_pos.2 h3, mul_self_nonneg u.1]
  simp
  linarith

/-- Example. The origin is a non-degenerate critical point (a saddle) of `x² - y²`. -/
theorem isNondegenerateCriticalPoint_sq_sub_sq :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) 0 := by
  have h : (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) = fun v =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) v v := by
    funext p; simp [sq]
  rw [h, isNondegenerateCriticalPoint_bilin_self_iff]
  intro u hu
  refine ⟨(u.1, -u.2), ?_⟩
  have h2 : 0 < u.1 * u.1 + u.2 * u.2 := by
    rcases ne_or_eq u.1 0 with h1 | h1
    · linarith [mul_self_pos.2 h1, mul_self_nonneg u.2]
    · have h3 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
      linarith [mul_self_pos.2 h3, mul_self_nonneg u.1]
  simp
  linarith

/-- Non-example. As a function on the plane, `x²` has a degenerate critical point at the origin:
its Hessian is not zero, but it vanishes on the `y`-axis. -/
theorem not_isNondegenerateCriticalPoint_sq_fst :
    ¬ IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2) 0 := by
  have h : (fun p : ℝ × ℝ => p.1 ^ 2) = fun v =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) v v := by
    funext p; simp [sq]
  rw [h, isNondegenerateCriticalPoint_bilin_self_iff]
  intro hnd
  obtain ⟨v, hv⟩ := hnd (0, 1) (by simp)
  simp at hv

/-- Non-example. For every real `ε`, in particular for `ε = 1` and `ε = -1`, the origin of the
plane is a critical point of `ε x² + y³`, but a degenerate one: the Hessian vanishes on the
`y`-axis. -/
theorem not_isNondegenerateCriticalPoint_sq_add_cube (ε : ℝ) :
    IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => ε * p.1 ^ 2 + p.2 ^ 3) 0 ∧
      ¬ IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => ε * p.1 ^ 2 + p.2 ^ 3) 0 := by
  have h1 : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    fun p => hasFDerivAt_fst
  have h2 : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p => hasFDerivAt_snd
  have hd : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => ε * p.1 ^ 2 + p.2 ^ 3)
      ((2 * ε * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    refine ((((h1 p).pow 2).const_mul ε).add ((h2 p).pow 3)).congr_fderiv ?_
    ext
    · simp; ring
    · simp
  have hfd : fderiv ℝ (fun p : ℝ × ℝ => ε * p.1 ^ 2 + p.2 ^ 3) = fun p =>
      (2 * ε * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := funext fun p => (hd p).fderiv
  constructor
  · rw [isCriticalPoint_iff_fderiv]
    exact ⟨(hd 0).differentiableAt, by rw [hfd]; simp⟩
  · rw [isNondegenerateCriticalPoint_iff_fderiv, hfd]
    rintro ⟨-, h⟩
    obtain ⟨v, hv⟩ := h (0, 1) (by simp)
    have h3 : HasFDerivAt (fun p : ℝ × ℝ => (2 * ε * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (((2 * ε) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((3 : ℝ) • ((2 • (0 : ℝ × ℝ).2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 :=
      (((h1 0).const_mul (2 * ε)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
        ((((h2 0).pow 2).const_mul (3 : ℝ)).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
    rw [h3.fderiv] at hv
    simp at hv

/-! ### Independence of the chart -/

/-- Property. At an interior point `x` and for `f` of class `C²` at `x`, the condition does not
depend on the chart: for every chart `e` of the atlas around `x`, the point `x` is a
non-degenerate critical point of `f` if and only if its image is a non-degenerate critical
point, in the sense of multivariable calculus, of `f` read in the chart `e`. -/
theorem isNondegenerateCriticalPoint_iff_of_mem_atlas [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M}
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) (hx : x ∈ e.source)
    (hint : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    IsNondegenerateCriticalPointB I f x ↔
      IsNondegenerateCriticalPointB 𝓘(ℝ, E) (f ∘ (e.extend I).symm) (e.extend I x) := by
  have hc : chartAt H x ∈ atlas H M := chart_mem_atlas H x
  have hxc : x ∈ (chartAt H x).source := mem_chart_source H x
  have hφ : extChartAt I x = (chartAt H x).extend I := rfl
  -- the images of `x` in both charts are interior points of the range of the model
  have hrp : range I ∈ 𝓝 (extChartAt I x x) := range_mem_nhds_isInteriorPoint hint
  have hrpe : range I ∈ 𝓝 (e.extend I x) := by
    have h := (I.isInteriorPoint_iff_of_mem_atlas (n := 2) (by norm_num) he hx).1 hint
    exact mem_of_superset (mem_interior_iff_mem_nhds.1 h) (e.extend_target_subset_range (I := I))
  -- the transition maps
  have hψ : ContDiffAt ℝ 2 (I.extendCoordChange e (chartAt H x)) (e.extend I x) :=
    (I.contDiffWithinAt_extendCoordChange' (IsManifold.subset_maximalAtlas he)
      (IsManifold.subset_maximalAtlas hc) hx hxc).contDiffAt hrpe
  have hχ : ContDiffAt ℝ 2 (I.extendCoordChange (chartAt H x) e) (extChartAt I x x) :=
    (I.contDiffWithinAt_extendCoordChange' (IsManifold.subset_maximalAtlas hc)
      (IsManifold.subset_maximalAtlas he) hxc hx).contDiffAt hrp
  have hψp : I.extendCoordChange e (chartAt H x) (e.extend I x) = extChartAt I x x := by
    simp [ModelWithCorners.extendCoordChange, e.left_inv hx]
  have hs1 : (I.extendCoordChange e (chartAt H x)).source ∈ 𝓝 (e.extend I x) :=
    nhds_of_nhdsWithin_of_nhds hrpe (I.extendCoordChange_source_mem_nhdsWithin' hx hxc)
  have hs2 : (I.extendCoordChange (chartAt H x) e).source ∈ 𝓝 (extChartAt I x x) :=
    nhds_of_nhdsWithin_of_nhds hrp (I.extendCoordChange_source_mem_nhdsWithin' hxc hx)
  have h1 : I.extendCoordChange (chartAt H x) e ∘ I.extendCoordChange e (chartAt H x)
      =ᶠ[𝓝 (e.extend I x)] id := by
    filter_upwards [hs1] with y hy
    exact (I.extendCoordChange e (chartAt H x)).left_inv hy
  have h2 : I.extendCoordChange e (chartAt H x) ∘ I.extendCoordChange (chartAt H x) e
      =ᶠ[𝓝 (I.extendCoordChange e (chartAt H x) (e.extend I x))] id := by
    rw [hψp]
    filter_upwards [hs2] with y hy
    exact (I.extendCoordChange (chartAt H x) e).left_inv hy
  -- the function in the preferred chart
  have hg : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hf).2
    have hw : extChartAt 𝓘(ℝ, ℝ) (f x) ∘ f ∘ (extChartAt I x).symm =
        f ∘ (extChartAt I x).symm := by
      ext y; simp [chartAt_self_eq]
    rw [hw] at h
    exact h.contDiffAt hrp
  have hge : f ∘ (e.extend I).symm =ᶠ[𝓝 (e.extend I x)]
      (f ∘ (extChartAt I x).symm) ∘ I.extendCoordChange e (chartAt H x) := by
    filter_upwards [hs1] with y hy
    have hy' : (e.extend I).symm y ∈ (extChartAt I x).source := by
      simpa [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source] using hy.2
    simp only [Function.comp_apply, ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans]
    rw [← hφ, (extChartAt I x).left_inv hy']
  rw [isNondegenerateCriticalPoint_iff_of_eventuallyEq hint hg (EventuallyEq.refl _ _),
    isNondegenerateCriticalPoint_iff_fderiv, ← hψp,
    ← SecondDerivative.nondegenerate_comp_iff hψ
      (by rw [hψp]; exact hχ.differentiableAt (by norm_num)) (by rw [hψp]; exact hg) h1 h2]
  have hd : DifferentiableAt ℝ (f ∘ (e.extend I).symm) (e.extend I x) := by
    have : DifferentiableAt ℝ ((f ∘ (extChartAt I x).symm) ∘ I.extendCoordChange e (chartAt H x))
        (e.extend I x) :=
      ((hψp ▸ hg).differentiableAt (by norm_num)).comp _ (hψ.differentiableAt (by norm_num))
    exact this.congr_of_eventuallyEq hge
  rw [hge.fderiv_eq, hge.fderiv.fderiv_eq]
  exact ⟨fun h => ⟨⟨hd, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-! ### Boundary points -/

/-- Value. At a boundary point of a manifold modelled on the closed half-space `{y | 0 ≤ y 0}`,
the directions tangent to the boundary are the vectors of the boundary hyperplane `v 0 = 0`. -/
theorem boundaryDirections_eq_of_isBoundaryPoint {n : ℕ} [NeZero n] {W : Type*}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W] {x : W}
    (hx : (𝓡∂ n).IsBoundaryPoint x) : boundaryDirections (𝓡∂ n) x = {v | v 0 = 0} :=
  boundaryDirections_halfSpace hx

/-- Value. At an interior point no vector is a direction tangent to the boundary. -/
theorem boundaryDirections_eq_empty_of_isInteriorPoint {x : M} (hx : I.IsInteriorPoint x) :
    boundaryDirections I x = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv => ?_
  have h0 := (show ∀ᶠ t : ℝ in 𝓝 0, extChartAt I x x + t • v ∈ frontier (range I) from
    hv).self_of_nhds
  rw [zero_smul, add_zero] at h0
  exact h0.2 hx

/-- Property. No point of the boundary is a non-degenerate critical point, whatever the
function. -/
theorem not_isNondegenerateCriticalPoint_of_mem_boundary [FiniteDimensional ℝ E] [IsManifold I 2 M]
    (f : M → ℝ) {x : M} (hx : I.IsBoundaryPoint x) : ¬ IsNondegenerateCriticalPointB I f x :=
  not_isNondegenerateCriticalPoint_of_isBoundaryPoint hx

/-- Value. On the closed half-plane, with values `a y₀ + b y₀² + c y₁²`, the origin is never a
non-degenerate critical point: not for `y₀² + y₁²`, whose differential vanishes there and whose
Hessian is non-degenerate, and not for `± y₀ ± y₁²`, critical on the boundary line only. -/
theorem not_isNondegenerateCriticalPoint_halfPlane_origin (a b c : ℝ) :
    ¬ IsNondegenerateCriticalPointB (𝓡∂ 2)
      (fun y : EuclideanHalfSpace 2 => a * y.1 0 + b * y.1 0 ^ 2 + c * y.1 1 ^ 2)
      ⟨0, le_rfl⟩ := by
  refine not_isNondegenerateCriticalPoint_of_isBoundaryPoint ?_
  refine isBoundaryPoint_halfSpace_iff.2 ?_
  simp [chartAt_self_eq]

/-- Example (a surface with boundary). On the closed half-plane, the interior point `(1, 0)` is a
non-degenerate critical point, a saddle, of `(y₀ - 1)² - y₁²`. -/
theorem isNondegenerateCriticalPoint_halfPlane_saddle :
    IsNondegenerateCriticalPointB (𝓡∂ 2)
      (fun y : EuclideanHalfSpace 2 => (y.1 0 - 1) ^ 2 - y.1 1 ^ 2)
      ⟨EuclideanSpace.single 0 1, by simp⟩ := by
  set p : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 0 1, by simp⟩ with hp
  set π : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i with hπ
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (z 0 - 1) ^ 2 - z 1 ^ 2 with hg
  have hpt : extChartAt (𝓡∂ 2) p p = p.1 := by simp [chartAt_self_eq]
  have hint : (𝓡∂ 2).IsInteriorPoint p := by
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 fun hb => ?_
    have h := isBoundaryPoint_halfSpace_iff.1 hb
    rw [hpt] at h
    simp [hp] at h
  have hd : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt g ((2 * (z 0 - 1)) • π 0 - (2 * z 1) • π 1) z := by
    intro z
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 0 - 1) (π 0) z :=
      (π 0).hasFDerivAt.sub_const 1
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 1) (π 1) z := (π 1).hasFDerivAt
    exact ((h0.pow 2).sub (h1.pow 2)).congr_fderiv (by simp)
  have hd2 : HasFDerivAt (fderiv ℝ g)
      (((2 : ℝ) • π 0).smulRight (π 0) - ((2 : ℝ) • π 1).smulRight (π 1)) p.1 := by
    rw [show fderiv ℝ g = fun z => (2 * (z 0 - 1)) • π 0 - (2 * z 1) • π 1 from
      funext fun z => (hd z).fderiv]
    exact ((((π 0).hasFDerivAt.sub_const 1).const_mul 2).smul_const (π 0)).sub
      (((π 1).hasFDerivAt.const_mul 2).smul_const (π 1))
  have hev : (fun y : EuclideanHalfSpace 2 => g y.1) ∘ (extChartAt (𝓡∂ 2) p).symm
      =ᶠ[𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) p p)] g :=
    eventuallyEq_of_eventually_eq_comp (Eventually.of_forall fun y => by simp [chartAt_self_eq])
  have hg2 : ContDiff ℝ 2 g :=
    (((π 0).contDiff.sub contDiff_const).pow 2).sub ((π 1).contDiff.pow 2)
  rw [isNondegenerateCriticalPoint_iff_of_eventuallyEq hint hg2.contDiffAt hev, hpt,
    (hd p.1).fderiv, hd2.fderiv]
  refine ⟨by simp [hp], fun u hu => ?_⟩
  by_cases h0 : u 0 = 0
  · refine ⟨EuclideanSpace.single 1 1, fun h => hu ?_⟩
    have h1 : u 1 = 0 := by simpa [hπ, h0] using h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · exact ⟨EuclideanSpace.single 0 1, by simpa [hπ] using h0⟩

/-- Link. At an interior point, and for a smooth function, the notion is the one of the jet
spaces, `Manifold.IsNondegenerateCriticalPoint`: the `2`-jet is critical and its Hessian has
corank `0`. -/
theorem isNondegenerateCriticalPointB_iff_jet [FiniteDimensional ℝ E] [IsManifold I 2 M]
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {x : M} (hx : I.IsInteriorPoint x) :
    IsNondegenerateCriticalPointB I f x ↔ IsNondegenerateCriticalPoint I f x := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := f.contMDiff.mdifferentiableAt (by simp)
  have hH : hessian I f x = chartHessianB I f x := by
    rw [hessian, chartHessianB, writtenInExtChartAt_real]
  have hdual : Module.finrank ℝ E ≤ Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ),
      Subspace.dual_finrank_eq]
  have hrank : (hessian I f x : E →ₗ[ℝ] E →L[ℝ] ℝ) ∈ LinearMap.corankLocus ℝ E (E →L[ℝ] ℝ) 0 ↔
      ∀ u : E, u ≠ 0 → ∃ v : E, chartHessianB I f x u v ≠ 0 := by
    change Module.finrank ℝ (LinearMap.range (hessian I f x : E →ₗ[ℝ] E →L[ℝ] ℝ)) + 0 =
      min (Module.finrank ℝ E) (Module.finrank ℝ (E →L[ℝ] ℝ)) ↔ _
    have h := LinearMap.finrank_range_add_finrank_ker (hessian I f x : E →ₗ[ℝ] E →L[ℝ] ℝ)
    rw [min_eq_left hdual, add_zero,
      show Module.finrank ℝ (LinearMap.range (hessian I f x : E →ₗ[ℝ] E →L[ℝ] ℝ)) =
          Module.finrank ℝ E ↔
        Module.finrank ℝ (LinearMap.ker (hessian I f x : E →ₗ[ℝ] E →L[ℝ] ℝ)) = 0 by omega,
      Submodule.finrank_eq_zero, LinearMap.ker_eq_bot', hH]
    refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
    · by_contra hv
      exact hu (h u (ContinuousLinearMap.ext fun v => by_contra fun hne => hv ⟨v, hne⟩))
    · by_contra hne
      obtain ⟨v, hv⟩ := h u hne
      exact hv (by rw [show chartHessianB I f x u = 0 from hu]; rfl)
  have hcrit : jet I 𝓘(ℝ, ℝ) 2 f x ∈ JetSpace.corankStratum I M one_le_two 1 ↔
      IsCriticalPoint I f x := by
    have hr : ∀ ℓ : E →L[ℝ] ℝ,
        Module.finrank ℝ (LinearMap.range (ℓ : E →ₗ[ℝ] ℝ)) + 1 = 1 ↔ ℓ = 0 := by
      intro ℓ
      rw [Nat.add_eq_right, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact ⟨fun h => ContinuousLinearMap.coe_injective (h.trans rfl), fun h => by rw [h]; rfl⟩
    exact (hr (mfderiv I 𝓘(ℝ, ℝ) f x)).trans ⟨fun h => ⟨hd, h⟩, fun h => h.2⟩
  rw [isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx]
  exact ⟨fun h => ⟨hcrit.2 h.1, hrank.2 h.2⟩, fun ⟨h, h'⟩ => ⟨hcrit.1 h, hrank.1 h'⟩⟩

/-- Property. A point at which the differential vanishes is a non-degenerate critical point
exactly when it is an interior point and the Hessian, read in the preferred chart, is a
non-degenerate bilinear form. -/
theorem isNondegenerateCriticalPoint_iff_of_isCriticalPoint [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M}
    (hc : IsCriticalPoint I f x) :
    IsNondegenerateCriticalPointB I f x ↔
      I.IsInteriorPoint x ∧ ∀ u : E, u ≠ 0 → ∃ v : E, chartHessianB I f x u v ≠ 0 :=
  hc.isNondegenerateCriticalPoint_iff

/-- Link. At a boundary point of a smooth manifold modelled on the closed half-space, the
directions tangent to the boundary, read in the preferred chart, are the vectors of the tangent
space of the boundary `Manifold.boundaryTangentSpace`, which is spanned by the velocities of the
smooth paths in the boundary and does not refer to a chart. -/
theorem mem_boundaryDirections_iff_mem_boundaryTangentSpace {n : ℕ} [NeZero n] {W : Type*}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] {x : W}
    (hx : (𝓡∂ n).IsBoundaryPoint x) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ boundaryDirections (𝓡∂ n) x ↔ v ∈ boundaryTangentSpace (𝓡∂ n) x := by
  rw [boundaryDirections_halfSpace hx, mem_boundaryTangentSpace_iff hx]
  exact Iff.rfl

/-! ### Invariance and isolation -/

/-- Property. The functions `f` and `-f` have the same non-degenerate critical points, at
interior points and at boundary points. -/
theorem isNondegenerateCriticalPoint_neg_iff [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M} :
    IsNondegenerateCriticalPointB I (fun y => -f y) x ↔ IsNondegenerateCriticalPointB I f x := by
  have h : (fun y => -f y) = fun y => 0 - f y := by
    funext y
    rw [zero_sub]
  rw [h]
  exact isNondegenerateCriticalPoint_const_sub_iff 0

/-- Property. Adding a constant to the function does not change its non-degenerate critical
points. -/
theorem isNondegenerateCriticalPoint_add_const_iff [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M} (c : ℝ) :
    IsNondegenerateCriticalPointB I (fun y => f y + c) x ↔ IsNondegenerateCriticalPointB I f x := by
  have h : (fun y => f y + c) = fun y => c - -f y := by
    funext y
    ring
  rw [h, isNondegenerateCriticalPoint_const_sub_iff]
  exact isNondegenerateCriticalPoint_neg_iff I

/-- Property. A non-degenerate critical point of a `C²` function on a finite-dimensional normed
space is isolated: no other point near it is critical. -/
theorem IsNondegenerateCriticalPointB.eventually_not_isCriticalPoint [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (h : IsNondegenerateCriticalPointB 𝓘(ℝ, E) f x)
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝[≠] x, ¬ IsCriticalPoint 𝓘(ℝ, E) f y := by
  rw [isNondegenerateCriticalPoint_iff_fderiv] at h
  filter_upwards [SecondDerivative.eventually_fderiv_ne_zero hf h.1.2 h.2] with y hy hc
  exact hy (isCriticalPoint_iff_fderiv.1 hc).2

/-- Property. On a finite-dimensional manifold, a non-degenerate critical point of a smooth
function that is an interior point is isolated: no other point near it is critical. -/
theorem IsNondegenerateCriticalPointB.eventually_not_isCriticalPoint_of_isInteriorPoint
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {f : M → ℝ} {x : M}
    (h : IsNondegenerateCriticalPointB I f x) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hint : I.IsInteriorPoint x) : ∀ᶠ y in 𝓝[≠] x, ¬ IsCriticalPoint I f y := by
  have hp : extChartAt I x x ∈ interior (extChartAt I x).target :=
    mem_interior_iff_mem_nhds.2 (extChartAt_target_mem_nhds_of_isInteriorPoint hint)
  have hx : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv (I := I) x
  have h' := h
  rw [← hx, isNondegenerateCriticalPoint_extChartAt_symm_iff hf x hp] at h'
  have hg : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    (((contDiffOn_comp_extChartAt_symm hf x).contDiffAt (isOpen_interior.mem_nhds hp))).of_le
      (by norm_cast)
  have hev := SecondDerivative.eventually_fderiv_ne_zero hg h'.1 h'.2
  have ht : Tendsto (extChartAt I x) (𝓝[≠] x) (𝓝[≠] (extChartAt I x x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_extChartAt (I := I) x).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) x),
      self_mem_nhdsWithin] with y hy hne heq
    exact hne ((extChartAt I x).injOn hy (mem_extChartAt_source (I := I) x) heq)
  have hint' : ∀ᶠ y in 𝓝[≠] x, extChartAt I x y ∈ interior (extChartAt I x).target :=
    (ht.mono_right nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds hp)
  filter_upwards [ht.eventually hev, hint',
    nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) x)] with y hy hy' hys hc
  rw [← (extChartAt I x).left_inv hys, isCriticalPoint_extChartAt_symm_iff hf x hy'] at hc
  exact hy hc

/-- Property. On a compact manifold without boundary, a smooth function all of whose critical
points are non-degenerate has finitely many critical points. -/
theorem finite_setOf_isCriticalPoint [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M]
    [BoundarylessManifold I M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ x, IsCriticalPoint I f x → IsNondegenerateCriticalPointB I f x) :
    {x | IsCriticalPoint I f x}.Finite := by
  by_contra hinf
  obtain ⟨p, hp⟩ := (Set.not_finite.1 hinf).exists_accPt_principal
  rw [accPt_iff_frequently_nhdsNE] at hp
  refine hp ?_
  by_cases hc : IsCriticalPoint I f p
  · exact IsNondegenerateCriticalPointB.eventually_not_isCriticalPoint_of_isInteriorPoint I
      (h p hc) hf BoundarylessManifold.isInteriorPoint
  · -- near a point that is not critical, no point is critical
    have hint : extChartAt I p p ∈ interior (extChartAt I p).target :=
      mem_interior_iff_mem_nhds.2 (extChartAt_target_mem_nhds_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint)
    have hpx : (extChartAt I p).symm (extChartAt I p p) = p := extChartAt_to_inv (I := I) p
    have hne : fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p p) ≠ 0 := by
      intro h0
      apply hc
      rw [← hpx]
      exact (isCriticalPoint_extChartAt_symm_iff hf p hint).2 h0
    have hcont : ContinuousAt (fderiv ℝ (f ∘ (extChartAt I p).symm)) (extChartAt I p p) :=
      ((contDiffOn_comp_extChartAt_symm hf p).continuousOn_fderiv_of_isOpen isOpen_interior
        (by simp)).continuousAt (isOpen_interior.mem_nhds hint)
    have hev : ∀ᶠ z in 𝓝 (extChartAt I p p), fderiv ℝ (f ∘ (extChartAt I p).symm) z ≠ 0 ∧
        z ∈ interior (extChartAt I p).target :=
      (hcont.eventually_ne hne).and (isOpen_interior.mem_nhds hint)
    have hev' := (continuousAt_extChartAt (I := I) p).eventually hev
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hev', extChartAt_source_mem_nhds (I := I) p] with y hy hys hcy
    rw [← (extChartAt I p).left_inv hys, isCriticalPoint_extChartAt_symm_iff hf p hy.2] at hcy
    exact hy.1 hcy

/-! ### The Hessian -/

/-- Property. At an interior point where `f` is of class `C²`, the Hessian is a symmetric
bilinear form. -/
theorem chartHessian_symm {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (u v : E) :
    chartHessianB I f x u v = chartHessianB I f x v u :=
  chartHessian_comm hx hf u v

/-- Property. In a basis of a finite-dimensional model space, an interior critical point is
non-degenerate if and only if the matrix of the Hessian has non-zero determinant, that is, full
rank. -/
theorem isNondegenerateCriticalPoint_iff_det_ne_zero [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x) :
    IsNondegenerateCriticalPointB I f x ↔ IsCriticalPoint I f x ∧
      (Matrix.of fun i j => chartHessianB I f x (b i) (b j)).det ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx]
  have hM : Matrix.of (fun i j => chartHessianB I f x (b i) (b j)) =
      LinearMap.toMatrix₂ b b (chartHessianB I f x).toLinearMap₁₂ := by
    ext i j
    rw [LinearMap.toMatrix₂_apply]
    rfl
  rw [hM, ← LinearMap.separatingLeft_iff_det_ne_zero b]
  refine and_congr_right fun _ => ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · by_contra hne
    obtain ⟨v, hv⟩ := h u hne
    exact hv (hu v)
  · by_contra hne
    exact hu (h u fun v => not_not.1 fun hv => hne ⟨v, hv⟩)

/-! ### The Morse lemma and generic functions -/

/-- Property (the Morse lemma in the plane). Near a non-degenerate critical point `y₀`, a smooth
function `g` on the Euclidean plane is, in a suitable smooth chart `φ` centred at `y₀`, its
critical value plus a signed sum of two squares: `g = g y₀ + ε₁ u² + ε₂ w²`. -/
theorem IsNondegenerateCriticalPointB.exists_chart {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin 2)}
    (h : IsNondegenerateCriticalPointB 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g y₀)
    (hg : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y) :
    ∃ (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ)) (ε₁ ε₂ : ℝ),
      y₀ ∈ φ.source ∧ φ y₀ = 0 ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ ε₁ ≤ ε₂ ∧
      ∀ q ∈ φ.target, g (φ.symm q) = g y₀ + ε₁ * q.1 ^ 2 + ε₂ * q.2 ^ 2 := by
  rw [isNondegenerateCriticalPoint_iff_fderiv] at h
  exact MorseLemma.exists_chart hg h.1.2 h.2

/-- Property (generic functions). On a compact surface without boundary, every smooth function
is approximated as closely as wanted by smooth functions all of whose critical points are
non-degenerate. -/
theorem exists_forall_isNondegenerateCriticalPoint {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    {f₀ : M → ℝ} (hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ w, |f w - f₀ w| < ε) ∧
      ∀ w, IsCriticalPoint I f w → IsNondegenerateCriticalPointB I f w := by
  obtain ⟨f, h1, -, h2, h3⟩ := exists_contMDiff_forall_nondegenerate hf₀ (Z₀ := ∅) (C := univ)
    (S := ∅) isCompact_empty (by simp) (by simp) isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) isClosed_empty (by simp) hε
  exact ⟨f, h1, h2, fun w => h3 w (by simp)⟩

/-! ### One-manifolds -/

/-- Example (one-manifolds). At an interior point of a manifold of dimension one, a
non-degenerate critical point is a local minimum, of index `0`, or a local maximum, of
index `1`. -/
theorem IsNondegenerateCriticalPointB.isLocalMin_or_isLocalMax [FiniteDimensional ℝ E]
    [IsManifold I 2 M] (hE : Module.finrank ℝ E = 1)
    {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x) (h : IsNondegenerateCriticalPointB I f x) :
    (IsLocalMin f x ∧ morseIndexB I f x = 0) ∨ (IsLocalMax f x ∧ morseIndexB I f x = 1) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hU : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  obtain ⟨hcont, hdiff, hzero⟩ := isCriticalPoint_iff_fderivWithin.1 (h.isCriticalPoint hx)
  have hd1 : fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) =ᶠ[𝓝 (extChartAt I x x)]
      fderiv ℝ (f ∘ (extChartAt I x).symm) := by
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
    exact fderivWithin_of_mem_nhds hy
  have hH : chartHessianB I f x =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) := by
    rw [chartHessianB, fderivWithin_of_mem_nhds hU]
    exact hd1.fderiv_eq
  have hloc : f =ᶠ[𝓝 x] (f ∘ (extChartAt I x).symm) ∘ extChartAt I x := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
    simp only [Function.comp_apply]
    rw [(extChartAt I x).left_inv hy]
  have hnd : ∀ u : E, u ≠ 0 → ∃ v : E,
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) u v ≠ 0 := by
    rw [← hH]
    exact fun u hu => h.exists_chartHessian_ne_zero hx hu
  rcases SecondDerivative.isLocalMin_or_isLocalMax_of_finrank_eq_one hE
    (hdiff.differentiableAt hU) ((fderivWithin_of_mem_nhds hU).symm.trans hzero) hnd with
    ⟨hmin, hpos⟩ | ⟨hmax, hneg⟩
  · left
    refine ⟨?_, morseIndex_eq_zero_of_nonneg fun u => by rw [hH]; exact hpos u⟩
    exact (IsLocalMin.comp_continuous (g := extChartAt I x) (b := x) hmin
      (continuousAt_extChartAt (I := I) x)).congr hloc.symm
  · right
    refine ⟨?_, ?_⟩
    · exact (IsLocalMax.comp_continuous (g := extChartAt I x) (b := x) hmax
        (continuousAt_extChartAt (I := I) x)).congr hloc.symm
    · rw [morseIndex_eq_finrank_of_neg hx fun u hu => by rw [hH]; exact hneg u hu, hE]

/-- Example. On the real line a non-degenerate critical point is a local minimum, of index `0`,
or a local maximum, of index `1`. -/
theorem IsNondegenerateCriticalPointB.isLocalMin_or_isLocalMax_real {f : ℝ → ℝ} {x : ℝ}
    (h : IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) f x) :
    (IsLocalMin f x ∧ morseIndexB 𝓘(ℝ, ℝ) f x = 0) ∨
      (IsLocalMax f x ∧ morseIndexB 𝓘(ℝ, ℝ) f x = 1) :=
  IsNondegenerateCriticalPointB.isLocalMin_or_isLocalMax 𝓘(ℝ, ℝ) (Module.finrank_self ℝ)
    BoundarylessManifold.isInteriorPoint h

/-! ### The index -/

/-- Values. The index of `a x² + b y²` at the origin of the plane is the number of negative
coefficients. -/
theorem morseIndex_diag (a b : ℝ) :
    morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => a * p.1 ^ 2 + b * p.2 ^ 2) 0 =
      (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) := by
  have h : (fun p : ℝ × ℝ => a * p.1 ^ 2 + b * p.2 ^ 2) = fun v =>
      (a • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        b • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) v v := by
    funext p; simp [sq]
  rw [h, morseIndex_bilin_self]
  have hQ : QuadraticMap.Equivalent (LinearMap.BilinMap.toQuadraticMap
      ((a • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        b • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (a • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        b • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).flip).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ ![2 * a, 2 * b]) := by
    refine ⟨⟨(LinearEquiv.finTwoArrow ℝ ℝ).symm, fun p => ?_⟩⟩
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
    ring
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
  have h2a : 2 * a < 0 ↔ a < 0 := by constructor <;> intro h <;> linarith
  have h2b : 2 * b < 0 ↔ b < 0 := by constructor <;> intro h <;> linarith
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have : {i : Fin 2 | ![2 * a, 2 * b] i < 0} = univ := by
      ext i; fin_cases i <;> simp [ha, hb, h2a, h2b]
    rw [this]; simp [ha, hb]
  · have : {i : Fin 2 | ![2 * a, 2 * b] i < 0} = {0} := by
      ext i; fin_cases i <;> simp [ha, hb, h2a, h2b]
    rw [this]; simp [ha, hb]
  · have : {i : Fin 2 | ![2 * a, 2 * b] i < 0} = {1} := by
      ext i; fin_cases i <;> simp [ha, hb, h2a, h2b]
    rw [this]; simp [ha, hb]
  · have : {i : Fin 2 | ![2 * a, 2 * b] i < 0} = ∅ := by
      ext i; fin_cases i <;> simp [ha, hb, h2a, h2b]
    rw [this]; simp [ha, hb]

/-- Value. The minimum of `x² + y²` has index `0`. -/
theorem morseIndex_sq_add_sq :
    morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) 0 = 0 := by
  have hf : (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) = fun p => 1 * p.1 ^ 2 + 1 * p.2 ^ 2 := by
    funext p; ring
  rw [hf, morseIndex_diag]
  norm_num

/-- Value. The saddle of `x² - y²` has index `1`. -/
theorem morseIndex_sq_sub_sq :
    morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) 0 = 1 := by
  have hf : (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) = fun p => 1 * p.1 ^ 2 + (-1) * p.2 ^ 2 := by
    funext p; ring
  rw [hf, morseIndex_diag]
  norm_num

/-- Value. The maximum of `-x² - y²` has index `2`. -/
theorem morseIndex_neg_sq_sub_sq :
    morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => -p.1 ^ 2 - p.2 ^ 2) 0 = 2 := by
  have hf : (fun p : ℝ × ℝ => -p.1 ^ 2 - p.2 ^ 2) =
      fun p => (-1) * p.1 ^ 2 + (-1) * p.2 ^ 2 := by
    funext p; ring
  rw [hf, morseIndex_diag]
  norm_num

/-- Value. The degenerate function `-x²` on the plane has index `1` at the origin: the direction
on which its Hessian vanishes is not counted. -/
theorem morseIndex_neg_fst_sq :
    morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => -p.1 ^ 2) 0 = 1 := by
  have hf : (fun p : ℝ × ℝ => -p.1 ^ 2) = fun p => (-1) * p.1 ^ 2 + 0 * p.2 ^ 2 := by
    funext p; ring
  rw [hf, morseIndex_diag]
  norm_num

/-- Example. On the real line, the origin is a non-degenerate critical point of `-t²`, of index
`1`, and the Hessian there takes the value `-2` on the unit vector. -/
theorem morseIndex_neg_sq :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (fun t : ℝ => -t ^ 2) 0 ∧
      chartHessianB 𝓘(ℝ, ℝ) (fun t : ℝ => -t ^ 2) 0 1 1 = -2 ∧
      morseIndexB 𝓘(ℝ, ℝ) (fun t : ℝ => -t ^ 2) 0 = 1 := by
  have hd : ∀ t : ℝ, HasFDerivAt (fun t : ℝ => -t ^ 2)
      ((-2 * t) • ContinuousLinearMap.id ℝ ℝ) t := by
    intro t
    refine (((hasFDerivAt_id t).pow 2).neg).congr_fderiv ?_
    ext
    simp
  have hfd : fderiv ℝ (fun t : ℝ => -t ^ 2) = fun t => (-2 * t) • ContinuousLinearMap.id ℝ ℝ :=
    funext fun t => (hd t).fderiv
  have h2 : HasFDerivAt (fun t : ℝ => (-2 * t) • ContinuousLinearMap.id ℝ ℝ)
      (((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).const_mul (-2)).smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hH : chartHessianB 𝓘(ℝ, ℝ) (fun t : ℝ => -t ^ 2) 0 =
      ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ) := by
    rw [chartHessian_eq_fderiv_fderiv, hfd, h2.fderiv]
  have hnd : IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (fun t : ℝ => -t ^ 2) 0 := by
    rw [isNondegenerateCriticalPoint_iff_fderiv, hfd, h2.fderiv]
    refine ⟨⟨(hd 0).differentiableAt, by simp⟩, fun u hu => ⟨1, ?_⟩⟩
    simpa using hu
  refine ⟨hnd, by rw [hH]; simp, ?_⟩
  rw [morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint fun u hu => ?_,
    Module.finrank_self]
  rw [hH]
  have : 0 < u * u := mul_self_pos.2 hu
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  nlinarith

/-- Value (the birth–death normal form in two variables). At the origin of the plane, a
degenerate critical point, the function `ε x² + y³` has index `1` if `ε < 0` and index `0`
otherwise: the direction of the cubic term is not counted. -/
theorem morseIndex_sq_add_cube (ε : ℝ) :
    morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => ε * p.1 ^ 2 + p.2 ^ 3) 0 =
      if ε < 0 then 1 else 0 := by
  have h1 : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    fun p => hasFDerivAt_fst
  have h2 : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p => hasFDerivAt_snd
  have hd : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => ε * p.1 ^ 2 + p.2 ^ 3)
      ((2 * ε * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    refine ((((h1 p).pow 2).const_mul ε).add ((h2 p).pow 3)).congr_fderiv ?_
    ext
    · simp; ring
    · simp
  have hfd : fderiv ℝ (fun p : ℝ × ℝ => ε * p.1 ^ 2 + p.2 ^ 3) = fun p =>
      (2 * ε * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := funext fun p => (hd p).fderiv
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => (2 * ε * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (((2 * ε) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((3 : ℝ) • ((2 • (0 : ℝ × ℝ).2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 :=
    (((h1 0).const_mul (2 * ε)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((((h2 0).pow 2).const_mul (3 : ℝ)).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  set B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
    ε • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) with hB
  have hH : fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => ε * p.1 ^ 2 + p.2 ^ 3)) 0 = B + B.flip := by
    rw [hfd, h3.fderiv]
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    simp [hB]
    ring
  have hq : (fun v : ℝ × ℝ => B v v) = fun p : ℝ × ℝ => ε * p.1 ^ 2 + 0 * p.2 ^ 2 := by
    funext p
    simp [hB, sq]
  rw [morseIndex_eq_sigNeg_fderiv, hH, ← morseIndex_bilin_self B 0, hq, morseIndex_diag]
  simp

/-- Value. On a finite-dimensional Euclidean space the function `z ↦ (c + ‖z‖²) / 2`, whose
only critical point is the minimum at the origin, has index `0`. -/
theorem morseIndex_half_norm_sq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (c : ℝ) (z : G) :
    morseIndexB 𝓘(ℝ, G) (fun z : G => (c + ‖z‖ ^ 2) / 2) z = 0 := by
  refine morseIndex_eq_zero_of_nonneg fun u => ?_
  rw [chartHessian_eq_fderiv_fderiv, SecondDerivative.fderiv_fderiv_half_norm_sq,
    innerSL_apply_apply]
  exact real_inner_self_nonneg

/-- Property. The index is at most the dimension of the manifold; on a surface it is `0`, `1`
or `2`. -/
theorem morseIndex_le (f : M → ℝ) (x : M) : morseIndexB I f x ≤ Module.finrank ℝ E :=
  morseIndex_le_finrank f x

/-- Property. At an interior point the index is Mathlib's `sigNeg` of the Hessian read in the
preferred chart, the invariant of Sylvester's law of inertia: the number of negative
coefficients in any diagonalisation of the Hessian. -/
theorem morseIndex_eq_sigNeg_chartHessian (f : M → ℝ) {x : M} (hx : I.IsInteriorPoint x) :
    morseIndexB I f x =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂) :=
  morseIndex_eq_sigNeg f hx

/-- Property. At an interior point the index is the number of negative eigenvalues of the
Hessian: in any diagonalisation `Σ i, w i * (t i) ^ 2` of its quadratic form, the index is the
number of negative coefficients `w i`. -/
theorem morseIndex_eq_ncard_neg_of_equivalent {ι : Type*} [Fintype ι] {w : ι → ℝ} (f : M → ℝ)
    {x : M} (hx : I.IsInteriorPoint x) (h : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ w)) :
    morseIndexB I f x = {i | w i < 0}.ncard := by
  rw [morseIndex_eq_sigNeg f hx, QuadraticForm.sigNeg_of_equiv_weightedSumSquares h]

/-- Property. The index is the number of negative eigenvalues.  On a finite-dimensional
Euclidean space, for a self-adjoint operator `A`, the quadratic function `v ↦ ⟪A v, v⟫ / 2`,
whose Hessian is `(u, v) ↦ ⟪A u, v⟫`, has as index at every point the number of negative
eigenvalues of `A`, counted with multiplicity. -/
theorem morseIndex_inner_self_eq_ncard_eigenvalues_neg {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {n : ℕ} (hn : Module.finrank ℝ G = n)
    (A : G →L[ℝ] G) (hA : (A : G →ₗ[ℝ] G).IsSymmetric) (x : G) :
    morseIndexB 𝓘(ℝ, G) (fun v : G => inner ℝ (A v) v / 2) x =
      {i : Fin n | hA.eigenvalues hn i < 0}.ncard := by
  set B : G →L[ℝ] G →L[ℝ] ℝ := (2⁻¹ : ℝ) • (innerSL ℝ).comp A with hB
  have hf : (fun v : G => inner ℝ (A v) v / 2) = fun v => B v v := by
    funext v
    simp [hB, div_eq_inv_mul]
  rw [hf, morseIndex_bilin_self]
  have hQ : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (B + B.flip).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ (hA.eigenvalues hn)) := by
    refine ⟨⟨(hA.eigenvectorBasis hn).repr.toLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)), fun v => ?_⟩⟩
    have h1 : (LinearMap.BilinMap.toQuadraticMap (B + B.flip).toLinearMap₁₂) v =
        inner ℝ (A v) v := by
      have : (LinearMap.BilinMap.toQuadraticMap (B + B.flip).toLinearMap₁₂) v =
          (B + B.flip) v v := rfl
      rw [this]
      simp [hB]
      ring
    rw [h1, ← OrthonormalBasis.sum_inner_mul_inner (hA.eigenvectorBasis hn) (A v) v]
    simp only [QuadraticMap.weightedSumSquares_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : inner ℝ (A v) (hA.eigenvectorBasis hn i) =
        hA.eigenvalues hn i * (hA.eigenvectorBasis hn).repr v i := by
      rw [real_inner_comm, ← OrthonormalBasis.repr_apply_apply]
      exact hA.eigenvectorBasis_apply_self_apply hn v i
    rw [h2, ← OrthonormalBasis.repr_apply_apply]
    simp
    ring
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]

/-- Property. On a finite-dimensional model space the index at an interior point is attained:
it is the largest dimension of a subspace on which the Hessian is negative definite. -/
theorem isGreatest_morseIndex [FiniteDimensional ℝ E] (f : M → ℝ) {x : M}
    (hx : I.IsInteriorPoint x) :
    IsGreatest {n : ℕ | ∃ V : Submodule ℝ E, Module.finrank ℝ V = n ∧
      ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0} (morseIndexB I f x) := by
  have h := sigNeg_isGreatest
    (LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂)
  rw [← morseIndex_eq_sigNeg f hx] at h
  have hset : {n : ℕ | ∃ V : Submodule ℝ E, Module.finrank ℝ V = n ∧
      ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0} =
      {r | ∃ V : Submodule ℝ E, Module.finrank ℝ V = r ∧ ((-LinearMap.BilinMap.toQuadraticMap
        (chartHessianB I f x).toLinearMap₁₂).restrict V).PosDef} := by
    ext n
    refine exists_congr fun V => and_congr_right fun _ => ⟨fun h w hw => ?_, fun h v hv hv0 => ?_⟩
    · have h1 := h w w.2 fun h0 => hw (Subtype.ext h0)
      simp only [QuadraticMap.restrict_apply, neg_apply]
      exact neg_pos.2 h1
    · have h1 := h ⟨v, hv⟩ fun h0 => hv0 (congrArg Subtype.val h0)
      simp only [QuadraticMap.restrict_apply, neg_apply] at h1
      exact neg_pos.1 h1
  rw [hset]
  exact h

/-- Values. On the Euclidean space of dimension `n`, the diagonal quadratic function
`c + ε₁ x₁² + … + ε_n x_n²` with non-zero coefficients has a non-degenerate critical point at the
origin, whose index is the number of negative coefficients. -/
theorem morseIndex_sum_mul_sq {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i ≠ 0) (c : ℝ) :
    IsNondegenerateCriticalPointB 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) => c + ∑ i, ε i * x i ^ 2) 0 ∧
      morseIndexB 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) => c + ∑ i, ε i * x i ^ 2) 0 =
          {i | ε i < 0}.ncard := by
  classical
  set B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, ε i • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i) with hB
  have hBapp : ∀ u v : EuclideanSpace ℝ (Fin n), B u v = ∑ i : Fin n, ε i * (u i * v i) := by
    intro u v
    simp [hB, sum_apply]
  have hf : (fun x : EuclideanSpace ℝ (Fin n) => c + ∑ i, ε i * x i ^ 2) =
      fun v => B v v + c := by
    funext x
    rw [hBapp, add_comm]
    simp [sq]
  rw [hf]
  refine ⟨?_, ?_⟩
  · rw [isNondegenerateCriticalPoint_add_const_iff, isNondegenerateCriticalPoint_bilin_self_iff]
    intro u hu
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra hcon
      exact hu (by ext i; simpa using not_not.1 (not_exists.1 hcon i))
    refine ⟨EuclideanSpace.single i 1, ?_⟩
    rw [hBapp, hBapp]
    have h1 : ∑ j : Fin n, ε j * (u j * (EuclideanSpace.single i (1 : ℝ)) j) = ε i * u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    have h2 : ∑ j : Fin n, ε j * ((EuclideanSpace.single i (1 : ℝ)) j * u j) = ε i * u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [h1, h2]
    have h3 : ε i * u i ≠ 0 := mul_ne_zero (hε i) hi
    intro h0
    exact h3 (by linarith)
  · have h1 : morseIndexB 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun v => B v v + c) 0 =
        morseIndexB 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun v => B v v) 0 := by
      rw [morseIndex_eq_sigNeg_fderiv, morseIndex_eq_sigNeg_fderiv]
      have h2 : fderiv ℝ (fun v => B v v + c) = fderiv ℝ (fun v => B v v) := by
        funext y
        exact fderiv_add_const c
      rw [h2]
    rw [h1, morseIndex_bilin_self]
    have hQ : QuadraticMap.Equivalent
        (LinearMap.BilinMap.toQuadraticMap (B + B.flip).toLinearMap₁₂)
        (QuadraticMap.weightedSumSquares ℝ fun i : Fin n => 2 * ε i) := by
      refine ⟨⟨WithLp.linearEquiv 2 ℝ (Fin n → ℝ), fun v => ?_⟩⟩
      have h3 : (LinearMap.BilinMap.toQuadraticMap (B + B.flip).toLinearMap₁₂) v =
          B v v + B v v := rfl
      rw [h3, hBapp]
      simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change 2 * ε i * (v i * v i) = _
      ring
    rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
    congr 1
    ext i
    change 2 * ε i < 0 ↔ ε i < 0
    constructor <;> intro h <;> linarith

/-- Value (the normal form of the Morse lemma). On the Euclidean space of dimension `n`, the
function `c - x₁² - … - x_m² + x_{m+1}² + … + x_n²` has a non-degenerate critical point of
index `m` at the origin. -/
theorem morseIndex_normalForm {n m : ℕ} (hm : m ≤ n) (c : ℝ) :
    IsNondegenerateCriticalPointB 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) =>
          c - ∑ i : Fin n with i.1 < m, x i ^ 2 + ∑ i : Fin n with m ≤ i.1, x i ^ 2) 0 ∧
      morseIndexB 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) =>
          c - ∑ i : Fin n with i.1 < m, x i ^ 2 + ∑ i : Fin n with m ≤ i.1, x i ^ 2) 0 = m := by
  have hf : (fun x : EuclideanSpace ℝ (Fin n) =>
      c - ∑ i : Fin n with i.1 < m, x i ^ 2 + ∑ i : Fin n with m ≤ i.1, x i ^ 2) = fun x =>
      c + ∑ i : Fin n, (if i.1 < m then (-1 : ℝ) else 1) * x i ^ 2 := by
    funext x
    rw [Finset.sum_filter, Finset.sum_filter, sub_add, sub_eq_add_neg, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < m
    · simp [hi, not_le.2 hi]
    · simp [hi, not_lt.1 hi]
  have hε : ∀ i : Fin n, (if i.1 < m then (-1 : ℝ) else 1) ≠ 0 := by
    intro i
    split_ifs <;> norm_num
  have hset : {i : Fin n | (if i.1 < m then (-1 : ℝ) else 1) < 0} = {i : Fin n | i.1 < m} := by
    ext i
    by_cases hi : i.1 < m <;> simp [hi]
  have hcard : {i : Fin n | i.1 < m}.ncard = m := by
    rw [Set.ncard_eq_toFinset_card']
    simp [Fin.card_filter_val_lt, hm]
  rw [hf]
  have h := morseIndex_sum_mul_sq (fun i : Fin n => if i.1 < m then (-1 : ℝ) else 1) hε c
  exact ⟨h.1, h.2.trans (hset ▸ hcard)⟩

/-- Property. The index is computed in any local parametrisation: if `f` is `g ∘ ι` near an
interior point `x`, where `ι` is a map into a normed space with bijective differential at `x`
and the derivative of `g` vanishes at `ι x`, then the index of `f` at `x` is the number of
negative eigenvalues of the second derivative of `g` at `ι x`. -/
theorem morseIndex_eq_of_eventuallyEq_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → ℝ} {ι : M → F} {g : F → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hι : ContMDiffAt I 𝓘(ℝ, F) 2 ι x) (hbij : Function.Bijective (mfderiv I 𝓘(ℝ, F) ι x))
    (hg : ContDiffAt ℝ 2 g (ι x)) (h0 : fderiv ℝ g (ι x) = 0) (hf : f =ᶠ[𝓝 x] g ∘ ι) :
    morseIndexB I f x =
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        (fderiv ℝ (fderiv ℝ g) (ι x)).toLinearMap₁₂) :=
  morseIndex_of_eventuallyEq_comp hx hι hbij hg h0 hf

/-- Property. At a non-degenerate critical point in the interior, the indices of `f` and of the
reversed function `c - f` add up to the dimension: minima and maxima are exchanged. -/
theorem morseIndex_const_sub_add_morseIndex [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hnd : IsNondegenerateCriticalPointB I f x) (c : ℝ) :
    morseIndexB I (fun y => c - f y) x + morseIndexB I f x = Module.finrank ℝ E :=
  morseIndex_const_sub_add hx hf hnd c

/-! ### The index at a boundary point -/

/-- Property. On a finite-dimensional model space the index at a boundary point is attained: it
is the largest dimension of a subspace of directions tangent to the boundary on which the
Hessian is negative definite. -/
theorem isGreatest_morseIndex_boundary [FiniteDimensional ℝ E] (f : M → ℝ) {x : M}
    (hx : I.IsBoundaryPoint x) :
    IsGreatest {n : ℕ | ∃ V : Submodule ℝ E, Module.finrank ℝ V = n ∧
      (V : Set E) ⊆ boundaryDirections I x ∧ ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0}
      (morseIndexB I f x) :=
  isGreatest_morseIndex_of_isBoundaryPoint f hx

/-- Property (boundary points in coordinates). Let `F` be a function of class `C²` on `ℝⁿ` and
`x` a point of the boundary hyperplane `y 0 = 0` of the closed half-space.  Then the index at
`x` of the restriction of `F` to the half-space is the largest dimension of a subspace of the
boundary hyperplane on which the second derivative of `F` at `x` is negative definite. -/
theorem isGreatest_morseIndex_halfSpace {n : ℕ} [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanHalfSpace n} (hx : x.1 0 = 0)
    (hF : ContDiffAt ℝ 2 F x.1) :
    IsGreatest {k : ℕ | ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = k ∧
      (∀ v ∈ V, v 0 = 0) ∧ ∀ v ∈ V, v ≠ 0 → fderiv ℝ (fderiv ℝ F) x.1 v v < 0}
      (morseIndexB (𝓡∂ n) (fun y : EuclideanHalfSpace n => F y.1) x) := by
  rw [morseIndex_comp_val_halfSpace hx hF]
  have h := isGreatest_sigNeg_restrict (LinearMap.BilinMap.toQuadraticMap
    (fderiv ℝ (fderiv ℝ F) x.1).toLinearMap₁₂)
    (LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))
  refine ⟨?_, ?_⟩
  · obtain ⟨W, hW, hle, hneg⟩ := h.1
    exact ⟨W, hW, fun v hv => LinearMap.mem_ker.1 (hle hv), hneg⟩
  · rintro k ⟨V, hV, hV0, hneg⟩
    exact h.2 ⟨V, hV, fun v hv => LinearMap.mem_ker.2 (hV0 v hv), hneg⟩

/-- Property (the wording of the source). Let `F` be a function of class `C²` on `ℝⁿ` and `x` a
point of the boundary hyperplane `y 0 = 0` of the closed half-space.  Then the index at `x` of
the restriction of `F` to the half-space is the index of the restriction of `F` to the boundary.
The restriction to the boundary is read as the function `w ↦ F (x + w)` on the vector space of
the `w` with `w 0 = 0`, at its origin. -/
theorem morseIndex_halfSpace_eq_restrict {n : ℕ} [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanHalfSpace n} (hx : x.1 0 = 0)
    (hF : ContDiffAt ℝ 2 F x.1) :
    morseIndexB (𝓡∂ n) (fun y : EuclideanHalfSpace n => F y.1) x =
      morseIndexB
        𝓘(ℝ, LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))
        (fun w : LinearMap.ker
          (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) =>
            F (x.1 + w)) 0 :=
  morseIndex_comp_val_halfSpace_eq_restrict hx hF

/-- Values. On the closed half-plane `{y | 0 ≤ y 0}`, the index at the origin of the polynomial
`a y₀ + b y₁ + c y₀² + d y₀ y₁ + e y₁²` is `1` if `e < 0` and `0` otherwise: it is the index of
the restriction `b y₁ + e y₁²` to the boundary line.  The coefficients `c` and `d` of the Hessian
in the normal direction play no role, nor does the normal derivative `a`. -/
theorem morseIndex_halfPlane_quadratic (a b c d e : ℝ) :
    morseIndexB (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 =>
        a * y.1 0 + b * y.1 1 + c * y.1 0 ^ 2 + d * (y.1 0 * y.1 1) + e * y.1 1 ^ 2)
      ⟨0, le_rfl⟩ = if e < 0 then 1 else 0 := by
  have hG := isGreatest_morseIndex_halfSpace
    (F := fun z => a * z 0 + b * z 1 + c * z 0 ^ 2 + d * (z 0 * z 1) + e * z 1 ^ 2)
    (x := ⟨0, le_rfl⟩) rfl (contDiff_planeQuadratic a b c d e).contDiffAt
  simp only [fderiv_fderiv_planeQuadratic] at hG
  obtain ⟨V, hV, hV0, hneg⟩ := hG.1
  have hs : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h
    have h' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simp at h'
  split_ifs with he
  · refine le_antisymm ?_ ?_
    · rw [← hV]
      have hle : V ≤ Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} := by
        intro v hv
        rw [Submodule.mem_span_singleton]
        refine ⟨v 1, ?_⟩
        ext i
        fin_cases i
        · simpa using (hV0 v hv).symm
        · simp
      exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hs).le
    · refine hG.2 ⟨Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)},
        finrank_span_singleton hs, fun v hv => ?_, fun v hv hne => ?_⟩
      · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
        simp
      · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
        have ht : t ≠ 0 := fun h => hne (by simp [h])
        have h0 : (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
        have h1 : (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = t := by simp
        rw [h0, h1]
        nlinarith [mul_self_pos.2 ht]
  · rw [← hV]
    by_contra hne
    obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hne)
    have h1 := hneg w w.2 fun h => hw (Subtype.ext h)
    rw [hV0 w w.2] at h1
    simp only [zero_mul, mul_zero, add_zero, zero_add] at h1
    nlinarith [mul_self_nonneg ((w : EuclideanSpace ℝ (Fin 2)) 1), not_lt.1 he]

/-- Values (the four types of boundary critical points). On the closed half-plane, the origin
has index `0` for `y₀ + y₁²` (type `0+`) and for `-y₀ + y₁²` (type `0-`), and index `1` for
`y₀ - y₁²` (type `1+`) and for `-y₀ - y₁²` (type `1-`): the index is that of the restriction
`± y₁²` to the boundary line, whatever the sign of the derivative normal to the boundary. -/
theorem morseIndex_halfPlane_signs :
    morseIndexB (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => y.1 0 + y.1 1 ^ 2) ⟨0, le_rfl⟩ = 0 ∧
      morseIndexB (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => -y.1 0 + y.1 1 ^ 2) ⟨0, le_rfl⟩ = 0 ∧
      morseIndexB (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => y.1 0 - y.1 1 ^ 2) ⟨0, le_rfl⟩ = 1 ∧
      morseIndexB (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => -y.1 0 - y.1 1 ^ 2) ⟨0, le_rfl⟩ = 1 := by
  have h1 := morseIndex_halfPlane_quadratic 1 0 0 0 1
  have h2 := morseIndex_halfPlane_quadratic (-1) 0 0 0 1
  have h3 := morseIndex_halfPlane_quadratic 1 0 0 0 (-1)
  have h4 := morseIndex_halfPlane_quadratic (-1) 0 0 0 (-1)
  norm_num at h1 h2 h3 h4
  exact ⟨h1, h2, by simpa [sub_eq_add_neg] using h3, by simpa [sub_eq_add_neg] using h4⟩

/-- Value. On the closed half-plane, the origin has index `1` for `y₀ - y₀² - y₁²`, a boundary
critical point of type `1+`, although the Hessian is negative definite on the whole plane: only
the directions tangent to the boundary are counted. -/
theorem morseIndex_halfPlane_coord_sub_sq_sub_sq :
    morseIndexB (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => y.1 0 - y.1 0 ^ 2 - y.1 1 ^ 2)
      ⟨0, le_rfl⟩ = 1 := by
  have h := morseIndex_halfPlane_quadratic 1 0 (-1) 0 (-1)
  norm_num at h
  simpa [sub_eq_add_neg] using h

/-- Property (time reversal at a boundary point). On the closed half-plane, at the origin, the
indices of the polynomial `a y₀ + b y₁ + c y₀² + d y₀ y₁ + e y₁²` with `e ≠ 0` and of its
opposite add up to `1`, the dimension of the boundary: reversing the function exchanges the
types `0+` and `1-`, and the types `0-` and `1+`. -/
theorem morseIndex_halfPlane_neg_add (a b c d e : ℝ) (he : e ≠ 0) :
    morseIndexB (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 =>
        -(a * y.1 0 + b * y.1 1 + c * y.1 0 ^ 2 + d * (y.1 0 * y.1 1) + e * y.1 1 ^ 2))
      ⟨0, le_rfl⟩ +
    morseIndexB (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 =>
        a * y.1 0 + b * y.1 1 + c * y.1 0 ^ 2 + d * (y.1 0 * y.1 1) + e * y.1 1 ^ 2)
      ⟨0, le_rfl⟩ = 1 := by
  have hf : (fun y : EuclideanHalfSpace 2 =>
      -(a * y.1 0 + b * y.1 1 + c * y.1 0 ^ 2 + d * (y.1 0 * y.1 1) + e * y.1 1 ^ 2)) =
      fun y : EuclideanHalfSpace 2 => -a * y.1 0 + -b * y.1 1 + -c * y.1 0 ^ 2 +
        -d * (y.1 0 * y.1 1) + -e * y.1 1 ^ 2 := by
    funext y
    ring
  rw [hf, morseIndex_halfPlane_quadratic, morseIndex_halfPlane_quadratic]
  rcases lt_or_gt_of_ne he with h | h
  · rw [if_neg (by linarith), if_pos h]
  · rw [if_pos (by linarith), if_neg (by linarith)]

/-- Values (every dimension). On the closed half-space `{y | 0 ≤ y 0}` of dimension `n`, the
index at the origin of `a y₀ + ε₀ y₀² + … + ε_{n-1} y_{n-1}²` is the number of negative
coefficients `ε_i` with `i ≠ 0`: the index of the restriction `ε₁ y₁² + … + ε_{n-1} y_{n-1}²` to
the boundary hyperplane.  The coefficients `a` and `ε₀` play no role. -/
theorem morseIndex_halfSpace_coord_add_sum_mul_sq {n : ℕ} [NeZero n] (a : ℝ) (ε : Fin n → ℝ) :
    morseIndexB (𝓡∂ n)
        (fun y : EuclideanHalfSpace n => a * y.1 0 + ∑ i, ε i * y.1 i ^ 2) ⟨0, le_rfl⟩ =
      {i : Fin n | i ≠ 0 ∧ ε i < 0}.ncard := by
  classical
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    a • (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) with hL
  set B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, ε i • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i) with hB
  have hBapp : ∀ u v : EuclideanSpace ℝ (Fin n), B u v = ∑ i : Fin n, ε i * (u i * v i) := by
    intro u v
    simp [hB]
  have hf : (fun z : EuclideanSpace ℝ (Fin n) => a * z 0 + ∑ i, ε i * z i ^ 2) =
      fun z => L z + B z z := by
    funext z
    rw [hBapp]
    simp [hL, sq]
  have h0 : (⟨0, le_rfl⟩ : EuclideanHalfSpace n).1 = 0 := rfl
  have hH : ∀ u v : EuclideanSpace ℝ (Fin n),
      (B + B.flip) u v = 2 * ∑ i : Fin n, ε i * (u i * v i) := by
    intro u v
    simp only [add_apply, ContinuousLinearMap.flip_apply, hBapp]
    rw [two_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [morseIndex_comp_val_halfSpace (F := fun z => a * z 0 + ∑ i, ε i * z i ^ 2) rfl
    (by rw [hf]; exact (contDiff_clm_add_bilin_self L B).contDiffAt), h0, hf,
    fderiv_fderiv_clm_add_bilin_self]
  set P := LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    with hP
  have hmem : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ P ↔ v 0 = 0 := fun v => by
    rw [hP, LinearMap.mem_ker]
    rfl
  -- the coordinates other than the coordinate `0`, a linear equivalence
  let e : P ≃ₗ[ℝ] ({i : Fin n // i ≠ 0} → ℝ) :=
    { toFun := fun u i => (u : EuclideanSpace ℝ (Fin n)) i.1
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl
      invFun := fun g => ⟨WithLp.toLp 2 (fun i => if h : i ≠ 0 then g ⟨i, h⟩ else 0),
        (hmem _).2 (by simp)⟩
      left_inv := fun u => by
        apply Subtype.ext
        ext i
        by_cases hi : i = 0
        · subst hi
          simpa using ((hmem _).1 u.2).symm
        · simp [hi]
      right_inv := fun g => by
        funext i
        simp [i.2] }
  have hQ : QuadraticMap.Equivalent ((LinearMap.BilinMap.toQuadraticMap
      (B + B.flip).toLinearMap₁₂).restrict P)
      (QuadraticMap.weightedSumSquares ℝ fun i : {i : Fin n // i ≠ 0} => 2 * ε i.1) := by
    refine ⟨⟨e, fun u => ?_⟩⟩
    have h1 : (LinearMap.BilinMap.toQuadraticMap (B + B.flip).toLinearMap₁₂).restrict P u =
        (B + B.flip) (u : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) := rfl
    rw [h1, hH, QuadraticMap.weightedSumSquares_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), (hmem _).1 u.2,
      Finset.sum_subtype (Finset.univ.erase (0 : Fin n)) (p := fun i => i ≠ 0) (by simp),
      mul_zero, mul_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [smul_eq_mul]
      exact mul_assoc _ _ _
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.2, by
      have h2 : 2 * ε j.1 < 0 := hj
      linarith⟩
  · rintro ⟨hi, hε⟩
    exact ⟨⟨i, hi⟩, by
      show 2 * ε i < 0
      linarith, rfl⟩

/-- Property (independence of the chart at boundary points). Let `x` be a boundary point of a
manifold of class `C²` modelled on the closed half-space `{y | 0 ≤ y 0}` and `f` a function of
class `C²` at `x` whose differential vanishes on the directions tangent to the boundary: `x` is
a critical point of the restriction of `f` to the boundary.  Then the index of `f` at `x` does
not depend on the chart: for every chart `e` of the atlas around `x`, it is the largest
dimension of a subspace of the boundary hyperplane on which the second derivative of `f` read in
the chart `e` is negative definite.  The derivatives are taken within the half-space. -/
theorem isGreatest_morseIndex_of_mem_atlas_boundary {n : ℕ} [NeZero n] {W : Type*}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) 2 W]
    {f : W → ℝ} {x : W} {e : OpenPartialHomeomorph W (EuclideanHalfSpace n)}
    (he : e ∈ atlas (EuclideanHalfSpace n) W) (hx : x ∈ e.source)
    (hb : (𝓡∂ n).IsBoundaryPoint x) (hf : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) 2 f x)
    (hc : ∀ v ∈ boundaryDirections (𝓡∂ n) x, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x v = 0) :
    IsGreatest {k : ℕ | ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = k ∧
      (∀ v ∈ V, v 0 = 0) ∧ ∀ v ∈ V, v ≠ 0 →
        fderivWithin ℝ (fderivWithin ℝ (f ∘ (e.extend (𝓡∂ n)).symm) (range (𝓡∂ n)))
          (range (𝓡∂ n)) (e.extend (𝓡∂ n) x) v v < 0} (morseIndexB (𝓡∂ n) f x) := by
  rw [morseIndex_eq_of_mem_atlas_of_isBoundaryPoint he hx hb hf hc]
  have h := isGreatest_sigNeg_restrict (LinearMap.BilinMap.toQuadraticMap
    (fderivWithin ℝ (fderivWithin ℝ (f ∘ (e.extend (𝓡∂ n)).symm) (range (𝓡∂ n)))
      (range (𝓡∂ n)) (e.extend (𝓡∂ n) x)).toLinearMap₁₂)
    (LinearMap.ker (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, hle, hneg⟩ := h.1
    exact ⟨V, hV, fun v hv => LinearMap.mem_ker.1 (hle hv), hneg⟩
  · rintro k ⟨V, hV, hV0, hneg⟩
    exact h.2 ⟨V, hV, fun v hv => LinearMap.mem_ker.2 (hV0 v hv), hneg⟩

/-- Property. At a boundary point of a manifold modelled on the closed half-space
`{y | 0 ≤ y 0}` of dimension `n`, the index is at most `n - 1`, the dimension of the boundary:
`0` or `1` on a surface. -/
theorem morseIndex_le_of_isBoundaryPoint {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W] (f : W → ℝ) {x : W}
    (hx : (𝓡∂ n).IsBoundaryPoint x) : morseIndexB (𝓡∂ n) f x ≤ n - 1 := by
  obtain ⟨V, hV, hVK, -⟩ := (isGreatest_morseIndex_of_isBoundaryPoint f hx).1
  rw [← hV]
  rw [boundaryDirections_halfSpace hx] at hVK
  have hle : V ≤ LinearMap.ker
      (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :=
    fun v hv => LinearMap.mem_ker.2 (hVK hv)
  refine (Submodule.finrank_mono hle).trans ?_
  have h := LinearMap.finrank_range_add_finrank_ker
    (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
  have hr : LinearMap.range
      (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t => ⟨EuclideanSpace.single 0 t, ?_⟩
    simp [EuclideanSpace.projₗ]
  rw [hr, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
  omega

/-- Property. At every point where the function is of class `C²`, boundary points included, the
Hessian read in the preferred chart is symmetric. -/
theorem chartHessian_symm_of_contMDiffAt {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (u v : E) :
    chartHessianB I f x u v = chartHessianB I f x v u := by
  have hp : extChartAt I x x ∈ range I := mem_range_self _
  have hg : ContDiffWithinAt ℝ 2 (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hf).2
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using h
  exact hg.isSymmSndFDerivWithinAt (by simp) I.uniqueDiffOn
    (I.range_subset_closure_interior hp) hp u v

/-- Property (time reversal at the boundary). At a boundary point of a manifold modelled on the
closed half-space of dimension `n` where the Hessian of a function of class `C²` is non-degenerate
on the directions tangent to the boundary,
the indices of `f` and of the reversed function `c - f` add up to `n - 1`, the dimension of the
boundary: on a surface, reversal exchanges the boundary indices `0` and `1`. -/
theorem morseIndex_const_sub_add_morseIndex_boundary {n : ℕ} [NeZero n] {W : Type*}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W] {f : W → ℝ} {x : W}
    (hx : (𝓡∂ n).IsBoundaryPoint x) (hf : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) 2 f x)
    (hnd' : ∀ u ∈ boundaryDirections (𝓡∂ n) x, u ≠ 0 →
      ∃ v ∈ boundaryDirections (𝓡∂ n) x, chartHessianB (𝓡∂ n) f x u v ≠ 0) (c : ℝ) :
    morseIndexB (𝓡∂ n) (fun y => c - f y) x + morseIndexB (𝓡∂ n) f x = n - 1 := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker
    (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) with hKdef
  have hK : boundaryDirections (𝓡∂ n) x = (K : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [boundaryDirections_halfSpace hx]
    ext v
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rfl
  rw [morseIndex_eq_sigNeg_restrict _ hx hK, morseIndex_eq_sigNeg_restrict _ hx hK,
    chartHessian_const_sub]
  set Q : QuadraticForm ℝ K := (LinearMap.BilinMap.toQuadraticMap
    (chartHessianB (𝓡∂ n) f x).toLinearMap₁₂).restrict K with hQ
  have hneg : (LinearMap.BilinMap.toQuadraticMap
      (-chartHessianB (𝓡∂ n) f x).toLinearMap₁₂).restrict K = -Q := by
    ext w
    simp [hQ]
  rw [hneg, sigNeg_neg]
  have hrad : Q.radical = ⊥ := by
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    have hu0 : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 => hne (Subtype.ext h0)
    obtain ⟨v, hv, hv0⟩ := hnd' u (hK ▸ u.2) hu0
    have hvK : v ∈ K := by
      have := hv
      rw [hK] at this
      exact this
    have h1 : QuadraticMap.polar Q u ⟨v, hvK⟩ = 0 := by
      have := LinearMap.congr_fun hu ⟨v, hvK⟩
      simpa using this
    have h2 : QuadraticMap.polar Q u ⟨v, hvK⟩ = 2 * chartHessianB (𝓡∂ n) f x u v := by
      have e1 : ∀ w : K, Q w = chartHessianB (𝓡∂ n) f x w w := fun w => rfl
      rw [QuadraticMap.polar, e1, e1, e1]
      simp only [Submodule.coe_add, map_add, add_apply]
      rw [chartHessian_symm_of_contMDiffAt (𝓡∂ n) hf v u]
      ring
    rw [h2] at h1
    exact hv0 (by linarith)
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hrad, finrank_bot, add_zero] at h
  rw [h]
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
  have hr : LinearMap.range
      (EuclideanSpace.projₗ (0 : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t => ⟨EuclideanSpace.single 0 t, ?_⟩
    simp [EuclideanSpace.projₗ]
  rw [hr, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin, ← hKdef] at hrk
  omega

/-- Value. At a boundary point of a manifold of dimension one, such as an end point of a compact
interval, the index of every function is `0`: the boundary is a point. -/
theorem morseIndex_eq_zero_of_isBoundaryPoint_one {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 1) W] (f : W → ℝ) {x : W}
    (hx : (𝓡∂ 1).IsBoundaryPoint x) : morseIndexB (𝓡∂ 1) f x = 0 :=
  Nat.le_zero.1 (morseIndex_le_of_isBoundaryPoint f hx)

/-- Value. On an infinite-dimensional model space the index is `0`. -/
theorem morseIndex_eq_zero_of_not_finiteDimensional (h : ¬ FiniteDimensional ℝ E) (f : M → ℝ)
    (x : M) : morseIndexB I f x = 0 := by
  have h1 := morseIndex_le_finrank (I := I) f x
  rwa [Module.finrank_of_not_finite h, Nat.le_zero] at h1

/-- Value. Where the second derivative of a function on a normed space does not exist, its index
is `0`. -/
theorem morseIndex_eq_zero_of_not_differentiableAt {f : E → ℝ} {x : E}
    (h : ¬ DifferentiableAt ℝ (fderiv ℝ f) x) : morseIndexB 𝓘(ℝ, E) f x = 0 := by
  by_cases hfd : FiniteDimensional ℝ E
  · rw [morseIndex_eq_sigNeg_fderiv, fderiv_zero_of_not_differentiableAt h]
    exact sigNeg_eq_zero_of_nonneg fun u => by simp
  · exact morseIndex_eq_zero_of_not_finiteDimensional 𝓘(ℝ, E) hfd f x

/-- Non-example. Where the second derivative of a function on a normed space, not reduced to
zero, does not exist, the point is not a non-degenerate critical point. -/
theorem not_isNondegenerateCriticalPoint_of_not_differentiableAt [FiniteDimensional ℝ E] [Nontrivial E] {f : E → ℝ}
    {x : E} (h : ¬ DifferentiableAt ℝ (fderiv ℝ f) x) :
    ¬ IsNondegenerateCriticalPointB 𝓘(ℝ, E) f x := by
  intro hc
  rw [isNondegenerateCriticalPoint_iff_fderiv] at hc
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := hc.2 u hu
  rw [fderiv_zero_of_not_differentiableAt h] at hv
  exact hv rfl

end MorseSanity

end Manifold
