/-
Tests for the corank of a critical point.
-/
import Canon.Manifold.CriticalCorank
import Canon.Manifold.Morse.Sanity
import Canon.Lemmas.Manifold.MorseInvariance
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for `Manifold.IsCriticalPointOfCorank`

The corank of a critical point is the dimension of the null space of the Hessian; it exists at
every critical point, is unique and is at most the dimension.  Corank `0` is the notion
`Manifold.IsNondegenerateCriticalPointB` of a nondegenerate critical point, and the corank is the
full dimension exactly when the Hessian vanishes.  For a quadratic function `v ↦ B v v` on a
vector space, the corank of the origin is the dimension of the null space of `B` symmetrised.

Examples: the origin has corank `0` for `x² + y²` and for the saddle `x² - y²`, corank `1` for
`x²` as a function on the plane and for `t³` on the line, and a constant function has the
dimension as corank everywhere.  The point `1` has corank `0` for `t³ - 3 t`, whose second
derivative vanishes at the origin.  The point `1` is not a critical point of `t²` and has no
corank, and neither has the origin for `|t|`, which is not differentiable there.

At interior points the corank of a function of class `C²` is computed in any local coordinates
and is carried along local diffeomorphisms: it does not depend on the chart.
-/

namespace Manifold

namespace CriticalCorank

open scoped Manifold ContDiff
open Filter Topology Set MorseSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The corank and the null space -/

/-- Property. The corank is the dimension of the null space of the Hessian, the space of the
vectors that pair to zero with every vector. -/
theorem isCriticalPointOfCorank_iff_finrank_ker {f : M → ℝ} {x : M} {r : ℕ} :
    IsCriticalPointOfCorank I f x r ↔
      IsCriticalPoint I f x ∧
        Module.finrank ℝ (LinearMap.ker (chartHessianB I f x).toLinearMap) = r := by
  unfold IsCriticalPointOfCorank
  refine and_congr_right fun _ => ?_
  have h := LinearMap.finrank_range_add_finrank_ker (chartHessianB I f x).toLinearMap
  omega

/-- Property. A point has at most one corank. -/
theorem eq_of_isCriticalPointOfCorank {f : M → ℝ} {x : M} {r r' : ℕ}
    (h : IsCriticalPointOfCorank I f x r) (h' : IsCriticalPointOfCorank I f x r') : r = r' := by
  have h1 := h.2
  have h2 := h'.2
  omega

/-- Property. The corank is at most the dimension of the manifold. -/
theorem le_finrank_of_isCriticalPointOfCorank {f : M → ℝ} {x : M} {r : ℕ}
    (h : IsCriticalPointOfCorank I f x r) : r ≤ Module.finrank ℝ E := by
  have h1 := h.2
  omega

/-- Property. The points that have a corank are the critical points. -/
theorem exists_isCriticalPointOfCorank_iff {f : M → ℝ} {x : M} :
    (∃ r, IsCriticalPointOfCorank I f x r) ↔ IsCriticalPoint I f x := by
  constructor
  · rintro ⟨r, h⟩
    exact h.1
  · intro h
    exact ⟨_, (isCriticalPointOfCorank_iff_finrank_ker I).2 ⟨h, rfl⟩⟩

/-- Link. At an interior point, a critical point of corank `0` is a nondegenerate critical point
in the sense of `Manifold.IsNondegenerateCriticalPointB`: the Hessian is a nondegenerate bilinear
form. -/
theorem isCriticalPointOfCorank_zero_iff [IsManifold I 2 M] {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x) :
    IsCriticalPointOfCorank I f x 0 ↔ IsNondegenerateCriticalPointB I f x := by
  rw [isCriticalPointOfCorank_iff_finrank_ker,
    isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx]
  refine and_congr_right fun _ => ?_
  rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
  constructor
  · intro h u hu
    by_contra hv
    exact hu (h u (ContinuousLinearMap.ext fun v => by_contra fun hne => hv ⟨v, hne⟩))
  · intro h u hu
    by_contra hne
    obtain ⟨v, hv⟩ := h u hne
    exact hv (by rw [show chartHessianB I f x u = 0 from hu]; rfl)

/-- Property. A critical point of positive corank is degenerate: it is a critical point, but
not a nondegenerate one. -/
theorem not_isNondegenerateCriticalPoint_of_pos [IsManifold I 2 M] {f : M → ℝ} {x : M} {r : ℕ}
    (h : IsCriticalPointOfCorank I f x r) (hr : 0 < r) :
    IsCriticalPoint I f x ∧ ¬ IsNondegenerateCriticalPointB I f x := by
  refine ⟨h.1, fun hnd => ?_⟩
  have h0 := eq_of_isCriticalPointOfCorank I h
    ((isCriticalPointOfCorank_zero_iff I (hnd.isInteriorPoint h.1)).2 hnd)
  omega

/-- Value. The corank is the full dimension exactly at the critical points where the Hessian
vanishes. -/
theorem isCriticalPointOfCorank_finrank_iff {f : M → ℝ} {x : M} :
    IsCriticalPointOfCorank I f x (Module.finrank ℝ E) ↔
      IsCriticalPoint I f x ∧ chartHessianB I f x = 0 := by
  unfold IsCriticalPointOfCorank
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have h0 : Module.finrank ℝ (LinearMap.range (chartHessianB I f x).toLinearMap) = 0 := by
      omega
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact ContinuousLinearMap.coe_injective h0
  · intro h
    rw [h]
    simp

/-! ### Vector spaces, examples and non-examples -/

section NormedSpace

omit [FiniteDimensional ℝ E] in
/-- On a vector space the null space of the Hessian of the quadratic function `v ↦ B v v` is
the null space of the symmetric bilinear form `(u, v) ↦ B u v + B v u`. -/
theorem chartHessian_bilin_self (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    chartHessianB 𝓘(ℝ, E) (fun v => B v v) x = B + B.flip := by
  rw [chartHessian_eq_fderiv_fderiv, SecondDerivative.fderiv_fderiv_bilin_self]

/-- Value. On a vector space, the origin is a critical point of the quadratic function
`v ↦ B v v`, and its corank is the dimension of the null space of the symmetric bilinear form
`(u, v) ↦ B u v + B v u`. -/
theorem isCriticalPointOfCorank_bilin_self_iff (B : E →L[ℝ] E →L[ℝ] ℝ) (r : ℕ) :
    IsCriticalPointOfCorank 𝓘(ℝ, E) (fun v => B v v) 0 r ↔
      Module.finrank ℝ (LinearMap.ker (B + B.flip).toLinearMap) = r := by
  rw [isCriticalPointOfCorank_iff_finrank_ker, chartHessian_bilin_self]
  refine and_iff_right ?_
  rw [isCriticalPoint_iff_fderiv]
  exact ⟨(SecondDerivative.hasFDerivAt_bilin_self B 0).differentiableAt,
    by rw [(SecondDerivative.hasFDerivAt_bilin_self B 0).fderiv]; simp⟩

/-- Example. A constant function has every point as a critical point, of corank the
dimension: its Hessian vanishes. -/
theorem isCriticalPointOfCorank_const (c : ℝ) (x : E) :
    IsCriticalPointOfCorank 𝓘(ℝ, E) (fun _ : E => c) x (Module.finrank ℝ E) := by
  rw [isCriticalPointOfCorank_finrank_iff, isCriticalPoint_iff_fderiv,
    chartHessian_eq_fderiv_fderiv]
  refine ⟨⟨differentiableAt_const c, by simp⟩, ?_⟩
  have h : fderiv ℝ (fun _ : E => c) = fun _ => 0 := by
    funext y
    simp
  rw [h]
  simp

end NormedSpace

/-- Example. The origin is a critical point of corank `0` of `x² + y²` on the plane. -/
theorem isCriticalPointOfCorank_sq_add_sq :
    IsCriticalPointOfCorank 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) 0 0 :=
  (isCriticalPointOfCorank_zero_iff _ BoundarylessManifold.isInteriorPoint).2
    isNondegenerateCriticalPoint_sq_add_sq

/-- Example. The origin is a critical point of corank `0` of the saddle `x² - y²`. -/
theorem isCriticalPointOfCorank_sq_sub_sq :
    IsCriticalPointOfCorank 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) 0 0 :=
  (isCriticalPointOfCorank_zero_iff _ BoundarylessManifold.isInteriorPoint).2
    isNondegenerateCriticalPoint_sq_sub_sq

/-- Example. As a function on the plane, `x²` has a critical point of corank `1` at the origin:
the null space of its Hessian is the `y`-axis. -/
theorem isCriticalPointOfCorank_sq_fst :
    IsCriticalPointOfCorank 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2) 0 1 := by
  have h : (fun p : ℝ × ℝ => p.1 ^ 2) = fun v =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) v v := by
    funext p
    simp [sq]
  rw [h, isCriticalPointOfCorank_bilin_self_iff]
  have hker : LinearMap.ker
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).flip).toLinearMap =
      LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by
    ext u
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.fst_apply]
    constructor
    · intro hu
      have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hu
      simp at h1
      linarith
    · intro hu
      refine ContinuousLinearMap.ext fun v => ?_
      simp [hu]
  rw [hker]
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.fst ℝ ℝ ℝ)
  rw [LinearMap.range_eq_top.2 LinearMap.fst_surjective, finrank_top, Module.finrank_self,
    Module.finrank_prod, Module.finrank_self] at h2
  omega

/-- Example. The origin is a critical point of corank `1` of `t ↦ t³` on the line: a degenerate
critical point. -/
theorem isCriticalPointOfCorank_cube :
    IsCriticalPointOfCorank 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 3) 0 1 := by
  obtain ⟨hc, hnd⟩ := not_isNondegenerateCriticalPoint_cube
  obtain ⟨r, hr⟩ := (exists_isCriticalPointOfCorank_iff _).2 hc
  have h1 := le_finrank_of_isCriticalPointOfCorank _ hr
  rw [Module.finrank_self] at h1
  have h0 : r ≠ 0 := by
    rintro rfl
    exact hnd ((isCriticalPointOfCorank_zero_iff _ BoundarylessManifold.isInteriorPoint).1 hr)
  have h2 : r = 1 := by omega
  rw [← h2]
  exact hr

/-- Non-example. The point `1` is not a critical point of `t ↦ t²` and has no corank. -/
theorem not_isCriticalPointOfCorank_sq_one (r : ℕ) :
    ¬ IsCriticalPointOfCorank 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 1 r := by
  rintro ⟨h, -⟩
  rw [isCriticalPoint_iff_fderiv] at h
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h.2
  simp at h1

/-- Non-example. The origin is a critical point of `t ↦ t²` of corank `0`, not of corank `1`. -/
theorem not_isCriticalPointOfCorank_sq_zero_one :
    IsCriticalPointOfCorank 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 0 0 ∧
      ¬ IsCriticalPointOfCorank 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 0 1 := by
  have h := (isCriticalPointOfCorank_zero_iff 𝓘(ℝ, ℝ) BoundarylessManifold.isInteriorPoint).2
    isNondegenerateCriticalPoint_sq
  exact ⟨h, fun h' => absurd (eq_of_isCriticalPointOfCorank _ h h') (by norm_num)⟩

/-- Example. The point `1` is a critical point of corank `0` of `t ↦ t³ - 3 t` on the line: the
Hessian is taken at the critical point, where the second derivative is `6`, and not at the
origin of the model space, where the second derivative vanishes. -/
theorem isCriticalPointOfCorank_cube_sub_one :
    IsCriticalPointOfCorank 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 3 - 3 * t) 1 0 := by
  rw [isCriticalPointOfCorank_zero_iff _ BoundarylessManifold.isInteriorPoint,
    isNondegenerateCriticalPoint_real_iff]
  have h1 : deriv (fun t : ℝ => t ^ 3 - 3 * t) = fun t => 3 * t ^ 2 - 3 := by
    funext t
    have h : HasDerivAt (fun t : ℝ => t ^ 3 - 3 * t) (3 * t ^ 2 - 3 * 1) t :=
      (hasDerivAt_pow 3 t).sub ((hasDerivAt_id t).const_mul (3 : ℝ))
    rw [h.deriv]
    ring
  rw [h1]
  have h2 : deriv (fun t : ℝ => 3 * t ^ 2 - 3) = fun t => 6 * t := by
    funext t
    have h : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 3) (3 * (2 * t ^ 1)) t :=
      ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).sub_const 3
    rw [h.deriv]
    ring
  rw [h2]
  exact ⟨⟨by fun_prop, by norm_num⟩, by norm_num⟩

/-- Non-example. The origin has no corank for `t ↦ |t|` on the line: the function is not
differentiable there, so the origin is not a critical point, although Mathlib's differential
of a function which is not differentiable is zero. -/
theorem not_isCriticalPointOfCorank_abs (r : ℕ) :
    ¬ IsCriticalPointOfCorank 𝓘(ℝ, ℝ) (fun t : ℝ => |t|) 0 r := by
  rintro ⟨h, -⟩
  rw [isCriticalPoint_iff_fderiv] at h
  exact not_differentiableAt_abs_zero h.1

/-! ### Independence of the chart -/

section Invariance

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Being a critical point depends only on the function near the point. -/
theorem isCriticalPoint_congr {f f' : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] f') :
    IsCriticalPoint I f x ↔ IsCriticalPoint I f' x := by
  unfold IsCriticalPoint
  rw [h.mfderiv_eq]
  exact and_congr_left' ⟨fun hd => hd.congr_of_eventuallyEq h.symm,
    fun hd => hd.congr_of_eventuallyEq h⟩

/-- Choice. The corank is computed in any local coordinates: if `f` is `g ∘ ι` near an interior
point `x`, for a map `ι` of class `C²` into a vector space with bijective differential at `x`
and a function `g` of class `C²` with vanishing derivative at `ι x`, then `x` is a critical
point of `f`, and its corank is the dimension of the null space of the second derivative of `g`
at `ι x`. -/
theorem isCriticalPointOfCorank_iff_of_eventuallyEq_comp {f : M → ℝ} {ι : M → F} {g : F → ℝ}
    {x : M} (hx : I.IsInteriorPoint x) (hι : ContMDiffAt I 𝓘(ℝ, F) 2 ι x)
    (hbij : Function.Bijective (mfderiv I 𝓘(ℝ, F) ι x))
    (hg : ContDiffAt ℝ 2 g (ι x)) (h0 : fderiv ℝ g (ι x) = 0) (hf : f =ᶠ[𝓝 x] g ∘ ι) (r : ℕ) :
    IsCriticalPointOfCorank I f x r ↔
      Module.finrank ℝ (LinearMap.ker (fderiv ℝ (fderiv ℝ g) (ι x)).toLinearMap) = r := by
  rw [isCriticalPointOfCorank_iff_finrank_ker]
  have hcrit : IsCriticalPoint I f x := by
    rw [isCriticalPoint_congr I hf]
    exact (isCriticalPoint_comp_iff (hι.mdifferentiableAt (by norm_num)) hbij.surjective
      (hg.differentiableAt (by norm_num))).2 h0
  rw [and_iff_right hcrit]
  obtain ⟨e, he⟩ : ∃ e : E ≃ₗ[ℝ] F, ∀ u, e u = mfderiv I 𝓘(ℝ, F) ι x u :=
    ⟨LinearEquiv.ofBijective (mfderiv I 𝓘(ℝ, F) ι x).toLinearMap hbij, fun _ => rfl⟩
  have hmap : (LinearMap.ker (chartHessianB I f x).toLinearMap).map e.toLinearMap =
      LinearMap.ker (fderiv ℝ (fderiv ℝ g) (ι x)).toLinearMap := by
    ext w
    obtain ⟨u, rfl⟩ := e.surjective w
    rw [Submodule.mem_map]
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    constructor
    · intro hu
      refine ContinuousLinearMap.ext fun w' => ?_
      obtain ⟨v, rfl⟩ := e.surjective w'
      rw [he, he, ← chartHessian_of_eventuallyEq_comp hx hι hg h0 hf u v, hu]
      rfl
    · intro hu
      refine ContinuousLinearMap.ext fun v => ?_
      rw [chartHessian_of_eventuallyEq_comp hx hι hg h0 hf u v, ← he, ← he, hu]
      rfl
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- Choice. The corank does not depend on the chart: it is carried along local diffeomorphisms.
If `φ` is a local diffeomorphism at an interior point `x` with `φ x` an interior point, and
`φ x` is a critical point of a function `f` which is smooth at `φ x`, then `x` is a critical
point of corank `r` of `f ∘ φ` if and only if `φ x` is a critical point of corank `r` of `f`. -/
theorem isCriticalPointOfCorank_comp_iff_of_isLocalDiffeomorphAt
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {φ : M → M'}
    {x : M} (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) {f : M' → ℝ}
    (hf : ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ f (φ x)) (hc : IsCriticalPoint I' f (φ x))
    (hx : I.IsInteriorPoint x) (hx' : I'.IsInteriorPoint (φ x)) (r : ℕ) :
    IsCriticalPointOfCorank I (f ∘ φ) x r ↔ IsCriticalPointOfCorank I' f (φ x) r := by
  obtain ⟨g, hgdef⟩ : ∃ g : E → ℝ, g = f ∘ (extChartAt I' (φ x)).symm := ⟨_, rfl⟩
  have hg : ContDiffAt ℝ 2 g (extChartAt I' (φ x) (φ x)) := by
    rw [hgdef]
    exact (contDiffAt_comp_extChartAt_symm hf hx').of_le (by norm_cast)
  have h0 : fderiv ℝ g (extChartAt I' (φ x) (φ x)) = 0 := by
    have h1 := (isCriticalPoint_iff_fderivWithin.1 hc).2.2
    rw [fderivWithin_of_mem_nhds (range_mem_nhds_of_isInteriorPoint hx')] at h1
    rw [hgdef]
    exact h1
  have hchart : ContMDiffAt I' 𝓘(ℝ, E) 2 (extChartAt I' (φ x)) (φ x) :=
    (contMDiffAt_extChartAt (n := ∞)).of_le (by norm_cast)
  have hbij : Function.Bijective (mfderiv I' 𝓘(ℝ, E) (extChartAt I' (φ x)) (φ x)) :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (φ x))).bijective
  have hright : f =ᶠ[𝓝 (φ x)] g ∘ extChartAt I' (φ x) := by
    filter_upwards [extChartAt_source_mem_nhds (I := I') (φ x)] with y hy
    rw [hgdef]
    simp only [Function.comp_apply]
    rw [(extChartAt I' (φ x)).left_inv hy]
  have hleft : f ∘ φ =ᶠ[𝓝 x] g ∘ (extChartAt I' (φ x) ∘ φ) :=
    hφ.contMDiffAt.continuousAt.eventually hright
  have hφ2 : ContMDiffAt I I' 2 φ x := hφ.contMDiffAt.of_le (by norm_cast)
  have hbij' : Function.Bijective (mfderiv I 𝓘(ℝ, E) (extChartAt I' (φ x) ∘ φ) x) := by
    rw [mfderiv_comp x (hchart.mdifferentiableAt (by norm_num))
      (hφ.mdifferentiableAt (by simp))]
    exact hbij.comp (hφ.mfderivToContinuousLinearEquiv (by simp)).bijective
  rw [isCriticalPointOfCorank_iff_of_eventuallyEq_comp I hx (hchart.comp x hφ2) hbij' hg h0
      hleft,
    isCriticalPointOfCorank_iff_of_eventuallyEq_comp I' hx' hchart hbij hg h0 hright]
  rfl

end Invariance

end CriticalCorank

end Manifold
