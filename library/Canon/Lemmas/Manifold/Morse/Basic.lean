import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Manifold.BoundaryLine.Basic
import Canon.Manifold.Morse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Critical points read in a chart

Lemmas that compute `Manifold.IsCriticalPoint` and `Manifold.IsNondegenerateCriticalPointB` from
a local expression of the function in the preferred chart.

* `Manifold.isNondegenerateCriticalPoint_iff_of_isInteriorPoint`,
  `Manifold.isNondegenerateCriticalPoint_iff_of_boundaryless`: at an interior point (every point
  of a manifold without boundary is one) the definition asks the differential to vanish and the
  Hessian to be non-degenerate;
  `Manifold.not_isNondegenerateCriticalPoint_of_isBoundaryPoint`: no boundary point qualifies.
* `Manifold.isCriticalPoint_iff_fderiv`, `Manifold.isNondegenerateCriticalPoint_iff_fderiv`: on
  a normed space the notions are those of multivariable calculus.
* `Manifold.isCriticalPoint_iff_of_eventuallyEq`,
  `Manifold.isNondegenerateCriticalPoint_iff_of_eventuallyEq`: if `f`, read in the preferred chart
  at an interior point `x`, agrees near the image of `x` with a differentiable (respectively `C²`)
  function `g` on the model vector space, the conditions on `f` at `x` are conditions of calculus
  on `g`.
* `Manifold.isCriticalPoint_comp_iff`, `Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp`:
  critical points of `g ∘ ι` for a map `ι` into a normed space with invertible differential.
* `Manifold.isCriticalPoint_const_sub_iff`, `Manifold.isNondegenerateCriticalPoint_const_sub_iff`:
  the functions `f` and `c - f` have the same (non-degenerate) critical points.
* `Manifold.morseIndex_eq_sigNeg`: the two cases of the index, at an interior point (the number of
  negative eigenvalues of the Hessian) and at a boundary point (the same for the restriction of the
  Hessian to the directions tangent to the boundary); `Manifold.morseIndex_comp_val_halfSpace`: the
  index at a boundary point of the half-space.
* `Manifold.morseIndex_of_eventuallyEq_comp`: the index of `g ∘ ι` for a map `ι` into a normed
  space with invertible differential; `Manifold.morseIndex_const_sub_add`: the indices of `f` and
  of `c - f` at a non-degenerate critical point in the interior add up to the dimension.
-/

open scoped Manifold
open Filter Topology Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The two cases of the definition -/

section Cases

variable {I} {f : M → ℝ} {x : M} [FiniteDimensional ℝ E] [IsManifold I 2 M]

/-- At an interior point, a non-degenerate critical point is a critical point at which the
Hessian, read in the preferred chart, is a non-degenerate bilinear form. -/
theorem isNondegenerateCriticalPoint_iff_of_isInteriorPoint (hx : I.IsInteriorPoint x) :
    IsNondegenerateCriticalPointB I f x ↔
      IsCriticalPoint I f x ∧ ∀ u : E, u ≠ 0 → ∃ v : E, chartHessianB I f x u v ≠ 0 :=
  ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- On a manifold without boundary, a non-degenerate critical point is a critical point at which
the Hessian, read in the preferred chart, is a non-degenerate bilinear form. -/
theorem isNondegenerateCriticalPoint_iff_of_boundaryless [BoundarylessManifold I M] :
    IsNondegenerateCriticalPointB I f x ↔
      IsCriticalPoint I f x ∧ ∀ u : E, u ≠ 0 → ∃ v : E, chartHessianB I f x u v ≠ 0 :=
  isNondegenerateCriticalPoint_iff_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

/-- Two functions that are differentiable at the same time at `x`, and whose differentials and
Hessians at `x` vanish on the same vectors and pairs of vectors, have the same non-degenerate
critical points at `x`. -/
theorem isNondegenerateCriticalPoint_congr {g : M → ℝ}
    (hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x ↔ MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hdf : ∀ v : E, mfderiv I 𝓘(ℝ, ℝ) f x v = 0 ↔ mfderiv I 𝓘(ℝ, ℝ) g x v = 0)
    (hH : ∀ u v : E, chartHessianB I f x u v = 0 ↔ chartHessianB I g x u v = 0) :
    IsNondegenerateCriticalPointB I f x ↔ IsNondegenerateCriticalPointB I g x := by
  have hcrit : IsCriticalPoint I f x ↔ IsCriticalPoint I g x := by
    refine and_congr hmd ⟨fun h => ?_, fun h => ?_⟩
    · ext v
      exact (hdf v).1 (by rw [h]; rfl)
    · ext v
      exact (hdf v).2 (by rw [h]; rfl)
  unfold IsNondegenerateCriticalPointB
  simp only [hcrit, hmd, hdf, hH, ne_eq]

end Cases

/-- On a normed space, a critical point is a point of differentiability with zero derivative. -/
theorem isCriticalPoint_iff_fderiv {f : E → ℝ} {x : E} :
    IsCriticalPoint 𝓘(ℝ, E) f x ↔ DifferentiableAt ℝ f x ∧ fderiv ℝ f x = 0 := by
  rw [IsCriticalPoint, mdifferentiableAt_iff_differentiableAt, mfderiv_eq_fderiv]
  exact Iff.rfl

/-- On a normed space, the Hessian in the preferred chart is the second derivative. -/
theorem chartHessian_eq_fderiv_fderiv (f : E → ℝ) (x : E) :
    chartHessianB 𝓘(ℝ, E) f x = fderiv ℝ (fderiv ℝ f) x := by
  simp [chartHessianB, fderivWithin_univ, chartAt_self_eq]

/-- On a normed space, non-degenerate critical points are those of multivariable calculus. -/
theorem isNondegenerateCriticalPoint_iff_fderiv [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} :
    IsNondegenerateCriticalPointB 𝓘(ℝ, E) f x ↔
      (DifferentiableAt ℝ f x ∧ fderiv ℝ f x = 0) ∧
        ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ f) x u v ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_of_boundaryless, isCriticalPoint_iff_fderiv,
    chartHessian_eq_fderiv_fderiv]

variable {I}

/-- **Critical points in a chart.**  If `f`, read in the preferred chart at `x`, agrees near the
image `p` of `x` (within the range of the model) with a function `g` on the model vector space
that is differentiable at `p`, then `x` is a critical point of `f` if and only if the derivative
of `g` vanishes at `p`. -/
theorem isCriticalPoint_iff_of_eventuallyEq {f : M → ℝ} {x : M} {g : E → ℝ}
    (hg : DifferentiableAt ℝ g (extChartAt I x x))
    (h : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)] g) :
    IsCriticalPoint I f x ↔ fderiv ℝ g (extChartAt I x x) = 0 := by
  rw [IsCriticalPoint, mfderiv_eq_fderiv_of_eventuallyEq hg h]
  exact ⟨fun h0 => h0.2, fun h0 => ⟨mdifferentiableAt_of_eventuallyEq hg h, h0⟩⟩

/-- **Hessian in a chart.**  If `f`, read in the preferred chart at `x`, agrees near the image
`p` of `x` (within the range of the model) with a function `g` of class `C²` on the model vector
space, then the Hessian of `f` at `x` is the second derivative of `g` at `p`. -/
theorem chartHessian_eq_of_eventuallyEq {f : M → ℝ} {x : M} {g : E → ℝ}
    (hg : ContDiffAt ℝ 2 g (extChartAt I x x))
    (h : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)] g) :
    chartHessianB I f x = fderiv ℝ (fderiv ℝ g) (extChartAt I x x) :=
  (SecondDerivative.fderivWithin_fderivWithin_eq I.uniqueDiffOn (mem_range_self _) hg h).2

/-- **Non-degenerate critical points in a chart, at an interior point.**  If `f`, read in the
preferred chart at an interior point `x`, agrees near the image `p` of `x` with a function `g`
of class `C²` on the model vector space, then `x` is a non-degenerate critical point of `f` if
and only if the derivative of `g` vanishes at `p` and the second derivative of `g` at `p` is a
non-degenerate bilinear form. -/
theorem isNondegenerateCriticalPoint_iff_of_eventuallyEq [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M} {g : E → ℝ}
    (hx : I.IsInteriorPoint x) (hg : ContDiffAt ℝ 2 g (extChartAt I x x))
    (h : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)] g) :
    IsNondegenerateCriticalPointB I f x ↔
      fderiv ℝ g (extChartAt I x x) = 0 ∧
        ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ g) (extChartAt I x x) u v ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx,
    isCriticalPoint_iff_of_eventuallyEq (hg.differentiableAt (by norm_num)) h,
    chartHessian_eq_of_eventuallyEq hg h]

/-- A real function on a manifold is a critical point at `x` if and only if it is continuous at
`x` and, read in the preferred chart, differentiable within the range of the model with zero
derivative. -/
theorem isCriticalPoint_iff_fderivWithin {f : M → ℝ} {x : M} :
    IsCriticalPoint I f x ↔ ContinuousAt f x ∧
      DifferentiableWithinAt ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) ∧
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) = 0 := by
  rw [IsCriticalPoint, mdifferentiableAt_iff, writtenInExtChartAt_real]
  constructor
  · rintro ⟨hmd, h0⟩
    refine ⟨hmd.1, hmd.2, ?_⟩
    have h := (mdifferentiableAt_iff (I := I) (I' := 𝓘(ℝ, ℝ)) f x).2
      (by rw [writtenInExtChartAt_real]; exact hmd)
    rw [h.mfderiv, writtenInExtChartAt_real] at h0
    exact h0
  · rintro ⟨hc, hd, h0⟩
    have h := (mdifferentiableAt_iff (I := I) (I' := 𝓘(ℝ, ℝ)) f x).2
      (by rw [writtenInExtChartAt_real]; exact ⟨hc, hd⟩)
    refine ⟨⟨hc, hd⟩, ?_⟩
    rw [h.mfderiv, writtenInExtChartAt_real]
    exact h0

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map into a normed space, read in the preferred chart at `x` of its source. -/
theorem writtenInExtChartAt_vectorSpace (ι : M → F) (x : M) :
    writtenInExtChartAt I 𝓘(ℝ, F) x ι = ι ∘ (extChartAt I x).symm := by
  ext y
  simp [writtenInExtChartAt, chartAt_self_eq]

/-- **Critical points of a composite.**  Let `ι : M → F` be differentiable at `x` with
surjective differential, and let `g : F → ℝ` be differentiable at `ι x`.  Then `x` is a critical
point of `g ∘ ι` if and only if the derivative of `g` vanishes at `ι x`. -/
theorem isCriticalPoint_comp_iff {ι : M → F} {g : F → ℝ} {x : M}
    (hι : MDifferentiableAt I 𝓘(ℝ, F) ι x)
    (hsurj : Function.Surjective (mfderiv I 𝓘(ℝ, F) ι x))
    (hg : DifferentiableAt ℝ g (ι x)) :
    IsCriticalPoint I (g ∘ ι) x ↔ fderiv ℝ g (ι x) = 0 := by
  have hgm : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) g (ι x) := hg.mdifferentiableAt
  have hcomp := mfderiv_comp x hgm hι
  rw [IsCriticalPoint, hcomp, mfderiv_eq_fderiv]
  constructor
  · rintro ⟨-, h0⟩
    ext w
    obtain ⟨v, rfl⟩ := hsurj w
    exact DFunLike.congr_fun h0 v
  · intro h0
    refine ⟨hgm.comp x hι, ?_⟩
    rw [h0]
    exact ContinuousLinearMap.zero_comp _

/-- **Non-degenerate critical points of a composite.**  Let `x` be an interior point of `M`, let
`ι : M → F` be of class `C²` at `x` with bijective differential, and let `g : F → ℝ` be of class
`C²` at `ι x`, with vanishing derivative and non-degenerate second derivative there.  Then `x` is
a non-degenerate critical point of every function that agrees with `g ∘ ι` near `x`. -/
theorem isNondegenerateCriticalPoint_of_eventuallyEq_comp [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {ι : M → F} {g : F → ℝ}
    {x : M} (hx : I.IsInteriorPoint x) (hι : ContMDiffAt I 𝓘(ℝ, F) 2 ι x)
    (hbij : Function.Bijective (mfderiv I 𝓘(ℝ, F) ι x))
    (hg : ContDiffAt ℝ 2 g (ι x)) (h0 : fderiv ℝ g (ι x) = 0)
    (hnd : ∀ w : F, w ≠ 0 → ∃ w' : F, fderiv ℝ (fderiv ℝ g) (ι x) w w' ≠ 0)
    (hf : f =ᶠ[𝓝 x] g ∘ ι) :
    IsNondegenerateCriticalPointB I f x := by
  have hp : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  have hinv : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv (I := I) x
  -- the map `ι` read in the chart
  have hF : ContDiffAt ℝ 2 (ι ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hι).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.contDiffAt hp
  have hg' : ContDiffAt ℝ 2 g ((ι ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
    rw [Function.comp_apply, hinv]
    exact hg
  have h0' : fderiv ℝ g ((ι ∘ (extChartAt I x).symm) (extChartAt I x x)) = 0 := by
    rw [Function.comp_apply, hinv]
    exact h0
  have hD : ∀ u : E, mfderiv I 𝓘(ℝ, F) ι x u =
      fderiv ℝ (ι ∘ (extChartAt I x).symm) (extChartAt I x x) u := by
    intro u
    rw [(hι.mdifferentiableAt (by norm_num)).mfderiv, writtenInExtChartAt_vectorSpace,
      fderivWithin_of_mem_nhds hp]
    rfl
  have heq : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      g ∘ (ι ∘ (extChartAt I x).symm) := by
    have h1 : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
      (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
    exact h1.eventually hf
  rw [isNondegenerateCriticalPoint_iff_of_eventuallyEq (I := I) hx (hg'.comp _ hF) heq]
  refine ⟨?_, fun u hu => ?_⟩
  · rw [fderiv_comp _ (hg'.differentiableAt (by norm_num)) (hF.differentiableAt (by norm_num)),
      h0']
    exact ContinuousLinearMap.zero_comp _
  · have hu' : fderiv ℝ (ι ∘ (extChartAt I x).symm) (extChartAt I x x) u ≠ 0 := by
      rw [← hD u]
      intro h
      exact hu (hbij.1 (h.trans (map_zero _).symm))
    have hnd' : ∀ w : F, w ≠ 0 → ∃ w' : F, fderiv ℝ (fderiv ℝ g)
        ((ι ∘ (extChartAt I x).symm) (extChartAt I x x)) w w' ≠ 0 := by
      rw [Function.comp_apply, hinv]
      exact hnd
    obtain ⟨w', hw'⟩ := hnd' _ hu'
    obtain ⟨v, rfl⟩ := hbij.2 w'
    refine ⟨v, ?_⟩
    rw [SecondDerivative.fderiv_fderiv_comp hF hg' h0' u v, ← hD v]
    exact hw'

/-- The critical points of `c - f` are those of `f`. -/
theorem isCriticalPoint_const_sub_iff {f : M → ℝ} {x : M} (c : ℝ) :
    IsCriticalPoint I (fun y => c - f y) x ↔ IsCriticalPoint I f x := by
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have hfun : (fun y => c - f y) ∘ (extChartAt I x).symm =
      fun z => c - (f ∘ (extChartAt I x).symm) z := rfl
  rw [isCriticalPoint_iff_fderivWithin, isCriticalPoint_iff_fderivWithin, hfun,
    fderivWithin_const_sub hu, neg_eq_zero, differentiableWithinAt_const_sub_iff]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => continuousAt_const.sub h⟩
  have h' : ContinuousAt (fun y => c - (c - f y)) x := continuousAt_const.sub h
  simpa using h'

/-- The Hessian of `c - f` in the preferred chart is the opposite of the Hessian of `f`. -/
theorem chartHessian_const_sub (f : M → ℝ) (x : M) (c : ℝ) :
    chartHessianB I (fun y => c - f y) x = -chartHessianB I f x := by
  have hp : extChartAt I x x ∈ range I := mem_range_self _
  have hfun : (fun y => c - f y) ∘ (extChartAt I x).symm =
      fun z => c - (f ∘ (extChartAt I x).symm) z := rfl
  rw [chartHessianB, chartHessianB, hfun, ← fderivWithin_neg (I.uniqueDiffOn _ hp)]
  refine fderivWithin_congr (fun z hz => ?_) ?_
  · exact fderivWithin_const_sub (I.uniqueDiffOn _ hz) c
  · exact fderivWithin_const_sub (I.uniqueDiffOn _ hp) c

/-- The non-degenerate critical points of `c - f` are those of `f`. -/
theorem isNondegenerateCriticalPoint_const_sub_iff [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M} (c : ℝ) :
    IsNondegenerateCriticalPointB I (fun y => c - f y) x ↔ IsNondegenerateCriticalPointB I f x := by
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => c - f y) x ↔
      MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
    refine ⟨fun h => ?_, fun h => mdifferentiableAt_const.sub h⟩
    have h' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => c - (c - f y)) x :=
      mdifferentiableAt_const.sub h
    simpa using h'
  refine isNondegenerateCriticalPoint_congr hmd (fun v => ?_) fun u v => ?_
  · by_cases hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
    · have h1 : mfderiv I 𝓘(ℝ, ℝ) (fun y => c - f y) x = -mfderiv I 𝓘(ℝ, ℝ) f x := by
        have h2 := mfderiv_sub (mdifferentiableAt_const (c := c) (I := I) (I' := 𝓘(ℝ, ℝ))) hf
        have h3 : (fun y => c - f y) = (fun _ => c) - f := rfl
        rw [h3, h2, mfderiv_const]
        exact zero_sub _
      rw [h1]
      exact neg_eq_zero
    · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
        mfderiv_zero_of_not_mdifferentiableAt (fun h => hf (hmd.1 h))]
      exact Iff.rfl
  · rw [chartHessian_const_sub]
    exact neg_eq_zero

/-! ### The index -/

/-- At an interior point the condition on the directions tangent to the boundary is void: the
index is the largest dimension of a subspace of the model vector space on which the Hessian is
negative definite. -/
theorem morseIndex_eq_sSup_of_isInteriorPoint (f : M → ℝ) {x : M} (hx : I.IsInteriorPoint x) :
    morseIndexB I f x = sSup {n : ℕ | n ≤ Module.finrank ℝ E ∧ ∃ V : Submodule ℝ E,
      Module.finrank ℝ V = n ∧ ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0} := by
  have hb : ¬ I.IsBoundaryPoint x := (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
  unfold morseIndexB
  congr 1
  ext n
  exact and_congr_right fun _ => exists_congr fun V => and_congr_right fun _ =>
    ⟨fun h => h.2, fun h => ⟨fun hb' => absurd hb' hb, h⟩⟩

/-- At an interior point the index is Mathlib's `sigNeg` of the Hessian read in the preferred
chart: the largest dimension of a subspace on which the Hessian is negative definite, and `0` if
the model vector space is infinite-dimensional. -/
theorem morseIndex_eq_sigNeg (f : M → ℝ) {x : M} (hx : I.IsInteriorPoint x) :
    morseIndexB I f x =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂) := by
  rw [morseIndex_eq_sSup_of_isInteriorPoint f hx]
  set Q := LinearMap.BilinMap.toQuadraticMap (chartHessianB I f x).toLinearMap₁₂ with hQ
  have hdef : ∀ V : Submodule ℝ E,
      ((-Q).restrict V).PosDef ↔ ∀ v ∈ V, v ≠ 0 → chartHessianB I f x v v < 0 := by
    intro V
    constructor
    · intro h v hv hv0
      have := h ⟨v, hv⟩ (fun h0 => hv0 (congrArg Subtype.val h0))
      simpa [hQ] using this
    · intro h w hw
      have := h w w.2 (fun h0 => hw (Subtype.ext h0))
      simpa [hQ] using this
  have hle : sigNeg Q ≤ Module.finrank ℝ E := by
    have := sigPos_le_finrank (-Q)
    simpa using this
  by_cases hfin : Module.Finite ℝ E
  · refine IsGreatest.csSup_eq ⟨⟨hle, ?_⟩, ?_⟩
    · obtain ⟨V, hV, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
      exact ⟨V, hV, (hdef V).1 hneg⟩
    · rintro n ⟨-, V, rfl, hV⟩
      exact le_sigNeg_of_negDef Q ((hdef V).2 hV)
  · have h0 : Module.finrank ℝ E = 0 := Module.finrank_of_not_finite hfin
    rw [h0, Nat.le_zero] at hle
    rw [hle]
    refine IsGreatest.csSup_eq ⟨⟨Nat.zero_le _, ⊥, ?_, ?_⟩, ?_⟩
    · simp
    · intro v hv hv0
      exact absurd ((Submodule.mem_bot ℝ).1 hv) hv0
    · rintro n ⟨hn, -⟩
      exact hn.trans h0.le

/-- The Hessian of a function that is `g ∘ ι` near an interior point `x`, for a map `ι` into a
normed space and a function `g` with vanishing derivative at `ι x`: it is the second derivative
of `g`, transported by the differential of `ι`. -/
theorem chartHessian_of_eventuallyEq_comp {f : M → ℝ} {ι : M → F} {g : F → ℝ}
    {x : M} (hx : I.IsInteriorPoint x) (hι : ContMDiffAt I 𝓘(ℝ, F) 2 ι x)
    (hg : ContDiffAt ℝ 2 g (ι x)) (h0 : fderiv ℝ g (ι x) = 0)
    (hf : f =ᶠ[𝓝 x] g ∘ ι) (u v : E) :
    chartHessianB I f x u v = fderiv ℝ (fderiv ℝ g) (ι x)
      (mfderiv I 𝓘(ℝ, F) ι x u) (mfderiv I 𝓘(ℝ, F) ι x v) := by
  have hp : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  have hp' : extChartAt I x x ∈ range I := mem_range_self _
  have hinv : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv (I := I) x
  have hF : ContDiffAt ℝ 2 (ι ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hι).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.contDiffAt hp
  have hg' : ContDiffAt ℝ 2 g ((ι ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
    rw [Function.comp_apply, hinv]
    exact hg
  have h0' : fderiv ℝ g ((ι ∘ (extChartAt I x).symm) (extChartAt I x x)) = 0 := by
    rw [Function.comp_apply, hinv]
    exact h0
  have hD : ∀ u : E, mfderiv I 𝓘(ℝ, F) ι x u =
      fderiv ℝ (ι ∘ (extChartAt I x).symm) (extChartAt I x x) u := by
    intro u
    rw [(hι.mdifferentiableAt (by norm_num)).mfderiv, writtenInExtChartAt_vectorSpace,
      fderivWithin_of_mem_nhds hp]
    rfl
  have heq : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      g ∘ (ι ∘ (extChartAt I x).symm) := by
    have h1 : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
      (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
    exact h1.eventually hf
  have h2 := (SecondDerivative.fderivWithin_fderivWithin_eq I.uniqueDiffOn hp'
    (hg'.comp _ hF) heq).2
  rw [chartHessianB, h2, SecondDerivative.fderiv_fderiv_comp hF hg' h0' u v, ← hD u, ← hD v]
  simp only [Function.comp_apply, hinv]

/-- **The index in a local parametrisation.**  If `f` is `g ∘ ι` near an interior point `x`, for
a map `ι` into a normed space with bijective differential at `x` and a function `g` with
vanishing derivative at `ι x`, then the index of `f` at `x` is the number of negative
eigenvalues of the second derivative of `g` at `ι x`. -/
theorem morseIndex_of_eventuallyEq_comp {f : M → ℝ} {ι : M → F} {g : F → ℝ}
    {x : M} (hx : I.IsInteriorPoint x) (hι : ContMDiffAt I 𝓘(ℝ, F) 2 ι x)
    (hbij : Function.Bijective (mfderiv I 𝓘(ℝ, F) ι x))
    (hg : ContDiffAt ℝ 2 g (ι x)) (h0 : fderiv ℝ g (ι x) = 0)
    (hf : f =ᶠ[𝓝 x] g ∘ ι) :
    morseIndexB I f x =
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        (fderiv ℝ (fderiv ℝ g) (ι x)).toLinearMap₁₂) := by
  rw [morseIndex_eq_sigNeg f hx]
  refine QuadraticMap.Equivalent.sigNeg_eq ⟨⟨LinearEquiv.ofBijective
    (mfderiv I 𝓘(ℝ, F) ι x).toLinearMap hbij, fun u => ?_⟩⟩
  exact (chartHessian_of_eventuallyEq_comp hx hι hg h0 hf u u).symm

end Manifold
