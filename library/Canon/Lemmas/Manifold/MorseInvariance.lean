/-
Critical points, non-degenerate critical points and their index under local diffeomorphisms.
-/
import Canon.Manifold.Morse
import Canon.Lemmas.Manifold.Morse
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Critical points under local diffeomorphisms

The notions `Manifold.IsCriticalPoint` and `Manifold.IsNondegenerateCriticalPointB` of a real
function on a manifold are defined with the preferred chart at the point.  This file shows that
they do not depend on it: they are carried along local diffeomorphisms.

* `Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt`: for a local diffeomorphism `φ` at
  `x`, the point `x` is critical for `f ∘ φ` if and only if `φ x` is critical for `f`.
* `Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt`: the same for
  non-degenerate critical points, at interior points.
* `Manifold.morseIndex_comp_of_isLocalDiffeomorphAt`: the index at a critical point is carried
  along local diffeomorphisms, at interior points.
* `Manifold.isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt`,
  `Manifold.isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt`: for a local
  parametrisation `φ` of the manifold by the model vector space, a (non-degenerate) critical point
  of `f` is one of `f ∘ φ` in the sense of calculus.
-/

open scoped Manifold ContDiff
open Filter Topology Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- **Critical points under a local diffeomorphism.**  If `φ` is a local diffeomorphism at `x`
and `f` is differentiable at `φ x`, then `x` is a critical point of `f ∘ φ` if and only if `φ x`
is a critical point of `f`. -/
theorem isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt {φ : M → M'} {x : M}
    (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) {f : M' → ℝ}
    (hf : MDifferentiableAt I' 𝓘(ℝ, ℝ) f (φ x)) :
    IsCriticalPoint I (f ∘ φ) x ↔ IsCriticalPoint I' f (φ x) := by
  have hφd : MDifferentiableAt I I' φ x := hφ.mdifferentiableAt (by simp)
  have hcomp : mfderiv I 𝓘(ℝ, ℝ) (f ∘ φ) x =
      (mfderiv I' 𝓘(ℝ, ℝ) f (φ x)).comp (mfderiv I I' φ x) := mfderiv_comp x hf hφd
  rw [IsCriticalPoint, IsCriticalPoint, hcomp]
  constructor
  · rintro ⟨-, h0⟩
    refine ⟨hf, ?_⟩
    ext w
    obtain ⟨u, rfl⟩ := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective w
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f (φ x)) => L u) h0
  · rintro ⟨-, h0⟩
    exact ⟨hf.comp x hφd, by rw [h0, ContinuousLinearMap.zero_comp]⟩

/-- At an interior point the preferred extended chart covers a neighbourhood of the image of the
point in the model vector space. -/
theorem range_mem_nhds_of_isInteriorPoint {x : M} (hx : I.IsInteriorPoint x) :
    range I ∈ 𝓝 (extChartAt I x x) :=
  mem_interior_iff_mem_nhds.1 hx

/-- At an interior point the target of the preferred extended chart is a neighbourhood of the
image of the point in the model vector space. -/
theorem extChartAt_target_mem_nhds_of_isInteriorPoint {x : M} (hx : I.IsInteriorPoint x) :
    (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
  mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)

/-- The inverse of the preferred extended chart at `x` tends to `x` at the image of `x`. -/
theorem tendsto_extChartAt_symm (x : M) :
    Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
  have h := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rwa [extChartAt_to_inv] at h

/-- A real function that is smooth at an interior point is, read in the preferred chart at the
point, a smooth function near the image of the point in the model vector space. -/
theorem contDiffAt_comp_extChartAt_symm {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (hx : I.IsInteriorPoint x) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have h := (contMDiffAt_iff.1 hf).2
  rw [← writtenInExtChartAt_real]
  exact h.contDiffAt (range_mem_nhds_of_isInteriorPoint hx)

/-- **Non-degenerate critical points under a local diffeomorphism.**  If `φ` is a local
diffeomorphism at an interior point `x` with `φ x` an interior point, and `f` is smooth near
`φ x`, then `x` is a non-degenerate critical point of `f ∘ φ` if and only if `φ x` is a
non-degenerate critical point of `f`.  In particular the non-degeneracy of the Hessian read in
the preferred chart does not depend on the chart. -/
theorem isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt [FiniteDimensional ℝ E] [IsManifold I 2 M] [IsManifold I' 2 M'] {φ : M → M'} {x : M}
    (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) {f : M' → ℝ}
    (hf : ∀ᶠ y in 𝓝 (φ x), ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ f y) (hx : I.IsInteriorPoint x)
    (hx' : I'.IsInteriorPoint (φ x)) :
    IsNondegenerateCriticalPointB I (f ∘ φ) x ↔ IsNondegenerateCriticalPointB I' f (φ x) := by
  -- the local inverse of `φ`, and the maps read in the preferred charts
  have hθx : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : E → E, ψ = extChartAt I' (φ x) ∘ φ ∘ (extChartAt I x).symm :=
    ⟨_, rfl⟩
  obtain ⟨χ, hχdef⟩ : ∃ χ : E → E,
      χ = extChartAt I x ∘ hφ.localInverse ∘ (extChartAt I' (φ x)).symm := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : E → ℝ, g = f ∘ (extChartAt I' (φ x)).symm := ⟨_, rfl⟩
  have hψp : ψ (extChartAt I x x) = extChartAt I' (φ x) (φ x) := by
    rw [hψdef, Function.comp_apply, Function.comp_apply, extChartAt_to_inv]
  -- smoothness in the charts
  have hψ : ContDiffAt ℝ 2 ψ (extChartAt I x x) := by
    have h := ((contMDiffAt_iff.1 hφ.contMDiffAt).2).contDiffAt
      (range_mem_nhds_of_isInteriorPoint hx)
    rw [hψdef]
    exact h.of_le (by norm_cast)
  have hg : ContDiffAt ℝ 2 g (ψ (extChartAt I x x)) := by
    rw [hψp, hgdef]
    exact (contDiffAt_comp_extChartAt_symm hf.self_of_nhds hx').of_le (by norm_cast)
  have hχ : DifferentiableAt ℝ χ (ψ (extChartAt I x x)) := by
    have h := ((contMDiffAt_iff.1 hφ.localInverse_contMDiffAt).2).contDiffAt
      (range_mem_nhds_of_isInteriorPoint hx')
    rw [hθx] at h
    rw [hψp, hχdef]
    exact h.differentiableAt (by simp)
  -- neighbourhoods on which the charts and the local inverse invert each other
  have hsrc : ∀ᶠ z in 𝓝 (extChartAt I x x),
      (extChartAt I x).symm z ∈ hφ.localInverse.target ∧
        φ ((extChartAt I x).symm z) ∈ (extChartAt I' (φ x)).source := by
    have h0 : ∀ᶠ y in 𝓝 x, y ∈ hφ.localInverse.target :=
      hφ.localInverse.open_target.mem_nhds hφ.localInverse_mem_target
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ hφ.localInverse.target ∧ φ y ∈ (extChartAt I' (φ x)).source :=
      h0.and
        (hφ.contMDiffAt.continuousAt.eventually (extChartAt_source_mem_nhds (I := I') (φ x)))
    exact (tendsto_extChartAt_symm x).eventually h1
  have h1 : χ ∘ ψ =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [hsrc, extChartAt_target_mem_nhds_of_isInteriorPoint hx] with z hz hzt
    rw [hχdef, hψdef]
    simp only [Function.comp_apply, id]
    rw [(extChartAt I' (φ x)).left_inv hz.2, hφ.localInverse_left_inv hz.1,
      (extChartAt I x).right_inv hzt]
  have htgt : ∀ᶠ w in 𝓝 (extChartAt I' (φ x) (φ x)),
      (extChartAt I' (φ x)).symm w ∈ hφ.localInverse.source ∧
        hφ.localInverse ((extChartAt I' (φ x)).symm w) ∈ (extChartAt I x).source := by
    have hcont : ContinuousAt hφ.localInverse (φ x) := hφ.localInverse_contMDiffAt.continuousAt
    have h0 : ∀ᶠ y in 𝓝 (φ x), y ∈ hφ.localInverse.source :=
      hφ.localInverse.open_source.mem_nhds hφ.localInverse_mem_source
    have h1 : ∀ᶠ y in 𝓝 (φ x), y ∈ hφ.localInverse.source ∧
        hφ.localInverse y ∈ (extChartAt I x).source := by
      refine h0.and ?_
      have h2 : (extChartAt I x).source ∈ 𝓝 (hφ.localInverse (φ x)) := by
        rw [hθx]
        exact extChartAt_source_mem_nhds (I := I) x
      exact hcont.eventually h2
    exact (tendsto_extChartAt_symm (φ x)).eventually h1
  have h2 : ψ ∘ χ =ᶠ[𝓝 (ψ (extChartAt I x x))] id := by
    rw [hψp]
    filter_upwards [htgt, extChartAt_target_mem_nhds_of_isInteriorPoint hx'] with w hw hwt
    rw [hχdef, hψdef]
    simp only [Function.comp_apply, id]
    rw [(extChartAt I x).left_inv hw.2, hφ.localInverse_right_inv hw.1,
      (extChartAt I' (φ x)).right_inv hwt]
  -- the two functions read in the charts
  have hleft : (f ∘ φ) ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)] g ∘ ψ := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hsrc] with z hz
    rw [hgdef, hψdef]
    simp only [Function.comp_apply]
    rw [(extChartAt I' (φ x)).left_inv hz.2]
  have hright : f ∘ (extChartAt I' (φ x)).symm =ᶠ[𝓝[range I'] (extChartAt I' (φ x) (φ x))] g := by
    rw [hgdef]
  rw [isNondegenerateCriticalPoint_iff_of_eventuallyEq hx (hg.comp _ hψ) hleft,
    isNondegenerateCriticalPoint_iff_of_eventuallyEq hx' (hψp ▸ hg) hright, ← hψp]
  exact SecondDerivative.nondegenerate_comp_iff hψ hχ hg h1 h2

/-- **Critical points in a local parametrisation.**  If `φ` is a local diffeomorphism at `p` from
the model vector space to the manifold and `f` is differentiable at `φ p`, then `φ p` is a
critical point of `f` if and only if `f ∘ φ` is differentiable at `p` with zero derivative. -/
theorem isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt {φ : E → M} {p : E}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ φ p) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (φ p)) :
    IsCriticalPoint I f (φ p) ↔ DifferentiableAt ℝ (f ∘ φ) p ∧ fderiv ℝ (f ∘ φ) p = 0 := by
  rw [← isCriticalPoint_iff_fderiv]
  exact (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hφ hf).symm

/-- **Non-degenerate critical points in a local parametrisation.**  If `φ` is a local
diffeomorphism at `p` from the model vector space to the manifold and `f` is smooth near `φ p`,
then `φ p` is a non-degenerate critical point of `f` if and only if `p` is a non-degenerate
critical point of `f ∘ φ` in the sense of calculus: the derivative of `f ∘ φ` vanishes at `p` and
its second derivative at `p` is a non-degenerate bilinear form. -/
theorem isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt [FiniteDimensional ℝ E]
    [IsManifold I 2 M] {φ : E → M} {p : E}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ φ p) {f : M → ℝ}
    (hf : ∀ᶠ y in 𝓝 (φ p), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y) :
    IsNondegenerateCriticalPointB I f (φ p) ↔
      (DifferentiableAt ℝ (f ∘ φ) p ∧ fderiv ℝ (f ∘ φ) p = 0) ∧
        ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ (f ∘ φ)) p u v ≠ 0 := by
  have hp : 𝓘(ℝ, E).IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  rw [← isNondegenerateCriticalPoint_iff_fderiv]
  exact (isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hφ hf hp
    ((hφ.isInteriorPoint_iff (by simp)).1 hp)).symm

/-- **The index under a local diffeomorphism.**  If `φ` is a local diffeomorphism at an interior
point `x` with `φ x` an interior point, and `φ x` is a critical point of a function `f` which is
smooth at `φ x`, then the index of `f ∘ φ` at `x` is the index of `f` at `φ x`.  In particular
the index at a critical point does not depend on the chart. -/
theorem morseIndex_comp_of_isLocalDiffeomorphAt [IsManifold I' ∞ M'] {φ : M → M'} {x : M}
    (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) {f : M' → ℝ}
    (hf : ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ f (φ x)) (hc : IsCriticalPoint I' f (φ x))
    (hx : I.IsInteriorPoint x) (hx' : I'.IsInteriorPoint (φ x)) :
    morseIndexB I (f ∘ φ) x = morseIndexB I' f (φ x) := by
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
  have hsrc : ∀ᶠ y in 𝓝 (φ x), y ∈ (extChartAt I' (φ x)).source :=
    extChartAt_source_mem_nhds (I := I') (φ x)
  have hright : f =ᶠ[𝓝 (φ x)] g ∘ extChartAt I' (φ x) := by
    filter_upwards [hsrc] with y hy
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
  rw [morseIndex_of_eventuallyEq_comp hx (hchart.comp x hφ2) hbij' hg h0 hleft,
    morseIndex_of_eventuallyEq_comp hx' hchart hbij hg h0 hright]
  rfl

end Manifold
