/-
The differential of a map into a manifold, read along curves.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The differential along a curve

The value of the differential of a map `f : F → M` of a normed space into a manifold on a vector
`a'` is the velocity of the curve `u ↦ f (a u)`, for any curve `a` of `F` with velocity `a'`.
So if two such composite curves agree for the parameters of a set with unique tangent at `0`,
for instance an interval of which `0` is a point or an end, the two differentials agree on
the two velocities.  Nothing is asked of the maps away from the curves, which is what is needed
at the end of a window where a map is known by a formula.

## Main results

* `Manifold.hasMFDerivAt_zero_unique_of_eqOn`: two curves of a manifold which agree on a set with
  unique tangent at `0` have the same velocity at `0`.
* `Manifold.mfderiv_apply_eq_of_eqOn_curves`: the differentials of two maps agree on the
  velocities of two curves whose images agree.
* `Manifold.mfderiv_apply_eq_of_eqOn_line`: two maps which agree on a piece of a line through a
  point have differentials with the same value on its direction.
* `Manifold.mfderiv_apply_eq_of_eqOn_line_curve`: the differential of a map which on a piece of
  a line is the image of a curve by a second map.
-/

open Set
open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Two curves of a manifold which agree on a set of parameters with unique tangent at `0` have
the same velocity at `0`. -/
theorem hasMFDerivAt_zero_unique_of_eqOn {c c' : ℝ → M} {s : Set ℝ}
    (hs : UniqueDiffWithinAt ℝ s 0) (h0 : (0 : ℝ) ∈ s) (heq : EqOn c c' s)
    {L : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace I (c 0)}
    {L' : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace I (c' 0)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 L) (hc' : HasMFDerivAt 𝓘(ℝ, ℝ) I c' 0 L') :
    (L : ℝ →L[ℝ] E) = L' := by
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c s 0 L := hc.hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c s 0 L' :=
    hc'.hasMFDerivWithinAt.congr_mono (fun x hx => heq hx) (heq h0) subset_rfl
  exact (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs).eq h1 h2

/-- The differentials of two maps into a manifold agree on the velocities of two curves whose
images by the two maps agree on a set of parameters with unique tangent at `0`. -/
theorem mfderiv_apply_eq_of_eqOn_curves {f : F → M} {φ : F' → M} {a : ℝ → F} {c : ℝ → F'}
    {q a' : F} {p c' : F'} {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s 0) (h0 : (0 : ℝ) ∈ s)
    (ha0 : a 0 = q) (ha : HasDerivAt a a' 0) (hf : MDifferentiableAt 𝓘(ℝ, F) I f q)
    (hc0 : c 0 = p) (hc : HasDerivAt c c' 0) (hφ : MDifferentiableAt 𝓘(ℝ, F') I φ p)
    (heq : ∀ u ∈ s, f (a u) = φ (c u)) :
    (mfderiv 𝓘(ℝ, F) I f q a' : E) = mfderiv 𝓘(ℝ, F') I φ p c' := by
  subst ha0 hc0
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I (f ∘ a) 0
      ((mfderiv 𝓘(ℝ, F) I f (a 0)).comp (ContinuousLinearMap.toSpanSingleton ℝ a')) :=
    HasMFDerivAt.comp (0 : ℝ) hf.hasMFDerivAt ha.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (φ ∘ c) 0
      ((mfderiv 𝓘(ℝ, F') I φ (c 0)).comp (ContinuousLinearMap.toSpanSingleton ℝ c')) :=
    HasMFDerivAt.comp (0 : ℝ) hφ.hasMFDerivAt hc.hasFDerivAt.hasMFDerivAt
  have h := hasMFDerivAt_zero_unique_of_eqOn hs h0 (fun u hu => heq u hu) h1 h2
  have e1 : (ContinuousLinearMap.toSpanSingleton ℝ a') (1 : ℝ) = a' := by simp
  have e2 : (ContinuousLinearMap.toSpanSingleton ℝ c') (1 : ℝ) = c' := by simp
  have h' : (mfderiv 𝓘(ℝ, F) I f (a 0) ((ContinuousLinearMap.toSpanSingleton ℝ a') (1 : ℝ)) : E) =
      mfderiv 𝓘(ℝ, F') I φ (c 0) ((ContinuousLinearMap.toSpanSingleton ℝ c') (1 : ℝ)) :=
    congrArg (fun L : ℝ →L[ℝ] E => L 1) h
  rw [e1, e2] at h'
  exact h'

/-- Two maps into a manifold which agree on a piece of the line through `q` of direction `v`
have differentials at `q` with the same value on `v`. -/
theorem mfderiv_apply_eq_of_eqOn_line {f f' : F → M} {q v : F} {s : Set ℝ}
    (hs : UniqueDiffWithinAt ℝ s 0) (h0 : (0 : ℝ) ∈ s)
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f q) (hf' : MDifferentiableAt 𝓘(ℝ, F) I f' q)
    (heq : ∀ u ∈ s, f (q + u • v) = f' (q + u • v)) :
    (mfderiv 𝓘(ℝ, F) I f q v : E) = mfderiv 𝓘(ℝ, F) I f' q v := by
  have ha : HasDerivAt (fun u : ℝ => q + u • v) v 0 := by
    have h1 : HasDerivAt (fun u : ℝ => u • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    simpa using h1.const_add q
  exact mfderiv_apply_eq_of_eqOn_curves hs h0 (by simp) ha hf (by simp) ha hf' heq

/-- If on a piece of the line through `q` of direction `v` the map `f` is the image by a map `φ`
of a curve `c`, the differential of `f` at `q` sends `v` to the image of the velocity of `c` by
the differential of `φ`. -/
theorem mfderiv_apply_eq_of_eqOn_line_curve {f : F → M} {φ : F' → M} {c : ℝ → F'}
    {q v : F} {p c' : F'} {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s 0) (h0 : (0 : ℝ) ∈ s)
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f q)
    (hc0 : c 0 = p) (hc : HasDerivAt c c' 0) (hφ : MDifferentiableAt 𝓘(ℝ, F') I φ p)
    (heq : ∀ u ∈ s, f (q + u • v) = φ (c u)) :
    (mfderiv 𝓘(ℝ, F) I f q v : E) = mfderiv 𝓘(ℝ, F') I φ p c' := by
  have ha : HasDerivAt (fun u : ℝ => q + u • v) v 0 := by
    have h1 : HasDerivAt (fun u : ℝ => u • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const v
    simpa using h1.const_add q
  exact mfderiv_apply_eq_of_eqOn_curves hs h0 (by simp) ha hf hc0 hc hφ heq

end Manifold
