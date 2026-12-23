/-
Surgery on a manifold: cutting along a two-sided hypersurface and regluing after a twist.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Surgery along a cut

Let `M` be a smooth manifold without boundary and `E` a two-sided hypersurface of `M`, possibly
with boundary, with a bicollar `c : E × [-1, 1] → M`.  Let `f` be a diffeomorphism of `E` that is
the identity near the boundary of `E`, and let `K` be its support.  Surgery along `E` with gluing
map `f` cuts `M` along `K` and glues the two sides again after twisting one of them by `f`.

## Main definitions

* `Manifold.movedSupport f`: the support of a self-map.
* `Manifold.IsBicollar I J c`: the map `c` is a bicollar of `E` in `M`.
* `Manifold.IsCutSurgery I J c f ι φ`: the manifold `M'` with the maps `ι : M → M'` and
  `φ : E × ℝ → M'` is obtained from `M` by surgery along `E` with gluing map `f`.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {EM HM EE HE : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ EE HE)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]

/-- The support of a self-map `f` of a topological space: the closure of the set of the points
`x` with `f x ≠ x`. -/
def movedSupport (f : E → E) : Set E := closure (fixedPoints f)ᶜ

/-- The map `c : E × ℝ → M` is a **bicollar** of the manifold `E` in the manifold `M`: on
`E × [-1, 1]` it is smooth with injective differential and restricts to a closed topological
embedding, and on `(E ∖ ∂E) × (-1, 1)` it is a local diffeomorphism.  The manifold `E` is placed
in `M` by `x ↦ c (x, 0)`; the values of `c` outside `E × [-1, 1]` play no role. -/
def IsBicollar (c : E × ℝ → M) : Prop :=
  ContMDiffOn (J.prod 𝓘(ℝ)) I ∞ c (univ ×ˢ Icc (-1 : ℝ) 1) ∧
    (∀ p ∈ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1,
      Injective (mfderivWithin (J.prod 𝓘(ℝ)) I c (univ ×ˢ Icc (-1 : ℝ) 1) p)) ∧
    IsClosedEmbedding (((univ : Set E) ×ˢ Icc (-1 : ℝ) 1).domRestrict c) ∧
    IsLocalDiffeomorphOn (J.prod 𝓘(ℝ)) I ∞ c (J.interior E ×ˢ Ioo (-1 : ℝ) 1)

/-- The smooth manifold `M'`, with the maps `ι : M → M'` and `φ : E × ℝ → M'`, is obtained from
the smooth manifold without boundary `M` by **surgery** along the hypersurface `E` with gluing
map `f`: cutting `M` along `E` and gluing the two sides again after twisting one of them by `f`.

Here `E` is a smooth manifold, possibly with boundary, `c : E × ℝ → M` is a bicollar of `E` in
`M`, and `f` is a diffeomorphism of `E` that is the identity on a neighbourhood of the boundary
of `E`.  Write `K` for the support of `f` and `K₀ = c (K × {0})` for its copy in `M`.  The
conditions on `M'` are:

* `ι` is injective on `M ∖ K₀` and a local diffeomorphism there, so `M ∖ K₀` is an open
  submanifold of `M'`;
* `φ` is injective on `(E ∖ ∂E) × (-1, 1)` and a local diffeomorphism there;
* for `x` in `E ∖ ∂E`, one has `φ (x, t) = ι (c (x, t))` for `-1 < t < 0`, `φ (x, 0) = ι (c (x, 0))`
  if `x` is not in `K`, and `φ (x, t) = ι (c (f x, t))` for `0 < t < 1`;
* every point of `M'` is either `ι y` for a point `y` of `M ∖ K₀` or `φ (x, 0)` for a point `x`
  of `K`, and not both: the points `φ (x, 0)` with `x` in `K` are the copy of `K` that replaces
  `K₀`.

See more: habiro-claspers p.73
See more: purcell-hyperbolic-knot-theory p.259
See more: purcell-hyperbolic-knot-theory p.291
Convention: the result is a manifold `M'` given with its two charts, the inclusion `ι` of `M ∖ K₀` (its values on `K₀` are not used) and the collar map `φ`, not a space built from `M`; `E` is an abstract manifold placed in `M` by `x ↦ c (x, 0)`; `c` is used only at the points `(x, t)` with `-1 ≤ t ≤ 1`. -/
def IsCutSurgery [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ E]
    (c : E × ℝ → M) (f : Diffeomorph J J E E ∞)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM M'] [IsManifold I ∞ M']
    (ι : M → M') (φ : E × ℝ → M') : Prop :=
  IsBicollar I J c ∧ (∀ᶠ x in 𝓝ˢ (J.boundary E), f x = x) ∧
    IsLocalDiffeomorphOn I I ∞ ι (c '' (movedSupport f ×ˢ {0}))ᶜ ∧
    InjOn ι (c '' (movedSupport f ×ˢ {0}))ᶜ ∧
    IsLocalDiffeomorphOn (J.prod 𝓘(ℝ)) I ∞ φ (J.interior E ×ˢ Ioo (-1 : ℝ) 1) ∧
    InjOn φ (J.interior E ×ˢ Ioo (-1 : ℝ) 1) ∧
    (∀ x ∈ J.interior E, ∀ t ∈ Ioo (-1 : ℝ) 0, φ (x, t) = ι (c (x, t))) ∧
    (∀ x ∈ J.interior E, x ∉ movedSupport f → φ (x, 0) = ι (c (x, 0))) ∧
    (∀ x ∈ J.interior E, ∀ t ∈ Ioo (0 : ℝ) 1, φ (x, t) = ι (c (f x, t))) ∧
    IsCompl (ι '' (c '' (movedSupport f ×ˢ {0}))ᶜ) (φ '' (movedSupport f ×ˢ {0}))

end Manifold
