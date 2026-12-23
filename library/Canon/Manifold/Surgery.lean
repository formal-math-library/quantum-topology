/-
Surgery on an oriented manifold along a framed sphere.
-/
import Canon.Manifold.FramedSphere
import Canon.Manifold.OrientedDiffeomorphic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Surgery along a framed sphere

Let `M` be an oriented smooth manifold of dimension `n` and let `S` be a framed sphere in `M`.
Surgery on `M` along `S` produces an oriented manifold `M(S)` of the same dimension:

* for a framed `k`-sphere `S : Sᵏ × Dⁿ⁻ᵏ ↪ M`, the interior of the image of `S` is removed and
  `Dᵏ⁺¹ × Sⁿ⁻ᵏ⁻¹` is glued in along `Sᵏ × Sⁿ⁻ᵏ⁻¹` by the restriction of `S`, the corners being
  smoothed;
* for the formal symbol `0`, a sphere is added: `M(0) = M ⊔ Sⁿ`;
* for the formal symbol `∅`, nothing happens: `M(∅) = M`.

The manifold `M(S)` is determined up to orientation-preserving diffeomorphism, so the file
defines the relation between a framed sphere and the oriented manifolds that result from surgery
along it.

## Main definitions

* `Manifold.FramedSphere.Embedding.core`: the core `S(Sᵏ × {0})` of a framed `k`-sphere.
* `Manifold.FramedSphere.IsSurgery T o'`: the manifold oriented by `o'` is the result of surgery
  along the framed sphere `T`.

## Implementation notes

Gluing in the handle and smoothing the corners are done in one step, as in Milnor's *A procedure
for killing homotopy groups of differentiable manifolds*: the tube `S(Sᵏ × Dᵐ)` minus the core
is kept, and its point `S(u, θv)`, for unit vectors `u`, `v` and `0 < θ ≤ 1`, is the point
`(θu, v)` of the handle `Dᵏ⁺¹ × Sᵐ⁻¹`.  Thus the result `N` contains the handle, and `N` minus
the belt sphere `{0} × Sᵐ⁻¹` of the handle is `M` minus the core; the smooth structure of `N`
across the seam `Sᵏ × Sᵐ⁻¹` is the one read off from the collar `θ ↦ S(u, θv)` in `M`.
-/

open scoped Manifold ContDiff
open Module Metric Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : Orientation I M} {k m : ℕ}

namespace FramedSphere

/-- The core of a framed `k`-sphere `S : Sᵏ × Dᵐ ↪ M`: the image `S(Sᵏ × {0})` of the sphere
itself, where `0` is the centre of the disc. -/
def Embedding.core (S : Embedding o k m) : Set M :=
  range fun u => S.toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- The subset `B` of `N` is the belt sphere of a handle glued to `M` along the framed
`k`-sphere `S : Sᵏ × Dᵐ ↪ M`, where `i : N → M` is a map whose restriction to the complement of
`B` is to identify it with the complement of the core of `S`.

* If `m = 0` the handle `Dᵏ⁺¹ × S⁻¹` is empty, and `B` is empty.
* If `m ≥ 1` there is a map `g` on `ℝᵏ⁺¹ × Sᵐ⁻¹` which is injective on the handle
  `Dᵏ⁺¹ × Sᵐ⁻¹` and, on its interior, smooth with invertible differential, such that
  `B = g({0} × Sᵐ⁻¹)` and, for unit vectors `u`, `v` and `0 < θ ≤ 1`, the map `i` carries the
  point `g(θu, v)` of the handle to the point `S(u, θv)` of the tube around the sphere.  For
  `θ = 1` this glues the boundary `Sᵏ × Sᵐ⁻¹` of the handle by the restriction of `S`. -/
def Embedding.IsBeltSphere : ∀ {m : ℕ}, Embedding o k m → (N → M) → Set N → Prop
  | 0, _, _, B => B = ∅
  | m' + 1, S, i, B =>
    ∃ g : EuclideanSpace ℝ (Fin (k + 1)) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1 → N,
      InjOn g (closedBall 0 1 ×ˢ univ) ∧
      ContMDiffOn ((𝓡 (k + 1)).prod (𝓡 m')) I ∞ g (ball 0 1 ×ˢ univ) ∧
      (∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
          (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1)),
        Function.Bijective (mfderiv ((𝓡 (k + 1)).prod (𝓡 m')) I g q)) ∧
      B = g '' ({0} ×ˢ univ) ∧
      ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
        (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1)
        (w : closedBall (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1) (θ : ℝ),
        θ ∈ Ioc (0 : ℝ) 1 →
        (w : EuclideanSpace ℝ (Fin (m' + 1))) = θ • (v : EuclideanSpace ℝ (Fin (m' + 1))) →
        i (g (θ • (u : EuclideanSpace ℝ (Fin (k + 1))), v)) = S.toFun (u, w)

/-- The manifold `N` oriented by `o'` is the result of surgery on `M` along the framed
`k`-sphere `S : Sᵏ × Dᵐ ↪ M`: there are a subset `B` of `N`, the belt sphere of the handle, and a
map `i : N → M` which restricts to an orientation-preserving diffeomorphism of the complement of
`B` onto the complement of the core of `S` — an injective local diffeomorphism with that image —
and `B` is the belt sphere of a handle `Dᵏ⁺¹ × Sᵐ⁻¹` glued along `S` in the sense of
`Embedding.IsBeltSphere`.  For manifolds with boundary this makes the boundary of `N` off the
belt sphere correspond to the boundary of `M` off the core. -/
def Embedding.IsSurgery [T2Space N] (S : Embedding o k m) (o' : Orientation I N) : Prop :=
  ∃ (i : N → M) (B : Set N), S.IsBeltSphere i B ∧ IsLocalDiffeomorphOn I I ∞ i Bᶜ ∧ InjOn i Bᶜ ∧
    (∀ y ∈ Bᶜ, o'.PreservesAt o i y) ∧ i '' Bᶜ = S.coreᶜ

/-- The oriented manifold `N`, with orientation `o'`, is the result `M(T)` of surgery on the
oriented manifold `M` along the framed sphere `T`.  The surgered manifold is determined up to
orientation-preserving diffeomorphism, and this is the relation "`N` is `M(T)`".

* For the formal symbol `∅`: `N` is `M`, that is, the two are diffeomorphic as oriented
  manifolds.
* For the formal symbol `0`: `N` is the disjoint union of `M` and the sphere `Sⁿ`, where `n` is
  the dimension of `M`: there are injective orientation-preserving local diffeomorphisms of `M` and
  of `Sⁿ` into `N` whose images are complementary, so that they are open embeddings.
* For a framed `k`-sphere `S : Sᵏ × Dᵐ ↪ M`: `N` is `M` with the interior of the image of `S`
  removed and the handle `Dᵏ⁺¹ × Sᵐ⁻¹` glued in along `Sᵏ × Sᵐ⁻¹` by `S`, with corners smoothed.
  Precisely, `N` contains the handle `Dᵏ⁺¹ × Sᵐ⁻¹`, smoothly embedded away from its boundary,
  and the complement in `N` of its belt sphere `{0} × Sᵐ⁻¹` is identified, by a diffeomorphism
  compatible with the orientations, with the complement in `M` of the core `S(Sᵏ × {0})`, the
  point `(θu, v)` of the handle being the point `S(u, θv)` of `M` for unit vectors `u`, `v` and
  `0 < θ ≤ 1`.  When `m = 0` the handle is empty and `N` is the complement of the image of `S`.

The orientation of `N` on the belt sphere is not prescribed: it is determined there by
continuity, the complement of the belt sphere being dense.

See more: juhasz-tqft-via-surgery p.2
Convention: `M(T)` is defined up to oriented diffeomorphism, so this is a relation between `T` and an oriented Hausdorff manifold `N` modelled as `M`. Handle and smoothed corners as in Milnor: `N` minus the belt sphere of `Dᵏ⁺¹ × Sᵐ⁻¹` is `M` minus the core `S(Sᵏ × 0)`, and `(θu, v) = S(u, θv)`, `0 < θ ≤ 1`. -/
def IsSurgery [T2Space N] (T : FramedSphere o) (o' : Orientation I N) : Prop :=
  match T with
  | .empty => o.Diffeomorphic o'
  | .zero => ∃ (n : ℕ) (a : M → N) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → N),
      n = finrank ℝ E ∧ IsLocalDiffeomorph I I ∞ a ∧ IsLocalDiffeomorph (𝓡 n) I ∞ b ∧
      Function.Injective a ∧ Function.Injective b ∧
      o.Preserves o' a ∧ (sphereOrientation n).Preserves o' b ∧ IsCompl (range a) (range b)
  | .sphere _ _ _ S => S.IsSurgery o'

end FramedSphere

end Manifold
