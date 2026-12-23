/-
The trace of a surgery along a framed sphere.
-/
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.Surgery
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The trace of a surgery

Let `M` be an oriented manifold of dimension `n` and let `S : Sᵏ × Dⁿ⁻ᵏ ↪ M` be a framed
`k`-sphere in `M`.  The trace of the surgery along `S` is the manifold with boundary

  `W(S) = (M × [0, 1]) ∪_S (Dᵏ⁺¹ × Dⁿ⁻ᵏ)`

of dimension `n + 1`: the handle `Dᵏ⁺¹ × Dⁿ⁻ᵏ` is glued to the cylinder `M × [0, 1]` along the
part `Sᵏ × Dⁿ⁻ᵏ` of its boundary, by the map `S` into the top `M × {1}` of the cylinder.  The
boundary of `W(S)` is made of the bottom `M × {0}` of the cylinder, the incoming end, and of the
manifold `M(S)` obtained from `M` by the surgery along `S`, the outgoing end.

As `M(S)`, the trace is determined up to diffeomorphism, so the file defines the relation "`W` is
the trace of the surgery along `S`" rather than a type.

## Main definition

* `Manifold.FramedSphere.Embedding.IsTrace S oN oW j`: the oriented manifold with boundary `W` is
  the trace of the surgery along the framed sphere `S` in `M`, the map `j : M ⊕ N → W` placing
  `M` as its incoming end and `N` as its outgoing end.
-/

open scoped Manifold ContDiff
open Module Metric Set

namespace Manifold

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]
  {o : Orientation (𝓡 n) M} {k m : ℕ}

/-- The cylinder `c` and the handle `h` exhibit `W` as the trace of the surgery along `S`: they
satisfy the clauses that are listed for `IsTrace` below.  Maps of the handle that agree on
`Dᵏ⁺¹ × Dᵐ` are interchangeable.  A choice of `c` and `h` is a diffeomorphism of the trace with
`W` that is the identity on `M`. -/
def FramedSphere.Embedding.IsTraceWith [T2Space W] (S : FramedSphere.Embedding o k m)
    (oN : Orientation (𝓡 n) N) (oW : Orientation (𝓡∂ (n + 1)) W) (j : M ⊕ N → W)
    (c : M × unitInterval → W)
    (h : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W) : Prop :=
  Topology.IsClosedEmbedding c ∧
  ContinuousOn h (closedBall 0 1 ×ˢ closedBall 0 1) ∧
  InjOn h (closedBall 0 1 ×ˢ closedBall 0 1) ∧
  range c ∪ h '' (closedBall 0 1 ×ˢ closedBall 0 1) = univ ∧
  (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
    h (p.1, p.2) = c (S.toFun p, 1)) ∧
  (∀ z, ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, c z = h q → ‖q.1‖ = 1) ∧
  (∀ z : M × unitInterval,
    ¬(z.2 = 1 ∧ ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
      ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ = 1 ∧ S.toFun p = z.1) →
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ c z ∧
      Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c z)) ∧
  (∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1) →
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
        (𝓡∂ (n + 1)) ∞ h (closedBall 0 1 ×ˢ closedBall 0 1) q ∧
      Function.Injective
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
          (𝓡∂ (n + 1)) h (closedBall 0 1 ×ˢ closedBall 0 1) q)) ∧
  (∀ x, j (Sum.inl x) = c (x, 0)) ∧
  ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j ∧ ((-o).sum oN).IsBoundary j oW ∧
  k + m = finrank ℝ (EuclideanSpace ℝ (Fin n)) ∧
  ∃ (i : N → M) (B : Set N), S.IsBeltSphere i B ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ i Bᶜ ∧
    InjOn i Bᶜ ∧ (∀ y ∈ Bᶜ, oN.PreservesAt o i y) ∧ i '' Bᶜ = S.coreᶜ ∧
    (∀ y ∈ Bᶜ, i y ∉ range S.toFun → j (Sum.inr y) = c (i y, 1)) ∧
    ∀ y ∈ Bᶜ, ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, S.toFun p = i y →
      j (Sum.inr y) = h (‖(p.2 : EuclideanSpace ℝ (Fin m))‖ •
          (p.1 : EuclideanSpace ℝ (Fin (k + 1))),
        ‖(p.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ • (p.2 : EuclideanSpace ℝ (Fin m)))

/-- The manifold with boundary `W`, of dimension `n + 1` and oriented by `oW`, is the **trace**
`W(S) = (M × [0, 1]) ∪_S (Dᵏ⁺¹ × Dᵐ)` of the surgery along the framed `k`-sphere
`S : Sᵏ × Dᵐ ↪ M` in the oriented manifold `M` of dimension `n`, and the map `j : M ⊕ N → W`
makes it a cobordism from `M` to the manifold `N` oriented by `oN`.  There are a map
`c : M × [0, 1] → W`, the cylinder, and a map `h : ℝᵏ⁺¹ × ℝᵐ → W`, of which only the restriction
to the handle `Dᵏ⁺¹ × Dᵐ` matters, such that:

* `c` is a closed embedding, `h` is continuous and injective on the handle, and the cylinder and
  the handle cover `W`;
* the part `Sᵏ × Dᵐ` of the boundary of the handle is identified with its image in the top
  `M × {1}` of the cylinder by `S`, that is `h (u, v) = c (S (u, v), 1)`, and the cylinder and
  the handle do not meet elsewhere;
* `c` and `h` are smooth with injective differentials away from the corners, which are the
  points `(S (u, v), 1)` of the cylinder and `(u, v)` of the handle with `‖u‖ = ‖v‖ = 1`;
* the incoming end is the bottom of the cylinder: `j (inl x) = c (x, 0)`;
* `W` is a cobordism from `M` to `N`: the map `j` is smooth and, by it, the disjoint union of
  `M` with the orientation opposite to `o` and of `N` with the orientation `oN` is the oriented
  boundary of `W`;
* the outgoing end is `M(S)`, read inside `W`: there are a belt sphere `B` in `N` and an
  identification `i` of `N` minus `B` with `M` minus the core of `S` which make `N` the result of
  the surgery, and by `j` a point `y` outside `B` goes to the top `(i y, 1)` of the cylinder if
  `i y` is outside the tube, and to the point `(‖w‖u, w/‖w‖)` of the handle if `i y = S (u, w)`.
  On the belt sphere `j` is then determined by continuity.

The orientation `oW` is determined by the others, every point of `W` being joined to the
incoming end.

See more: juhasz-tqft-via-surgery p.11
See more: juhasz-tqft-via-surgery p.11
Convention: `W(S)` is defined up to diffeomorphism, so this is a relation on an oriented manifold with boundary `W` and a map `j` of `M ⊔ N` onto its boundary; corners are smoothed. `M` need not be compact: `W` is compact exactly when `M` is, and is then an oriented cobordism. Boundary: outward normal first. -/
def FramedSphere.Embedding.IsTrace [T2Space W] (S : FramedSphere.Embedding o k m)
    (oN : Orientation (𝓡 n) N) (oW : Orientation (𝓡∂ (n + 1)) W) (j : M ⊕ N → W) : Prop :=
  ∃ (c : M × unitInterval → W)
    (h : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W),
    S.IsTraceWith oN oW j c h

end Manifold
