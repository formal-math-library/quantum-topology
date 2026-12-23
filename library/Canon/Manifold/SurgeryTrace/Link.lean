/-
The trace of a surgery along a framed link: one handle for each of its spheres.
-/
import Canon.Manifold.SurgeryTrace

/-!
# The trace of a surgery along a framed link

Let `S` be a family of `r` framed `k`-spheres `S a : Sᵏ × Dᵐ ↪ M` in an oriented manifold `M` of
dimension `n` with disjoint images, a framed link when `k = 1` and `n = 3`.  The trace of the
surgery along the family is the manifold with boundary

  `W(S) = (M × [0, 1]) ∪ (Dᵏ⁺¹ × Dᵐ) ∪ … ∪ (Dᵏ⁺¹ × Dᵐ)`

with one handle for each sphere, all of them attached to the top `M × {1}` of the cylinder.  Its
incoming end is `M`, and its outgoing end is the result of the surgeries along all the spheres.

## Main definitions

* `Manifold.FramedSphere.IsLinkTrace S oN oW j`: the oriented manifold with boundary `W` is the
  trace of the surgery along the family `S`, the map `j : M ⊕ N → W` placing its two ends.
* `Manifold.FramedSphere.IsLinkTraceWith S oN oW j c h`: the same with the cylinder `c` and the
  handles `h a` given.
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
  {o : Orientation (𝓡 n) M} {k m r : ℕ}

/-- The cylinder `c` and the handles `h a` exhibit `W` as the trace of the surgery along the
family `S` of framed spheres: they satisfy the clauses that are listed for `IsLinkTrace` below.
Maps of a handle that agree on `Dᵏ⁺¹ × Dᵐ` are interchangeable. -/
def FramedSphere.IsLinkTraceWith [T2Space W] (S : Fin r → FramedSphere.Embedding o k m)
    (oN : Orientation (𝓡 n) N) (oW : Orientation (𝓡∂ (n + 1)) W) (j : M ⊕ N → W)
    (c : M × unitInterval → W)
    (h : Fin r → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W) : Prop :=
  Topology.IsClosedEmbedding c ∧
  (∀ a, ContinuousOn (h a) (closedBall 0 1 ×ˢ closedBall 0 1)) ∧
  (∀ a, InjOn (h a) (closedBall 0 1 ×ˢ closedBall 0 1)) ∧
  (Pairwise fun a b => Disjoint (h a '' (closedBall 0 1 ×ˢ closedBall 0 1))
    (h b '' (closedBall 0 1 ×ˢ closedBall 0 1))) ∧
  range c ∪ ⋃ a, h a '' (closedBall 0 1 ×ˢ closedBall 0 1) = univ ∧
  (∀ a, ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
    h a (p.1, p.2) = c ((S a).toFun p, 1)) ∧
  (∀ a z, ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, c z = h a q → ‖q.1‖ = 1) ∧
  (∀ z : M × unitInterval,
    ¬(z.2 = 1 ∧ ∃ (a : Fin r) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1),
      ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ = 1 ∧ (S a).toFun p = z.1) →
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ c z ∧
      Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c z)) ∧
  (∀ a, ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1) →
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
        (𝓡∂ (n + 1)) ∞ (h a) (closedBall 0 1 ×ˢ closedBall 0 1) q ∧
      Function.Injective
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m))
          (𝓡∂ (n + 1)) (h a) (closedBall 0 1 ×ˢ closedBall 0 1) q)) ∧
  (∀ x, j (Sum.inl x) = c (x, 0)) ∧
  ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j ∧ ((-o).sum oN).IsBoundary j oW ∧
  k + m = finrank ℝ (EuclideanSpace ℝ (Fin n)) ∧
  ∃ (i : N → M) (B : Fin r → Set N), (∀ a, (S a).IsBeltSphere i (B a)) ∧
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ i (⋃ a, B a)ᶜ ∧ InjOn i (⋃ a, B a)ᶜ ∧
    (∀ y ∈ (⋃ a, B a)ᶜ, oN.PreservesAt o i y) ∧ i '' (⋃ a, B a)ᶜ = (⋃ a, (S a).core)ᶜ ∧
    (∀ y ∈ (⋃ a, B a)ᶜ, (∀ a, i y ∉ range (S a).toFun) → j (Sum.inr y) = c (i y, 1)) ∧
    ∀ a, ∀ y ∈ (⋃ a, B a)ᶜ, ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, (S a).toFun p = i y →
      j (Sum.inr y) = h a (‖(p.2 : EuclideanSpace ℝ (Fin m))‖ •
          (p.1 : EuclideanSpace ℝ (Fin (k + 1))),
        ‖(p.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ • (p.2 : EuclideanSpace ℝ (Fin m)))

/-- The manifold with boundary `W`, of dimension `n + 1` and oriented by `oW`, is the **trace** of
the surgery along the framed spheres `S a : Sᵏ × Dᵐ ↪ M`, for `a` less than `r`, in the oriented
manifold `M` of dimension `n`, and the map `j : M ⊕ N → W` makes it a cobordism from `M` to the
manifold `N` oriented by `oN`.  There are a map `c : M × [0, 1] → W`, the cylinder, and for every
`a` a map `h a : ℝᵏ⁺¹ × ℝᵐ → W`, of which only the restriction to the handle `Dᵏ⁺¹ × Dᵐ` matters,
such that:

* `c` is a closed embedding, each `h a` is continuous and injective on the handle, different
  handles are disjoint, and the cylinder and the handles cover `W`;
* the part `Sᵏ × Dᵐ` of the boundary of the handle of `a` is identified with its image in the top
  `M × {1}` of the cylinder by `S a`, so that the images of the spheres are disjoint, and the
  cylinder and the handle do not meet elsewhere;
* `c` and the `h a` are smooth with injective differentials away from the corners, which are the
  points `(S a (u, v), 1)` of the cylinder and `(u, v)` of the handles with `‖u‖ = ‖v‖ = 1`;
* the incoming end is the bottom of the cylinder: `j (inl x) = c (x, 0)`;
* `W` is a cobordism from `M` to `N`: the map `j` is smooth and, by it, the disjoint union of
  `M` with the orientation opposite to `o` and of `N` with the orientation `oN` is the oriented
  boundary of `W`;
* the outgoing end is the result of the surgeries, read inside `W`: there are belt spheres `B a`
  in `N` and an identification `i` of `N` minus the belt spheres with `M` minus the cores of the
  `S a` which make `N` the result of the surgery along each of them, and by `j` a point `y` off
  the belt spheres goes to the top `(i y, 1)` of the cylinder if `i y` is outside the tubes, and
  to the point `(‖w‖u, w/‖w‖)` of the handle of `a` if `i y = S a (u, w)`.

For one sphere this is the trace of `FramedSphere.Embedding.IsTrace`, and for none the cylinder.

See more: standard ; ozsvath-szabo-absolutely-graded-floer p.54
Convention: as for one sphere: a relation on an oriented manifold with boundary `W` and a map `j` of `M ⊔ N` onto its boundary; corners are smoothed; `M` need not be compact; outward normal first. All spheres have one dimension, and the handles are attached to the cylinder at once. -/
def FramedSphere.IsLinkTrace [T2Space W] (S : Fin r → FramedSphere.Embedding o k m)
    (oN : Orientation (𝓡 n) N) (oW : Orientation (𝓡∂ (n + 1)) W) (j : M ⊕ N → W) : Prop :=
  ∃ (c : M × unitInterval → W)
    (h : Fin r → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W),
    FramedSphere.IsLinkTraceWith S oN oW j c h

end Manifold
