/-
Framed spheres in an oriented manifold.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere

/-!
# Framed spheres

Let `M` be an oriented smooth manifold of dimension `n`.  For `0 ≤ k ≤ n`, a framed `k`-sphere in
`M` is an orientation-reversing embedding `S : Sᵏ × Dⁿ⁻ᵏ ↪ M`, where `Sᵏ` is the unit sphere of
`ℝᵏ⁺¹`, oriented as the boundary of the unit ball, `Dⁿ⁻ᵏ` is the closed unit ball of `ℝⁿ⁻ᵏ`, and
`Sᵏ × Dⁿ⁻ᵏ` has the product orientation.  Two formal symbols `0` and `∅` are also counted as
framed spheres in `M`; surgery along `0` adds a sphere to `M` and surgery along `∅` leaves `M`
unchanged.

## Main definitions

* `Manifold.FramedSphere.Embedding o k m`: the framed `k`-spheres `Sᵏ × Dᵐ ↪ M` in the manifold
  oriented by `o`, that is, the orientation-reversing embeddings.
* `Manifold.FramedSphere o`: the framed spheres in the manifold oriented by `o`: the framed
  `k`-spheres for `0 ≤ k ≤ n` and the two formal symbols.
* `Manifold.FramedSphere.index`: the dimension of the sphere of a framed sphere.
-/

open scoped Manifold ContDiff
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A framed `k`-sphere in the manifold `M` oriented by `o`, with a disc of dimension `m`: an
orientation-reversing embedding `S : Sᵏ × Dᵐ ↪ M`.  It is a map `toFun` on the product of the unit
sphere of `ℝᵏ⁺¹` and the closed unit ball of `ℝᵐ` which is injective and is the restriction of a
smooth map `F : Sᵏ × ℝᵐ → M` whose differential at every point of `Sᵏ × Dᵐ` is a linear
isomorphism that carries the product of the standard orientations of `Sᵏ` and of `ℝᵐ` to the
opposite of `o`.  As `Sᵏ × Dᵐ` is compact and `M` is Hausdorff, such a map is an embedding; its
differential being invertible, `k + m` is the dimension of `M`.

See more: juhasz-tqft-via-surgery p.2
Convention: `Sᵏ` is the unit sphere of `ℝᵏ⁺¹`, oriented as the boundary of the ball, outward normal first; `Dᵐ` is the closed unit ball of `ℝᵐ`; products are oriented first factor first. An embedding of `Sᵏ × Dᵐ` is an injective restriction of a smooth map of `Sᵏ × ℝᵐ` immersive on `Sᵏ × Dᵐ`; `M` is Hausdorff. -/
structure FramedSphere.Embedding [T2Space M] (o : Orientation I M) (k m : ℕ) where
  /-- The map `Sᵏ × Dᵐ → M`. -/
  toFun : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M
  /-- The map is injective. -/
  injective' : Function.Injective toFun
  /-- The map extends to a smooth map of `Sᵏ × ℝᵐ` that reverses orientation at every point of
  `Sᵏ × Dᵐ`. -/
  exists_extension' : ∃ F : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      EuclideanSpace ℝ (Fin m) → M,
    ContMDiff ((𝓡 k).prod (𝓡 m)) I ∞ F ∧ (∀ p, F (p.1, p.2) = toFun p) ∧
      ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
        ((sphereOrientation k).prod (Orientation.euclidean m)).PreservesAt (-o) F (p.1, p.2)

/-- A framed sphere in the manifold `M` of dimension `n` oriented by `o`: either a framed
`k`-sphere for some `0 ≤ k ≤ n`, that is, an embedding `S : Sᵏ × Dⁿ⁻ᵏ ↪ M` that reverses
orientation, where `Sᵏ × Dⁿ⁻ᵏ` carries its standard product orientation, or one of the two formal
symbols `0` and `∅`.  The symbol `0` stands for the framed attaching sphere of a 0-handle.

See more: juhasz-tqft-via-surgery p.2
Convention: the framed `k`-spheres are the `FramedSphere.Embedding o k m` with `k + m = n`, that is `m = n - k` and `0 ≤ k ≤ n`, where `n` is the dimension of the model vector space of `M`; the formal symbols `0` and `∅` are two further elements, distinct from each other and from every embedding. -/
inductive FramedSphere [T2Space M] (o : Orientation I M) : Type _
  /-- The formal symbol `0`, the framed attaching sphere of a 0-handle. -/
  | zero : FramedSphere o
  /-- The formal symbol `∅`, the empty framed sphere. -/
  | empty : FramedSphere o
  /-- A framed `k`-sphere: an orientation-reversing embedding of `Sᵏ × Dᵐ`, `k + m = n`. -/
  | sphere (k m : ℕ) (h : k + m = finrank ℝ E) (S : FramedSphere.Embedding o k m) : FramedSphere o

/-- The dimension `k` of the sphere of a framed `k`-sphere; the formal symbols `0` and `∅` have
none. -/
def FramedSphere.index [T2Space M] {o : Orientation I M} : FramedSphere o → Option ℕ
  | .zero => none
  | .empty => none
  | .sphere k _ _ _ => some k

end Manifold
