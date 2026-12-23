/-
Crossings of a Heegaard diagram in an oriented 3-manifold, their signs, and the code of the
diagram.
-/
import Canon.Manifold3.HeegaardDiagram
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Signed crossings and the code of a Heegaard diagram

Let `M` be an oriented smooth 3-manifold with a Heegaard splitting `(H₁, H₂)`; `H₁` is the lower
and `H₂` the upper handlebody. The orientation of `M` orients the Heegaard surface: a frame of
the surface is positive when it becomes a positive frame of `M` after a normal vector pointing
from the lower to the upper side is appended. A lower circle and an upper circle, both oriented,
which cross transversally at a point have a sign there: `1` when the tangent of the lower circle
followed by the tangent of the upper circle is a positive frame of the surface, `-1` otherwise.
The sign is defined in the same way for any two oriented simple closed curves on the Heegaard
surface, taken in order.

## Main definitions

* `Manifold3.IsHeegaardCrossing o H₁ H₂ a b s t ε`: the simple closed curves `a` and `b` on the
  Heegaard surface of the Heegaard splitting `(H₁, H₂)` cross transversally at the point
  `a s = b t`, with sign `ε`.
* `Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε`: the lists `lower i`, `upper j` and the
  signs `ε` record the crossings of the Heegaard diagram `(α, β)`: a combinatorial code of the
  diagram.
-/

open scoped Manifold ContDiff Real
open Set

namespace Manifold3

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The simple closed curves `a` and `b` on the Heegaard surface `H₁ ∩ H₂` of the oriented
manifold `M` *cross transversally with sign `ε`* at the point `a s = b t`. In a Heegaard diagram
`a` is a lower circle and `b` an upper circle.

This means: `M` is a Hausdorff space and `(H₁, H₂)` is a Heegaard splitting of `M`, of some
genus, with lower handlebody `H₁` and upper handlebody `H₂`; `a` and `b` are simple closed curves
on its Heegaard surface, oriented by their parametrisations; and there is a smooth embedding `ψ`
of `ℝ³` into `M` which preserves orientation, sends the origin to the point `a s = b t`, and
straightens the picture: the points of the lower handlebody `H₁` are the points with third
coordinate `≤ 0`, those of the upper handlebody `H₂` the points with third coordinate `≥ 0`; the
first coordinate axis runs along `a`, in the direction of `a` (the point `(x, 0, 0)` is
`a (s * exp (i θ))` for an angle `θ` of the same sign as `x`); and the second coordinate axis
runs along `b`, in the direction of `b` when `ε = 1` and against it when `ε = -1`.

So `ε = 1` says that the tangent of `a`, the tangent of `b` and a vector pointing from the lower
to the upper handlebody form a positive frame of `M` at the crossing.

See more: kuperberg-noninvolutory-hopf p.9
See more: kuperberg-noninvolutory-hopf p.3
Convention: the sign is that of the pair (tangent of `a`, tangent of `b`) on the Heegaard surface, oriented so that a normal vector from the lower to the upper side completes a positive frame of the manifold; `a`, `b` may be any simple closed curves on the surface; the source's are a lower and an upper circle. -/
def IsHeegaardCrossing (o : Manifold.Orientation I M) (H₁ H₂ : Set M) (a b : Circle → M)
    (s t : Circle) (ε : ℤˣ) : Prop :=
  (∃ (_ : T2Space M) (g : ℕ), IsHeegaardSplitting g H₁ H₂) ∧
  Topology.IsEmbedding a ∧ Topology.IsEmbedding b ∧
  range a ⊆ H₁ ∩ H₂ ∧ range b ⊆ H₁ ∩ H₂ ∧
  ∃ ψ : EuclideanSpace ℝ (Fin 3) → M,
    ContMDiff (𝓡 3) I ∞ ψ ∧ Function.Injective ψ ∧
    (Manifold.Orientation.euclidean 3).Preserves o ψ ∧
    ψ 0 = a s ∧ ψ 0 = b t ∧
    (∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) ∧
    (∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ x * θ ∧ ψ !₂[x, 0, 0] = a (s * Circle.exp θ)) ∧
    (∀ y : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ (ε : ℤ) * y * θ ∧ ψ !₂[0, y, 0] = b (t * Circle.exp θ))

/-- The lists `lower i`, `upper j` and the signs `ε` form a *code* of the Heegaard diagram
`(α, β)` on the Heegaard splitting `(H₁, H₂)` of the oriented manifold `M`, with crossings
labelled by `X`.

This means: `(α, β)` is a Heegaard diagram on `(H₁, H₂)`, and there are, for every label `x`,
a lower circle `α (i x)` with an angle `s x` and an upper circle `β (j x)` with an angle `t x`,
both angles strictly between `0` and `2π`, such that
* the label `x` stands for the point `α (i x) (exp (i s x)) = β (j x) (exp (i t x))`, where the
  two circles cross transversally with sign `ε x`;
* different labels stand for different points, and every point on a lower and on an upper
  circle has a label;
* `lower i₀` lists the labels of the crossings on the lower circle `α i₀`, by increasing angle
  `s`, that is, in the order in which the circle meets them after its base point `α i₀ 1`;
* `upper j₀` lists the labels of the crossings on the upper circle `β j₀`, by increasing
  angle `t`.

In particular no base point is a crossing, and all crossings are transverse. Every circle is
read from its base point, the image of `1`, in the direction of its parametrisation. -/
def IsHeegaardCode [T2Space M] (o : Manifold.Orientation I M) {g : ℕ} (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) {X : Type*} (lower upper : Fin g → List X) (ε : X → ℤˣ) : Prop :=
  IsHeegaardDiagram g H₁ H₂ α β ∧
  ∃ (i j : X → Fin g) (s t : X → ℝ),
    (∀ x, s x ∈ Ioo 0 (2 * π) ∧ t x ∈ Ioo 0 (2 * π)) ∧
    (∀ x, IsHeegaardCrossing o H₁ H₂ (α (i x)) (β (j x)) (Circle.exp (s x)) (Circle.exp (t x))
      (ε x)) ∧
    (∀ x y, α (i x) (Circle.exp (s x)) = α (i y) (Circle.exp (s y)) → x = y) ∧
    (∀ i₀ j₀ u v, α i₀ u = β j₀ v → ∃ x, α (i x) (Circle.exp (s x)) = α i₀ u) ∧
    (∀ i₀, (lower i₀).Pairwise (fun x y => s x < s y) ∧ ∀ x, x ∈ lower i₀ ↔ i x = i₀) ∧
    (∀ j₀, (upper j₀).Pairwise (fun x y => t x < t y) ∧ ∀ x, x ∈ upper j₀ ↔ j x = j₀)

end Manifold3
