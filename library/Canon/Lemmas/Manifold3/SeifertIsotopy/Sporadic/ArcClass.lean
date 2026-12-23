/-
Classes of pushed arcs of a band between corners.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush

/-!
# Classes of pushed arcs between corners

An end of an arc of the band moves along its edge as the level moves in a slab in which the height
is monotone on the knot, so it is joined to a corner of a fixed level, which may be seen on the
other edge across the seam. Closed up by the pushes of these joins, an arc of any level gives a
homotopy class of paths between the pushes of two corners.

## Main definitions

* `Manifold3.SeifertIsotopy.IsBandPushed.IsEdgeJoin`
* `Manifold3.SeifertIsotopy.IsBandPushed.IsArcClass`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {a : ℝ × ℝ → M} {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)}
  {c c' d d' t : ℝ} {η : I}

namespace IsBandPushed

variable (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)

/-- The class `K` is the push of a segment of an edge from a copy of the corner `z₀` to the end
`z`. -/
def IsEdgeJoin (z₀ z : ↥(bandDomain (h ∘ a) c' d'))
    (K : Path.Homotopic.Quotient (hp.push z₀) (hp.push z)) : Prop :=
  ∃ (z' : ↥(bandDomain (h ∘ a) c' d')) (Y : Path z' z)
    (he : coverMap (ψ z₀) = coverMap (ψ z')),
    |(z : ℝ × ℝ).1| = 1 ∧
      (∀ s, ((Y s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).1 = (z : ℝ × ℝ).1) ∧
      K = Path.Homotopic.Quotient.mk ((Y.map hp.push.continuous).cast (hp.push_congr he) rfl)

/-- The class `C` between the corners `z₀` and `z₁` is the push of the arc `w`, closed up by edge
joins at its two ends. -/
def IsArcClass (w : ℝ → ℝ × ℝ) (z₀ z₁ : ↥(bandDomain (h ∘ a) c' d'))
    (C : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)) : Prop :=
  ∃ (za zb : ↥(bandDomain (h ∘ a) c' d')) (W : Path za zb)
    (K : Path.Homotopic.Quotient (hp.push z₀) (hp.push za))
    (K' : Path.Homotopic.Quotient (hp.push z₁) (hp.push zb)),
    (∀ s : I, ((W s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ) = w (2 * (s : ℝ) - 1)) ∧
      hp.IsEdgeJoin z₀ za K ∧ hp.IsEdgeJoin z₁ zb K' ∧
      C = (K.trans (Path.Homotopic.Quotient.mk (W.map hp.push.continuous))).trans K'.symm

end IsBandPushed

end Manifold3.SeifertIsotopy

end
