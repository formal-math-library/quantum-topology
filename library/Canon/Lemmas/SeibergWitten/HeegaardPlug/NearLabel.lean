/-
Paths of pairs near the generators that belong to a Heegaard diagram.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormCount
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Paths near generators

The generators of the Floer complex of a Heegaard diagram are pairs `[x, k]` of a tuple of crossings
of the curves and a number. The corresponding solutions on the manifold have a zero along the line of
each point of `x`, and `k` zeros along the short orbit.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.IsFine F ε`: small numbers.
* `SeibergWitten.HeegaardPlug.IsNearLabel P F ε x k n s`: the path `n` is near `[x, k]` around the
  time `s`.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The disc of radius `ε` about the point `p` of a surface, in a chart. -/
def chartDisc (p : S) (ε : ℝ) : Set S := (chartAt ℂ p).symm '' ball (chartAt ℂ p p) ε

/-- The number `ε` is so small that the discs of radius `3 ε` about the crossings of the curves are
disjoint and do not meet the disc about the basepoint, and the points where the complex time is
small lie near the short orbit. -/
structure PlugField.IsFine (F : PlugField o ι a b c thin T L) (ε : ℝ) : Prop where
  pos : 0 < ε
  lt_one : ε < 1
  ball_subset (p : S) (hp : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) :
    ball (chartAt ℂ p p) (3 * ε) ⊆ (chartAt ℂ p).target
  disjoint (p q : S) (hp : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)
    (hq : q ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) (h : p ≠ q) :
    Disjoint (chartDisc p (3 * ε)) (chartDisc q (3 * ε))
  disjoint_basepoint (p : S) (hp : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) :
    Disjoint (chartDisc p (3 * ε)) (c.symm '' closedBall 0 1)
  mem_short (x : M) (hx : ‖F.winding x‖ ≤ ε) : x ∈ F.short.image (F.short.radius / 4)

/-- Around the time `s` the spinor of the path `n` is small, on the screen of the plug, only near the
lines of the points of the tuple `x` and near the short orbit. It has one zero across each of these
lines and `k` zeros across the orbit. -/
structure IsNearLabel (P : PathSequence o) (F : PlugField o ι a b c thin T L) (ε : ℝ)
    (x : SymmetricProductSpace S g) (k n : ℕ) (s : ℝ) : Prop where
  notMem (t : ℝ) (ht : |t - s| ≤ 1) (y : M) (hy : y ∈ F.screen) (h0 : ε ≤ ‖F.winding y‖)
    (hx : ∀ p ∈ points x, ∀ q ∈ chartDisc p ε, ∀ t' ∈ Ioo 1 2, y ≠ F.page (q, t')) :
    (t, y) ∉ P.smallSet n
  integral_page (p : S) (hp : p ∈ points x) : ∫ w in ball 0 1, discDensity (P.form n)
    (fun w => (s, F.page ((chartAt ℂ p).symm (chartAt ℂ p p + 2 * ε * w), 3 / 2))) w = 1
  integral_short : ∫ w in ball 0 1, discDensity (P.form n)
    (fun w => (s, F.short (0, F.short.radius / 2 * w))) w = k

end SeibergWitten.HeegaardPlug
