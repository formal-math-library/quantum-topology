import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteData

/-!
# The band through a leaf

The shape to which the slammed lines are brought: every line of the bundle comes back over its
route, dipping below the tree in two steep straight legs through the disc of the leaf, and the
line beside the arm steps aside past the disc while it is in the height of the tree.

## Main definitions

* `Canon.Clasper.BandShape`: such a shape;
* `Canon.Clasper.BandShape.arcs`: its arcs.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open RouteData (leafPoint)

/-- A band for a route: one dip of all the crossings and the plan of the line beside the arm. -/
structure BandShape {M : LeafModel} (D : RouteData M) where
  /-- The dip below the natural height of a crossing. -/
  dip : ℝ → ℝ
  /-- The second coordinate of the line beside the arm, over the height. -/
  y : ℝ → ℝ
  /-- The steepness of the legs. -/
  slope : ℝ
  slope_pos : 0 < slope
  contDiff_dip : ContDiff ℝ ∞ dip
  contDiff_y : ContDiff ℝ ∞ y
  dip_nonneg : ∀ x, 0 ≤ dip x
  dip_eq_zero : ∃ η > (0 : ℝ), ∀ x, 2 - η ≤ |x| → dip x = 0
  Lo_lt_height : ∀ a ∈ D.route.I, ∀ x, D.Lo < D.route.level a + D.route.psi x - dip x
  below : ∀ a ∈ D.route.I, ∀ x ∈ Icc (-2 : ℝ) 2,
    D.route.level a + D.route.psi x - dip x < M.lo → x ∈ Ioo (-1 / 2 : ℝ) (3 / 2)
  legs : ∀ a ∈ D.route.I, ∀ x ∈ Icc (-2 : ℝ) 2,
    D.route.level a + D.route.psi x - dip x ∈ Icc M.lo M.hi →
      (|x + 3 / 10| < 1 / 10 ∧ D.route.psi x - dip x = -slope * (x + 3 / 10)) ∨
        |x - 6 / 5| < 1 / 10 ∧ D.route.psi x - dip x = slope * (x - 6 / 5)
  bottom : ∀ a ∈ D.route.I, D.route.level a + D.route.psi 0 - dip 0 < M.lo ∧
    ∀ u ≤ D.route.level a + D.route.psi 0 - dip 0, y u = (leafPoint (M := M)).im
  y_outside : ∀ u ∉ Ioo D.Lo D.route.top, y u = (leafPoint (M := M)).im
  y_foot : ∃ b ∈ Ioo D.Lo M.lo, ∀ u ≤ b, y u = (leafPoint (M := M)).im
  y_middle : ∀ u ∈ Icc M.lo M.hi, y u = -11 / 4
  y_mem : ∀ u, y u ∈ Icc (-11 / 4 : ℝ) (leafPoint (M := M)).im
  antitoneOn_y : AntitoneOn y (Iic M.lo)
  monotoneOn_y : MonotoneOn y (Ici M.hi)

/-- The arcs of the band: the undone route with the dip. -/
def BandShape.arcs {M : LeafModel} {D : RouteData M} (B : BandShape D) : ℂ → ℝ → V :=
  D.arcs 0 (fun _ x => -B.dip x) B.y

end Canon.Clasper
