import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafModel
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafRoute

/-!
# A route at the leaf of a model

A bundle of lines far outside a tree is routed over the tree into the column of its special leaf,
where it crosses at the levels at which lines cross the arm of the grown leaf; one further line
beside the grown arm and lines beside the bundle are taken along.

## Main definitions

* `Canon.Clasper.RouteData`: a route fitting a model;
* `Canon.Clasper.RouteData.points`: the points of the lines;
* `Canon.Clasper.RouteData.bentArcs`, `Canon.Clasper.RouteData.arcs`: the lines after the bend,
  and with the crossings lifted.
-/

noncomputable section

open Set

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point)
open ClaspModel (clamp)

/-- A route fitting a model: far out on the negative side, above the tree, and crossing at the
levels of the grown arm. -/
structure RouteData (M : LeafModel) where
  /-- The route; its abscissae are those of the bundle. -/
  route : LeafRoute
  /-- The abscissa of the lines beside the bundle. -/
  side : ℝ
  /-- The second coordinates, measured from the bundle, of the lines beside it. -/
  offsets : Set ℝ
  /-- The distance from the node at which a line crosses the arm. -/
  dist : ℝ → ℝ
  /-- The bottom of the slab of the lines. -/
  Lo : ℝ
  /-- The top of the slab of the lines. -/
  Hi : ℝ
  /-- The first time of the rest at the far end of the route. -/
  Zc : ℝ
  /-- The last time of the rest at the far end of the route. -/
  Zd : ℝ
  /-- The plan of the lines. -/
  C' : Set ℂ
  finite_I : route.I.Finite
  finite_offsets : offsets.Finite
  offsets_subset : offsets ⊆ Ioo (-3 : ℝ) (-2)
  level_eq : ∀ a ∈ route.I, route.level a = clamp 2 (2 + M.δ) (dist a)
  dist_mem : ∀ a ∈ route.I, dist a ∈ Ioo (16 : ℝ) (41 / 2)
  strictAntiOn_dist : StrictAntiOn dist route.I
  abscissa_mem : ∀ a ∈ insert side route.I, a ∈ Icc (-9 / 2 : ℝ) (-33 / 10)
  phi_mem : ∀ a ∈ insert side route.I, ∀ u, a + route.phi u ∈ Icc (-9 / 2 : ℝ) (29 / 10)
  psi_side : route.psi side = 0
  descent : ∀ a ∈ insert side route.I, ∀ u ∈ Icc route.zt route.ztop,
    2 < u - route.psi (a + route.phi u)
  hi_lt_top : M.hi < route.top
  top_lt_zt : route.top < route.zt
  Lo_lt : Lo < M.lo - 1
  zt_le_ztop : route.zt ≤ route.ztop
  Za_le_Zb : route.Za ≤ route.Zb
  Zb_le_Zc : route.Zb ≤ Zc
  Zc_lt_Zd : Zc < Zd
  phi_flat : ∀ u ∈ Icc Zc Zd, route.phi u = route.phi Zc
  monotoneOn_phi : MonotoneOn route.phi (Iic Zc)
  ztop_lt : route.ztop < Hi
  L_lt : route.L < -4
  notMem_C : ∀ w : ℂ, w.im ≤ route.L + 4 → w ∉ M.C
  isClosed_C' : IsClosed C'
  C_subset : M.C ⊆ C'
  rect_subset : {w : ℂ | w.re ∈ Icc (-5 : ℝ) 7 ∧ w.im ∈ Icc (route.L - 4) 4} ⊆ interior C'

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

/-- The point of the line beside the grown arm. -/
def leafPoint : ℂ := ⟨0, clamp 2 (2 + M.δ) 18⟩

/-- The lines of the bundle stand on the row at `L`. -/
def bundle : Set ℂ := (fun a => (⟨a, D.route.L⟩ : ℂ)) '' D.route.I

/-- The points of all the lines. -/
def points : Set ℂ :=
  M.S ∪ {leafPoint (M := M)} ∪ D.bundle ∪ (fun b => (⟨D.side, D.route.L + b⟩ : ℂ)) '' D.offsets

/-- A line bent in part: advanced by `s`, by `k` towards the column and lowered by `t`. -/
def bend (t s k : ℝ) (w : ℂ) (u : ℝ) : V :=
  !₂[w.re + s * D.route.phi u, w.im - k * (D.route.L * D.route.kappa u),
    u - t * D.route.psi (w.re + s * D.route.phi u)]

open Classical in
/-- The lines after the bend: those far out are bent, the others stand. -/
def bentArcs (q : ℂ) (u : ℝ) : V :=
  if q.re ∈ insert D.side D.route.I ∧ q.im ≤ D.route.L then D.bend 1 1 1 q u else point q u

open Classical in
/-- The bundle on the route lifted by `Δ`, the line beside the arm drawn over `y`, and the other
lines straight. -/
def arcs (t : ℝ) (Δ : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (q : ℂ) (u : ℝ) : V :=
  if q ∈ D.bundle then D.route.curve t Δ q.re u
  else if q = leafPoint (M := M) then !₂[0, y u, u] else point q u

end RouteData

end Canon.Clasper
