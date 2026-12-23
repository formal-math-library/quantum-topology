/-
The torus and the closed annulus as surfaces: charts, boundary circles, positive squares.
-/
import Canon.Lemmas.Topology.TorusWinding
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The torus and the closed annulus as surfaces

The closed annulus `ℝ/ℤ × [0, 1]` sits in the torus `(ℝ/ℤ)²` through `(θ, s) ↦ (θ, s / 2)`.  This
file collects what is needed to treat both as oriented surfaces with marked boundary circles.

## Main definitions

* `TorusWinding.annulusCharted`: charts of the annulus with values in the half-plane.
* `TorusWinding.annSquares`: the positive squares of the annulus, those whose image in the torus
  winds once counterclockwise.
* `TorusWinding.sideOf`: the side, top or bottom, of a boundary circle of the annulus, and
  `TorusWinding.marked`: the points `(0, 0)` and `(0, 1)` on the two circles.
* `TorusWinding.torusCharted`: charts of the torus with values in the open half-plane.
* `TorusWinding.quarter`, `TorusWinding.shrink`, `TorusWinding.turn`, `TorusWinding.turning`:
  the quarter of the square and the quarter turn of the square, with the families of injective
  maps of the square that join the identity to them.
* `TorusWinding.mixing`: the straight-line homotopy from the identity of the square to its
  mirror.
* `TorusWinding.sliding`: the translations of the torus that join the identity to a given
  translation.

## Main results

* `TorusWinding.mem_boundary_annulus`: the boundary of the annulus consists of the points of
  height `0` or `1`.
* `TorusWinding.annSquares_isotopy`, `TorusWinding.annSquares_swap`,
  `TorusWinding.annSquares_covers`: the positive squares of the annulus are closed under
  isotopy, never contain a square with its mirror, and reach every point.
* `TorusWinding.bijective_sideOf`, `TorusWinding.mk_marked_sideOf`: the annulus has exactly two
  boundary circles, and the marked point of each side lies on the circle of that side.
* `TorusWinding.boundary_torus`: the torus has no boundary.
-/

open Set Topology unitInterval
open scoped Manifold

noncomputable section

namespace TorusWinding

/-- The closed annulus `ℝ/ℤ × [0, 1]`. -/
abbrev Annulus : Type := UnitAddCircle × I

/-! ### Charts of the annulus -/

/-- The half-plane is the product of a line and a half-line: `(r, y) ↦ (y, r)`. -/
def halfPlaneHomeomorph : ℝ × EuclideanHalfSpace 1 ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨!₂[p.2.1 0, p.1], p.2.2⟩
  invFun z := (z.1 1, ⟨!₂[z.1 0], z.2⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  right_inv z := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart of the circle less the point `a`: the lift of a point in `(a, a + 1)`. -/
def circleChart (a : ℝ) : OpenPartialHomeomorph UnitAddCircle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

/-- A real number `a` such that the point `θ` of the circle is not the class of `a`. -/
def window (θ : UnitAddCircle) : ℝ :=
  haveI := Classical.propDecidable (θ = 0)
  if θ = 0 then 1 / 2 else 0

/-- The point `1/2` of the circle `ℝ/ℤ` is not `0`. -/
theorem half_ne_zero_circle : (((1 / 2 : ℝ) : ℝ) : UnitAddCircle) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by norm_num, by norm_num⟩]
  norm_num

/-- A point of the circle lies in the domain of the chart of its window. -/
theorem mem_circleChart_source (θ : UnitAddCircle) : θ ∈ (circleChart (window θ)).source := by
  show θ ∈ ({((window θ : ℝ) : UnitAddCircle)}ᶜ : Set UnitAddCircle)
  rw [mem_compl_singleton_iff, window]
  split_ifs with h
  · rw [h]
    exact half_ne_zero_circle.symm
  · simpa using h

/-- The chart of the annulus over the circle less `a`: near the circle of height `0` if `b` is
`false`, where it is `(θ, s) ↦ (s, r)` with `r` the lift of `θ`, and near the circle of height
`1` if `b` is `true`, where it is `(θ, s) ↦ (1 - s, r)`. -/
def annulusChart (a : ℝ) (b : Bool) : OpenPartialHomeomorph Annulus (EuclideanHalfSpace 2) :=
  ((circleChart a).prod (if b then IccRightChart 0 1 else IccLeftChart 0 1)).trans
    halfPlaneHomeomorph.toOpenPartialHomeomorph

/-- The annulus as a surface with boundary, charted on the half-plane. -/
@[reducible] def annulusCharted : ChartedSpace (EuclideanHalfSpace 2) Annulus where
  atlas := range fun ab : ℝ × Bool => annulusChart ab.1 ab.2
  chartAt p := annulusChart (window p.1) (decide ((1 / 2 : ℝ) ≤ p.2))
  mem_chart_source p := by
    refine ⟨⟨mem_circleChart_source p.1, ?_⟩, mem_univ _⟩
    by_cases h : (1 / 2 : ℝ) ≤ p.2
    · simp only [h, decide_true, if_true]
      show (0 : ℝ) < p.2
      linarith
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      show (p.2 : ℝ) < 1
      linarith
  chart_mem_atlas p := ⟨(_, _), rfl⟩

attribute [local instance] annulusCharted

/-- The boundary points of the annulus are the points of height `0` or `1`. -/
theorem mem_boundary_annulus {p : Annulus} :
    p ∈ (𝓡∂ 2).boundary Annulus ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  show (𝓡∂ 2).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  by_cases h : (1 / 2 : ℝ) ≤ p.2
  · have e : extChartAt (𝓡∂ 2) p p 0 = 1 - (p.2 : ℝ) := by
      show ((annulusChart (window p.1) (decide ((1 / 2 : ℝ) ≤ p.2)) p).1 : _) 0 = _
      simp only [h, decide_true]
      rfl
    rw [mem_ofPred_eq, e]
    constructor
    · intro e; right; linarith
    · rintro (e | e) <;> linarith
  · have e : extChartAt (𝓡∂ 2) p p 0 = (p.2 : ℝ) - 0 := by
      show ((annulusChart (window p.1) (decide ((1 / 2 : ℝ) ≤ p.2)) p).1 : _) 0 = _
      simp only [h, decide_false]
      rfl
    rw [mem_ofPred_eq, e]
    constructor
    · intro e; left; linarith
    · rintro (e | e) <;> [linarith; exact absurd (by linarith) h]

/-! ### Positive squares of the annulus -/

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_I : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num, by norm_num⟩)

/-- The inclusion `(θ, s) ↦ (θ, s / 2)` of the closed annulus `ℝ/ℤ × [0, 1]` in the torus. -/
def annToTorus : C(Annulus, T2) :=
  ⟨fun p => (p.1, (((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle)), by fun_prop⟩

/-- The inclusion of the closed annulus in the torus is injective. -/
theorem annToTorus_injective : Function.Injective annToTorus := fun x y h => by
  have h1 : (annToTorus x).1 = (annToTorus y).1 := congrArg Prod.fst h
  have h2 : (annToTorus x).2 = (annToTorus y).2 := congrArg Prod.snd h
  exact Prod.ext h1 (half_coe_injective h2)

/-- The inclusion of the closed annulus in the torus is an embedding. -/
theorem isEmbedding_annToTorus : IsEmbedding annToTorus :=
  (annToTorus.continuous.isClosedEmbedding annToTorus_injective).isEmbedding

/-- The positive squares of the closed annulus: the squares whose image in the torus is
positive. -/
def annSquares : Set C(I × I, Annulus) := {φ | annToTorus.comp φ ∈ posSquares}

/-- A positive square of the annulus is an embedding. -/
theorem isEmbedding_of_mem_annSquares {φ : C(I × I, Annulus)} (h : φ ∈ annSquares) :
    IsEmbedding φ :=
  IsEmbedding.of_comp φ.continuous annToTorus.continuous h.1

/-- A square isotopic to a positive square of the annulus is positive. -/
theorem annSquares_isotopy (H : C(I × (I × I), Annulus)) (hH : ∀ t, IsEmbedding (H.curry t))
    (h0 : H.curry 0 ∈ annSquares) : H.curry 1 ∈ annSquares :=
  posSquares_isotopy (annToTorus.comp H) (fun t => isEmbedding_annToTorus.comp (hH t)) h0

/-- The mirror of a positive square of the annulus is not positive. -/
theorem annSquares_swap {φ : C(I × I, Annulus)} (h : φ ∈ annSquares) :
    φ.comp ⟨Prod.swap, continuous_swap⟩ ∉ annSquares :=
  posSquares_swap h

/-- The square `(s, t) ↦ (s / 2, t)` of the annulus. -/
def annSquare : C(I × I, Annulus) :=
  ⟨fun p => ((((p.1 : ℝ) / 2 : ℝ) : UnitAddCircle), p.2), by fun_prop⟩

/-- The square `(s, t) ↦ (s / 2, t)` of the annulus is positive. -/
theorem annSquare_mem : annSquare ∈ annSquares := halfSquare_mem

/-- Every point of the annulus is joined by a path to a corner of a positive square. -/
theorem annSquares_covers (x : Annulus) : ∃ φ ∈ annSquares, Joined x (φ (0, 0)) :=
  haveI := pathConnectedSpace_I
  ⟨annSquare, annSquare_mem, PathConnectedSpace.joined _ _⟩

/-! ### The two boundary circles of the annulus -/

/-- A boundary point of the annulus has height `0` or `1`. -/
theorem height_boundary (p : (𝓡∂ 2).boundary Annulus) : (p.1.2 : ℝ) = 0 ∨ (p.1.2 : ℝ) = 1 :=
  mem_boundary_annulus.1 p.2

/-- The side of a boundary point of the annulus: `true` on the circle of height `1` and `false`
on the circle of height `0`. -/
def topSide (p : (𝓡∂ 2).boundary Annulus) : Bool := decide ((1 / 2 : ℝ) < p.1.2)

/-- The side of a boundary point of the annulus depends continuously on the point. -/
theorem continuous_topSide : Continuous topSide := by
  have hc : Continuous fun p : (𝓡∂ 2).boundary Annulus => (p.1.2 : ℝ) := by fun_prop
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · have : topSide ⁻¹' {false} = {p | (p.1.2 : ℝ) < 1 / 2} := by
      ext p
      rcases height_boundary p with h | h <;> norm_num [topSide, h]
    rw [this]
    exact isOpen_lt hc continuous_const
  · have : topSide ⁻¹' {true} = {p | (1 / 2 : ℝ) < p.1.2} := by
      ext p
      simp [topSide]
    rw [this]
    exact isOpen_lt continuous_const hc

/-- The side of a boundary circle of the annulus. -/
def sideOf : ConnectedComponents ((𝓡∂ 2).boundary Annulus) → Bool :=
  continuous_topSide.connectedComponentsLift

/-- The side of the boundary circle through a boundary point is the side of the point. -/
theorem sideOf_mk (p : (𝓡∂ 2).boundary Annulus) : sideOf (ConnectedComponents.mk p) = topSide p :=
  continuous_topSide.connectedComponentsLift_apply_coe p

/-- The point `(0, 1)` of the annulus if `b` is `true`, and the point `(0, 0)` otherwise. -/
def marked (b : Bool) : (𝓡∂ 2).boundary Annulus :=
  ⟨((0 : UnitAddCircle), if b then 1 else 0), mem_boundary_annulus.2 (by cases b <;> simp)⟩

/-- The point `marked b` lies on the side `b`. -/
theorem topSide_marked (b : Bool) : topSide (marked b) = b := by
  cases b <;> norm_num [topSide, marked]

/-- The marked point of the side of a boundary circle lies on this circle. -/
theorem mk_marked_sideOf (i : ConnectedComponents ((𝓡∂ 2).boundary Annulus)) :
    ConnectedComponents.mk (marked (sideOf i)) = i := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe i
  rw [sideOf_mk, ConnectedComponents.coe_eq_coe']
  have hp : (p.1.2 : ℝ) = 0 ∨ (p.1.2 : ℝ) = 1 := height_boundary p
  let c : UnitAddCircle → (𝓡∂ 2).boundary Annulus :=
    fun θ => ⟨(θ, p.1.2), mem_boundary_annulus.2 hp⟩
  have hc : Continuous c := by fun_prop
  have hpre : IsPreconnected (range c) := isPreconnected_range hc
  have h1 : p ∈ range c := ⟨p.1.1, rfl⟩
  have hval : p.1.2 = if topSide p then 1 else 0 := by
    rcases hp with h | h <;> exact Subtype.ext (by norm_num [topSide, h])
  have h2 : marked (topSide p) ∈ range c := ⟨0, Subtype.ext (Prod.ext rfl hval)⟩
  exact hpre.subset_connectedComponent h1 h2

/-- The annulus has two boundary circles, one on each side. -/
theorem bijective_sideOf : Function.Bijective sideOf :=
  ⟨fun i j h => by rw [← mk_marked_sideOf i, ← mk_marked_sideOf j, h],
    fun b => ⟨ConnectedComponents.mk (marked b), by rw [sideOf_mk, topSide_marked]⟩⟩

/-- The marked points of the two boundary circles of the annulus are `(0, 0)` and `(0, 1)`. -/
theorem range_marked_sideOf :
    (range fun i : ConnectedComponents ((𝓡∂ 2).boundary Annulus) =>
        ((marked (sideOf i) : _) : Annulus)) =
      {((0 : UnitAddCircle), (0 : I)), ((0 : UnitAddCircle), (1 : I))} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    cases sideOf i <;> simp [marked]
  · rintro (rfl | rfl)
    · refine ⟨ConnectedComponents.mk (marked false), ?_⟩
      show ((marked (sideOf (ConnectedComponents.mk (marked false))) : _) : Annulus) = _
      rw [sideOf_mk, topSide_marked]
      rfl
    · refine ⟨ConnectedComponents.mk (marked true), ?_⟩
      show ((marked (sideOf (ConnectedComponents.mk (marked true))) : _) : Annulus) = _
      rw [sideOf_mk, topSide_marked]
      rfl

/-! ### The torus as a closed surface -/

/-- The chart `r ↦ r - a` of the interval `(a, a + 1)` onto the open unit interval. -/
def unitChart (a : ℝ) : OpenPartialHomeomorph ℝ I where
  toFun r := projIcc 0 1 zero_le_one (r - a)
  invFun s := (s : ℝ) + a
  source := Ioo a (a + 1)
  target := {s | 0 < (s : ℝ) ∧ (s : ℝ) < 1}
  map_source' r hr := by
    rw [mem_ofPred_eq, projIcc_of_mem zero_le_one ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  map_target' s hs := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  left_inv' r hr := by
    rw [projIcc_of_mem zero_le_one ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    exact sub_add_cancel r a
  right_inv' s _ := by
    rw [add_sub_cancel_right]
    exact projIcc_val zero_le_one s
  open_source := isOpen_Ioo
  open_target := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  continuousOn_toFun := (continuous_projIcc.comp (continuous_id.sub continuous_const)).continuousOn
  continuousOn_invFun := (continuous_subtype_val.add continuous_const).continuousOn

/-- The chart of the circle less the point `a` with values in the open unit interval. -/
def circToI (a : ℝ) : OpenPartialHomeomorph UnitAddCircle I :=
  (circleChart a).trans (unitChart a)

/-- The values of the chart `circToI a` lie strictly between `0` and `1`. -/
theorem circToI_mem {a : ℝ} {θ : UnitAddCircle} (hθ : θ ∈ (circleChart a).source) :
    0 < (circToI a θ : ℝ) ∧ (circToI a θ : ℝ) < 1 :=
  (unitChart a).map_source ((circleChart a).map_source hθ)

/-- The point of the annulus over a point of the torus: the second coordinate is read in the
chart of the circle at its window. -/
def torusToAnnulus (p : T2) : Annulus := (p.1, circToI (window p.2) p.2)

/-- The chart of the torus at a point: the second coordinate is read in a chart of the circle,
and the resulting point of the annulus in the chart of the annulus there. -/
def torusChartAt (p : T2) : OpenPartialHomeomorph T2 (EuclideanHalfSpace 2) :=
  ((OpenPartialHomeomorph.refl UnitAddCircle).prod (circToI (window p.2))).trans
    (chartAt (EuclideanHalfSpace 2) (torusToAnnulus p))

/-- The torus as a surface charted on the half-plane; all its charts take their values in the
open half-plane. -/
@[reducible] def torusCharted : ChartedSpace (EuclideanHalfSpace 2) T2 where
  atlas := range torusChartAt
  chartAt := torusChartAt
  mem_chart_source p :=
    ⟨⟨mem_univ _, mem_circleChart_source p.2,
        (circleChart (window p.2)).map_source (mem_circleChart_source p.2)⟩,
      mem_chart_source (EuclideanHalfSpace 2) (torusToAnnulus p)⟩
  chart_mem_atlas p := ⟨p, rfl⟩

attribute [local instance] torusCharted

/-- The torus has no boundary. -/
theorem boundary_torus : (𝓡∂ 2).boundary T2 = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  intro hp
  have hq : torusToAnnulus p ∈ (𝓡∂ 2).boundary Annulus := hp
  have h := circToI_mem (mem_circleChart_source p.2)
  rcases mem_boundary_annulus.1 hq with h0 | h1
  · exact h.1.ne' h0
  · exact h.2.ne h1

/-- The torus has no boundary circle. -/
theorem isEmpty_components_boundary_torus :
    IsEmpty (ConnectedComponents ((𝓡∂ 2).boundary T2)) :=
  ⟨fun i => by
    obtain ⟨p, -⟩ := ConnectedComponents.surjective_coe i
    exact Set.notMem_empty _ (boundary_torus.subset p.2)⟩

/-! ### Maps of the square and of the torus -/

/-- The mirror of the square `(s, t) ↦ (s / 2, t / 2)` of the torus is another square. -/
theorem halfSquare_comp_swap_ne : halfSquare.comp ⟨Prod.swap, continuous_swap⟩ ≠ halfSquare := by
  intro h
  have h1 : (halfSquare.comp ⟨Prod.swap, continuous_swap⟩ (1, 0)).1 = (halfSquare (1, 0)).1 := by
    rw [h]
  have h2 : (((0 : ℝ) / 2 : ℝ) : UnitAddCircle) = (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) := by
    simpa [halfSquare] using h1
  rw [zero_div, AddCircle.coe_zero] at h2
  exact half_ne_zero_circle h2.symm

/-- The quarter of the square: the map `(u, v) ↦ (u / 2, v / 2)` of the square into itself. -/
def quarter : C(I × I, I × I) :=
  ⟨fun x => (⟨(x.1 : ℝ) / 2, by constructor <;> linarith [x.1.2.1, x.1.2.2]⟩,
    ⟨(x.2 : ℝ) / 2, by constructor <;> linarith [x.2.2.1, x.2.2.2]⟩), by fun_prop⟩

/-- The maps `(u, v) ↦ ((1 - t / 2) u, (1 - t / 2) v)` of the square into itself, which shrink
the square onto its quarter. -/
def shrink : C(I × (I × I), I × I) :=
  ⟨fun p => (⟨(1 - (p.1 : ℝ) / 2) * p.2.1, by
      constructor <;> nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.1, p.2.1.2.2]⟩,
    ⟨(1 - (p.1 : ℝ) / 2) * p.2.2, by
      constructor <;> nlinarith [p.1.2.1, p.1.2.2, p.2.2.2.1, p.2.2.2.2]⟩), by fun_prop⟩

/-- The shrinking maps of the square start at the identity. -/
theorem shrink_zero (x : I × I) : shrink (0, x) = x :=
  Prod.ext (Subtype.ext (by simp [shrink])) (Subtype.ext (by simp [shrink]))

/-- The shrinking maps of the square end at the quarter. -/
theorem shrink_one (x : I × I) : shrink (1, x) = quarter x :=
  Prod.ext (Subtype.ext (by simp [shrink, quarter]; ring))
    (Subtype.ext (by simp [shrink, quarter]; ring))

/-- The shrinking maps of the square are injective. -/
theorem shrink_injective (t : I) : Function.Injective fun x => shrink (t, x) := by
  intro x y h
  have hpos : 0 < 1 - (t : ℝ) / 2 := by linarith [t.2.2]
  have h1 : (1 - (t : ℝ) / 2) * x.1 = (1 - (t : ℝ) / 2) * y.1 :=
    congrArg (fun z : I × I => (z.1 : ℝ)) h
  have h2 : (1 - (t : ℝ) / 2) * x.2 = (1 - (t : ℝ) / 2) * y.2 :=
    congrArg (fun z : I × I => (z.2 : ℝ)) h
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ hpos.ne' h1))
    (Subtype.ext (mul_left_cancel₀ hpos.ne' h2))

/-- The quarter turn of the square: the map `(u, v) ↦ (1 - v, u)`. -/
def turn : C(I × I, I × I) := ⟨fun x => (σ x.2, x.1), by fun_prop⟩

/-- The maps `x ↦ c + A_t (x - c)` of the square into itself, where `c` is the centre and `A_t`
is the matrix with rows `(1 - t, -t)` and `(t, 1 - t)`; they turn the square by a quarter
turn. -/
def turning : C(I × (I × I), I × I) :=
  ⟨fun p => (⟨1 / 2 + (1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) - 1 / 2) - p.1 * ((p.2.2 : ℝ) - 1 / 2), by
      constructor <;>
        nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.1, p.2.1.2.2, p.2.2.2.1, p.2.2.2.2,
          mul_nonneg p.1.2.1 p.2.2.2.1, mul_nonneg p.1.2.1 (sub_nonneg.2 p.2.2.2.2),
          mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.1.2.1,
          mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 p.2.1.2.2)]⟩,
    ⟨1 / 2 + p.1 * ((p.2.1 : ℝ) - 1 / 2) + (1 - (p.1 : ℝ)) * ((p.2.2 : ℝ) - 1 / 2), by
      constructor <;>
        nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.1, p.2.1.2.2, p.2.2.2.1, p.2.2.2.2,
          mul_nonneg p.1.2.1 p.2.1.2.1, mul_nonneg p.1.2.1 (sub_nonneg.2 p.2.1.2.2),
          mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.2.2.1,
          mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 p.2.2.2.2)]⟩), by fun_prop⟩

/-- The turning maps of the square start at the identity. -/
theorem turning_zero (x : I × I) : turning (0, x) = x :=
  Prod.ext (Subtype.ext (by simp [turning])) (Subtype.ext (by simp [turning]))

/-- The turning maps of the square end at the quarter turn. -/
theorem turning_one (x : I × I) : turning (1, x) = turn x :=
  Prod.ext (Subtype.ext (by simp [turning, turn]; ring)) (Subtype.ext (by simp [turning, turn]))

/-- The turning maps of the square are injective. -/
theorem turning_injective (t : I) : Function.Injective fun x => turning (t, x) := by
  intro x y h
  have h1 : 1 / 2 + (1 - (t : ℝ)) * ((x.1 : ℝ) - 1 / 2) - t * ((x.2 : ℝ) - 1 / 2) =
      1 / 2 + (1 - (t : ℝ)) * ((y.1 : ℝ) - 1 / 2) - t * ((y.2 : ℝ) - 1 / 2) :=
    congrArg (fun z : I × I => (z.1 : ℝ)) h
  have h2 : 1 / 2 + t * ((x.1 : ℝ) - 1 / 2) + (1 - (t : ℝ)) * ((x.2 : ℝ) - 1 / 2) =
      1 / 2 + t * ((y.1 : ℝ) - 1 / 2) + (1 - (t : ℝ)) * ((y.2 : ℝ) - 1 / 2) :=
    congrArg (fun z : I × I => (z.2 : ℝ)) h
  have hd : 0 < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]
  have e1 : ((1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2) * ((x.1 : ℝ) - y.1) = 0 := by
    linear_combination (1 - (t : ℝ)) * h1 + (t : ℝ) * h2
  have e2 : ((1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2) * ((x.2 : ℝ) - y.2) = 0 := by
    linear_combination (1 - (t : ℝ)) * h2 - (t : ℝ) * h1
  exact Prod.ext
    (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hd.ne')))
    (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hd.ne')))

/-- The maps `(u, v) ↦ ((1 - t) u + t v, t u + (1 - t) v)` of the square into itself, which join
the identity to the mirror `(u, v) ↦ (v, u)`; the map at `t = 1/2` is not injective. -/
def mixing : C(I × (I × I), I × I) :=
  ⟨fun p => (⟨(1 - (p.1 : ℝ)) * p.2.1 + p.1 * p.2.2, by
      constructor <;>
        nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.1, p.2.1.2.2, p.2.2.2.1, p.2.2.2.2,
          mul_nonneg p.1.2.1 p.2.2.2.1, mul_nonneg p.1.2.1 (sub_nonneg.2 p.2.2.2.2),
          mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.1.2.1,
          mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 p.2.1.2.2)]⟩,
    ⟨p.1 * p.2.1 + (1 - (p.1 : ℝ)) * p.2.2, by
      constructor <;>
        nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.1, p.2.1.2.2, p.2.2.2.1, p.2.2.2.2,
          mul_nonneg p.1.2.1 p.2.1.2.1, mul_nonneg p.1.2.1 (sub_nonneg.2 p.2.1.2.2),
          mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.2.2.1,
          mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 p.2.2.2.2)]⟩), by fun_prop⟩

/-- The mixing maps of the square start at the identity. -/
theorem mixing_zero (x : I × I) : mixing (0, x) = x :=
  Prod.ext (Subtype.ext (by simp [mixing])) (Subtype.ext (by simp [mixing]))

/-- The mixing maps of the square end at the mirror. -/
theorem mixing_one (x : I × I) : mixing (1, x) = x.swap :=
  Prod.ext (Subtype.ext (by simp [mixing])) (Subtype.ext (by simp [mixing]))

/-- The translations `x ↦ x + (t a₁, t a₂)` of the torus, which join the identity to the
translation by `(a₁, a₂)`. -/
def sliding (a₁ a₂ : ℝ) : C(I × T2, T2) :=
  ⟨fun p => (p.2.1 + (((p.1 : ℝ) * a₁ : ℝ) : UnitAddCircle),
    p.2.2 + (((p.1 : ℝ) * a₂ : ℝ) : UnitAddCircle)), by fun_prop⟩

/-- The sliding translations of the torus start at the identity. -/
theorem sliding_zero (a₁ a₂ : ℝ) (x : T2) : sliding a₁ a₂ (0, x) = x := by
  simp [sliding]

/-- The sliding translations of the torus end at the translation by `(a₁, a₂)`. -/
theorem sliding_one (a₁ a₂ : ℝ) (x : T2) :
    sliding a₁ a₂ (1, x) = x + ((a₁ : UnitAddCircle), (a₂ : UnitAddCircle)) :=
  Prod.ext (by simp [sliding]) (by simp [sliding])

/-- The sliding translations of the torus are embeddings. -/
theorem isEmbedding_sliding (a₁ a₂ : ℝ) (t : I) : IsEmbedding fun x => sliding a₁ a₂ (t, x) :=
  (Homeomorph.addRight (((((t : ℝ) * a₁ : ℝ) : UnitAddCircle),
    ((((t : ℝ) * a₂ : ℝ)) : UnitAddCircle)) : T2)).isEmbedding

end TorusWinding
