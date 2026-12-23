import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# The four sectors at the crossings of a layout

At a crossing the vertical triangles cut a neighbourhood of the vertical segment into four convex
sectors, one around each arm. None of them meets a triangle, and near the segment and near inner
points of the vertical triangles there is nothing else.

## Main definitions

* `Canon.UnorientedDiagram.Layout.crossCoord`: the coordinates at a crossing.
* `Canon.UnorientedDiagram.Layout.sector`: the sector round an arm.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.disjoint_sector_triangle`.
* `Canon.UnorientedDiagram.Layout.IsValid.eventually_near_axis`,
  `Canon.UnorientedDiagram.Layout.IsValid.eventually_near_wall`.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset PLDisc Canon Filter
open scoped Topology

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The coordinate at a crossing along the direction `d`. -/
def crossCoord (c : Fin D.numCrossings) (d : Fin 4) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (X 0 - (P.crossingPoint c).1) * (axisVector d).1 +
    (X 1 - (P.crossingPoint c).2) * (axisVector d).2

/-- The sector at a crossing round the arm in the direction `d`. -/
def sector (c : Fin D.numCrossings) (d : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | |P.crossCoord c (d + 1) X| < P.crossCoord c d X ∧ |X 2| + 2 * P.crossCoord c d X < 1}

variable {P}

/-- The opposite direction has the opposite coordinate. -/
theorem crossCoord_add_two (c : Fin D.numCrossings) (d : Fin 4) (X : EuclideanSpace ℝ (Fin 3)) :
    P.crossCoord c (d + 2) X = -P.crossCoord c d X := by
  simp only [crossCoord, axisVector_add_two, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

/-- The coordinates are affine. -/
theorem crossCoord_combine (c : Fin D.numCrossings) (d : Fin 4) (X Y : EuclideanSpace ℝ (Fin 3))
    {a b : ℝ}
    (hab : a + b = 1) :
    P.crossCoord c d (a • X + b • Y) = a * P.crossCoord c d X + b * P.crossCoord c d Y := by
  obtain rfl : b = 1 - a := by linarith
  simp [crossCoord]
  ring

/-- A sector is open. -/
theorem isOpen_sector (c : Fin D.numCrossings) (d : Fin 4) : IsOpen (P.sector c d) := by
  have h : ∀ e, Continuous (P.crossCoord c e) := fun e => by unfold crossCoord; fun_prop
  exact (isOpen_lt (h _).abs (h _)).inter
    (isOpen_lt (((continuous_apply 2).comp (PiLp.continuous_ofLp _ _)).abs.add
      (continuous_const.mul (h d))) continuous_const)

/-- A sector is convex. -/
theorem convex_sector (c : Fin D.numCrossings) (d : Fin 4) : Convex ℝ (P.sector c d) := by
  rintro X ⟨x1, x2⟩ Y ⟨y1, y2⟩ a b ha hb hab
  have hz : (a • X + b • Y) 2 = a * X 2 + b * Y 2 := by simp
  simp only [sector, Set.mem_ofPred_eq, crossCoord_combine c _ X Y hab, hz]
  have hlt : ∀ {p q r s : ℝ}, p < r → q < s → a * p + b * q < a * r + b * s := fun h g => by
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using g
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha')
        (mul_le_mul_of_nonneg_left g.le hb)
  have tri : ∀ p q : ℝ, |a * p + b * q| ≤ a * |p| + b * |q| := fun p q =>
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  refine ⟨(tri _ _).trans_lt (hlt x1 y1), ?_⟩
  have := hlt x2 y2
  linarith [tri (X 2) (Y 2), hab, this]

/-- The sectors round two arms do not meet. -/
theorem disjoint_sector (c : Fin D.numCrossings) {d d' : Fin 4} (hne : d ≠ d') :
    Disjoint (P.sector c d) (P.sector c d') := by
  refine Set.disjoint_left.2 fun X h h' => ?_
  have key : ∀ e, X ∈ P.sector c e → X ∉ P.sector c (e + 1) ∧ X ∉ P.sector c (e + 2) := by
    rintro e ⟨g, -⟩
    obtain ⟨g1, g2⟩ := abs_lt.1 g
    refine ⟨fun ⟨q, _⟩ => ?_, fun ⟨q, _⟩ => ?_⟩
    · rw [show e + 1 + 1 = e + 2 by omega, crossCoord_add_two, abs_neg] at q
      linarith [le_abs_self (P.crossCoord c e X)]
    · rw [show e + 2 + 1 = e + 1 + 2 by omega, crossCoord_add_two, crossCoord_add_two] at q
      linarith [abs_nonneg (-P.crossCoord c (e + 1) X)]
  rcases (show d' = d + 1 ∨ d' = d + 2 ∨ d = d' + 1 by omega) with rfl | rfl | rfl
  exacts [(key d h).1 h', (key d h).2 h', (key d' h').1 h]

/-- Sums of the sizes of the coordinates near a crossing and its neighbour. -/
theorem abs_coord_add (c : Fin D.numCrossings) (d : Fin 4) (X : EuclideanSpace ℝ (Fin 3)) :
    (|X 0 - (P.crossingPoint c).1| + |X 1 - (P.crossingPoint c).2| =
        |P.crossCoord c d X| + |P.crossCoord c (d + 1) X|) ∧
      |X 0 - (P.crossingPoint c + axisVector d).1| + |X 1 - (P.crossingPoint c + axisVector d).2| =
        |P.crossCoord c d X - 1| + |P.crossCoord c (d + 1) X| := by
  have key : ∀ u v : ℝ, |u| + |v| = |u * (axisVector d).1 + v * (axisVector d).2| +
      |u * (axisVector (d + 1)).1 + v * (axisVector (d + 1)).2| := by
    intro u v
    fin_cases d <;> simp [axisVector, add_comm]
  refine ⟨key _ _, (key _ _).trans ?_⟩
  fin_cases d <;> simp [crossCoord, axisVector] <;> ring_nf

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- Near a crossing the hat functions give the weights of every triangle. -/
theorem boxWeight_eq {t : Finset (Spot D)} (ht : t ∈ P.triangles) {w : Spot D → ℝ}
    (hw : IsWeight t w) {X : EuclideanSpace ℝ (Fin 3)} (hX : ∑ y ∈ t, w y • P.spotPoint y = X)
    {c : Fin D.numCrossings}
    (h0 : |X 0 - (P.crossingPoint c).1| ≤ 1) (h1 : |X 1 - (P.crossingPoint c).2| ≤ 1)
    (h2 : |X 2| ≤ 1) : P.boxWeight X = w := by
  subst hX
  rcases hP.weight_cases ht hw with ⟨g, -, -⟩ | ⟨a, ha, hb, rfl, hpos⟩
  · exact g
  · obtain ⟨p1, p2⟩ := hP.pyramid_point ha hb hw
    obtain ⟨b1, b2, b3, b4⟩ := hP.crossingPoint_bounds c
    rify at b1 b2 b3 b4
    refine (false_of_box_pyramid hpos p1 p2 fun _ => ⟨(abs_le.1 h2).1, ?_, ?_⟩).elim <;>
      simp only [boxMiddle, boxRadius, boxEnd] <;> push_cast <;>
      rw [abs_le] <;> constructor <;> linarith [abs_le.1 h0, abs_le.1 h1]

omit hP in
/-- The weights of a point above a square near a crossing. -/
theorem boxWeight_crossing {X : EuclideanSpace ℝ (Fin 3)} (c : Fin D.numCrossings) {s : ℝ}
    (hs : pointHat (P.crossingPoint c) (X 0) (X 1) = s) (hpos : s ≠ 0) :
    P.boxWeight X (.over c) = (s + X 2) / 2 ∧ P.boxWeight X (.under c) = (s - X 2) / 2 := by
  simp only [boxWeight, hs, if_neg hpos, and_self]

omit hP in
/-- The weight of the neighbour of a crossing. -/
theorem boxWeight_neighbour (c : Fin D.numCrossings) (d : Fin 4) (X : EuclideanSpace ℝ (Fin 3)) :
    P.boxWeight X (.point (P.crossingPoint c + axisVector d)) =
      max 0 (1 - |P.crossCoord c d X - 1| - |P.crossCoord c (d + 1) X|) := by
  simp only [boxWeight, pointHat]
  rw [if_neg fun ⟨c', e⟩ => crossingPoint_ne_add c c' d e.symm]
  congr 1
  linarith [(abs_coord_add (P := P) c d X).2]

/-- **No triangle meets a sector.** -/
theorem disjoint_sector_triangle (c : Fin D.numCrossings) (d : Fin 4) {t : Finset (Spot D)}
    (ht : t ∈ P.triangles) :
    Disjoint (P.sector c d) (convexHull ℝ (t.image P.spotPoint :
      Set (EuclideanSpace ℝ (Fin 3)))) := by
  refine Set.disjoint_left.2 fun X ⟨hb, hz⟩ hX => ?_
  rw [coe_image] at hX
  obtain ⟨w, hw, hwX⟩ := exists_weight_of_mem_convexHull hX
  obtain ⟨h1, h2⟩ := abs_coord_add (P := P) c d X
  have ha : 0 < P.crossCoord c d X := (abs_nonneg _).trans_lt hb
  have := abs_nonneg (X 2)
  have := abs_nonneg (X 0 - (P.crossingPoint c).1)
  have := abs_nonneg (X 1 - (P.crossingPoint c).2)
  rw [abs_of_pos ha] at h1
  obtain rfl := hP.boxWeight_eq ht hw hwX (c := c) (by linarith) (by linarith) (by linarith)
  have hs : pointHat (P.crossingPoint c) (X 0) (X 1) =
      1 - P.crossCoord c d X - |P.crossCoord c (d + 1) X| := by
    rw [pointHat, max_eq_right (by linarith)]
    linarith
  obtain ⟨wo, wu⟩ := boxWeight_crossing c hs (by linarith)
  have mem : ∀ y, 0 < P.boxWeight X y → y ∈ t := fun y hy =>
    by_contra fun g => hy.ne' (hw.eq_zero y g)
  have hsub : ({.over c, .under c} : Finset (Spot D)) ⊆ t := insert_subset_iff.2
    ⟨mem _ (by rw [wo]; linarith [(abs_le.1 (le_refl |X 2|)).1]),
      singleton_subset_iff.2 (mem _ (by rw [wu]; linarith [(abs_le.1 (le_refl |X 2|)).2]))⟩
  obtain ⟨q, rfl⟩ := eq_wallTriangle ht hsub
  have hp := mem (.point (P.crossingPoint c + axisVector d)) (by
    rw [boxWeight_neighbour, abs_of_nonpos (show P.crossCoord c d X - 1 ≤ 0 by linarith)]
    exact lt_max_of_lt_right (by linarith))
  simp [wallTriangle, hub_of_mem (hP.squareAt_crossingPoint_mem c q)] at hp

/-- A point over the diagonal of a quadrant near the crossing is on the vertical triangle. -/
theorem mem_wallTriangle_hull {c : Fin D.numCrossings} {q : Fin 4} {X : EuclideanSpace ℝ (Fin 3)}
    (he : P.crossCoord c q X = P.crossCoord c (q + 1) X) (h0 : 0 ≤ P.crossCoord c q X)
    (hz : |X 2| + 2 * P.crossCoord c q X ≤ 1) :
    X ∈ convexHull ℝ ((P.wallTriangle (c, q)).image P.spotPoint :
      Set (EuclideanSpace ℝ (Fin 3))) := by
  set r := P.crossCoord c q X with hr
  obtain ⟨z1, z2⟩ := abs_le.1 (le_refl |X 2|)
  have hbox := hP.squareAt_crossingPoint_mem c q
  let w : Spot D → ℝ := fun y => if y = .centre (squareAt (P.crossingPoint c) q) then 2 * r
    else if y = .over c then (1 - 2 * r + X 2) / 2
    else if y = .under c then (1 - 2 * r - X 2) / 2 else 0
  have ht : P.wallTriangle (c, q) =
      {.centre (squareAt (P.crossingPoint c) q), .over c, .under c} := by
    rw [wallTriangle, hub_of_mem hbox]
  obtain ⟨hsum, hco⟩ := sum_three (P := P) (h := .centre (squareAt (P.crossingPoint c) q))
    (A := .over c) (B := .under c) (by simp) (by simp) (by simp) w
  have hw : IsWeight (P.wallTriangle (c, q)) w := by
    refine ⟨fun y => ?_, fun y hy => ?_, by rw [ht, hsum]; simp [w]; ring⟩
    · simp only [w]; split_ifs <;> linarith
    · rw [ht] at hy
      simp only [mem_insert, mem_singleton, not_or] at hy
      simp [w, hy]
  have hm := hw.sum_mem_convexHull P.spotPoint
  rw [coe_image]
  convert hm using 1
  ext i
  rw [ht, hco]
  have e1 : P.crossCoord c (q + 1) X = r := he.symm
  have e0 : P.crossCoord c q X = r := rfl
  clear_value r
  fin_cases i <;> fin_cases q <;>
    simp [w, crossCoord, spotPoint, spacePoint, toPlane, squareAt, axisVector] at e0 e1 ⊢ <;>
    linarith

/-- **Near a vertical segment** there are the four sectors and the vertical triangles. -/
theorem eventually_near_axis {c : Fin D.numCrossings} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ openFace (({.over c, .under c} : Finset (Spot D)).image P.spotPoint)) :
    ∀ᶠ y in 𝓝 x, (∃ d, y ∈ P.sector c d) ∨
      ∃ q, y ∈ convexHull ℝ ((P.wallTriangle (c, q)).image P.spotPoint :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨w, hpos, hsum, hwx⟩ := hx
  have hne : P.spotPoint (.over c) ≠ P.spotPoint (.under c) := fun e => by
    simpa using hP.spotPoint_injective e
  have hpo := hpos _ (mem_image_of_mem P.spotPoint (by simp : Spot.over c ∈
    ({.over c, .under c} : Finset (Spot D))))
  have hpu := hpos _ (mem_image_of_mem P.spotPoint (by simp : Spot.under c ∈
    ({.over c, .under c} : Finset (Spot D))))
  simp only [image_insert, image_singleton, sum_pair hne] at hsum hwx
  generalize w (P.spotPoint (.over c)) = a at hsum hwx hpo
  generalize w (P.spotPoint (.under c)) = b at hsum hwx hpu
  have hco : ∀ d, P.crossCoord c d x = 0 := fun d => by
    rw [← hwx, crossCoord_combine c d _ _ hsum]
    simp [crossCoord, spotPoint, spacePoint, toPlane]
  have hz : |x 2| < 1 := by
    rw [← hwx]
    simp [spotPoint, spacePoint, abs_lt]
    constructor <;> linarith
  have h : ∀ e, Continuous (P.crossCoord c e) := fun e => by unfold crossCoord; fun_prop
  have hev : ∀ᶠ y in 𝓝 x, ∀ e, |y 2| + 2 * |P.crossCoord c e y| < 1 := eventually_all.2 fun e =>
    ((((continuous_apply 2).comp (PiLp.continuous_ofLp _ _)).abs.add
      (continuous_const.mul (h e).abs)).tendsto x).eventually_lt_const
      (show |x 2| + 2 * |P.crossCoord c e x| < 1 by rw [hco, abs_zero]; linarith)
  refine hev.mono fun y hy => ?_
  have hd : ∀ d, |P.crossCoord c (d + 1) y| < P.crossCoord c d y →
      ∃ d, y ∈ P.sector c d := fun d g => ⟨d, g, by
    linarith [hy d, le_abs_self (P.crossCoord c d y)]⟩
  have hq : ∀ q, P.crossCoord c q y = P.crossCoord c (q + 1) y → 0 ≤ P.crossCoord c q y →
      ∃ q, y ∈ convexHull ℝ ((P.wallTriangle (c, q)).image P.spotPoint :
          Set (EuclideanSpace ℝ (Fin 3))) :=
    fun q e g => ⟨q, hP.mem_wallTriangle_hull e g (by
      linarith [hy q, le_abs_self (P.crossCoord c q y)])⟩
  have e2 : ∀ d, P.crossCoord c (d + 2) y = -P.crossCoord c d y := fun d =>
    crossCoord_add_two c d y
  have h02 := e2 0
  have h13 := e2 1
  rw [show (0 : Fin 4) + 2 = 2 from rfl] at h02
  rw [show (1 : Fin 4) + 2 = 3 from rfl] at h13
  rcases lt_trichotomy |P.crossCoord c 1 y| |P.crossCoord c 0 y| with g | g | g
  · rcases abs_cases (P.crossCoord c 0 y) with ⟨g', -⟩ | ⟨g', -⟩ <;> rw [g'] at g
    · exact .inl (hd 0 g)
    · refine .inl (hd 2 ?_)
      rw [show (2 : Fin 4) + 1 = 3 from rfl, h13, h02, abs_neg]
      exact g
  · rcases abs_cases (P.crossCoord c 0 y) with ⟨g', g''⟩ | ⟨g', g''⟩ <;>
      rcases abs_cases (P.crossCoord c 1 y) with ⟨k', k''⟩ | ⟨k', k''⟩ <;> rw [g', k'] at g
    · exact .inr (hq 0 g.symm g'')
    · exact .inr (hq 3 (by rw [show (3 : Fin 4) + 1 = 0 from rfl, h13]; linarith)
        (by rw [h13]; linarith))
    · exact .inr (hq 1 (by rw [show (1 : Fin 4) + 1 = 2 from rfl, h02]; linarith) k'')
    · exact .inr (hq 2 (by rw [show (2 : Fin 4) + 1 = 3 from rfl, h02, h13]; linarith)
        (by rw [h02]; linarith))
  · rcases abs_cases (P.crossCoord c 1 y) with ⟨g', -⟩ | ⟨g', -⟩ <;> rw [g'] at g
    · exact .inl (hd 1 (by rwa [show (1 : Fin 4) + 1 = 2 from rfl, h02, abs_neg]))
    · exact .inl (hd 3 (by rwa [show (3 : Fin 4) + 1 = 0 from rfl, h13]))

/-- **Near an inner point of a vertical triangle** there are the two sectors beside it. -/
theorem eventually_near_wall {c : Fin D.numCrossings} {q : Fin 4} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ openFace ((P.wallTriangle (c, q)).image P.spotPoint)) :
    ∀ᶠ y in 𝓝 x, y ∈ convexHull ℝ ((P.wallTriangle (c, q)).image P.spotPoint :
        Set (EuclideanSpace ℝ (Fin 3))) ∨
      y ∈ P.sector c q ∨ y ∈ P.sector c (q + 1) := by
  obtain ⟨w, hpos, hsum, hwx⟩ := hx
  have hbox := hP.squareAt_crossingPoint_mem c q
  have ht : P.wallTriangle (c, q) =
      {.centre (squareAt (P.crossingPoint c) q), .over c, .under c} := by
    rw [wallTriangle, hub_of_mem hbox]
  have pc := hpos _ (mem_image_of_mem P.spotPoint
    (show Spot.centre (squareAt (P.crossingPoint c) q) ∈ P.wallTriangle (c, q) by simp [ht]))
  have po := hpos _ (mem_image_of_mem P.spotPoint
    (show Spot.over c ∈ P.wallTriangle (c, q) by simp [ht]))
  have pu := hpos _ (mem_image_of_mem P.spotPoint
    (show Spot.under c ∈ P.wallTriangle (c, q) by simp [ht]))
  rw [ht, sum_image hP.spotPoint_injective.injOn] at hsum hwx
  obtain ⟨s1, s2⟩ := sum_three (P := P) (h := .centre (squareAt (P.crossingPoint c) q))
    (A := .over c) (B := .under c) (by simp) (by simp) (by simp) fun y => w (P.spotPoint y)
  rw [s1] at hsum
  have hx' : ∀ i, x i = _ := fun i =>
      (congrArg (fun X : EuclideanSpace ℝ (Fin 3) => X i) hwx.symm).trans (s2 i)
  generalize w (P.spotPoint (.centre (squareAt (P.crossingPoint c) q))) = r at hsum hx' pc
  generalize w (P.spotPoint (.over c)) = a at hsum hx' po
  generalize w (P.spotPoint (.under c)) = b at hsum hx' pu
  obtain rfl : a = 1 - r - b := by linarith
  have hco : P.crossCoord c q x = r / 2 ∧ P.crossCoord c (q + 1) x = r / 2 := by
    simp only [crossCoord, hx']
    fin_cases q <;> simp [spotPoint, spacePoint, toPlane, squareAt, axisVector] <;>
      constructor <;> ring
  have hz : |x 2| < 1 - r := by
    rw [hx' 2]
    simp [spotPoint, spacePoint, abs_lt]
    constructor <;> linarith
  have h : ∀ e, Continuous (P.crossCoord c e) := fun e => by unfold crossCoord; fun_prop
  have hev : ∀ e, (e = q ∨ e = q + 1) →
      ∀ᶠ y in 𝓝 x, 0 < P.crossCoord c e y ∧ |y 2| + 2 * P.crossCoord c e y < 1 := by
    intro e he
    have ex : P.crossCoord c e x = r / 2 := by
      rcases he with rfl | rfl
      exacts [hco.1, hco.2]
    exact (((h e).tendsto x).eventually_const_lt (by linarith)).and
      (((((continuous_apply 2).comp (PiLp.continuous_ofLp _ _)).abs.add
        (continuous_const.mul (h e))).tendsto x).eventually_lt_const
        (show |x 2| + 2 * P.crossCoord c e x < 1 by linarith))
  filter_upwards [hev q (.inl rfl), hev (q + 1) (.inr rfl)] with y ⟨a0, a1⟩ ⟨b0, b1⟩
  rcases lt_trichotomy (P.crossCoord c (q + 1) y) (P.crossCoord c q y) with g | g | g
  · exact .inr (.inl ⟨by rwa [abs_of_pos b0], a1⟩)
  · exact .inl (hP.mem_wallTriangle_hull g.symm a0.le a1.le)
  · refine .inr (.inr ⟨?_, b1⟩)
    rwa [show q + 1 + 1 = q + 2 by omega, crossCoord_add_two, abs_neg, abs_of_pos a0]

end IsValid

end Canon.UnorientedDiagram.Layout
