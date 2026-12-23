import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutCells

/-!
# The cells of a layout near the link

Above a point of the plane a triangle over a layout is no higher than the hat function of a
crossing there, and no lower than its negative. So at the point over a crossing the cells lie
below a cone, above which the parity vanishes, along the first step from a crossing they follow
the height of the arm, and elsewhere along the link they fill a neighbourhood in the plane, the
white face on the left of the direction from over to under and the black face on the right.

## Main definitions

* `Canon.UnorientedDiagram.Layout.latticeCoord`: the coordinates at a lattice point.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.parity_eq_zero_of_pointHat_lt`: the free upward rays.
* `Canon.UnorientedDiagram.Layout.IsValid.eventually_le_over`,
  `Canon.UnorientedDiagram.Layout.IsValid.eventually_parity_over`,
  `Canon.UnorientedDiagram.Layout.IsValid.eventually_le_under`: at the ends of the edges.
* `Canon.UnorientedDiagram.Layout.IsValid.eventually_arm`: along the steps from the crossings.
* `Canon.UnorientedDiagram.Layout.IsValid.eventually_flat_step`: along flat stretches.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset PLDisc Canon Canon.Flyping Filter
open scoped Topology

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The coordinate at a lattice point along the direction `d`. -/
def latticeCoord (v : ℤ × ℤ) (d : Fin 4) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (X 0 - v.1) * (axisVector d).1 + (X 1 - v.2) * (axisVector d).2

variable {P}

/-- A coordinate is continuous. -/
theorem continuous_latticeCoord (v : ℤ × ℤ) (d : Fin 4) : Continuous (latticeCoord v d) := by
  unfold latticeCoord
  fun_prop

/-- A point with small coordinates at a lattice point is near it. -/
theorem abs_sub_le_of_latticeCoord {v : ℤ × ℤ} {d : Fin 4} {X : EuclideanSpace ℝ (Fin 3)}
    (ha : |latticeCoord v d X| ≤ 1)
    (hb : |latticeCoord v (d + 1) X| ≤ 1) : |X 0 - v.1| ≤ 1 ∧ |X 1 - v.2| ≤ 1 := by
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  all_goals
    simp [latticeCoord, axisVector, abs_le] at ha hb ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The coordinates at a lattice point of the square on the left of a direction. -/
theorem mem_squareAt_of_latticeCoord {v : ℤ × ℤ} {d : Fin 4} {X : EuclideanSpace ℝ (Fin 3)}
    (ha : latticeCoord v d X ∈ Set.Icc (0 : ℝ) 1)
    (hb : latticeCoord v (d + 1) X ∈ Set.Icc (0 : ℝ) 1) :
    X 0 ∈ Set.Icc ((squareAt v d).1 : ℝ) ((squareAt v d).1 + 1) ∧
      X 1 ∈ Set.Icc ((squareAt v d).2 : ℝ) ((squareAt v d).2 + 1) := by
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  all_goals
    simp [latticeCoord, axisVector, squareAt] at ha hb ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A lattice point next to another is one step from it. -/
theorem exists_eq_add_axisVector {v w : ℤ × ℤ} (hne : v ≠ w)
    (hle : |v.1 - w.1| + |v.2 - w.2| ≤ 1) : ∃ e, w = v + axisVector e := by
  obtain ⟨p, q⟩ := v
  obtain ⟨p', q'⟩ := w
  rw [ne_eq, Prod.mk.injEq] at hne
  simp only at hle
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p' = p + 1 ∧ q' = q) ∨
      (p' = p ∧ q' = q + 1) ∨ (p' = p - 1 ∧ q' = q) ∨ (p' = p ∧ q' = q - 1) := by
    rcases abs_cases (p - p') with g | g <;> rcases abs_cases (q - q') with g' | g' <;> omega
  exacts [⟨0, by simp [axisVector]⟩, ⟨1, by simp [axisVector]⟩,
    ⟨2, by simp [axisVector, sub_eq_add_neg]⟩, ⟨3, by simp [axisVector, sub_eq_add_neg]⟩]

/-- The inner points of a step are further than one step from the other lattice points. -/
theorem one_lt_abs_add_abs {v w : ℤ × ℤ} {d : Fin 4} {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : v ≠ w) (h1 : v + axisVector d ≠ w) :
    1 < |(v.1 + l * (axisVector d).1 - w.1 : ℝ)| + |(v.2 + l * (axisVector d).2 - w.2 : ℝ)| := by
  have key : ∀ a b : ℤ, (b = 0 → a ≠ 0 ∧ a ≠ 1) → 1 < |l - a| + |(b : ℝ)| := fun a b hab => by
    obtain ⟨l0, l1⟩ := hl
    rcases eq_or_ne b 0 with rfl | hb
    · rcases (show a ≤ -1 ∨ 2 ≤ a by have := hab rfl; omega) with g | g <;> rify at g <;>
        rcases abs_cases (l - a) with e | e <;> simp <;> linarith
    · have hla : l - a ≠ 0 := fun e => by
        have g0 : 0 < a := by exact_mod_cast (show (0 : ℝ) < a by linarith)
        have g1 : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
        omega
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb
      linarith [abs_pos.2 hla]
  obtain ⟨p, q⟩ := v
  obtain ⟨p', q'⟩ := w
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  all_goals simp [axisVector, Prod.ext_iff] at h0 h1 ⊢
  · refine (key (p' - p) (q - q') (by omega)).trans_eq ?_
    congr 1 <;> refine abs_eq_abs.2 (.inl ?_) <;> push_cast <;> ring
  · refine (key (q' - q) (p - p') (by omega)).trans_eq ((add_comm _ _).trans ?_)
    congr 1 <;> refine abs_eq_abs.2 (.inl ?_) <;> push_cast <;> ring
  · refine (key (p - p') (q - q') (by omega)).trans_eq ?_
    congr 1
    · refine abs_eq_abs.2 (.inr ?_); push_cast; ring
    · push_cast; rfl
  · refine (key (q - q') (p - p') (by omega)).trans_eq ((add_comm _ _).trans ?_)
    congr 1
    · push_cast; rfl
    · refine abs_eq_abs.2 (.inr ?_); push_cast; ring

/-- The coordinates of a point on a step. -/
theorem latticeCoord_of_step {v : ℤ × ℤ} {d : Fin 4} {X : EuclideanSpace ℝ (Fin 3)} {l : ℝ}
    (h0 : X 0 = v.1 + l * (axisVector d).1) (h1 : X 1 = v.2 + l * (axisVector d).2) :
    latticeCoord v d X = l ∧ latticeCoord v (d + 1) X = 0 := by
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  all_goals simp [latticeCoord, axisVector, h0, h1]

/-- Near another crossing the hat function of a crossing vanishes. -/
theorem pointHat_eq_zero_of_ne (hP : P.IsValid) {c c' : Fin D.numCrossings} (hne : c' ≠ c) {a b : ℝ}
    (h : |a - (P.crossingPoint c).1| + |b - (P.crossingPoint c).2| ≤ 3) :
    pointHat (P.crossingPoint c') a b = 0 := by
  obtain ⟨h1, h2⟩ : (4 ∣ (P.crossingPoint c').1 - (P.crossingPoint c).1) ∧
      4 ∣ (P.crossingPoint c').2 - (P.crossingPoint c).2 := by
    simp only [crossingPoint, abscissa]
    constructor <;> omega
  have hfar : 4 ≤ |(P.crossingPoint c').1 - (P.crossingPoint c).1| ∨
      4 ≤ |(P.crossingPoint c').2 - (P.crossingPoint c).2| := by
    by_contra hc
    simp only [not_or, not_le, abs_lt] at hc
    exact hne (hP.crossingPoint_injective (Prod.ext (by omega) (by omega)))
  refine max_eq_left ?_
  have := abs_nonneg (a - (P.crossingPoint c').1)
  have := abs_nonneg (b - (P.crossingPoint c').2)
  have := abs_nonneg (a - (P.crossingPoint c).1)
  have := abs_nonneg (b - (P.crossingPoint c).2)
  rcases hfar with g | g <;> rify at g
  · have := abs_sub_le ((P.crossingPoint c').1 : ℝ) a (P.crossingPoint c).1
    rw [abs_sub_comm _ a] at this
    linarith
  · have := abs_sub_le ((P.crossingPoint c').2 : ℝ) b (P.crossingPoint c).2
    rw [abs_sub_comm _ b] at this
    linarith

/-- Away from the lattice neighbours of a crossing its hat function vanishes nearby. -/
theorem eventually_pointHat_eq_zero {x : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ c, 1 < |x 0 - (P.crossingPoint c).1| + |x 1 - (P.crossingPoint c).2|) :
    ∀ᶠ X in 𝓝 x, ∀ c, pointHat (P.crossingPoint c) (X 0) (X 1) = 0 := by
  refine eventually_all.2 fun c => ?_
  have hc : Continuous fun X : EuclideanSpace ℝ (Fin 3) =>
      |X 0 - (P.crossingPoint c).1| + |X 1 - (P.crossingPoint c).2| := by fun_prop
  exact ((hc.tendsto x).eventually_const_lt (h c)).mono fun X hX => max_eq_left (by linarith)

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- A point near an end of a drawn side is in the window of the box. -/
theorem abs_sub_boxMiddle_le {v : ℤ × ℤ} {d : Fin 4} (hs : P.IsSide v d) {a b : ℝ}
    (ha : |a - v.1| ≤ 1) (hb : |b - v.2| ≤ 1) :
    |a - boxMiddle D| ≤ boxRadius D - 1 ∧ |b - boxMiddle D| ≤ boxRadius D - 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := hP.isSide_bounds hs
  rify at b1 b2 b3 b4
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨c1, c2⟩ := abs_le.1 hb
  simp only [boxMiddle, boxRadius, boxEnd]
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- A point of a triangle above the plane is below the hat function of some crossing. -/
theorem exists_le_pointHat {t : Finset (Spot D)} (ht : t ∈ P.triangles)
    {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ convexHull ℝ (t.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3)))) (hz : 0 < X 2) :
    ∃ c, X 2 ≤ pointHat (P.crossingPoint c) (X 0) (X 1) := by
  rw [coe_image] at hX
  obtain ⟨w, hw, rfl⟩ := exists_weight_of_mem_convexHull hX
  rcases hP.weight_cases ht hw with ⟨hbw, hap, -⟩ | ⟨a, ha, hb, rfl, hpos⟩
  · obtain ⟨y, hy, hpy⟩ : ∃ y ∈ t, 0 < w y * P.spotPoint y 2 := by
      by_contra hc
      push Not at hc
      have := sum_nonpos hc
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hz
      linarith
    rcases y with v | s | _ | c | c
    · simp [spotPoint, spacePoint] at hpy
    · simp [spotPoint, spacePoint] at hpy
    · simp [hap] at hpy
    · refine ⟨c, ?_⟩
      have hwo : 0 < w (.over c) := by simpa [spotPoint, spacePoint] using hpy
      set X := ∑ y ∈ t, w y • P.spotPoint y
      have hne : pointHat (P.crossingPoint c) (X 0) (X 1) ≠ 0 := fun e => by
        have := congrFun hbw (.over c)
        simp only [boxWeight, e, if_true] at this
        linarith
      obtain ⟨-, wu⟩ := boxWeight_crossing (P := P) c (X := X) rfl hne
      have := hw.nonneg (.under c)
      rw [← congrFun hbw (.under c), wu] at this
      linarith
    · have := mul_nonpos_iff.2 (.inl ⟨hw.nonneg (.under c),
        show P.spotPoint (.under c) 2 ≤ 0 by simp [spotPoint, spacePoint]⟩)
      linarith
  · obtain ⟨p1, -⟩ := hP.pyramid_point ha hb hw
    have hR : 0 ≤ boxRadius D := by
      simp only [boxRadius, boxEnd]
      push_cast
      positivity
    have := mul_nonneg hR hpos.le
    rw [p1] at hz
    linarith

/-- A point of a triangle below the plane and in the window of the box is above the negative of
the hat function of some crossing. -/
theorem exists_neg_le_pointHat {t : Finset (Spot D)} (ht : t ∈ P.triangles)
    {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ convexHull ℝ (t.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3)))) (hz : X 2 < 0)
    (hwin : -1 ≤ X 2 ∧ |X 0 - boxMiddle D| ≤ boxRadius D - 1 ∧
      |X 1 - boxMiddle D| ≤ boxRadius D - 1) :
    ∃ c, -X 2 ≤ pointHat (P.crossingPoint c) (X 0) (X 1) := by
  rw [coe_image] at hX
  obtain ⟨w, hw, rfl⟩ := exists_weight_of_mem_convexHull hX
  rcases hP.weight_cases ht hw with ⟨hbw, hap, -⟩ | ⟨a, ha, hb, rfl, hpos⟩
  · obtain ⟨y, hy, hpy⟩ : ∃ y ∈ t, w y * P.spotPoint y 2 < 0 := by
      by_contra hc
      push Not at hc
      have := sum_nonneg hc
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hz
      linarith
    rcases y with v | s | _ | c | c
    · simp [spotPoint, spacePoint] at hpy
    · simp [spotPoint, spacePoint] at hpy
    · simp [hap] at hpy
    · have := mul_nonneg (hw.nonneg (.over c))
        (show 0 ≤ P.spotPoint (.over c) 2 by simp [spotPoint, spacePoint])
      linarith
    · refine ⟨c, ?_⟩
      have hwu : 0 < w (.under c) := by simpa [spotPoint, spacePoint] using hpy
      set X := ∑ y ∈ t, w y • P.spotPoint y
      have hne : pointHat (P.crossingPoint c) (X 0) (X 1) ≠ 0 := fun e => by
        have := congrFun hbw (.under c)
        simp only [boxWeight, e, if_true] at this
        linarith
      obtain ⟨wo, -⟩ := boxWeight_crossing (P := P) c (X := X) rfl hne
      have := hw.nonneg (.over c)
      rw [← congrFun hbw (.over c), wo] at this
      linarith
  · obtain ⟨p1, p2⟩ := hP.pyramid_point ha hb hw
    exact (false_of_box_pyramid hpos p1 p2 fun _ => hwin).elim

/-- Where the hat functions of the crossings vanish the triangles in the window are in the
plane. -/
theorem eq_zero_of_pointHat_eq_zero {t : Finset (Spot D)} (ht : t ∈ P.triangles)
    {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ convexHull ℝ (t.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3))))
    (h0 : ∀ c, pointHat (P.crossingPoint c) (X 0) (X 1) = 0)
    (hwin : -1 ≤ X 2 ∧ |X 0 - boxMiddle D| ≤ boxRadius D - 1 ∧
      |X 1 - boxMiddle D| ≤ boxRadius D - 1) : X 2 = 0 := by
  rcases lt_trichotomy (X 2) 0 with g | g | g
  · obtain ⟨c, hc⟩ := hP.exists_neg_le_pointHat ht hX g hwin
    linarith [h0 c]
  · exact g
  · obtain ⟨c, hc⟩ := hP.exists_le_pointHat ht hX g
    linarith [h0 c]

/-- **At the point over a crossing** the cells lie below a cone. -/
theorem eventually_le_over (c : Fin D.numCrossings) :
    ∀ᶠ X in 𝓝 (P.spotPoint (.over c)), ∀ t ∈ P.spaceTriangles, X ∈ convexHull ℝ
        (t : Set (EuclideanSpace ℝ (Fin 3))) →
      X 2 - 1 + (|X 0 - (P.crossingPoint c).1| + |X 1 - (P.crossingPoint c).2|) ≤ 0 := by
  have hL : Continuous fun X : EuclideanSpace ℝ (Fin 3) =>
      |X 0 - (P.crossingPoint c).1| + |X 1 - (P.crossingPoint c).2| := by fun_prop
  have h2 : Continuous fun X : EuclideanSpace ℝ (Fin 3) => X 2 := by fun_prop
  filter_upwards [(hL.tendsto _).eventually_lt_const
      (show |P.spotPoint (.over c) 0 - (P.crossingPoint c).1| +
        |P.spotPoint (.over c) 1 - (P.crossingPoint c).2| < 1 by
        simp [spotPoint, spacePoint, toPlane]),
    (h2.tendsto _).eventually_const_lt
      (show (0 : ℝ) < P.spotPoint (.over c) 2 by simp [spotPoint, spacePoint])] with X hX hz
  rintro _ ht hXt
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
  obtain ⟨c', hc'⟩ := hP.exists_le_pointHat ha hXt hz
  rcases eq_or_ne c' c with rfl | hne
  · rw [pointHat, max_eq_right (by linarith)] at hc'
    linarith
  · rw [pointHat_eq_zero_of_ne hP hne (by linarith)] at hc'
    linarith

/-- **At the point under a crossing** the cells lie above a cone. -/
theorem eventually_le_under (c : Fin D.numCrossings) :
    ∀ᶠ X in 𝓝 (P.spotPoint (.under c)), ∀ t ∈ P.spaceTriangles, X ∈ convexHull ℝ
        (t : Set (EuclideanSpace ℝ (Fin 3))) →
      0 ≤ X 2 + 1 - (|X 0 - (P.crossingPoint c).1| + |X 1 - (P.crossingPoint c).2|) := by
  have hL : Continuous fun X : EuclideanSpace ℝ (Fin 3) =>
      |X 0 - (P.crossingPoint c).1| + |X 1 - (P.crossingPoint c).2| := by fun_prop
  have h2 : Continuous fun X : EuclideanSpace ℝ (Fin 3) => X 2 := by fun_prop
  filter_upwards [(hL.tendsto _).eventually_lt_const
      (show |P.spotPoint (.under c) 0 - (P.crossingPoint c).1| +
        |P.spotPoint (.under c) 1 - (P.crossingPoint c).2| < 1 by
        simp [spotPoint, spacePoint, toPlane]),
    (h2.tendsto _).eventually_lt_const
      (show P.spotPoint (.under c) 2 < 0 by simp [spotPoint, spacePoint]),
    (h2.tendsto _).eventually_const_lt
      (show (-2 : ℝ) < P.spotPoint (.under c) 2 by simp [spotPoint, spacePoint])] with X hX hz hz2
  rintro _ ht hXt
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
  rcases lt_or_ge (X 2) (-1) with hlow | hlow
  · -- below the point under the crossing there is only the pyramid, far away
    rw [coe_image] at hXt
    obtain ⟨w, hw, rfl⟩ := exists_weight_of_mem_convexHull hXt
    set X := ∑ y ∈ a, w y • P.spotPoint y
    have h0 := abs_nonneg (X 0 - (P.crossingPoint c).1)
    have h1 := abs_nonneg (X 1 - (P.crossingPoint c).2)
    rcases hP.weight_cases ha hw with ⟨-, -, h3⟩ | ⟨b, hb, hbox, rfl, hpos⟩
    · linarith [(h3 hz).1]
    · obtain ⟨w0, w1⟩ := hP.abs_sub_boxMiddle_le (hP.isSide_crossingPoint c 0)
        (a := X 0) (b := X 1) (by linarith) (by linarith)
      obtain ⟨p1, p2⟩ := hP.pyramid_point hb hbox hw
      change X 2 = _ at p1
      change _ ≤ |X 0 - _| ∨ _ ≤ |X 1 - _| at p2
      rw [p1] at hz2
      exfalso
      rcases p2 with g | g <;> linarith
  · obtain ⟨w0, w1⟩ := hP.abs_sub_boxMiddle_le (hP.isSide_crossingPoint c 0)
      (a := X 0) (b := X 1) (by linarith [abs_nonneg (X 1 - (P.crossingPoint c).2)])
      (by linarith [abs_nonneg (X 0 - (P.crossingPoint c).1)])
    obtain ⟨c', hc'⟩ := hP.exists_neg_le_pointHat ha hXt hz ⟨hlow, w0, w1⟩
    rcases eq_or_ne c' c with rfl | hne
    · rw [pointHat, max_eq_right (by linarith)] at hc'
      linarith
    · rw [pointHat_eq_zero_of_ne hP hne (by linarith)] at hc'
      linarith

/-- On a triangle the vertex over an end of the arm at a crossing is the one seen along it. -/
theorem eq_spotAt_of_mem {c : Fin D.numCrossings} {d : Fin 4} {t : Finset (Spot D)}
    (ht : t ∈ P.triangles) (hn : Spot.point (P.crossingPoint c + axisVector d) ∈ t) {y : Spot D}
    (hy : y ∈ t) (hh : ¬y.IsHub) (hf : P.spotFoot y = P.crossingPoint c) :
    y = P.spotAt (P.crossingPoint c) d := by
  obtain ⟨⟨s, j⟩, -, rfl⟩ : ∃ a ∈ cells D, P.sideTriangle a = t := by
    rcases mem_union.1 ht with g | g
    · exact mem_image.1 g
    · obtain ⟨k, -, rfl⟩ := mem_image.1 g
      simp [wallTriangle, hub_of_mem (hP.squareAt_crossingPoint_mem k.1 k.2)] at hn
  simp only [sideTriangle, mem_insert, mem_singleton] at hn hy
  have hne : P.crossingPoint c + axisVector d ≠ P.crossingPoint c := fun e => by
    fin_cases d <;> simp [axisVector, Prod.ext_iff] at e
  have key : ∀ y', y' = P.spotAt (cornerPoint s j) j ∨
      y' = P.spotAt (cornerPoint s (j + 1)) (j + 2) →
      P.spotFoot y' = cornerPoint s j ∨ P.spotFoot y' = cornerPoint s (j + 1) := by
    rintro _ (rfl | rfl)
    exacts [.inl (spotFoot_spotAt _ _), .inr (spotFoot_spotAt _ _)]
  have hn' := hn.resolve_left fun e => Eq.mpr (congrArg Spot.IsHub e) (isHub_hub _)
  rcases hy.resolve_left (fun e => hh (Eq.mpr (congrArg Spot.IsHub e) (isHub_hub _))) with rfl | rfl
  · rw [spotFoot_spotAt] at hf
    rcases key _ hn' with g | g <;> simp only [spotFoot] at g
    · exact absurd (g.trans hf) hne
    · rw [cornerPoint_add_one, hf] at g
      rw [hf, axisVector_injective (add_left_cancel g)]
  · rw [spotFoot_spotAt] at hf
    rcases key _ hn' with g | g <;> simp only [spotFoot] at g
    · have he : axisVector d = axisVector (j + 2) := by
        rw [cornerPoint_add_one, ← g, add_assoc, add_eq_left] at hf
        rw [axisVector_add_two]
        exact eq_neg_of_add_eq_zero_left hf
      rw [hf, axisVector_injective he]
    · exact absurd (g.trans hf) hne

/-- The height of the cells over the triangles at an arm. -/
theorem height_arm (c : Fin D.numCrossings) (d : Fin 4) {t : Finset (Spot D)}
    (ht : t ∈ P.triangles) {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ convexHull ℝ (t.image P.spotPoint : Set (EuclideanSpace ℝ (Fin 3))))
    (hb : |P.crossCoord c (d + 1) X| < P.crossCoord c d X)
    (hn : |P.crossCoord c d X - 1| + |P.crossCoord c (d + 1) X| ≤ 1) (hz : |X 2| ≤ 1) :
    X 2 = spotHeight (P.spotAt (P.crossingPoint c) d) *
      max 0 (1 - P.crossCoord c d X - |P.crossCoord c (d + 1) X|) := by
  obtain ⟨h1, h2⟩ := abs_coord_add (P := P) c d X
  have ha : 0 < P.crossCoord c d X := (abs_nonneg _).trans_lt hb
  rw [abs_of_pos ha] at h1
  obtain ⟨a1, a2⟩ := abs_le.1 (show |P.crossCoord c d X - 1| ≤ 1 by
    linarith [abs_nonneg (P.crossCoord c (d + 1) X)])
  have hL : |X 0 - (P.crossingPoint c).1| + |X 1 - (P.crossingPoint c).2| ≤ 3 := by
    linarith [abs_nonneg (P.crossCoord c d X - 1)]
  rcases le_or_gt (1 - P.crossCoord c d X - |P.crossCoord c (d + 1) X|) 0 with hs | hs
  · rw [max_eq_left hs, mul_zero]
    obtain ⟨w0, w1⟩ := hP.abs_sub_boxMiddle_le ((isSide_add _ d).2 (hP.isSide_crossingPoint c d))
      (a := X 0) (b := X 1)
      (by linarith [abs_nonneg (X 1 - ((P.crossingPoint c + axisVector d).2 : ℝ))])
      (by linarith [abs_nonneg (X 0 - ((P.crossingPoint c + axisVector d).1 : ℝ))])
    refine hP.eq_zero_of_pointHat_eq_zero ht hX (fun c' => ?_) ⟨(abs_le.1 hz).1, w0, w1⟩
    rcases eq_or_ne c' c with rfl | hne
    · exact max_eq_left (by linarith)
    · exact pointHat_eq_zero_of_ne hP hne hL
  · rw [max_eq_right hs.le]
    rw [coe_image] at hX
    obtain ⟨w, hw, hwX⟩ := exists_weight_of_mem_convexHull hX
    have e0 := abs_nonneg (X 0 - (P.crossingPoint c).1)
    have e1 := abs_nonneg (X 1 - (P.crossingPoint c).2)
    obtain rfl := hP.boxWeight_eq ht hw hwX (c := c) (by linarith) (by linarith) hz
    have hhat : pointHat (P.crossingPoint c) (X 0) (X 1) =
        1 - P.crossCoord c d X - |P.crossCoord c (d + 1) X| := by
      rw [pointHat, max_eq_right (by linarith)]
      linarith
    obtain ⟨wo, wu⟩ := boxWeight_crossing (P := P) c hhat hs.ne'
    have mem : ∀ y, 0 < P.boxWeight X y → y ∈ t := fun y hy =>
      by_contra fun g => hy.ne' (hw.eq_zero y g)
    have hp : Spot.point (P.crossingPoint c + axisVector d) ∈ t := mem _ (by
      rw [boxWeight_neighbour, abs_of_nonpos (show P.crossCoord c d X - 1 ≤ 0 by
        linarith [abs_nonneg (P.crossCoord c (d + 1) X)])]
      exact lt_max_of_lt_right (by linarith))
    have zero : ∀ y, ¬y.IsHub → P.spotFoot y = P.crossingPoint c →
        y ≠ P.spotAt (P.crossingPoint c) d → P.boxWeight X y = 0 := fun y hh hf hne =>
      hw.eq_zero y fun g => hne (hP.eq_spotAt_of_mem ht hp g hh hf)
    rcases (show P.spotAt (P.crossingPoint c) d = .over c ∨
        P.spotAt (P.crossingPoint c) d = .under c by
      rw [hP.spotAt_crossingPoint]; split_ifs <;> simp) with e | e <;> rw [e, spotHeight]
    · have := zero (.under c) id rfl (by simp [e])
      linarith
    · have := zero (.over c) id rfl (by simp [e])
      linarith

/-- **Along the step from a crossing** the cells are at the height of the arm. -/
theorem eventually_arm (c : Fin D.numCrossings) (d : Fin 4) {x : EuclideanSpace ℝ (Fin 3)}
    (hb : P.crossCoord c (d + 1) x = 0) (ha0 : 0 < P.crossCoord c d x)
    (ha1 : P.crossCoord c d x ≤ 1) (hz : |x 2| < 1) :
    ∀ᶠ X in 𝓝 x, ∀ t ∈ P.spaceTriangles, X ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) →
      X 2 = spotHeight (P.spotAt (P.crossingPoint c) d) *
        max 0 (1 - P.crossCoord c d X - |P.crossCoord c (d + 1) X|) := by
  have h : ∀ e, Continuous (P.crossCoord c e) := fun e => by unfold crossCoord; fun_prop
  have h2 : Continuous fun X : EuclideanSpace ℝ (Fin 3) => |X 2| := by fun_prop
  filter_upwards [((h d).sub (h (d + 1)).abs).tendsto x |>.eventually_const_lt
      (show 0 < P.crossCoord c d x - |P.crossCoord c (d + 1) x| by simpa [hb] using ha0),
    (((h d).sub continuous_const).abs.add (h (d + 1)).abs).tendsto x |>.eventually_lt_const
      (show |P.crossCoord c d x - 1| + |P.crossCoord c (d + 1) x| < 1 by
        rw [hb, abs_zero, add_zero, abs_lt]
        constructor <;> linarith),
    (h2.tendsto x).eventually_lt_const hz] with X hX1 hX2 hX3
  rintro _ ht hXt
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
  exact hP.height_arm c d ha hXt (sub_pos.1 hX1) hX2.le hX3.le

omit hP in
/-- In the plane, off the hats of the crossings, a square is covered by the triangles of its
cells. -/
theorem exists_mem_sideTriangle {s : ℤ × ℤ} (hs : s ∈ box D) {X : EuclideanSpace ℝ (Fin 3)}
    (hz : X 2 = 0)
    (h0 : ∀ c, pointHat (P.crossingPoint c) (X 0) (X 1) = 0)
    (hu : X 0 ∈ Set.Icc (s.1 : ℝ) (s.1 + 1)) (hv : X 1 ∈ Set.Icc (s.2 : ℝ) (s.2 + 1)) :
    ∃ j, X ∈ convexHull ℝ ((P.sideTriangle (s, j)).image P.spotPoint :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨v1, v2⟩ := hv
  obtain ⟨j, a0, a1, a2, n0, n1, n2, hsum, hx, hy⟩ : ∃ (j : Fin 4) (a0 a1 a2 : ℝ),
      0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ a0 + a1 + a2 = 1 ∧
      X 0 = a0 * (s.1 + 1 / 2) + a1 * (cornerPoint s j).1 + a2 * (cornerPoint s (j + 1)).1 ∧
      X 1 = a0 * (s.2 + 1 / 2) + a1 * (cornerPoint s j).2 + a2 * (cornerPoint s (j + 1)).2 := by
    set u := X 0 - s.1 with hu'
    set v := X 1 - s.2 with hv'
    rcases le_total v u with g | g <;> rcases le_total v (1 - u) with g' | g'
    · refine ⟨0, 2 * v, 1 - u - v, u - v, ?_⟩
      simp [cornerPoint]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨1, 2 * (1 - u), u - v, u + v - 1, ?_⟩
      simp [cornerPoint]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨3, 2 * u, v - u, 1 - u - v, ?_⟩
      simp [cornerPoint]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨2, 2 * (1 - v), u + v - 1, v - u, ?_⟩
      simp [cornerPoint]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨j, ?_⟩
  obtain ⟨hpt, -⟩ := hat_eq s j n0 n1 n2 hsum hx hy
  obtain ⟨m1, m2, m3⟩ := sideTriangle_ne (P := P) (s, j)
  dsimp only at m1 m2 m3
  set A := P.spotAt (cornerPoint s j) j with hA
  set B := P.spotAt (cornerPoint s (j + 1)) (j + 2) with hB
  rw [hub_of_mem hs] at m1 m2
  let w : Spot D → ℝ := fun y =>
    if y = .centre s then a0 else if y = A then a1 else if y = B then a2 else 0
  have wA : w A = a1 := by simp [w, m1.symm]
  have wB : w B = a2 := by simp [w, m2.symm, m3.symm]
  have wC : w (.centre s) = a0 := by simp [w]
  have ht : P.sideTriangle (s, j) = {.centre s, A, B} := by
    rw [sideTriangle, hub_of_mem hs]
  obtain ⟨hwsum, hco⟩ := sum_three (P := P) m1 m2 m3 w
  have hw : IsWeight (P.sideTriangle (s, j)) w := by
    refine ⟨fun y => ?_, fun y hy => ?_, by rw [ht, hwsum, wA, wB, wC, hsum]⟩
    · simp only [w]; split_ifs <;> linarith
    · rw [ht] at hy
      simp only [mem_insert, mem_singleton, not_or] at hy
      simp [w, hy]
  obtain ⟨A0, A1, -⟩ := spotPoint_of_not_isHub (P := P) (y := A) (not_isHub_spotAt _ _)
  obtain ⟨B0, B1, -⟩ := spotPoint_of_not_isHub (P := P) (y := B) (not_isHub_spotAt _ _)
  obtain ⟨C0, C1, C2⟩ := spotPoint_centre (P := P) s
  have height : ∀ (p : ℤ × ℤ) (e : Fin 4) (r : ℝ), pointHat p (X 0) (X 1) = r →
      r * P.spotPoint (P.spotAt p e) 2 = 0 := by
    intro p e r hr
    by_cases hp : ∃ c, p = P.crossingPoint c
    · obtain ⟨c, rfl⟩ := hp
      rw [← hr, h0, zero_mul]
    · rw [spotAt_of_forall_ne fun c g => hp ⟨c, g⟩]
      simp [spotPoint, spacePoint]
  have hcA := height _ j _ ((hpt _).trans (if_pos rfl))
  have hcB := height _ (j + 2) _ ((hpt (cornerPoint s (j + 1))).trans (by
    rw [if_neg fun e => absurd (cornerPoint_injective _ e) (by omega), if_pos rfl]))
  rw [coe_image]
  convert hw.sum_mem_convexHull P.spotPoint using 1
  ext i
  rw [ht, hco, wA, wB, wC]
  rw [hA, spotFoot_spotAt] at A0 A1
  rw [hB, spotFoot_spotAt] at B0 B1
  rw [← hA] at A0 A1
  rw [← hB] at B0 B1
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, C0, A0, B0]; linarith
  · simp only [Fin.mk_one, Fin.isValue, C1, A1, B1]; linarith
  · simp only [Fin.reduceFinMk, Fin.isValue, C2]
    rw [← hA] at hcA
    rw [← hB] at hcB
    linarith

/-- Beside a drawn side, off the hats of the crossings, the plane is in the face on the left. -/
theorem exists_mem_left {v : ℤ × ℤ} {d : Fin 4} (hs : P.IsSide v d) {X : EuclideanSpace ℝ (Fin 3)}
    (hz : X 2 = 0)
    (h0 : ∀ c, pointHat (P.crossingPoint c) (X 0) (X 1) = 0)
    (ha : latticeCoord v d X ∈ Set.Icc (0 : ℝ) 1)
    (hb : latticeCoord v (d + 1) X ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ (P.regionTriangles (squareAt v d)).image (Finset.image P.spotPoint),
      X ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hbox := hP.squareAt_mem_box hs d
  obtain ⟨hu, hv⟩ := mem_squareAt_of_latticeCoord ha hb
  obtain ⟨j, hj⟩ := exists_mem_sideTriangle (P := P) hbox hz h0 hu hv
  have hcell : (squareAt v d, j) ∈ cells D := mem_cells.2 (.inl hbox)
  have hmem := sideTriangle_mem (P := P) (a := (squareAt v d, j)) hcell
  dsimp only at hmem
  exact ⟨_, mem_image_of_mem (Finset.image P.spotPoint) hmem, hj⟩

/-- Beside a drawn side, off the hats of the crossings, the plane is in the face on the right. -/
theorem exists_mem_right {v : ℤ × ℤ} {d : Fin 4} (hs : P.IsSide v d) {X : EuclideanSpace ℝ (Fin 3)}
    (hz : X 2 = 0)
    (h0 : ∀ c, pointHat (P.crossingPoint c) (X 0) (X 1) = 0)
    (ha : latticeCoord v d X ∈ Set.Icc (0 : ℝ) 1)
    (hb : latticeCoord v (d + 1) X ∈ Set.Icc (-1 : ℝ) 0) :
    ∃ t ∈ (P.regionTriangles (squareAt v (d - 1))).image (Finset.image P.spotPoint),
      X ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  rw [← (squareAt_add v d).2]
  refine hP.exists_mem_left ((isSide_add _ _).2 hs) hz h0 ?_ ?_ <;>
    fin_cases d <;> simp [latticeCoord, axisVector] at a1 a2 b1 b2 ⊢ <;> constructor <;> linarith

variable (h : D.IsAlternating) (hsph : (Frame.ofDiagram h).IsSpherical)
  (hred : (Frame.ofDiagram h).IsReduced)
include hsph hred

/-- **The free upward rays.** A point above the plane and above the hat functions of all crossings
has parity zero. -/
theorem parity_eq_zero_of_pointHat_lt {X : EuclideanSpace ℝ (Fin 3)} (hz : 0 < X 2)
    (h0 : ∀ c, pointHat (P.crossingPoint c) (X 0) (X 1) < X 2) :
    (hP.layoutCells h hsph hred).parity X = 0 := by
  refine hP.parity_layoutCells_eq_zero h hsph hred (u := spacePoint (0, 0) 1)
    (fun e => by simpa [spacePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e) ?_
  rintro _ ht ε hε hm
  obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
  have e : ∀ i, (X + ε • spacePoint (0, 0) 1) i = X i + if i = 2 then ε else 0 := fun i => by
    fin_cases i <;> simp [spacePoint]
  obtain ⟨c, hc⟩ := hP.exists_le_pointHat ha hm (by rw [e]; simp; linarith)
  simp only [e] at hc
  simp at hc
  linarith [h0 c]

/-- Above the cone at the point over a crossing the parity vanishes. -/
theorem eventually_parity_over (c : Fin D.numCrossings) :
    ∀ᶠ X in 𝓝 (P.spotPoint (.over c)),
      (0 : ℝ) < X 2 - 1 + (|(X 0 : ℝ) - (P.crossingPoint c).1| +
        |(X 1 : ℝ) - (P.crossingPoint c).2|) →
        (hP.layoutCells h hsph hred).parity X = 0 := by
  have hL : Continuous fun X : EuclideanSpace ℝ (Fin 3) =>
      |X 0 - (P.crossingPoint c).1| + |X 1 - (P.crossingPoint c).2| := by fun_prop
  filter_upwards [(hL.tendsto _).eventually_lt_const
    (show |P.spotPoint (.over c) 0 - (P.crossingPoint c).1| +
      |P.spotPoint (.over c) 1 - (P.crossingPoint c).2| < 1 by
      simp [spotPoint, spacePoint, toPlane])] with X hX hg
  refine hP.parity_eq_zero_of_pointHat_lt h hsph hred (by linarith) fun c' => ?_
  rcases eq_or_ne c' c with rfl | hne
  · rw [pointHat, max_eq_right (by linarith)]
    linarith
  · rw [pointHat_eq_zero_of_ne hP hne (by linarith)]
    linarith

/-- The two faces beside a step of the route of an edge, in space. -/
theorem exists_mem_step (k : Fin D.numCrossings × Bool) {i : ℕ}
    (hi : i < P.routeLength (Frame.overSlot k)) {X : EuclideanSpace ℝ (Fin 3)} (hz : X 2 = 0)
    (h0 : ∀ c, pointHat (P.crossingPoint c) (X 0) (X 1) = 0)
    (ha : latticeCoord (P.routePoint (Frame.overSlot k) i)
      (P.routeStep (Frame.overSlot k) i) X ∈ Set.Icc (0 : ℝ) 1)
    (hb : |latticeCoord (P.routePoint (Frame.overSlot k) i)
      (P.routeStep (Frame.overSlot k) i + 1) X| ≤ 1) :
    (0 ≤ latticeCoord (P.routePoint (Frame.overSlot k) i)
        (P.routeStep (Frame.overSlot k) i + 1) X →
      ∃ t ∈ (hP.layoutCells h hsph hred).white ((Frame.ofDiagram h).under k),
        X ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (latticeCoord (P.routePoint (Frame.overSlot k) i)
        (P.routeStep (Frame.overSlot k) i + 1) X ≤ 0 →
      ∃ t ∈ (hP.layoutCells h hsph hred).black k, X ∈ convexHull ℝ
          (t : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have hside := hP.isSide_routeStep hi
  obtain ⟨hw, hbl⟩ := hP.faces_routeStep h hsph k hi
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  refine ⟨fun g => ?_, fun g => ?_⟩
  · obtain ⟨t, ht, hXt⟩ := hP.exists_mem_left hside hz h0 ha ⟨g, b2⟩
    exact ⟨t, by simpa only [layoutCells, hw] using ht, hXt⟩
  · obtain ⟨t, ht, hXt⟩ := hP.exists_mem_right hside hz h0 ha ⟨b1, g⟩
    exact ⟨t, by simpa only [layoutCells, hbl] using ht, hXt⟩

/-- **Inside a flat step.** Near an inner point of a step between ordinary lattice points the
cells are the plane, white on the left and black on the right. -/
theorem eventually_flat_step (k : Fin D.numCrossings × Bool) {i : ℕ} (h1 : 0 < i)
    (h2 : i + 1 < P.routeLength (Frame.overSlot k)) {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ X in 𝓝 ((1 - l) • P.spotPoint (P.routeSpot (Frame.overSlot k) i) +
        l • P.spotPoint (P.routeSpot (Frame.overSlot k) (i + 1))),
      ((∃ t ∈ (hP.layoutCells h hsph hred).triangles, X ∈ convexHull ℝ
          (t : Set (EuclideanSpace ℝ (Fin 3)))) ↔ X 2 = 0) ∧
      (X 2 = 0 → 0 ≤ latticeCoord (P.routePoint (Frame.overSlot k) i)
          (P.routeStep (Frame.overSlot k) i + 1) X →
        ∃ t ∈ (hP.layoutCells h hsph hred).white ((Frame.ofDiagram h).under k),
          X ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (X 2 = 0 → latticeCoord (P.routePoint (Frame.overSlot k) i)
          (P.routeStep (Frame.overSlot k) i + 1) X ≤ 0 →
        ∃ t ∈ (hP.layoutCells h hsph hred).black k, X ∈ convexHull ℝ
            (t : Set (EuclideanSpace ℝ (Fin 3)))) := by
  set y := Frame.overSlot k
  have hi : i < P.routeLength y := by omega
  have hc0 := (hP.routePoint_ne h1 hi).1
  have hc1 := (hP.routePoint_ne (i := i + 1) (by omega) h2).1
  rw [routePoint_succ hi] at hc1
  set v := P.routePoint y i with hv
  set d := P.routeStep y i with hd
  set x := (1 - l) • P.spotPoint (P.routeSpot y i) + l • P.spotPoint (P.routeSpot y (i + 1))
  have hx0 : x 0 = v.1 + l * (axisVector d).1 ∧ x 1 = v.2 + l * (axisVector d).2 ∧ x 2 = 0 := by
    simp only [x, routeSpot, if_neg h1.ne', if_neg (show i + 1 ≠ 0 by omega), if_pos hi,
      if_pos h2, routePoint_succ hi, ← hv, ← hd]
    simp [spotPoint, spacePoint, toPlane]
    constructor <;> ring
  have hfar : ∀ c, 1 < |x 0 - (P.crossingPoint c).1| + |x 1 - (P.crossingPoint c).2| := fun c => by
    rw [hx0.1, hx0.2.1]
    exact one_lt_abs_add_abs hl (hc0 c) (hc1 c)
  have hA := latticeCoord_of_step hx0.1 hx0.2.1
  have c2 : Continuous fun X : EuclideanSpace ℝ (Fin 3) => |X 2| := by fun_prop
  filter_upwards [eventually_pointHat_eq_zero hfar,
    ((continuous_latticeCoord v d).tendsto x).eventually
      (Ioo_mem_nhds (a := (0 : ℝ)) (b := 1) (by rw [hA.1]; exact hl.1) (by rw [hA.1]; exact hl.2)),
    ((continuous_latticeCoord v (d + 1)).abs.tendsto x).eventually_lt_const
      (show |latticeCoord v (d + 1) x| < 1 by simp [hA.2]),
    (c2.tendsto x).eventually_lt_const (show |x 2| < 1 by simp [hx0.2.2])] with X h0 ha hb hzX
  have hstep := fun hz => hP.exists_mem_step h hsph hred k hi hz h0 ⟨ha.1.le, ha.2.le⟩ hb.le
  refine ⟨⟨?_, fun hz => ?_⟩, fun hz => (hstep hz).1, fun hz => (hstep hz).2⟩
  · rintro ⟨_, ht, hXt⟩
    obtain ⟨a, ha', rfl⟩ := mem_image.1 ht
    obtain ⟨x0, x1⟩ := abs_sub_le_of_latticeCoord (v := v) (d := d) (X := X)
      (abs_le.2 ⟨by linarith [ha.1], ha.2.le⟩) hb.le
    obtain ⟨w0, w1⟩ := hP.abs_sub_boxMiddle_le (hP.isSide_routeStep hi) x0 x1
    exact hP.eq_zero_of_pointHat_eq_zero ha' hXt h0 ⟨(abs_lt.1 hzX).1.le, w0, w1⟩
  · have hn := (hP.layoutCells h hsph hred).mem_triangles
    rcases le_total (latticeCoord v (d + 1) X) 0 with g | g
    · obtain ⟨t, ht, hXt⟩ := (hstep hz).2 g
      exact ⟨t, (hn t).2 (.inr ⟨_, ht⟩), hXt⟩
    · obtain ⟨t, ht, hXt⟩ := (hstep hz).1 g
      exact ⟨t, (hn t).2 (.inl ⟨_, ht⟩), hXt⟩

end IsValid

end Canon.UnorientedDiagram.Layout
