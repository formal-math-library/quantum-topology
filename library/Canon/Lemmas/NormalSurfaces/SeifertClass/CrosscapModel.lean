/-
A band model of a closed non-orientable surface less discs.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapPolar
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Lemmas.Surface.TypeCircle
import Mathlib.Analysis.Convex.Contractible

/-!
# The polygon less discs as a disc with bands

In polar coordinates on the polygon `a₁ a₁ ⋯ a_g a_g`, remove the disc of radius `1/4` about the
centre and `m` small discs about points `(1/2, u_k)`, `0 < u_k < 1/4`.  The spokes round the
vertices, less the columns under the holes, contract to the vertex.  The middle halves of the two
sides of a letter make one band over them, and so does the column under each hole.

## Main definitions

* `NormalSurfaces.SeifertClass.Crosscap.core`: the spokes less the columns.
* `NormalSurfaces.SeifertClass.Crosscap.bandFun`: the bands.
* `NormalSurfaces.SeifertClass.Crosscap.holeDisc`: the discs.

## Main statements

* `NormalSurfaces.SeifertClass.Crosscap.bandFun_mem_core_iff`: bands meet the core in two sides.
* `NormalSurfaces.SeifertClass.Crosscap.bandFun_eq_iff`: the bands are disjoint and injective.

This file contains lemmas and auxiliary definitions only.
-/

open Real Set Metric Function Topology unitInterval

noncomputable section

namespace NormalSurfaces.SeifertClass.Crosscap

variable {g m : ℕ}

/-! ### The numbers -/

/-- The distance between the centres of two neighbouring holes. -/
def spacing (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) + 1))

/-- The radius of a hole in the coordinates. -/
def holeRadius (m : ℕ) : ℝ := spacing m / 3

/-- The parameter of the centre of a hole; it decreases with the number of the hole. -/
def holeCentre (m : ℕ) (k : Fin m) : ℝ := ((m : ℝ) - (k : ℕ)) * spacing m

/-- Half of the chord of a circle of radius `ρ` at the distance `x` from the centre, or zero. -/
def chordHalf (ρ x : ℝ) : ℝ := √(ρ ^ 2 - x ^ 2)

/-- The spacing is positive and at most one quarter. -/
theorem spacing_bounds (m : ℕ) : 0 < spacing m ∧ spacing m ≤ 1 / 4 ∧
    ((m : ℝ) + 1) * spacing m = 1 / 4 := by
  have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨by unfold spacing; positivity, ?_, ?_⟩
  · rw [spacing, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · rw [spacing]
    field_simp

/-- The radius of a hole is positive and at most one twelfth. -/
theorem holeRadius_bounds (m : ℕ) : 0 < holeRadius m ∧ holeRadius m ≤ 1 / 12 := by
  obtain ⟨h1, h2, -⟩ := spacing_bounds m
  unfold holeRadius
  constructor <;> linarith

/-- The holes lie between the parameters `0` and `1/4`, with room for twice their radius. -/
theorem holeCentre_bounds (k : Fin m) :
    0 < holeCentre m k - 2 * holeRadius m ∧ holeCentre m k + 2 * holeRadius m < 1 / 4 := by
  obtain ⟨h1, -, h3⟩ := spacing_bounds m
  have hk : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  unfold holeCentre holeRadius
  constructor <;> nlinarith

/-- Different holes are three radii apart. -/
theorem holeCentre_separated {k l : Fin m} (h : k ≠ l) :
    3 * holeRadius m ≤ |holeCentre m k - holeCentre m l| := by
  obtain ⟨h1, -, -⟩ := spacing_bounds m
  have hne : ((l : ℕ) : ℤ) - (k : ℕ) ≠ 0 := by
    intro e
    exact h (Fin.ext (by omega))
  have h2 : (1 : ℝ) ≤ |((l : ℕ) : ℝ) - (k : ℕ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  rw [holeCentre, holeCentre, ← sub_mul, abs_mul, abs_of_pos h1,
    show (m : ℝ) - (k : ℕ) - ((m : ℝ) - (l : ℕ)) = (l : ℕ) - (k : ℕ) by ring, holeRadius]
  nlinarith

/-- Half a chord is at most the radius. -/
theorem chordHalf_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) :
    0 ≤ chordHalf ρ x ∧ chordHalf ρ x ≤ ρ :=
  ⟨Real.sqrt_nonneg _, by
    rw [chordHalf, Real.sqrt_le_left hρ]
    nlinarith [sq_nonneg x]⟩

/-- The chord is empty off the open disc. -/
theorem chordHalf_eq_zero_iff {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℝ} : chordHalf ρ x = 0 ↔ ρ ≤ |x| := by
  rw [chordHalf, Real.sqrt_eq_zero']
  constructor <;> intro h
  · nlinarith [sq_abs x, abs_nonneg x]
  · nlinarith [sq_abs x, abs_nonneg x]

/-- The point `(y, x)` is inside the circle exactly when `y` is inside the chord at `x`. -/
theorem sq_add_sq_lt_iff {ρ x y : ℝ} :
    y ^ 2 + x ^ 2 < ρ ^ 2 ↔ |y| < chordHalf ρ x := by
  rw [chordHalf, Real.lt_sqrt (abs_nonneg _), sq_abs]
  constructor <;> intro h <;> linarith

/-! ### The pieces -/

/-- The coordinates of the core: within `1/4` of a vertex and off the columns under the holes. -/
def coreParams (g m : ℕ) : Set (ℝ × ℝ) :=
  Icc (1 / 4 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * g) ∩
    {p | (∃ v : Fin (2 * g + 1), |p.2 - (v : ℕ)| ≤ 1 / 4) ∧
      ∀ k : Fin m, holeRadius m ≤ |p.2 - holeCentre m k| ∨
        1 / 2 + chordHalf (holeRadius m) (p.2 - holeCentre m k) ≤ p.1}

/-- The coordinates of the core form a compact set. -/
theorem isCompact_coreParams (g m : ℕ) : IsCompact (coreParams g m) := by
  refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
  simp only [ofPred_and, ofPred_exists, ofPred_forall]
  refine (isClosed_iUnion_of_finite fun v => ?_).inter (isClosed_iInter fun k => ?_)
  · exact isClosed_le (by fun_prop) continuous_const
  · rw [ofPred_or]
    refine (isClosed_le continuous_const (by fun_prop)).union ?_
    unfold chordHalf
    exact isClosed_le (by fun_prop) continuous_fst

/-- The side of a letter that a point of its band is on. -/
def sideOf (s : I) : Fin 2 := if (s : ℝ) ≤ 1 / 2 then 0 else 1

/-- The proportion on the side of a point of the band of a letter. -/
def bandProportion (p : I × I) : ℝ := 1 / 4 + (p.2 : ℝ) / 2

/-- The distance from the centre of a point of the band of a letter. -/
def bandRadius (p : I × I) : ℝ := 1 - 3 / 4 * |2 * (p.1 : ℝ) - 1|

/-- The parameter of a point of the column under the hole `k`. -/
def columnParam (m : ℕ) (k : Fin m) (p : I × I) : ℝ :=
  holeCentre m k + holeRadius m * (2 * (p.2 : ℝ) - 1)

/-- The distance from the centre of a point of the column under the hole `k`. -/
def columnRadius (m : ℕ) (k : Fin m) (p : I × I) : ℝ :=
  1 / 4 +
    (1 / 4 - chordHalf (holeRadius m) (columnParam m k p - holeCentre m k)) * (p.1 : ℝ)

/-- The coordinates of the bands: over the letters, read in the reverse order, and under the
holes. -/
def bandCoord (g m : ℕ) : Fin g ⊕ Fin m → I × I → ℝ × ℝ
  | Sum.inl j, p =>
    (bandRadius p, 2 * ((j.rev : ℕ) : ℝ) + (sideOf p.1 : ℕ) + bandProportion p)
  | Sum.inr k, p => (columnRadius m k p, columnParam m k p)

/-- The discs of the holes and of the centre, in the polygon. -/
def holeDisc (g m : ℕ) : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → closedBall (0 : ℂ) 1 :=
  Fin.lastCases
    (fun v => ⟨((1 / 4 : ℝ) : ℂ) *
      Complex.orthonormalBasisOneI.repr.symm (Surface.radialShrinkTo 2 v), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, LinearIsometryEquiv.norm_map,
        Real.norm_of_nonneg (by norm_num)]
      linarith [Surface.norm_radialShrinkTo_lt (R := 2) (by norm_num) v]⟩)
    fun k v => point g (1 / 2 + holeRadius m * Surface.radialShrinkTo 2 v 0)
      (holeCentre m k + holeRadius m * Surface.radialShrinkTo 2 v 1)

/-- A coordinate is at most the norm. -/
theorem abs_apply_le_norm (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |w i| ≤ ‖w‖ := by
  simpa using PiLp.norm_apply_le w i

/-- The coordinates of the disc of a hole stay near the hole. -/
theorem holeCoord_bounds (k : Fin m) (v : EuclideanSpace ℝ (Fin 2)) :
    |holeRadius m * Surface.radialShrinkTo 2 v 0| < 2 * holeRadius m ∧
      |holeRadius m * Surface.radialShrinkTo 2 v 1| < 2 * holeRadius m ∧
      1 / 2 + holeRadius m * Surface.radialShrinkTo 2 v 0 ∈ Ioo (1 / 4 : ℝ) 1 ∧
      holeCentre m k + holeRadius m * Surface.radialShrinkTo 2 v 1 ∈ Ioo (0 : ℝ) (1 / 4) := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  obtain ⟨hu, hu'⟩ := holeCentre_bounds k
  have hw := Surface.norm_radialShrinkTo_lt (R := 2) (by norm_num) v
  have key : ∀ i, |holeRadius m * Surface.radialShrinkTo 2 v i| < 2 * holeRadius m := fun i => by
    rw [abs_mul, abs_of_pos hρ, mul_comm (2 : ℝ)]
    exact mul_lt_mul_of_pos_left ((abs_apply_le_norm _ i).trans_lt hw) hρ
  refine ⟨key 0, key 1, ?_, ?_⟩
  · have := abs_lt.1 (key 0)
    constructor <;> linarith
  · have := abs_lt.1 (key 1)
    constructor <;> linarith

/-- The coordinates of a point of a band are in range. -/
theorem bandCoord_bounds (i : Fin g ⊕ Fin m) (p : I × I) :
    (bandCoord g m i p).1 ∈ Icc (1 / 4 : ℝ) 1 := by
  have h0 := p.1.2.1
  have h1 := p.1.2.2
  rcases i with j | k
  · have ha : |2 * (p.1 : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    constructor <;> simp only [bandCoord, bandRadius] <;>
      linarith [abs_nonneg (2 * (p.1 : ℝ) - 1)]
  · obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
    obtain ⟨hc, hc'⟩ := chordHalf_bounds hρ.le (columnParam m k p - holeCentre m k)
    constructor <;> simp only [bandCoord, columnRadius] <;> nlinarith

/-- A point of the band of a letter is off the ends of its side. -/
theorem bandProportion_bounds (p : I × I) : bandProportion p ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have := p.2.2.1
  have := p.2.2.2
  constructor <;> unfold bandProportion <;> linarith

/-- A point of a column lies within a radius of the centre of its hole. -/
theorem columnParam_bounds (k : Fin m) (p : I × I) :
    |columnParam m k p - holeCentre m k| ≤ holeRadius m := by
  obtain ⟨hρ, -⟩ := holeRadius_bounds m
  rw [columnParam, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
  exact mul_le_of_le_one_right hρ.le
    (abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

/-- A point of a column is below its hole. -/
theorem columnRadius_le (k : Fin m) (p : I × I) :
    columnRadius m k p ≤
      1 / 2 - chordHalf (holeRadius m) (columnParam m k p - holeCentre m k) := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  obtain ⟨hc, hc'⟩ := chordHalf_bounds hρ.le (columnParam m k p - holeCentre m k)
  have := p.1.2.2
  unfold columnRadius
  nlinarith

/-- A point of a column is strictly inside the polygon. -/
theorem columnRadius_lt_one (k : Fin m) (p : I × I) : columnRadius m k p < 1 := by
  have h1 := columnRadius_le k p
  have h2 := (chordHalf_bounds (holeRadius_bounds m).1.le
    (columnParam m k p - holeCentre m k)).1
  linarith

/-- A parameter between `0` and `1/4` of a column or of the disc of a hole, as a point of a
side. -/
theorem exists_side_of_small (hg : 0 < g) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) :
    t ∈ Ioo (0 : ℝ) 1 ∧
      t = 2 * (((⟨0, hg⟩ : Fin g) : ℕ) : ℝ) + ((0 : Fin 2) : ℕ) + t :=
  ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, by simp⟩

/-- A point of a column as a point of a side. -/
theorem columnParam_mem (k : Fin m) (p : I × I) :
    columnParam m k p ∈ Ioo (0 : ℝ) (1 / 4) := by
  obtain ⟨h1, h2⟩ := holeCentre_bounds k
  have h3 := abs_le.1 (columnParam_bounds k p)
  have := (holeRadius_bounds m).1
  constructor <;> linarith

/-- The side of a letter is read off the first coordinate. -/
theorem eq_of_radius_eq {s s' : I} (h : |2 * (s : ℝ) - 1| = |2 * (s' : ℝ) - 1|)
    (ha : sideOf s = sideOf s' ∨ |2 * (s : ℝ) - 1| = 0) : s = s' := by
  refine Subtype.ext ?_
  rcases ha with ha | ha
  · unfold sideOf at ha
    rcases abs_eq_abs.1 h with e | e
    · linarith
    · split_ifs at ha with h1 h2 h2
      · linarith
      · exact absurd ha (by decide)
      · exact absurd ha (by decide)
      · push Not at h1 h2
        linarith
  · rw [ha] at h
    have h1 := abs_eq_zero.1 ha
    have h2 := abs_eq_zero.1 h.symm
    linarith

variable {B : Type*} [TopologicalSpace B] {f : closedBall (0 : ℂ) 1 → B}

/-- The core in the surface. -/
def core (f : closedBall (0 : ℂ) 1 → B) (g m : ℕ) : Set B :=
  (fun p : ℝ × ℝ => f (point g p.1 p.2)) '' coreParams g m

/-- A band in the surface, as a function. -/
def bandFun (f : closedBall (0 : ℂ) 1 → B) (g m : ℕ) (i : Fin g ⊕ Fin m) (p : I × I) : B :=
  f (point g (bandCoord g m i p).1 (bandCoord g m i p).2)

section Fibres

variable (hg : 0 < g) (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)

include hg hfib

omit [TopologicalSpace B] in
/-- A point inside the polygon is alone in its class. -/
theorem eq_of_apply_eq_of_norm_lt {z w : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1)
    (h : f z = f w) : z = w := by
  have hrim : ∀ {a b}, Surface.CrosscapRel g a b → ‖(a : ℂ)‖ = 1 ∧ ‖(b : ℂ)‖ = 1 :=
    fun ⟨_, _, _, ha, hb⟩ => ⟨by rw [ha, Circle.norm_coe], by rw [hb, Circle.norm_coe]⟩
  rcases (eqvGen_crosscapRel_iff hg z w).1 ((hfib z w).1 h) with e | ⟨⟨_, e⟩, -⟩ | e | e
  · exact e
  · rw [e] at hz
    exact absurd hz (not_lt.2 (Circle.norm_coe _).ge)
  · exact absurd (hrim e).1 hz.ne
  · exact absurd (hrim e).2 hz.ne

omit [TopologicalSpace B] in
/-- A point of the surface at a point off the vertices has coordinates on a side. -/
theorem exists_side_of_apply_point_eq {r r' t s : ℝ} {j : Fin g} {a : Fin 2}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) (2 * g))
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : f (point g r t) = f (point g r' (2 * (j : ℕ) + (a : ℕ) + s))) :
    r = r' ∧ ∃ b : Fin 2, t = 2 * (j : ℕ) + (b : ℕ) + s ∧ (b = a ∨ r = 1) := by
  rcases exists_int_or_side ht with ⟨n, hn⟩ | ⟨i, b, u, hu, rfl⟩
  · obtain ⟨n', hn'⟩ := exists_int_of_apply_point_eq hg hfib hr' hr hn h.symm
    have h1 : ((n' - 2 * (j : ℕ) - (a : ℕ) : ℤ) : ℝ) = s := by
      push_cast
      linarith
    have h2 : (0 : ℤ) < n' - 2 * (j : ℕ) - (a : ℕ) ∧ n' - 2 * (j : ℕ) - (a : ℕ) < 1 :=
      ⟨Int.cast_lt.1 (show ((0 : ℤ) : ℝ) < _ by rw [h1]; simpa using hs.1),
        Int.cast_lt.1 (show _ < ((1 : ℤ) : ℝ) by rw [h1]; simpa using hs.2)⟩
    omega
  · obtain ⟨rfl, rfl, h1, h2⟩ := (apply_point_side_eq_iff hg hfib hr hr' hu hs).1 h
    exact ⟨h1, b, rfl, h2⟩

omit [TopologicalSpace B] in
/-- A point with the image of a point inside the polygon at a small parameter is that point. -/
theorem eq_of_apply_point_eq_small {r r' t t' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hr' : r' ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) (2 * g))
    (ht' : t' ∈ Ioo (0 : ℝ) (1 / 4)) (h : f (point g r t) = f (point g r' t')) :
    r = r' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := exists_side_of_small hg ht'
  rw [h2] at h
  obtain ⟨rfl, b, hb, hb'⟩ := exists_side_of_apply_point_eq hg hfib hr
    ⟨hr'.1, hr'.2.le⟩ ht h1 h
  obtain rfl := hb'.resolve_right hr'.2.ne
  exact ⟨rfl, hb.trans h2.symm⟩

omit [TopologicalSpace B] in
/-- **Two points of bands coincide only if they are one point of one band.** -/
theorem bandFun_eq_iff {i i' : Fin g ⊕ Fin m} {p p' : I × I} :
    bandFun f g m i p = bandFun f g m i' p' ↔ i = i' ∧ p = p' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hmem : ∀ (i : Fin g ⊕ Fin m) (p : I × I), (bandCoord g m i p).1 ∈ Ioc (0 : ℝ) 1 :=
    fun i p => ⟨by linarith [(bandCoord_bounds i p).1], (bandCoord_bounds i p).2⟩
  have hprop : ∀ p : I × I, bandProportion p ∈ Ioo (0 : ℝ) 1 := fun p =>
    ⟨by linarith [(bandProportion_bounds p).1], by linarith [(bandProportion_bounds p).2]⟩
  have hcol : ∀ (k : Fin m) (p : I × I) (j : Fin g) (q : I × I),
      f (point g (bandRadius q)
        (2 * ((j.rev : ℕ) : ℝ) + (sideOf q.1 : ℕ) + bandProportion q)) ≠
        f (point g (columnRadius m k p) (columnParam m k p)) := by
    intro k p j q e
    obtain ⟨h1, h2⟩ := exists_side_of_small hg (columnParam_mem k p)
    rw [h2] at e
    obtain ⟨-, e', -⟩ := (apply_point_side_eq_iff hg hfib (hmem (Sum.inl j) q)
      (hmem (Sum.inr k) p) (hprop q) h1).1 e
    linarith [(bandProportion_bounds q).1, (columnParam_mem k p).2]
  rcases i with j | k <;> rcases i' with j' | k'
  · obtain ⟨h1, h2, h3, h4⟩ := (apply_point_side_eq_iff hg hfib (hmem (Sum.inl j) p)
      (hmem (Sum.inl j') p') (hprop p) (hprop p')).1 h
    obtain rfl := Fin.rev_injective h1
    refine ⟨rfl, Prod.ext (eq_of_radius_eq ?_ ?_) (Subtype.ext ?_)⟩
    · simp only [bandCoord, bandRadius] at h3
      linarith
    · refine h4.imp id fun h4 => ?_
      simp only [bandCoord, bandRadius] at h4
      linarith
    · simp only [bandProportion] at h2
      linarith
  · exact absurd h (hcol k' p' j p)
  · exact absurd h.symm (hcol k p j' p')
  · have hp := columnParam_mem k p
    obtain ⟨h1, h2⟩ := eq_of_apply_point_eq_small hg hfib (hmem (Sum.inr k) p)
      (show columnRadius m k' p' ∈ Ioo (0 : ℝ) 1 from
        ⟨(hmem (Sum.inr k') p').1, columnRadius_lt_one k' p'⟩)
      ⟨hp.1.le, by
        have : (1 : ℝ) ≤ g := by exact_mod_cast hg
        show columnParam m k p ≤ _
        linarith [hp.2]⟩ (columnParam_mem k' p') h
    simp only [bandCoord] at h1 h2
    obtain rfl : k = k' := by
      by_contra hne
      have h3 := holeCentre_separated hne
      have h4 := abs_le.1 (columnParam_bounds k p)
      have h5 := abs_le.1 (columnParam_bounds k' p')
      have := (holeRadius_bounds m).1
      rcases abs_cases (holeCentre m k - holeCentre m k') with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
    refine ⟨rfl, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · rw [columnRadius, columnRadius, h2] at h1
      obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
      have hne : (1 / 4 : ℝ) - chordHalf (holeRadius m) (columnParam m k p' - holeCentre m k) ≠
          0 := by
        linarith [(chordHalf_bounds hρ.le (columnParam m k p' - holeCentre m k)).2]
      exact mul_left_cancel₀ hne (add_left_cancel h1)
    · simp only [columnParam] at h2
      have := mul_left_cancel₀ (holeRadius_bounds m).1.ne' (add_left_cancel h2)
      linarith

omit [TopologicalSpace B] in
/-- **A band meets the core exactly in its two end sides.** -/
theorem bandFun_mem_core_iff (i : Fin g ⊕ Fin m) (p : I × I) :
    bandFun f g m i p ∈ core f g m ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hρ := holeRadius_bounds m
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hb := bandCoord_bounds (g := g) i p
  have hmem : (bandCoord g m i p).1 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hb.1], hb.2⟩
  constructor
  · rintro ⟨⟨r, t⟩, ⟨⟨hr, ht⟩, ⟨v, hv⟩, hk⟩, e⟩
    simp only at hr ht hv hk e
    have hr' : r ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    rcases i with j | k
    · have hprop := bandProportion_bounds p
      obtain ⟨-, b, rfl, -⟩ := exists_side_of_apply_point_eq hg hfib hr' hmem ht
        ⟨by linarith [hprop.1], by linarith [hprop.2]⟩ e
      have hvle := abs_le.1 hv
      rcases le_or_gt (v : ℕ) (2 * (j.rev : ℕ) + (b : ℕ)) with hle | hlt
      · have h1 : ((v : ℕ) : ℝ) ≤ 2 * ((j.rev : ℕ) : ℝ) + (b : ℕ) := by exact_mod_cast hle
        refine Or.inl (Subtype.ext ?_)
        simp only [bandProportion] at hvle
        show (p.2 : ℝ) = 0
        linarith [p.2.2.1]
      · have h1 : 2 * ((j.rev : ℕ) : ℝ) + (b : ℕ) + 1 ≤ ((v : ℕ) : ℝ) := by
          exact_mod_cast hlt
        refine Or.inr (Subtype.ext ?_)
        simp only [bandProportion] at hvle
        show (p.2 : ℝ) = 1
        linarith [p.2.2.2]
    · obtain ⟨h1, h2⟩ := eq_of_apply_point_eq_small hg hfib hr'
        ⟨hmem.1, columnRadius_lt_one k p⟩ ht (columnParam_mem k p) e
      have hle := columnRadius_le k p
      rcases hk k with h3 | h3
      · have h4 := le_antisymm (columnParam_bounds k p) (h2 ▸ h3)
        rw [columnParam, add_sub_cancel_left, abs_mul, abs_of_pos hρ.1] at h4
        have h5 : |2 * (p.2 : ℝ) - 1| = 1 :=
          mul_left_cancel₀ hρ.1.ne' (h4.trans (mul_one _).symm)
        rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h5 with h6 | h6
        · exact Or.inr (Subtype.ext (show (p.2 : ℝ) = 1 by linarith))
        · exact Or.inl (Subtype.ext (show (p.2 : ℝ) = 0 by linarith))
      · change r = columnRadius m k p at h1
        rw [h2, h1] at h3
        have h4 : chordHalf (holeRadius m) (columnParam m k p - holeCentre m k) = 0 := by
          linarith [(chordHalf_bounds hρ.1.le (columnParam m k p - holeCentre m k)).1]
        rw [chordHalf_eq_zero_iff hρ.1.le, columnParam, add_sub_cancel_left, abs_mul,
          abs_of_pos hρ.1] at h4
        have h5 : 1 ≤ |2 * (p.2 : ℝ) - 1| := le_of_mul_le_mul_left (by linarith) hρ.1
        rcases le_abs.1 h5 with h6 | h6
        · exact Or.inr (Subtype.ext (show (p.2 : ℝ) = 1 by linarith [p.2.2.2]))
        · exact Or.inl (Subtype.ext (show (p.2 : ℝ) = 0 by linarith [p.2.2.1]))
  · intro hp
    refine ⟨bandCoord g m i p, ⟨⟨hb, ?_⟩, ?_, ?_⟩, rfl⟩
    · rcases i with j | k
      · have hj : ((j.rev : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.rev.isLt
        have ha : ((sideOf p.1 : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast Nat.le_of_lt_succ (sideOf p.1).isLt
        have := bandProportion_bounds p
        simp only [bandCoord]
        constructor <;> linarith [this.1, this.2, (Nat.cast_nonneg (sideOf p.1 : ℕ) :
          (0 : ℝ) ≤ _), (Nat.cast_nonneg (j.rev : ℕ) : (0 : ℝ) ≤ _)]
      · have := columnParam_mem k p
        simp only [bandCoord]
        constructor <;> linarith [this.1, this.2]
    · rcases i with j | k
      · have hlt : 2 * (j.rev : ℕ) + (sideOf p.1 : ℕ) + 1 < 2 * g + 1 := by
          have := j.rev.isLt
          have := (sideOf p.1).isLt
          omega
        rcases hp with hp | hp
        · refine ⟨⟨2 * (j.rev : ℕ) + (sideOf p.1 : ℕ), by omega⟩, ?_⟩
          simp [bandCoord, bandProportion, hp]
        · refine ⟨⟨2 * (j.rev : ℕ) + (sideOf p.1 : ℕ) + 1, hlt⟩, ?_⟩
          rw [abs_le]
          simp only [bandCoord, bandProportion, hp, Icc.coe_one]
          push_cast
          constructor <;> linarith
      · have := columnParam_mem k p
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [bandCoord, Nat.cast_zero, sub_zero, abs_of_pos this.1]
        linarith [this.2]
    · intro l
      left
      obtain ⟨hu, hu'⟩ := holeCentre_bounds l
      rcases i with j | k
      · have := bandProportion_bounds p
        simp only [bandCoord]
        refine le_trans ?_ (le_abs_self _)
        linarith [hρ.1, this.1, (Nat.cast_nonneg (sideOf p.1 : ℕ) : (0 : ℝ) ≤ _),
          (Nat.cast_nonneg (j.rev : ℕ) : (0 : ℝ) ≤ _)]
      · have hend : |columnParam m k p - holeCentre m k| = holeRadius m := by
          rw [columnParam, add_sub_cancel_left, abs_mul, abs_of_pos hρ.1]
          rcases hp with hp | hp <;> norm_num [hp]
        simp only [bandCoord]
        rcases eq_or_ne k l with rfl | hne
        · exact hend.ge
        · have h1 := holeCentre_separated hne
          have h2 := abs_sub_le (holeCentre m k) (columnParam m k p) (holeCentre m l)
          rw [abs_sub_comm (holeCentre m k) (columnParam m k p)] at h2
          linarith

end Fibres

end NormalSurfaces.SeifertClass.Crosscap
