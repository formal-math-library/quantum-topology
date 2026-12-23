/-
The half-plane with two marked points on its boundary, triangulated by one ideal triangle.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Surface.IdealTriangulation.Vertex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The marked half-plane as an ideal triangle

The closed half-plane without the two marked boundary points `(0, 0)` and `(0, 1)` is an ideal
triangle: its vertices are the two marked points and the point at infinity, and its sides are
the segment of the boundary line between the marked points and the two rays of the boundary
line.  This file gives the homeomorphism explicitly and reads the U-turn, the arc joining the two
marked points, in the triangle.

A point of the triangle with barycentric coordinates `(x₀, x₁, x₂)` goes to the point
`(u, (w + 1) / 2)` of the half-plane, where `w = (x₁ - x₀) / (x₀ + x₁) ^ 2` and
`u = 2 x₂ min(x₀, x₁) / (x₀ + x₁) ^ 3`.  In terms of `s = 1 / (x₀ + x₁)`, which is at least
`1` and at least `|w|`, one has `u = (s - 1) (s - |w|)`; so `s` is recovered from `(u, w)` as the
larger root of a quadratic equation, and then `x₀ = (s - w) / (2 s ^ 2)`,
`x₁ = (s + w) / (2 s ^ 2)` and `x₂ = (s - 1) / s`.

## Main definitions and statements

* `Skein.MarkedHalfPlane.opens`: the complement of the two marked points, as an open subset.
* `Skein.MarkedHalfPlane.triangleHomeomorph`: the homeomorphism from the ideal triangle.
* `Skein.MarkedHalfPlane.triangulation`: the ideal triangulation of `opens` by one triangle.
* `Skein.MarkedHalfPlane.uTurnOpens`: the U-turn as a tangle with ends over the complement of
  `opens`.
* `Skein.MarkedHalfPlane.lift`: the U-turn read in the triangle; `lift_pos`, `injOn_lift`,
  `tendsto_lift_zero`, `tendsto_lift_one`, `verticalBand_uTurn_fst`: it runs through the interior
  of the triangle from the vertex `0` to the vertex `1`, under the band of the U-turn.
* `Skein.MarkedHalfPlane.not_tendsto_two_of_band`: no band of the thickened half-plane lies over
  an arc of the triangle which arrives at, or leaves, the vertex at infinity.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace MarkedHalfPlane

/-- The sum `s ≥ 1` of the two inverted coordinates, as a function of the coordinates `(u, w)`
of a point of the half-plane: the larger root of `(s - 1) * (s - |w|) = u`. -/
def invSum (u w : ℝ) : ℝ :=
  (1 + |w| + Real.sqrt ((1 - |w|) ^ 2 + 4 * u)) / 2

/-- The defining equation of `invSum`. -/
theorem invSum_root {u : ℝ} (hu : 0 ≤ u) (w : ℝ) :
    (invSum u w - 1) * (invSum u w - |w|) = u := by
  have h0 : 0 ≤ (1 - |w|) ^ 2 + 4 * u := by positivity
  have h1 := Real.sq_sqrt h0
  unfold invSum
  nlinarith

/-- `invSum u w` is at least `1`. -/
theorem one_le_invSum {u : ℝ} (hu : 0 ≤ u) (w : ℝ) : 1 ≤ invSum u w := by
  have h0 : 0 ≤ (1 - |w|) ^ 2 + 4 * u := by positivity
  have h1 : abs (1 - |w|) ≤ Real.sqrt ((1 - |w|) ^ 2 + 4 * u) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 := le_abs_self (1 - |w|)
  unfold invSum
  linarith

/-- `invSum u w` is at least `|w|`. -/
theorem abs_le_invSum {u : ℝ} (hu : 0 ≤ u) (w : ℝ) : |w| ≤ invSum u w := by
  have h0 : 0 ≤ (1 - |w|) ^ 2 + 4 * u := by positivity
  have h1 : abs (1 - |w|) ≤ Real.sqrt ((1 - |w|) ^ 2 + 4 * u) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 := neg_abs_le (1 - |w|)
  unfold invSum
  linarith

/-- `invSum u w` is the only solution `s ≥ 1`, `s ≥ |w|` of `(s - 1) * (s - |w|) = u`. -/
theorem invSum_eq {u w s : ℝ} (h1 : 1 ≤ s) (hw : |w| ≤ s) (h : (s - 1) * (s - |w|) = u) :
    invSum u w = s := by
  have h2 : (1 - |w|) ^ 2 + 4 * u = (2 * s - 1 - |w|) ^ 2 := by
    rw [← h]
    ring
  unfold invSum
  rw [h2, Real.sqrt_sq (by linarith)]
  ring

/-- For a positive first coordinate, `invSum u w` is larger than `1`. -/
theorem one_lt_invSum {u : ℝ} (hu : 0 < u) (w : ℝ) : 1 < invSum u w := by
  rcases (one_le_invSum hu.le w).lt_or_eq with h | h
  · exact h
  · have := invSum_root hu.le w
    rw [← h] at this
    simp at this
    exact absurd this hu.ne

/-- `invSum` is continuous. -/
theorem continuous_invSum : Continuous fun p : ℝ × ℝ => invSum p.1 p.2 := by
  unfold invSum
  fun_prop

/-- The first coordinate in the half-plane of a point of the triangle. -/
def toU (x : Fin 3 → ℝ) : ℝ :=
  2 * x 2 * min (x 0) (x 1) / (x 0 + x 1) ^ 3

/-- The second coordinate in the half-plane of a point of the triangle. -/
def toW (x : Fin 3 → ℝ) : ℝ :=
  (x 1 - x 0) / (x 0 + x 1) ^ 2

/-- The barycentric coordinates of the point of the triangle over the point `(u, w)` of the
half-plane. -/
def ofUW (u w : ℝ) : Fin 3 → ℝ :=
  ![(invSum u w - w) / (2 * invSum u w ^ 2), (invSum u w + w) / (2 * invSum u w ^ 2),
    (invSum u w - 1) / invSum u w]

open Surface

/-- On the ideal triangle the sum of the first two coordinates is positive. -/
theorem add_pos_of_mem {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) : 0 < x 0 + x 1 := by
  have h1 := idealTriangle_sum_three hx
  have h2 := idealTriangle_lt_one hx 2
  linarith

/-- The first coordinate in the half-plane is non-negative. -/
theorem toU_nonneg {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) : 0 ≤ toU x := by
  have h0 := idealTriangle_nonneg hx 0
  have h1 := idealTriangle_nonneg hx 1
  have h2 := idealTriangle_nonneg hx 2
  have hd := add_pos_of_mem hx
  unfold toU
  have : 0 ≤ min (x 0) (x 1) := le_min h0 h1
  positivity

/-- The sum of the inverted coordinates of a point of the triangle. -/
theorem invSum_toU_toW {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    invSum (toU x) (toW x) = 1 / (x 0 + x 1) := by
  have h0 := idealTriangle_nonneg hx 0
  have h1 := idealTriangle_nonneg hx 1
  have h2 := idealTriangle_nonneg hx 2
  have hs := idealTriangle_sum_three hx
  have hd := add_pos_of_mem hx
  have habs : |toW x| = |x 1 - x 0| / (x 0 + x 1) ^ 2 := by
    unfold toW
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (x 0 + x 1) ^ 2)]
  have hmin : min (x 0) (x 1) = (x 0 + x 1 - |x 1 - x 0|) / 2 := by
    rcases le_total (x 0) (x 1) with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]
      ring
  have hle : |x 1 - x 0| ≤ x 0 + x 1 := by
    rw [abs_le]
    constructor <;> linarith
  apply invSum_eq
  · rw [le_div_iff₀ hd]
    linarith
  · rw [habs, div_le_div_iff₀ (by positivity) hd]
    nlinarith
  · rw [habs]
    unfold toU
    have e1 : x 2 = 1 - (x 0 + x 1) := by linarith
    rw [hmin, e1]
    field_simp

/-- The point of the triangle over the image of a point of the triangle is that point. -/
theorem ofUW_toU_toW {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) : ofUW (toU x) (toW x) = x := by
  have hs := idealTriangle_sum_three hx
  have hd := add_pos_of_mem hx
  have hI := invSum_toU_toW hx
  funext i
  fin_cases i
  · change (invSum (toU x) (toW x) - toW x) / (2 * invSum (toU x) (toW x) ^ 2) = x 0
    rw [hI]
    unfold toW
    field_simp
    ring
  · change (invSum (toU x) (toW x) + toW x) / (2 * invSum (toU x) (toW x) ^ 2) = x 1
    rw [hI]
    unfold toW
    field_simp
    ring
  · change (invSum (toU x) (toW x) - 1) / invSum (toU x) (toW x) = x 2
    rw [hI]
    field_simp
    linarith

/-- The first two barycentric coordinates of the point over `(u, w)` add up to the inverse of
`invSum u w`. -/
theorem ofUW_zero_add_one {u : ℝ} (hu : 0 ≤ u) (w : ℝ) :
    ofUW u w 0 + ofUW u w 1 = 1 / invSum u w := by
  have h1 := one_le_invSum hu w
  have hpos : 0 < invSum u w := by linarith
  change (invSum u w - w) / (2 * invSum u w ^ 2) + (invSum u w + w) / (2 * invSum u w ^ 2) = _
  field_simp
  ring

/-- The difference of the first two barycentric coordinates of the point over `(u, w)`. -/
theorem ofUW_one_sub_zero {u : ℝ} (hu : 0 ≤ u) (w : ℝ) :
    ofUW u w 1 - ofUW u w 0 = w / invSum u w ^ 2 := by
  have h1 := one_le_invSum hu w
  have hpos : 0 < invSum u w := by linarith
  change (invSum u w + w) / (2 * invSum u w ^ 2) - (invSum u w - w) / (2 * invSum u w ^ 2) = _
  field_simp
  ring

/-- The smaller of the first two barycentric coordinates of the point over `(u, w)`. -/
theorem min_ofUW {u : ℝ} (hu : 0 ≤ u) (w : ℝ) :
    min (ofUW u w 0) (ofUW u w 1) = (invSum u w - |w|) / (2 * invSum u w ^ 2) := by
  have h1 := one_le_invSum hu w
  have hpos : 0 < invSum u w := by linarith
  change min ((invSum u w - w) / (2 * invSum u w ^ 2))
    ((invSum u w + w) / (2 * invSum u w ^ 2)) = _
  rw [min_div_div_right (by positivity : (0 : ℝ) ≤ 2 * invSum u w ^ 2)]
  congr 1
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]
    ring

/-- The second coordinate of the image of the point over `(u, w)` is `w`. -/
theorem toW_ofUW {u : ℝ} (hu : 0 ≤ u) (w : ℝ) : toW (ofUW u w) = w := by
  have h1 := one_le_invSum hu w
  have hpos : 0 < invSum u w := by linarith
  unfold toW
  rw [ofUW_one_sub_zero hu, ofUW_zero_add_one hu]
  field_simp

/-- The first coordinate of the image of the point over `(u, w)` is `u`. -/
theorem toU_ofUW {u : ℝ} (hu : 0 ≤ u) (w : ℝ) : toU (ofUW u w) = u := by
  have h1 := one_le_invSum hu w
  have hroot := invSum_root hu w
  have hpos : 0 < invSum u w := by linarith
  have h2 : ofUW u w 2 = (invSum u w - 1) / invSum u w := rfl
  unfold toU
  rw [min_ofUW hu, ofUW_zero_add_one hu, h2]
  have h3 : 2 * ((invSum u w - 1) / invSum u w) * ((invSum u w - |w|) / (2 * invSum u w ^ 2)) /
      (1 / invSum u w) ^ 3 = (invSum u w - 1) * (invSum u w - |w|) := by
    field_simp
  rw [h3, hroot]

/-- At the two marked points the sum of the inverted coordinates is `1`. -/
theorem invSum_zero_of_abs_eq_one {w : ℝ} (hw : |w| = 1) : invSum 0 w = 1 :=
  invSum_eq le_rfl hw.le (by rw [hw]; ring)

/-- The point over a point `(u, w)` of the half-plane other than `(0, -1)` and `(0, 1)` lies in
the ideal triangle. -/
theorem ofUW_mem {u w : ℝ} (hu : 0 ≤ u) (h : ¬ (u = 0 ∧ (w = -1 ∨ w = 1))) :
    ofUW u w ∈ idealTriangle := by
  have h1 := one_le_invSum hu w
  have hw := abs_le_invSum hu w
  have hroot := invSum_root hu w
  have hpos : 0 < invSum u w := by linarith
  have hsum := ofUW_zero_add_one hu w
  have h2 : ofUW u w 2 = (invSum u w - 1) / invSum u w := rfl
  have hn0 : 0 ≤ ofUW u w 0 := by
    change 0 ≤ (invSum u w - w) / (2 * invSum u w ^ 2)
    have := le_abs_self w
    exact div_nonneg (by linarith) (by positivity)
  have hn1 : 0 ≤ ofUW u w 1 := by
    change 0 ≤ (invSum u w + w) / (2 * invSum u w ^ 2)
    have := neg_abs_le w
    exact div_nonneg (by linarith) (by positivity)
  have hn2 : 0 ≤ ofUW u w 2 := by
    rw [h2]
    exact div_nonneg (by linarith) hpos.le
  have hs : ofUW u w 0 + ofUW u w 1 + ofUW u w 2 = 1 := by
    rw [hsum, h2]
    field_simp
    ring
  have hone : invSum u w = 1 → u = 0 := by
    intro h3
    rw [h3] at hroot
    linarith
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, hs, fun i hi => ?_⟩
  · fin_cases i
    · exact hn0
    · exact hn1
    · exact hn2
  · fin_cases i
    · have e2 : ofUW u w 2 = 0 := by
        have : ofUW u w (0 : Fin 3) = 1 := hi
        linarith
      have e1 : ofUW u w 1 = 0 := by
        have : ofUW u w (0 : Fin 3) = 1 := hi
        linarith
      have hs1 : invSum u w = 1 := by
        rw [h2, div_eq_zero_iff] at e2
        rcases e2 with e2 | e2
        · linarith
        · exact absurd e2 hpos.ne'
      have hw1 : w = -1 := by
        have e3 : (invSum u w + w) / (2 * invSum u w ^ 2) = 0 := e1
        rw [hs1] at e3
        norm_num at e3
        linarith
      exact h ⟨hone hs1, Or.inl hw1⟩
    · have e2 : ofUW u w 2 = 0 := by
        have : ofUW u w (1 : Fin 3) = 1 := hi
        linarith
      have e0 : ofUW u w 0 = 0 := by
        have : ofUW u w (1 : Fin 3) = 1 := hi
        linarith
      have hs1 : invSum u w = 1 := by
        rw [h2, div_eq_zero_iff] at e2
        rcases e2 with e2 | e2
        · linarith
        · exact absurd e2 hpos.ne'
      have hw1 : w = 1 := by
        have e3 : (invSum u w - w) / (2 * invSum u w ^ 2) = 0 := e0
        rw [hs1] at e3
        norm_num at e3
        linarith
      exact h ⟨hone hs1, Or.inr hw1⟩
    · have e2 : (invSum u w - 1) / invSum u w = 1 := hi
      rw [div_eq_one_iff_eq hpos.ne'] at e2
      linarith

/-- The image of a point of the ideal triangle is neither `(0, -1)` nor `(0, 1)`. -/
theorem toU_toW_ne {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    ¬ (toU x = 0 ∧ (toW x = -1 ∨ toW x = 1)) := by
  rintro ⟨hu, hw⟩
  have h := ofUW_toU_toW hx
  rw [hu] at h
  rcases hw with hw | hw
  · rw [hw] at h
    have e : ofUW 0 (-1) 0 = 1 := by
      change (invSum 0 (-1) - -1) / (2 * invSum 0 (-1) ^ 2) = 1
      rw [invSum_zero_of_abs_eq_one (by simp)]
      norm_num
    rw [h] at e
    exact (idealTriangle_lt_one hx 0).ne e
  · rw [hw] at h
    have e : ofUW 0 1 1 = 1 := by
      change (invSum 0 1 + 1) / (2 * invSum 0 1 ^ 2) = 1
      rw [invSum_zero_of_abs_eq_one (by simp)]
      norm_num
    rw [h] at e
    exact (idealTriangle_lt_one hx 1).ne e

/-! ### The half-plane with two marked points -/

/-- The complement of the two marked points `(0, 0)` and `(0, 1)` in the closed half-plane. -/
def opens : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨marksᶜ, by
    have hc : ∀ i : Fin 2, Continuous fun y : EuclideanHalfSpace 2 => y.val i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact (((isClosed_eq (hc 0) continuous_const).inter
      ((isClosed_eq (hc 1) continuous_const).union
        (isClosed_eq (hc 1) continuous_const)))).isOpen_compl⟩

/-- The complement of `opens` consists of the two marked points. -/
theorem compl_opens : ((opens : Set (EuclideanHalfSpace 2))ᶜ) = marks :=
  compl_compl _

/-- A point of the half-plane lies in `opens` exactly when it is neither `(0, 0)` nor
`(0, 1)`. -/
theorem mem_opens_iff (y : EuclideanHalfSpace 2) :
    y ∈ opens ↔ ¬ (y.val 0 = 0 ∧ (y.val 1 = 0 ∨ y.val 1 = 1)) :=
  Iff.rfl

/-- A point of the half-plane is determined by its two coordinates. -/
theorem halfPlane_ext {y z : EuclideanHalfSpace 2} (h0 : y.val 0 = z.val 0)
    (h1 : y.val 1 = z.val 1) : y = z := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The map from the ideal triangle onto the half-plane without its two marked points: the
vertices `0` and `1` of the triangle go to the marked points `(0, 0)` and `(0, 1)`, and the
vertex `2` goes to infinity. -/
def toPlane (x : idealTriangle) : opens :=
  ⟨⟨!₂[toU (x : Fin 3 → ℝ), (toW (x : Fin 3 → ℝ) + 1) / 2], by simpa using toU_nonneg x.2⟩,
    (mem_opens_iff _).2 (by
      have h := toU_toW_ne x.2
      contrapose! h
      obtain ⟨h0, h1⟩ := h
      refine ⟨by simpa using h0, ?_⟩
      rcases h1 with h1 | h1
      · left
        have : (toW (x : Fin 3 → ℝ) + 1) / 2 = 0 := by simpa using h1
        linarith
      · right
        have : (toW (x : Fin 3 → ℝ) + 1) / 2 = 1 := by simpa using h1
        linarith)⟩

/-- The inverse map, from the half-plane without its two marked points onto the ideal
triangle. -/
def ofPlane (y : opens) : idealTriangle :=
  ⟨ofUW (y.1.val 0) (2 * y.1.val 1 - 1), ofUW_mem y.1.2 (by
    have h := (mem_opens_iff _).1 y.2
    contrapose! h
    obtain ⟨h0, h1⟩ := h
    refine ⟨h0, ?_⟩
    rcases h1 with h1 | h1
    · left
      linarith
    · right
      linarith)⟩

/-- The first coordinate of the image of a point of the triangle. -/
theorem toPlane_val_zero (x : idealTriangle) : (toPlane x).1.val 0 = toU (x : Fin 3 → ℝ) := rfl

/-- The second coordinate of the image of a point of the triangle. -/
theorem toPlane_val_one (x : idealTriangle) :
    (toPlane x).1.val 1 = (toW (x : Fin 3 → ℝ) + 1) / 2 := rfl

/-- The barycentric coordinates of the point of the triangle over a point of the half-plane. -/
theorem ofPlane_coe (y : opens) :
    (ofPlane y : Fin 3 → ℝ) = ofUW (y.1.val 0) (2 * y.1.val 1 - 1) := rfl

/-- The map from the triangle to the half-plane is continuous. -/
theorem continuous_toPlane : Continuous toPlane := by
  have hc : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hd : ∀ x : idealTriangle, (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 ≠ 0 := fun x =>
    (add_pos_of_mem x.2).ne'
  have hu : Continuous fun x : idealTriangle => toU (x : Fin 3 → ℝ) := by
    unfold toU
    exact (((continuous_const.mul (hc 2)).mul ((hc 0).min (hc 1))).div
      (((hc 0).add (hc 1)).pow 3) fun x => pow_ne_zero 3 (hd x))
  have hw : Continuous fun x : idealTriangle => (toW (x : Fin 3 → ℝ) + 1) / 2 := by
    unfold toW
    exact ((((hc 1).sub (hc 0)).div (((hc 0).add (hc 1)).pow 2)
      fun x => pow_ne_zero 2 (hd x)).add continuous_const).div_const 2
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have h : Continuous fun x : idealTriangle =>
      (![toU (x : Fin 3 → ℝ), (toW (x : Fin 3 → ℝ) + 1) / 2] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hu
    · exact hw
  exact (PiLp.continuous_toLp 2 _).comp h

/-- The map from the half-plane to the triangle is continuous. -/
theorem continuous_ofPlane : Continuous ofPlane := by
  have hc : ∀ i : Fin 2, Continuous fun y : opens => y.1.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hw : Continuous fun y : opens => 2 * y.1.val 1 - 1 :=
    (continuous_const.mul (hc 1)).sub continuous_const
  have hs : Continuous fun y : opens => invSum (y.1.val 0) (2 * y.1.val 1 - 1) :=
    continuous_invSum.comp ((hc 0).prodMk hw)
  have hpos : ∀ y : opens, invSum (y.1.val 0) (2 * y.1.val 1 - 1) ≠ 0 := fun y =>
    (lt_of_lt_of_le one_pos (one_le_invSum y.1.2 _)).ne'
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact (hs.sub hw).div (continuous_const.mul (hs.pow 2)) fun y =>
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hpos y))
  · exact (hs.add hw).div (continuous_const.mul (hs.pow 2)) fun y =>
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hpos y))
  · exact (hs.sub continuous_const).div hs hpos

/-- The ideal triangle is homeomorphic to the closed half-plane without the two marked points
`(0, 0)` and `(0, 1)`. -/
def triangleHomeomorph : idealTriangle ≃ₜ opens where
  toFun := toPlane
  invFun := ofPlane
  left_inv x := Subtype.ext (by
    rw [ofPlane_coe, toPlane_val_zero, toPlane_val_one]
    have e : 2 * ((toW (x : Fin 3 → ℝ) + 1) / 2) - 1 = toW (x : Fin 3 → ℝ) := by ring
    rw [e]
    exact ofUW_toU_toW x.2)
  right_inv y := Subtype.ext (halfPlane_ext
    (by rw [toPlane_val_zero, ofPlane_coe]; exact toU_ofUW y.1.2 _)
    (by rw [toPlane_val_one, ofPlane_coe, toW_ofUW y.1.2]; ring))
  continuous_toFun := continuous_toPlane
  continuous_invFun := continuous_ofPlane

/-! ### The triangulation by one ideal triangle -/

/-- The closed half-plane with the marked points `(0, 0)` and `(0, 1)`, triangulated by a single
ideal triangle: the vertices `0` and `1` are the two marked points and the vertex `2` is at
infinity; the side `0` is the segment of the boundary line between the marked points, and the
sides `1` and `2` are the two rays of the boundary line. -/
def triangulation : Surface.IdealTriangulation opens Unit (Fin 3) where
  side := fun _ k => k
  finite_faces := inferInstance
  side_surjective e := ⟨(), e, rfl⟩
  side_le_two p q r hpq hqr := Or.inl (Prod.ext rfl hpq)
  toHomeomorph :=
    IdealRealization.homeomorphOfIsQuotientMap (fun p => triangleHomeomorph p.2)
      (triangleHomeomorph.isQuotientMap.comp
        (Topology.IsQuotientMap.of_inverse (f := Sigma.mk ()) continuous_sigmaMk
          (continuous_sigma fun _ => continuous_id) fun _ => rfl))
      (fun p q => by
        constructor
        · intro h
          exact Or.inl (Sigma.ext rfl (heq_of_eq (triangleHomeomorph.injective h)))
        · rintro (rfl | h)
          · rfl
          · exact absurd h (not_sideGlued_of_injective
              (fun a b hab => Prod.ext rfl hab) p q))

/-- The face map of the triangulation of the marked half-plane. -/
theorem triangulation_faceMap (x : idealTriangle) : triangulation.faceMap () x = toPlane x :=
  rfl

/-- The side `k` of the single face is the edge `k`. -/
theorem triangulation_side (k : Fin 3) : triangulation.side () k = k :=
  rfl

/-- No two corners of the single triangle are glued. -/
theorem not_cornerGlued (p q : Unit × Fin 3) : ¬ Surface.CornerGlued triangulation.side p q := by
  rintro ⟨hne, hs⟩
  exact hne (Prod.ext rfl hs)

/-- No chain of glued corners joins two corners of the single triangle. -/
theorem not_transGen_cornerGlued (p q : Unit × Fin 3) :
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p) p q := by
  intro h
  obtain ⟨r, -, hr⟩ := Relation.TransGen.tail'_iff.1 h
  exact not_cornerGlued _ _ hr

/-! ### The arc between the two marked points -/

/-- The vertical band over the U-turn `t ↦ (t (1 - t), t)` is a boundary tangle with ends over
the two marked points, the complement of `opens`. -/
theorem isTangleParam_uTurn_opens {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) :
    IsTangleParam (𝓡∂ 2) ((opens : Set (EuclideanHalfSpace 2))ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) := by
  rw [compl_opens]
  refine (isTangleParam_uTurn hh).mono marks_subset_boundary ?_
  rintro j t (rfl | rfl)
  · exact arch_mem_marks (Or.inl rfl) (Or.inl rfl)
  · exact arch_mem_marks (Or.inr rfl) (Or.inr rfl)

/-- The U-turn as a tangle of the marked half-plane, with the complement of `opens` as its set
of marked points. -/
def uTurnOpens (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) :
    StatedTangle (𝓡∂ 2) ((opens : Set (EuclideanHalfSpace 2))ᶜ) Unit :=
  arcTangle (isTangleParam_uTurn_opens hh) () ()

/-- The points of the U-turn other than its two ends are not marked points. -/
theorem arch_mem_opens {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : arch id t ∈ opens := by
  rw [mem_opens_iff]
  rintro ⟨h0, -⟩
  rw [arch_val_zero] at h0
  have : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
  rw [max_eq_left this.le] at h0
  exact this.ne' h0

/-- The U-turn read in the ideal triangle: the point of the triangle over the point
`(t (1 - t), t)` of the half-plane, for `0 < t < 1`. -/
def lift (t : ℝ) : idealTriangle :=
  if h : t ∈ Set.Ioo (0 : ℝ) 1 then ofPlane ⟨arch id t, arch_mem_opens h⟩
  else ofPlane ⟨arch id (1 / 2), arch_mem_opens (by norm_num)⟩

/-- The face map carries the lifted arc to the U-turn. -/
theorem toPlane_lift {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (toPlane (lift t) : EuclideanHalfSpace 2) = arch id t := by
  unfold lift
  rw [dif_pos ht]
  exact congrArg Subtype.val (triangleHomeomorph.apply_symm_apply ⟨arch id t, arch_mem_opens ht⟩)

/-- The barycentric coordinates of the lifted arc. -/
theorem lift_coe {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (lift t : Fin 3 → ℝ) = ofUW (t * (1 - t)) (2 * t - 1) := by
  unfold lift
  rw [dif_pos ht, ofPlane_coe]
  have h0 : (arch id t).val 0 = t * (1 - t) := by
    rw [arch_val_zero]
    exact max_eq_left (mul_nonneg ht.1.le (by linarith [ht.2]))
  have h1 : (arch id t).val 1 = t := arch_val_one id t
  rw [h0, h1]

/-- The lifted arc runs through the interior of the triangle. -/
theorem lift_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 3) :
    0 < (lift t : Fin 3 → ℝ) i := by
  have hu : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
  have hs := one_lt_invSum hu (2 * t - 1)
  have hpos : 0 < invSum (t * (1 - t)) (2 * t - 1) := by linarith
  rw [lift_coe ht]
  fin_cases i
  · change 0 < (invSum (t * (1 - t)) (2 * t - 1) - (2 * t - 1)) /
      (2 * invSum (t * (1 - t)) (2 * t - 1) ^ 2)
    exact div_pos (by linarith [ht.2]) (by positivity)
  · change 0 < (invSum (t * (1 - t)) (2 * t - 1) + (2 * t - 1)) /
      (2 * invSum (t * (1 - t)) (2 * t - 1) ^ 2)
    exact div_pos (by linarith [ht.1]) (by positivity)
  · change 0 < (invSum (t * (1 - t)) (2 * t - 1) - 1) / invSum (t * (1 - t)) (2 * t - 1)
    exact div_pos (by linarith) hpos

/-- The lifted arc does not cross itself. -/
theorem injOn_lift : Set.InjOn lift (Set.Ioo 0 1) := by
  intro t ht t' ht' h
  have h1 : arch id t = arch id t' := by
    rw [← toPlane_lift ht, ← toPlane_lift ht', h]
  exact injective_arch_id h1

/-- The coordinates of the point over `(max (t (1 - t)) 0, 2 t - 1)` depend continuously on
`t`. -/
theorem continuous_ofUW_arch (i : Fin 3) :
    Continuous fun t : ℝ => ofUW (max (t * (1 - t)) 0) (2 * t - 1) i := by
  have hu : Continuous fun t : ℝ => max (t * (1 - t)) 0 := by fun_prop
  have hw : Continuous fun t : ℝ => 2 * t - 1 := by fun_prop
  have hs : Continuous fun t : ℝ => invSum (max (t * (1 - t)) 0) (2 * t - 1) :=
    continuous_invSum.comp (hu.prodMk hw)
  have hpos : ∀ t : ℝ, invSum (max (t * (1 - t)) 0) (2 * t - 1) ≠ 0 := fun t =>
    (lt_of_lt_of_le one_pos (one_le_invSum (le_max_right _ _) _)).ne'
  fin_cases i
  · exact (hs.sub hw).div (continuous_const.mul (hs.pow 2)) fun t =>
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hpos t))
  · exact (hs.add hw).div (continuous_const.mul (hs.pow 2)) fun t =>
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hpos t))
  · exact (hs.sub continuous_const).div hs hpos

/-- The lifted arc leaves the vertex `0` of the triangle. -/
theorem tendsto_lift_zero :
    Filter.Tendsto (fun t => (lift t : Fin 3 → ℝ) 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 : ofUW (max ((0 : ℝ) * (1 - 0)) 0) (2 * 0 - 1) 0 = 1 := by
    change (invSum (max ((0 : ℝ) * (1 - 0)) 0) (2 * 0 - 1) - (2 * 0 - 1)) /
      (2 * invSum (max ((0 : ℝ) * (1 - 0)) 0) (2 * 0 - 1) ^ 2) = 1
    have e : max ((0 : ℝ) * (1 - 0)) 0 = 0 := by norm_num
    rw [e, invSum_zero_of_abs_eq_one (by norm_num)]
    norm_num
  have h2 := (continuous_ofUW_arch 0).tendsto 0
  rw [h1] at h2
  refine (tendsto_nhdsWithin_of_tendsto_nhds h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [lift_coe ht, max_eq_left (mul_nonneg ht.1.le (by linarith [ht.2]))]

/-- The lifted arc arrives at the vertex `1` of the triangle. -/
theorem tendsto_lift_one :
    Filter.Tendsto (fun t => (lift t : Fin 3 → ℝ) 1) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have h1 : ofUW (max ((1 : ℝ) * (1 - 1)) 0) (2 * 1 - 1) 1 = 1 := by
    change (invSum (max ((1 : ℝ) * (1 - 1)) 0) (2 * 1 - 1) + (2 * 1 - 1)) /
      (2 * invSum (max ((1 : ℝ) * (1 - 1)) 0) (2 * 1 - 1) ^ 2) = 1
    have e : max ((1 : ℝ) * (1 - 1)) 0 = 0 := by norm_num
    rw [e, invSum_zero_of_abs_eq_one (by norm_num)]
    norm_num
  have h2 := (continuous_ofUW_arch 1).tendsto 1
  rw [h1] at h2
  refine (tendsto_nhdsWithin_of_tendsto_nhds h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  rw [lift_coe ht, max_eq_left (mul_nonneg ht.1.le (by linarith [ht.2]))]

/-- The vertical band over the U-turn lies over the image of the lifted arc under the face
map. -/
theorem verticalBand_uTurn_fst (η : ℝ → ℝ) (r : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (s : ℝ) :
    (verticalBand (arch id) η r (t, s)).1 = (triangulation.faceMap () (lift t) :
      EuclideanHalfSpace 2) := by
  rw [triangulation_faceMap, toPlane_lift ht]
  rfl

/-! ### The vertex at infinity -/

/-- The sum of the inverted coordinates at the image of a point of the triangle, in terms of its
barycentric coordinate at the vertex `2`. -/
theorem invSum_toPlane (x : idealTriangle) :
    invSum ((toPlane x).1.val 0) (2 * (toPlane x).1.val 1 - 1) =
      1 / (1 - (x : Fin 3 → ℝ) 2) := by
  rw [toPlane_val_zero, toPlane_val_one]
  have e : 2 * ((toW (x : Fin 3 → ℝ) + 1) / 2) - 1 = toW (x : Fin 3 → ℝ) := by ring
  rw [e, invSum_toU_toW x.2]
  congr 1
  linarith [idealTriangle_sum_three x.2]

/-- The vertex `2` of the triangle is at infinity: along a family of points of the triangle
which tends to the vertex `2`, the images in the half-plane have no limit. -/
theorem not_tendsto_toPlane {l : Filter ℝ} [l.NeBot] {c : ℝ → idealTriangle}
    (hc : Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) 2) l (nhds 1)) (y : EuclideanHalfSpace 2) :
    ¬ Filter.Tendsto (fun t => (toPlane (c t) : EuclideanHalfSpace 2)) l (nhds y) := by
  intro h
  have hv : ∀ i : Fin 2, Continuous fun z : EuclideanHalfSpace 2 => z.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hg : Continuous fun z : EuclideanHalfSpace 2 => invSum (z.val 0) (2 * z.val 1 - 1) :=
    continuous_invSum.comp ((hv 0).prodMk ((continuous_const.mul (hv 1)).sub continuous_const))
  have h1 : Filter.Tendsto (fun t => 1 / (1 - (c t : Fin 3 → ℝ) 2)) l
      (nhds (invSum (y.val 0) (2 * y.val 1 - 1))) :=
    ((hg.tendsto y).comp h).congr fun t => invSum_toPlane (c t)
  have h2 : Filter.Tendsto (fun t => 1 - (c t : Fin 3 → ℝ) 2) l (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  have h3 := h2.mul h1
  have h4 : (fun t => (1 - (c t : Fin 3 → ℝ) 2) * (1 / (1 - (c t : Fin 3 → ℝ) 2))) =
      fun _ => (1 : ℝ) := by
    funext t
    have : 1 - (c t : Fin 3 → ℝ) 2 ≠ 0 := by
      have := idealTriangle_lt_one (c t).2 2
      linarith
    field_simp
  rw [h4, zero_mul] at h3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

/-- No band of the thickened half-plane lies over an arc of the triangle which arrives at, or
leaves, the vertex at infinity: if the rectangle `a` is continuous and lies, for `0 < t < 1`,
over the image of the point `c t` of the triangle, then the coordinate of `c t` at the vertex
`2` tends to `1` neither for `t → 1` nor for `t → 0`. -/
theorem not_tendsto_two_of_band {a : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ} {c : ℝ → idealTriangle}
    (ha : ContinuousOn a bandRect)
    (hac : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (a (t, 0)).1 = (triangulation.faceMap () (c t) : EuclideanHalfSpace 2)) :
    ¬ Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) ∧
      ¬ Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hmem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨⟨ht.1.le, ht.2.le⟩, by norm_num, by norm_num⟩
  have hpair : Continuous fun t : ℝ => ((t, 0) : ℝ × ℝ) := by fun_prop
  constructor
  · intro hc
    have h1 : ((1, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
    have h2 : Filter.Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin (1, 0) bandRect) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hpair.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using hmem t ht
    have h3 : Filter.Tendsto (fun t : ℝ => (a (t, 0)).1) (nhdsWithin 1 (Set.Iio 1))
        (nhds (a (1, 0)).1) :=
      (continuous_fst.tendsto _).comp ((ha _ h1).tendsto.comp h2)
    refine not_tendsto_toPlane hc (a (1, 0)).1 (h3.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using hac t ht
  · intro hc
    have h1 : ((0, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    have h2 : Filter.Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (0, 0) bandRect) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hpair.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hmem t ht
    have h3 : Filter.Tendsto (fun t : ℝ => (a (t, 0)).1) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (a (0, 0)).1) :=
      (continuous_fst.tendsto _).comp ((ha _ h1).tendsto.comp h2)
    refine not_tendsto_toPlane hc (a (0, 0)).1 (h3.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hac t ht

end MarkedHalfPlane

end Skein
