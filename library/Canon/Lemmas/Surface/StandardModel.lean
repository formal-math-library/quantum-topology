/-
The standard closed surface of genus `g` in Euclidean three-space: compactness, connectedness
and local structure.
-/
import Canon.Lemmas.Topology.RegularLevelSet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The standard surface of genus `g`

The set of points `(x, y, z)` of `ℝ³` with
`z² = (1 - x² - y²) · ∏_{i < g} ((x - cᵢ)² + y² - r²)`, `cᵢ = -1 + (2 i + 1) / g`,
`r = 1 / (3 g)`, is the double of the closed unit disc with `g` round holes.  This file proves,
for every `g`, that it is compact and path connected and that each of its points has a
neighbourhood homeomorphic to an open subset of the plane.

Everything is stated for the explicit set `Surface.StandardModel.carrier g`, which unfolds to the
formula above, so that the results apply to any definition given by the same formula.

## Main statements

* `Surface.StandardModel.profile_nonneg_iff`: the right-hand side is non-negative exactly on the
  closed unit disc minus the open holes.
* `Surface.StandardModel.isCompact_carrier`
* `Surface.StandardModel.isPathConnected_carrier`
* `Surface.StandardModel.exists_chart`
-/

open Topology Set Metric

namespace Surface.StandardModel

/-- The factor of the hole `i`: negative inside the open disc of radius `1 / (3 g)` about the
point `(-1 + (2 i + 1) / g, 0)`, zero on its boundary circle and positive outside. -/
noncomputable def hole (g : ℕ) (i : Fin g) (x y : ℝ) : ℝ :=
  (x - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + y ^ 2 - (1 / (3 * (g : ℝ))) ^ 2

/-- The polynomial `(1 - x² - y²) · ∏ᵢ ((x - cᵢ)² + y² - r²)` whose square roots are the two
sheets of the standard surface of genus `g`. -/
noncomputable def profile (g : ℕ) (x y : ℝ) : ℝ :=
  (1 - x ^ 2 - y ^ 2) *
    ∏ i : Fin g, ((x - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + y ^ 2 - (1 / (3 * (g : ℝ))) ^ 2)

/-- The standard surface of genus `g`: the points `q` of `ℝ³` with `q₂² = profile g q₀ q₁`. -/
def carrier (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 ^ 2 = profile g (q 0) (q 1)}

/-- The profile is the product of the factor of the unit disc and the factors of the holes. -/
theorem profile_eq (g : ℕ) (x y : ℝ) :
    profile g x y = (1 - x ^ 2 - y ^ 2) * ∏ i : Fin g, hole g i x y := rfl

/-- The radius of the holes is positive (when there is a hole). -/
theorem radius_pos {g : ℕ} (i : Fin g) : 0 < 1 / (3 * (g : ℝ)) := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  positivity

/-- Each hole lies to the right of the line `x = -1`. -/
theorem neg_one_lt_centre_sub_radius {g : ℕ} (i : Fin g) :
    -1 < -1 + (2 * (i : ℝ) + 1) / g - 1 / (3 * (g : ℝ)) := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have h : (2 * (i : ℝ) + 1) / g - 1 / (3 * (g : ℝ)) = (6 * (i : ℝ) + 2) / (3 * g) := by
    field_simp
    ring
  have h2 : 0 < (6 * (i : ℝ) + 2) / (3 * g) := by positivity
  linarith

/-- Each hole lies to the left of the line `x = 1`. -/
theorem centre_add_radius_lt_one {g : ℕ} (i : Fin g) :
    -1 + (2 * (i : ℝ) + 1) / g + 1 / (3 * (g : ℝ)) < 1 := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  have h : (2 * (i : ℝ) + 1) / g + 1 / (3 * (g : ℝ)) = (6 * (i : ℝ) + 4) / (3 * g) := by
    field_simp
    ring
  have h2 : (6 * (i : ℝ) + 4) / (3 * g) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- The centres of two different holes are more than three radii apart. -/
theorem three_radius_lt_abs_centre_sub {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    3 * (1 / (3 * (g : ℝ))) <
      |(-1 + (2 * (i : ℝ) + 1) / g) - (-1 + (2 * (j : ℝ) + 1) / g)| := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have h : (-1 + (2 * (i : ℝ) + 1) / g) - (-1 + (2 * (j : ℝ) + 1) / g) =
      2 * ((i : ℝ) - j) / g := by
    field_simp
    ring
  have h1 : 3 * (1 / (3 * (g : ℝ))) = 1 / g := by
    field_simp
  rw [h, h1, abs_div, abs_of_pos hg, div_lt_div_iff_of_pos_right hg, abs_mul, abs_two]
  have h2 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have h3 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      intro h4
      exact hij (Fin.ext (by omega))
    have h5 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| := Int.one_le_abs h3
    have h6 : ((|((i : ℕ) : ℤ) - (j : ℕ)| : ℤ) : ℝ) = |(i : ℝ) - j| := by
      push_cast
      rfl
    rw [← h6]
    exact_mod_cast h5
  linarith

/-- A closed disc of radius `r` about `(c, 0)` with `-1 < c - r` and `c + r < 1` lies in the open
unit disc. -/
theorem disc_pos_of_sq_le {c r x y : ℝ} (hr : 0 ≤ r) (h1 : -1 < c - r) (h2 : c + r < 1)
    (h : (x - c) ^ 2 + y ^ 2 - r ^ 2 ≤ 0) : 0 < 1 - x ^ 2 - y ^ 2 := by
  obtain ⟨ha, hb⟩ := abs_le_of_sq_le_sq' (show (x - c) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg y]) hr
  rcases le_total 0 c with hc | hc
  · have h3 : 0 ≤ c * (c + r - x) := mul_nonneg hc (by linarith)
    have h4 : 0 < (1 - (c + r)) * (1 + (c + r)) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg y]
  · have h3 : 0 ≤ -c * (x - c + r) := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 < (1 + (c - r)) * (1 - (c - r)) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg y]

/-- Two closed discs of radius `r` about points of the `x`-axis that are more than `3 r` apart
are disjoint. -/
theorem sq_pos_of_sq_le {c c' r x y : ℝ} (hr : 0 ≤ r) (hc : 3 * r < |c - c'|)
    (h : (x - c) ^ 2 + y ^ 2 - r ^ 2 ≤ 0) : 0 < (x - c') ^ 2 + y ^ 2 - r ^ 2 := by
  obtain ⟨ha, hb⟩ := abs_le_of_sq_le_sq' (show (x - c) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg y]) hr
  rcases lt_abs.1 hc with h3 | h3
  · have h4 : r < x - c' := by linarith
    nlinarith [sq_nonneg y]
  · have h4 : r < c' - x := by linarith
    nlinarith [sq_nonneg y]

/-- A hole lies in the open unit disc. -/
theorem disc_pos_of_hole_nonpos {g : ℕ} {i : Fin g} {x y : ℝ} (h : hole g i x y ≤ 0) :
    0 < 1 - x ^ 2 - y ^ 2 :=
  disc_pos_of_sq_le (radius_pos i).le (neg_one_lt_centre_sub_radius i)
    (centre_add_radius_lt_one i) h

/-- Two different holes are disjoint. -/
theorem hole_pos_of_hole_nonpos {g : ℕ} {i j : Fin g} (hij : i ≠ j) {x y : ℝ}
    (h : hole g i x y ≤ 0) : 0 < hole g j x y :=
  sq_pos_of_sq_le (radius_pos i).le (three_radius_lt_abs_centre_sub hij) h

/-- The profile is non-negative exactly on the closed unit disc minus the open holes. -/
theorem profile_nonneg_iff {g : ℕ} {x y : ℝ} :
    0 ≤ profile g x y ↔ 0 ≤ 1 - x ^ 2 - y ^ 2 ∧ ∀ i, 0 ≤ hole g i x y := by
  constructor
  · intro h
    have hholes : ∀ i, 0 ≤ hole g i x y := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := hcon
      have hu := disc_pos_of_hole_nonpos hi.le
      have hrest : 0 < ∏ j ∈ Finset.univ.erase i, hole g j x y :=
        Finset.prod_pos fun j hj => hole_pos_of_hole_nonpos (Finset.ne_of_mem_erase hj).symm hi.le
      have hsplit : profile g x y =
          (1 - x ^ 2 - y ^ 2) * (hole g i x y * ∏ j ∈ Finset.univ.erase i, hole g j x y) := by
        rw [profile_eq, Finset.mul_prod_erase _ (fun j => hole g j x y) (Finset.mem_univ i)]
      rw [hsplit] at h
      have h1 : hole g i x y * ∏ j ∈ Finset.univ.erase i, hole g j x y < 0 :=
        mul_neg_of_neg_of_pos hi hrest
      nlinarith
    refine ⟨?_, hholes⟩
    by_contra hcon
    push Not at hcon
    have hpos : ∀ i, 0 < hole g i x y := by
      intro i
      by_contra hi
      push Not at hi
      linarith [disc_pos_of_hole_nonpos hi]
    have hprod : 0 < ∏ i : Fin g, hole g i x y := Finset.prod_pos fun i _ => hpos i
    rw [profile_eq] at h
    nlinarith
  · rintro ⟨hu, hholes⟩
    rw [profile_eq]
    exact mul_nonneg hu (Finset.prod_nonneg fun i _ => hholes i)

/-- The profile vanishes exactly on the unit circle and on the boundary circles of the holes. -/
theorem profile_eq_zero_iff {g : ℕ} {x y : ℝ} :
    profile g x y = 0 ↔ 1 - x ^ 2 - y ^ 2 = 0 ∨ ∃ i, hole g i x y = 0 := by
  rw [profile_eq, mul_eq_zero, Finset.prod_eq_zero_iff]
  simp

/-- On the closed unit disc, each factor of a hole is at most `5`. -/
theorem hole_le_five {g : ℕ} (i : Fin g) {x y : ℝ} (h : 0 ≤ 1 - x ^ 2 - y ^ 2) :
    hole g i x y ≤ 5 := by
  have h1 := neg_one_lt_centre_sub_radius i
  have h2 := centre_add_radius_lt_one i
  have h3 := radius_pos i
  unfold hole
  have hx : -1 ≤ x ∧ x ≤ 1 :=
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg y]))
  nlinarith [sq_nonneg y, sq_nonneg (1 / (3 * (g : ℝ)))]

/-- The standard surface of genus `g` is a closed subset of `ℝ³`. -/
theorem isClosed_carrier (g : ℕ) : IsClosed (carrier g) := by
  unfold carrier profile
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- The standard surface of genus `g` is compact. -/
theorem isCompact_carrier (g : ℕ) : IsCompact (carrier g) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    (Real.sqrt (1 + 5 ^ g))).of_isClosed_subset (isClosed_carrier g) ?_
  intro q hq
  have hq' : q 2 ^ 2 = profile g (q 0) (q 1) := hq
  have hnn : 0 ≤ profile g (q 0) (q 1) := hq' ▸ sq_nonneg _
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 hnn
  have hprod : ∏ i : Fin g, hole g i (q 0) (q 1) ≤ 5 ^ g := by
    calc ∏ i : Fin g, hole g i (q 0) (q 1) ≤ ∏ _i : Fin g, (5 : ℝ) :=
          Finset.prod_le_prod (fun i _ => hholes i) (fun i _ => hole_le_five i hu)
      _ = 5 ^ g := by simp
  have hz : q 2 ^ 2 ≤ 5 ^ g := by
    rw [hq', profile_eq]
    have h0 : 0 ≤ ∏ i : Fin g, hole g i (q 0) (q 1) := Finset.prod_nonneg fun i _ => hholes i
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  linarith

/-- The closed unit disc minus the open holes, as a subset of the complex plane, is path
connected: every point is joined to the unit circle by a vertical segment. -/
theorem isPathConnected_region (g : ℕ) :
    IsPathConnected {w : ℂ | 0 ≤ profile g w.re w.im} := by
  have hsphere : sphere (0 : ℂ) 1 ⊆ {w : ℂ | 0 ≤ profile g w.re w.im} := by
    intro w hw
    have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have h3 := Complex.sq_norm w
      rw [h2, Complex.normSq_apply] at h3
      linarith
    refine profile_nonneg_iff.2 ⟨by linarith, fun i => ?_⟩
    by_contra hi
    push Not at hi
    linarith [disc_pos_of_hole_nonpos hi.le]
  have hS : IsPathConnected (sphere (0 : ℂ) 1) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
  have h1mem : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  refine ⟨1, hsphere h1mem, fun w hw => ?_⟩
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 hw
  have hx : 0 ≤ 1 - w.re ^ 2 := by nlinarith [sq_nonneg w.im]
  have hsq : Real.sqrt (1 - w.re ^ 2) ^ 2 = 1 - w.re ^ 2 := Real.sq_sqrt hx
  have hs0 : 0 ≤ Real.sqrt (1 - w.re ^ 2) := Real.sqrt_nonneg _
  -- the point of the unit circle above or below `w`
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, t ^ 2 = 1 - w.re ^ 2 ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        w.im ^ 2 ≤ (a * w.im + b * t) ^ 2 ∧ (a * w.im + b * t) ^ 2 ≤ 1 - w.re ^ 2 := by
    rcases le_total 0 w.im with hy | hy
    · have hle : w.im ≤ Real.sqrt (1 - w.re ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      refine ⟨Real.sqrt (1 - w.re ^ 2), hsq, fun a b ha hb hab => ?_⟩
      have h1 : w.im ≤ a * w.im + b * Real.sqrt (1 - w.re ^ 2) := by nlinarith
      have h2 : a * w.im + b * Real.sqrt (1 - w.re ^ 2) ≤ Real.sqrt (1 - w.re ^ 2) := by nlinarith
      constructor
      · exact pow_le_pow_left₀ hy h1 2
      · exact (pow_le_pow_left₀ (le_trans hy h1) h2 2).trans hsq.le
    · have hle : -w.im ≤ Real.sqrt (1 - w.re ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      refine ⟨-Real.sqrt (1 - w.re ^ 2), by rw [neg_sq, hsq], fun a b ha hb hab => ?_⟩
      have h1 : -w.im ≤ -(a * w.im + b * -Real.sqrt (1 - w.re ^ 2)) := by nlinarith
      have h2 : -(a * w.im + b * -Real.sqrt (1 - w.re ^ 2)) ≤ Real.sqrt (1 - w.re ^ 2) := by
        nlinarith
      constructor
      · have h3 := pow_le_pow_left₀ (neg_nonneg.2 hy) h1 2
        rwa [neg_sq, neg_sq] at h3
      · have h3 := pow_le_pow_left₀ (le_trans (neg_nonneg.2 hy) h1) h2 2
        rw [neg_sq] at h3
        exact h3.trans hsq.le
  have htop : (⟨w.re, t⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h3 := Complex.sq_norm (⟨w.re, t⟩ : ℂ)
    rw [Complex.normSq_apply] at h3
    have h4 : ‖(⟨w.re, t⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [h3]
      change w.re * w.re + t * t = 1
      nlinarith
    have h5 : (0 : ℝ) ≤ ‖(⟨w.re, t⟩ : ℂ)‖ := norm_nonneg _
    nlinarith
  have hseg : JoinedIn {w : ℂ | 0 ≤ profile g w.re w.im} (⟨w.re, t⟩ : ℂ) w := by
    refine JoinedIn.of_segment_subset ?_
    rintro z ⟨b, a, hb, ha, hab, rfl⟩
    have hre : (b • (⟨w.re, t⟩ : ℂ) + a • w).re = w.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination w.re * hab
    have him : (b • (⟨w.re, t⟩ : ℂ) + a • w).im = a * w.im + b * t := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      ring
    obtain ⟨h1, h2⟩ := ht2 a b ha hb (by linarith)
    change 0 ≤ profile g (b • (⟨w.re, t⟩ : ℂ) + a • w).re (b • (⟨w.re, t⟩ : ℂ) + a • w).im
    rw [hre, him]
    refine profile_nonneg_iff.2 ⟨by linarith, fun i => ?_⟩
    have h3 := hholes i
    unfold hole at h3 ⊢
    linarith
  exact ((hS.joinedIn 1 h1mem _ htop).mono hsphere).trans hseg

/-- The sheet `w ↦ (re w, im w, s √(profile g (re w) (im w)))` of the standard surface over
the complex plane; `s = 1` gives the upper sheet and `s = -1` the lower one. -/
noncomputable def sheet (g : ℕ) (s : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w.re, w.im, s * Real.sqrt (profile g w.re w.im)]

/-- The sheets are continuous. -/
theorem continuous_sheet (g : ℕ) (s : ℝ) : Continuous (sheet g s) := by
  unfold sheet profile
  fun_prop

/-- The upper and the lower sheet over the holed disc lie on the standard surface. -/
theorem sheet_mem_carrier {g : ℕ} {s : ℝ} (hs : s ^ 2 = 1) {w : ℂ}
    (hw : 0 ≤ profile g w.re w.im) : sheet g s w ∈ carrier g := by
  change (sheet g s w) 2 ^ 2 = profile g ((sheet g s w) 0) ((sheet g s w) 1)
  simp only [sheet, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [mul_pow, hs, one_mul, Real.sq_sqrt hw]

/-- The standard surface is the union of its two sheets over the holed disc. -/
theorem carrier_eq_union (g : ℕ) :
    carrier g = sheet g 1 '' {w : ℂ | 0 ≤ profile g w.re w.im} ∪
      sheet g (-1) '' {w : ℂ | 0 ≤ profile g w.re w.im} := by
  ext q
  constructor
  · intro hq
    have hq' : q 2 ^ 2 = profile g (q 0) (q 1) := hq
    have hnn : 0 ≤ profile g (q 0) (q 1) := hq' ▸ sq_nonneg _
    rcases le_total 0 (q 2) with hz | hz
    · refine Or.inl ⟨⟨q 0, q 1⟩, hnn, ?_⟩
      have h1 : Real.sqrt (profile g (q 0) (q 1)) = q 2 := by
        rw [← hq', Real.sqrt_sq hz]
      ext i
      fin_cases i <;> simp [sheet, h1]
    · refine Or.inr ⟨⟨q 0, q 1⟩, hnn, ?_⟩
      have h1 : Real.sqrt (profile g (q 0) (q 1)) = -q 2 := by
        rw [← hq', ← neg_sq, Real.sqrt_sq (neg_nonneg.2 hz)]
      ext i
      fin_cases i <;> simp [sheet, h1]
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact sheet_mem_carrier (by norm_num) hw
    · exact sheet_mem_carrier (by norm_num) hw

/-- The standard surface of genus `g` is path connected. -/
theorem isPathConnected_carrier (g : ℕ) : IsPathConnected (carrier g) := by
  rw [carrier_eq_union]
  refine ((isPathConnected_region g).image (continuous_sheet g 1)).union
    ((isPathConnected_region g).image (continuous_sheet g (-1))) ?_
  have h1 : profile g 1 0 = 0 := by
    rw [profile_eq]
    simp
  refine ⟨sheet g 1 1, ⟨1, by simp [h1], rfl⟩, ⟨1, by simp [h1], ?_⟩⟩
  simp [sheet, h1]

/-- The function `q ↦ q₂² - profile g q₀ q₁` whose zero set is the standard surface. -/
noncomputable def defect (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q 2 ^ 2 - profile g (q 0) (q 1)

/-- The standard surface is the zero set of `defect g`. -/
theorem carrier_eq_zeroSet (g : ℕ) : carrier g = {q | defect g q = 0} := by
  ext q
  exact sub_eq_zero.symm

/-- The function `defect g` is continuously differentiable. -/
theorem contDiff_defect (g : ℕ) : ContDiff ℝ 1 (defect g) := by
  unfold defect profile
  have h0 : ContDiff ℝ 1 fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ 1 fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 1 fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  fun_prop

/-- The derivative at `0` of a product of two functions of which the first vanishes at `0`. -/
theorem hasDerivAt_mul_of_eq_zero {a b : ℝ → ℝ} {a' : ℝ} (ha : HasDerivAt a a' 0)
    (ha0 : a 0 = 0) (hb : DifferentiableAt ℝ b 0) :
    HasDerivAt (fun t => a t * b t) (a' * b 0) 0 := by
  have h := ha.mul hb.hasDerivAt
  rw [ha0, zero_mul, add_zero] at h
  exact h

/-- Along the line `t ↦ q + t d`, the function `defect g` is the following function of `t`. -/
theorem defect_add_smul (g : ℕ) (q d : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    defect g (q + t • d) =
      (q 2 + t * d 2) ^ 2 - profile g (q 0 + t * d 0) (q 1 + t * d 1) := by
  simp [defect]

/-- The derivative at `0` of `t ↦ (1 + t)² - 1` is `2`. -/
theorem hasDerivAt_one_add_sq_sub_one : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 - 1) 2 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
  simpa using (h1.pow 2).sub_const 1

/-- The radial derivative of the profile at a point of the unit circle. -/
theorem hasDerivAt_profile_of_unit {g : ℕ} {x y : ℝ} (hu : 1 - x ^ 2 - y ^ 2 = 0) :
    HasDerivAt (fun t : ℝ => profile g (x + t * x) (y + t * y))
      (-(2 * ∏ i : Fin g, hole g i x y)) 0 := by
  have hfun : (fun t : ℝ => profile g (x + t * x) (y + t * y)) = fun t : ℝ =>
      -(((1 + t) ^ 2 - 1) * ∏ i : Fin g, hole g i (x + t * x) (y + t * y)) := by
    funext t
    rw [profile_eq, ← neg_mul]
    congr 1
    linear_combination (1 + t) ^ 2 * hu
  rw [hfun]
  have hb : DifferentiableAt ℝ
      (fun t : ℝ => ∏ i : Fin g, hole g i (x + t * x) (y + t * y)) 0 := by
    unfold hole
    fun_prop
  have h := (hasDerivAt_mul_of_eq_zero hasDerivAt_one_add_sq_sub_one (by norm_num) hb).neg
  simp only [zero_mul, add_zero] at h
  exact h

/-- The derivative of the profile at a point of the boundary circle of the hole `j`, along the
ray from the centre of the hole. -/
theorem hasDerivAt_profile_of_hole {g : ℕ} {x y : ℝ} {j : Fin g} (hj : hole g j x y = 0) :
    HasDerivAt
      (fun t : ℝ => profile g (x + t * (x - (-1 + (2 * (j : ℝ) + 1) / g))) (y + t * y))
      (2 * ((1 / (3 * (g : ℝ))) ^ 2 *
        ((1 - x ^ 2 - y ^ 2) * ∏ i ∈ Finset.univ.erase j, hole g i x y))) 0 := by
  have hfun : (fun t : ℝ =>
        profile g (x + t * (x - (-1 + (2 * (j : ℝ) + 1) / g))) (y + t * y)) = fun t : ℝ =>
      ((1 + t) ^ 2 - 1) * ((1 / (3 * (g : ℝ))) ^ 2 *
        ((1 - (x + t * (x - (-1 + (2 * (j : ℝ) + 1) / g))) ^ 2 - (y + t * y) ^ 2) *
          ∏ i ∈ Finset.univ.erase j,
            hole g i (x + t * (x - (-1 + (2 * (j : ℝ) + 1) / g))) (y + t * y))) := by
    funext t
    rw [profile_eq, ← Finset.mul_prod_erase _ (fun i => hole g i _ _) (Finset.mem_univ j)]
    have h1 : hole g j (x + t * (x - (-1 + (2 * (j : ℝ) + 1) / g))) (y + t * y) =
        ((1 + t) ^ 2 - 1) * (1 / (3 * (g : ℝ))) ^ 2 := by
      unfold hole at hj ⊢
      linear_combination (1 + t) ^ 2 * hj
    rw [h1]
    ring
  rw [hfun]
  have hb : DifferentiableAt ℝ (fun t : ℝ => (1 / (3 * (g : ℝ))) ^ 2 *
      ((1 - (x + t * (x - (-1 + (2 * (j : ℝ) + 1) / g))) ^ 2 - (y + t * y) ^ 2) *
        ∏ i ∈ Finset.univ.erase j,
          hole g i (x + t * (x - (-1 + (2 * (j : ℝ) + 1) / g))) (y + t * y))) 0 := by
    unfold hole
    fun_prop
  have h := hasDerivAt_mul_of_eq_zero hasDerivAt_one_add_sq_sub_one (by norm_num) hb
  simp only [zero_mul, add_zero] at h
  exact h

/-- At a point `(x, y, z)` with `z² = profile g x y`, the function `z² - profile g x y` of three
variables has a non-zero derivative along some line `t ↦ (x + t a, y + t b, z + t c)`: the
vertical line where `z ≠ 0`, the radial line of the unit circle or of a hole where `z = 0`. -/
theorem exists_hasDerivAt_sq_sub_profile_ne_zero {g : ℕ} {x y z : ℝ}
    (h : z ^ 2 = profile g x y) :
    ∃ a b c D : ℝ, D ≠ 0 ∧
      HasDerivAt (fun t : ℝ => (z + t * c) ^ 2 - profile g (x + t * a) (y + t * b)) D 0 := by
  by_cases hz : z = 0
  · have hp : profile g x y = 0 := by rw [← h, hz]; norm_num
    rcases profile_eq_zero_iff.1 hp with hu | ⟨j, hj⟩
    · -- a point of the unit circle: move radially
      have hpos : ∀ i, 0 < hole g i x y := by
        intro i
        by_contra hi
        push Not at hi
        linarith [disc_pos_of_hole_nonpos hi]
      refine ⟨x, y, 0, 2 * ∏ i : Fin g, hole g i x y,
        mul_ne_zero two_ne_zero (Finset.prod_pos fun i _ => hpos i).ne', ?_⟩
      have h1 := (hasDerivAt_profile_of_unit (g := g) hu).const_sub (z ^ 2)
      rw [neg_neg] at h1
      simp only [mul_zero, add_zero]
      exact h1
    · -- a point of the boundary circle of the hole `j`: move radially from its centre
      have hu : 0 < 1 - x ^ 2 - y ^ 2 := disc_pos_of_hole_nonpos hj.le
      have hrest : 0 < ∏ i ∈ Finset.univ.erase j, hole g i x y :=
        Finset.prod_pos fun i hi =>
          hole_pos_of_hole_nonpos (Finset.ne_of_mem_erase hi).symm hj.le
      have hr : 0 < 1 / (3 * (g : ℝ)) := radius_pos j
      refine ⟨x - (-1 + (2 * (j : ℝ) + 1) / g), y, 0, -(2 * ((1 / (3 * (g : ℝ))) ^ 2 *
          ((1 - x ^ 2 - y ^ 2) * ∏ i ∈ Finset.univ.erase j, hole g i x y))),
        neg_ne_zero.2 (mul_pos two_pos (mul_pos (pow_pos hr 2) (mul_pos hu hrest))).ne', ?_⟩
      have h1 := (hasDerivAt_profile_of_hole hj).const_sub (z ^ 2)
      simp only [mul_zero, add_zero]
      exact h1
  · -- a point off the plane `z = 0`: move vertically
    refine ⟨0, 0, 1, 2 * z, mul_ne_zero two_ne_zero hz, ?_⟩
    simp only [mul_zero, add_zero, mul_one]
    have h1 : HasDerivAt (fun t : ℝ => z + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z
    simpa using (h1.pow 2).sub_const (profile g x y)

/-- At every point of the standard surface, `defect g` has a non-zero derivative along some
line. -/
theorem exists_hasDerivAt_defect_ne_zero {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ carrier g) :
    ∃ (d : EuclideanSpace ℝ (Fin 3)) (D : ℝ), D ≠ 0 ∧
      HasDerivAt (fun t : ℝ => defect g (q + t • d)) D 0 := by
  obtain ⟨a, b, c, D, hD, hder⟩ := exists_hasDerivAt_sq_sub_profile_ne_zero hq
  obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d : EuclideanSpace ℝ (Fin 3), d 0 = a ∧ d 1 = b ∧ d 2 = c :=
    ⟨!₂[a, b, c], by simp, by simp, by simp⟩
  refine ⟨d, D, hD, ?_⟩
  have hfun : (fun t : ℝ => defect g (q + t • d)) = fun t : ℝ =>
      (q 2 + t * c) ^ 2 - profile g (q 0 + t * a) (q 1 + t * b) := by
    funext t
    rw [defect_add_smul, hd0, hd1, hd2]
  rw [hfun]
  exact hder

/-- The derivative of `defect g` does not vanish at the points of the standard surface. -/
theorem fderiv_defect_ne_zero {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ carrier g) :
    fderiv ℝ (defect g) q ≠ 0 := by
  obtain ⟨d, D, hD, hder⟩ := exists_hasDerivAt_defect_ne_zero hq
  intro h0
  have hdiff : DifferentiableAt ℝ (defect g) q := (contDiff_defect g).differentiable one_ne_zero q
  have hline : HasDerivAt (fun t : ℝ => defect g (q + t • d)) (fderiv ℝ (defect g) q d) 0 :=
    hdiff.hasFDerivAt.hasLineDerivAt d
  rw [h0] at hline
  exact hD (hder.unique hline)

/-- **The standard surface is a topological surface.**  Every point of the standard surface of
genus `g` has an open neighbourhood homeomorphic to an open subset of the plane. -/
theorem exists_chart (g : ℕ) (x : carrier g) :
    ∃ e : OpenPartialHomeomorph (carrier g) (EuclideanSpace ℝ (Fin 2)), x ∈ e.source := by
  have hstrict : HasStrictFDerivAt (defect g) (fderiv ℝ (defect g) (x : EuclideanSpace ℝ (Fin 3)))
      (x : EuclideanSpace ℝ (Fin 3)) :=
    ((contDiff_defect g).contDiffAt).hasStrictFDerivAt one_ne_zero
  have hx0 : defect g (x : EuclideanSpace ℝ (Fin 3)) = 0 := sub_eq_zero.2 x.2
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_euclidean_of_hasStrictFDerivAt
    (by simp) hstrict (fderiv_defect_ne_zero x.2) hx0
  exact ⟨(Homeomorph.setCongr (carrier_eq_zeroSet g)).transOpenPartialHomeomorph e, he⟩

end Surface.StandardModel
