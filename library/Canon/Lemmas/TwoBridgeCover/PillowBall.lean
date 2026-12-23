/-
The solid torus as a double cover of the ball branched along two chords.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The solid torus covers the ball, branched along two chords

Dividing the solid torus `closedBall (0 : ℂ) 1 × Circle` by the involution
`(w, ζ) ↦ (conj w, ζ⁻¹)` gives a closed ball; the two fixed arcs become the chords
`y = ± 1 / √2`, `z = 0` of the ball.  On the boundary torus the quotient map is
`(a, b) ↦ (re a, re b, im a * im b)`, divided by its norm: the pillowcase map of the torus onto
the 2-sphere.

The map is written down as a composition of a map onto the pillow body
`{(u, v, m) | u² ≤ 1, v² ≤ 1, m² ≤ (1 - u²) (1 - v²)}` and a radial homeomorphism of space that
carries that body onto the unit ball.

## Main definitions and results

* `Knot.TwoBridgeCover.pillow`: the pillowcase map, with `pillow_eq_iff` for its fibres.
* `Knot.TwoBridgeCover.ballMap`: the map of the solid torus onto the ball, with
  `ballMap_eq_iff`, `ballMap_boundary` and `ballMap_image_fixed`.
-/

open Metric Set
open scoped ComplexConjugate

noncomputable section

namespace Knot.TwoBridgeCover

/-- The squared semi-axis `κ u ^ 2` of the branch points in the slice at `u` of the pillow body. -/
def kappaSq (u : ℝ) : ℝ := (1 + √(1 + 8 * u ^ 2)) / 4

/-- The rate at which the horizontal semi-axis grows in the slice at `u`. -/
def axisRate (u : ℝ) : ℝ := 2 / (3 + √(1 + 8 * u ^ 2))

/-- The horizontal semi-axis of the ellipse through the points at depth `s` of the slice at
`u`. -/
def semiAxis (u s : ℝ) : ℝ := √(kappaSq u + s ^ 2 * axisRate u)

theorem kappaSq_pos (u : ℝ) : 0 < kappaSq u := by
  unfold kappaSq
  positivity

theorem axisRate_pos (u : ℝ) : 0 < axisRate u := by
  unfold axisRate
  positivity

theorem semiAxis_pos (u s : ℝ) : 0 < semiAxis u s := by
  have := kappaSq_pos u
  have := axisRate_pos u
  unfold semiAxis
  positivity

theorem semiAxis_sq (u s : ℝ) : semiAxis u s ^ 2 = kappaSq u + s ^ 2 * axisRate u := by
  have := kappaSq_pos u
  have := axisRate_pos u
  exact Real.sq_sqrt (by positivity)

/-- At the boundary depth the semi-axis is one. -/
theorem kappaSq_add (u : ℝ) : kappaSq u + (1 - u ^ 2) * axisRate u = 1 := by
  have h : √(1 + 8 * u ^ 2) ^ 2 = 1 + 8 * u ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : 0 < 3 + √(1 + 8 * u ^ 2) := by positivity
  unfold kappaSq axisRate
  field_simp
  nlinarith

/-- Inside the pillow body the semi-axis is at most one. -/
theorem semiAxis_sq_le_one {u s : ℝ} (h : u ^ 2 + s ^ 2 ≤ 1) : semiAxis u s ^ 2 ≤ 1 := by
  rw [semiAxis_sq, ← kappaSq_add u]
  have := mul_le_mul_of_nonneg_right (show s ^ 2 ≤ 1 - u ^ 2 by linarith) (axisRate_pos u).le
  linarith

theorem continuous_semiAxis : Continuous fun q : ℝ × ℝ => semiAxis q.1 q.2 := by
  have h : ∀ q : ℝ × ℝ, 3 + √(1 + 8 * q.1 ^ 2) ≠ 0 := fun q => by positivity
  unfold semiAxis kappaSq axisRate
  fun_prop (disch := assumption)

/-- The three coordinates of a point of space, as a vector. -/
def vec (u v m : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[u, v, m]

@[simp] theorem vec_apply_zero (u v m : ℝ) : vec u v m 0 = u := rfl

@[simp] theorem vec_apply_one (u v m : ℝ) : vec u v m 1 = v := rfl

@[simp] theorem vec_apply_two (u v m : ℝ) : vec u v m 2 = m := rfl

theorem vec_eq_iff {u v m u' v' m' : ℝ} :
    vec u v m = vec u' v' m' ↔ u = u' ∧ v = v' ∧ m = m' := by
  constructor
  · intro h
    exact ⟨congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h,
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h,
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem eq_vec (x : EuclideanSpace ℝ (Fin 3)) : x = vec (x 0) (x 1) (x 2) := by
  ext i
  fin_cases i <;> rfl

theorem norm_sq_eq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

@[fun_prop]
theorem continuous_vec {X : Type*} [TopologicalSpace X] {f g k : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hk : Continuous k) : Continuous fun x => vec (f x) (g x) (k x) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simpa

/-- The map of the solid torus onto the pillow body. -/
def bodyMap (x : closedBall (0 : ℂ) 1 × Circle) : EuclideanSpace ℝ (Fin 3) :=
  vec (x.1 : ℂ).re (semiAxis (x.1 : ℂ).re (x.1 : ℂ).im * (x.2 : ℂ).re)
    ((x.1 : ℂ).im * (x.2 : ℂ).im)

theorem continuous_bodyMap : Continuous bodyMap := by
  have h1 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ).re := by fun_prop
  have h2 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ).im := by fun_prop
  have h3 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.2 : ℂ).re := by fun_prop
  have h4 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.2 : ℂ).im := by fun_prop
  exact continuous_vec h1 ((continuous_semiAxis.comp (h1.prodMk h2)).mul h3) (h2.mul h4)

theorem circle_re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  nlinarith

/-- The point of the circle with the coordinates `r` and `i`. -/
def circlePoint (r i : ℝ) (h : r ^ 2 + i ^ 2 = 1) : Circle :=
  ⟨⟨r, i⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    exact h)⟩

@[simp] theorem circlePoint_re (r i : ℝ) (h : r ^ 2 + i ^ 2 = 1) :
    ((circlePoint r i h : Circle) : ℂ).re = r := rfl

@[simp] theorem circlePoint_im (r i : ℝ) (h : r ^ 2 + i ^ 2 = 1) :
    ((circlePoint r i h : Circle) : ℂ).im = i := rfl

theorem circle_ext {a b : Circle} (hr : (a : ℂ).re = (b : ℂ).re)
    (hi : (a : ℂ).im = (b : ℂ).im) : a = b :=
  Circle.ext (Complex.ext hr hi)

theorem circle_inv_re (a : Circle) : ((a⁻¹ : Circle) : ℂ).re = (a : ℂ).re := by
  rw [Circle.coe_inv_eq_conj, Complex.conj_re]

theorem circle_inv_im (a : Circle) : ((a⁻¹ : Circle) : ℂ).im = -(a : ℂ).im := by
  rw [Circle.coe_inv_eq_conj, Complex.conj_im]

theorem ball_re_sq_add_im_sq (w : closedBall (0 : ℂ) 1) :
    (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ≤ 1 := by
  have h := mem_closedBall_zero_iff.1 w.2
  have h' : ‖(w : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w : ℂ)]
  rw [Complex.sq_norm, Complex.normSq_apply] at h'
  nlinarith

/-- The point with one coordinate negated twice: the involution of the solid torus. -/
def flip (x : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨conj (x.1 : ℂ), by
    rw [mem_closedBall_zero_iff, RCLike.norm_conj]
    exact mem_closedBall_zero_iff.1 x.1.2⟩, x.2⁻¹)

@[simp] theorem flip_fst (x : closedBall (0 : ℂ) 1 × Circle) :
    ((flip x).1 : ℂ) = conj (x.1 : ℂ) := rfl

@[simp] theorem flip_snd (x : closedBall (0 : ℂ) 1 × Circle) : (flip x).2 = x.2⁻¹ := rfl

/-- The fibres of the map onto the body are the orbits of the involution. -/
theorem bodyMap_eq_iff (x y : closedBall (0 : ℂ) 1 × Circle) :
    bodyMap x = bodyMap y ↔ y = x ∨ y = flip x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨hu, hv, hm⟩ := vec_eq_iff.1 h
    rw [← hu] at hv
    set u := (x.1 : ℂ).re with hudef
    set s := (x.1 : ℂ).im with hsdef
    set s' := (y.1 : ℂ).im with hs'def
    have c1 := circle_re_sq_add_im_sq x.2
    have c2 := circle_re_sq_add_im_sq y.2
    have q1 := semiAxis_sq u s
    have q2 := semiAxis_sq u s'
    have hκ := kappaSq_pos u
    have hc := axisRate_pos u
    have hv2 : semiAxis u s ^ 2 * (x.2 : ℂ).re ^ 2 = semiAxis u s' ^ 2 * (y.2 : ℂ).re ^ 2 := by
      rw [← mul_pow, ← mul_pow, hv]
    have hm2 : s ^ 2 * (x.2 : ℂ).im ^ 2 = s' ^ 2 * (y.2 : ℂ).im ^ 2 := by
      rw [← mul_pow, ← mul_pow, hm]
    -- the depths agree: a deeper ellipse encloses the other
    have key : ∀ (S S' r r' i i' : ℝ), 0 ≤ S → S < S' → r ^ 2 + i ^ 2 = 1 → r' ^ 2 + i' ^ 2 = 1 →
        (kappaSq u + S * axisRate u) * r ^ 2 = (kappaSq u + S' * axisRate u) * r' ^ 2 →
        S * i ^ 2 = S' * i' ^ 2 → False := by
      intro S S' r r' i i' hS hlt hri hri' hr hi
      have hA : 0 < kappaSq u + S * axisRate u := by positivity
      have hlt' : kappaSq u + S * axisRate u < kappaSq u + S' * axisRate u := by
        nlinarith
      have h1 : r' ^ 2 ≤ r ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith [sq_nonneg r, sq_nonneg r']
      have h2 : i ^ 2 ≤ i' ^ 2 := by linarith
      have h3 : i' ^ 2 = 0 := by
        by_contra hne
        have : 0 < i' ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        nlinarith
      have h4 : i ^ 2 = 0 := le_antisymm (h3 ▸ h2) (sq_nonneg _)
      have h5 : r ^ 2 = 1 := by linarith
      have h6 : r' ^ 2 = 1 := by linarith
      rw [h5, h6] at hr
      linarith
    have hS : s ^ 2 = s' ^ 2 := by
      rw [q1, q2] at hv2
      rcases lt_trichotomy (s ^ 2) (s' ^ 2) with hlt | heq | hlt
      · exact (key _ _ _ _ _ _ (sq_nonneg _) hlt c1 c2 hv2 hm2).elim
      · exact heq
      · exact (key _ _ _ _ _ _ (sq_nonneg _) hlt c2 c1 hv2.symm hm2.symm).elim
    have hq : semiAxis u s = semiAxis u s' := by
      rw [semiAxis, semiAxis, hS]
    have hr : (x.2 : ℂ).re = (y.2 : ℂ).re := by
      rw [← hq] at hv
      exact mul_left_cancel₀ (semiAxis_pos u s).ne' hv
    have hiy : (y.2 : ℂ).im = (x.2 : ℂ).im ∨ (y.2 : ℂ).im = -(x.2 : ℂ).im :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hr] at c1; linarith)
    by_cases hs0 : s = 0
    · have hs'0 : s' = 0 := by simpa [hs0] using hS.symm
      rcases hiy with hi | hi
      · left
        refine Prod.ext (Subtype.ext (Complex.ext hu.symm ?_)) (circle_ext hr.symm hi)
        exact hs'0.trans hs0.symm
      · right
        refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (circle_ext ?_ ?_)
        · simpa using hu.symm
        · simp [← hs'def, hs'0, ← hsdef, hs0]
        · simpa [circle_inv_re] using hr.symm
        · simpa [circle_inv_im] using hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hS.symm with hs | hs
    · left
      refine Prod.ext (Subtype.ext (Complex.ext hu.symm hs)) (circle_ext hr.symm ?_)
      rw [hs] at hm
      exact (mul_left_cancel₀ hs0 hm).symm
    · right
      refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (circle_ext ?_ ?_)
      · simpa using hu.symm
      · simpa using hs
      · simpa [circle_inv_re] using hr.symm
      · rw [flip_snd, circle_inv_im]
        rw [hs, neg_mul, ← mul_neg] at hm
        linarith [mul_left_cancel₀ hs0 hm]
  · rintro (rfl | rfl)
    · rfl
    · simp [bodyMap, semiAxis]

/-- The map onto the body takes its values in the body. -/
theorem bodyMap_mem (x : closedBall (0 : ℂ) 1 × Circle) :
    bodyMap x 0 ^ 2 ≤ 1 ∧ bodyMap x 1 ^ 2 ≤ 1 ∧
      bodyMap x 2 ^ 2 ≤ (1 - bodyMap x 0 ^ 2) * (1 - bodyMap x 1 ^ 2) := by
  have hw := ball_re_sq_add_im_sq x.1
  have hc := circle_re_sq_add_im_sq x.2
  have hq := semiAxis_sq_le_one hw
  simp only [bodyMap, vec_apply_zero, vec_apply_one, vec_apply_two, mul_pow]
  set u := (x.1 : ℂ).re
  set s := (x.1 : ℂ).im
  set r := (x.2 : ℂ).re
  set i := (x.2 : ℂ).im
  have hqr : semiAxis u s ^ 2 * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hq
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc s ^ 2 * i ^ 2 ≤ (1 - u ^ 2) * i ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ (1 - u ^ 2) * (1 - semiAxis u s ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)

/-- Every point of the body is a value of the map. -/
theorem exists_bodyMap_eq {p : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 ^ 2 ≤ 1) (h1 : p 1 ^ 2 ≤ 1)
    (h2 : p 2 ^ 2 ≤ (1 - p 0 ^ 2) * (1 - p 1 ^ 2)) : ∃ x, bodyMap x = p := by
  set u := p 0
  set v := p 1
  set m := p 2
  set k := kappaSq u
  set c := axisRate u
  have hk : 0 < k := kappaSq_pos u
  have hc : 0 < c := axisRate_pos u
  have hadd : k + (1 - u ^ 2) * c = 1 := kappaSq_add u
  set B := k - v ^ 2 - c * m ^ 2 with hB
  set R := √(B ^ 2 + 4 * c * k * m ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = B ^ 2 + 4 * c * k * m ^ 2 := Real.sq_sqrt (by positivity)
  set τ := (-B + R) / (2 * c) with hτ
  have hτc : τ * (2 * c) = -B + R := by rw [hτ]; field_simp
  have hBR : B ≤ R := by
    have : 0 ≤ 4 * c * k * m ^ 2 := by positivity
    nlinarith
  have hτ0 : 0 ≤ τ := div_nonneg (by linarith) (by linarith)
  have hroot : c * τ ^ 2 + B * τ - k * m ^ 2 = 0 := by
    have h : (4 * c) * (c * τ ^ 2 + B * τ - k * m ^ 2) = 0 := by
      have hR' : (τ * (2 * c) + B) ^ 2 = R ^ 2 := by rw [hτc]; ring
      nlinarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact h
  have hτb : τ ≤ 1 - u ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have hb : 0 ≤ 1 - u ^ 2 := by linarith
    -- the quadratic is nonnegative at the boundary depth and increases beyond it
    have hF : 0 ≤ c * (1 - u ^ 2) ^ 2 + B * (1 - u ^ 2) - k * m ^ 2 := by
      have : c * (1 - u ^ 2) ^ 2 + B * (1 - u ^ 2) - k * m ^ 2 =
          (1 - u ^ 2) * (1 - v ^ 2) - m ^ 2 := by
        rw [hB]
        linear_combination (1 - u ^ 2 - m ^ 2) * hadd
      rw [this]
      linarith
    by_cases hb0 : 1 - u ^ 2 = 0
    · rw [hb0, zero_mul] at h2
      have hm : m ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
      have hk1 : k = 1 := by rw [hb0, zero_mul, add_zero] at hadd; exact hadd
      have hR' : R = |B| := by rw [hR, hm]; simp [Real.sqrt_sq_eq_abs]
      have hB0 : 0 ≤ B := by rw [hB, hm, hk1]; linarith
      rw [hR', abs_of_nonneg hB0] at hτc
      have : τ = 0 := by nlinarith
      linarith
    · have hbpos : 0 < 1 - u ^ 2 := lt_of_le_of_ne hb (Ne.symm hb0)
      have hlin : 0 ≤ c * (1 - u ^ 2) + B := by
        by_contra hn
        rw [not_le] at hn
        nlinarith [mul_neg_of_pos_of_neg hbpos hn, sq_nonneg m]
      nlinarith [mul_pos (sub_pos.2 hcon) hc, mul_nonneg (sub_pos.2 hcon).le hlin]
  set q := semiAxis u √τ with hq
  have hs2 : √τ ^ 2 = τ := Real.sq_sqrt hτ0
  have hq2 : q ^ 2 = k + τ * c := by rw [hq, semiAxis_sq, hs2]
  have hqpos : 0 < q := semiAxis_pos _ _
  have hwmem : (⟨u, √τ⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk]
    nlinarith
  -- the equation of the ellipse
  have hell : v ^ 2 * τ + m ^ 2 * q ^ 2 = τ * q ^ 2 := by
    rw [hq2, hB] at *
    nlinarith
  by_cases hτz : τ = 0
  · have hm : m = 0 := by
      rw [hτz] at hroot
      have : k * m ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · simpa using h
    have hv : v ^ 2 ≤ q ^ 2 := by
      rw [hq2, hτz, zero_mul, add_zero]
      rw [hτz, zero_mul] at hτc
      have : R = B := by linarith
      rw [hB, hm] at this
      simp at this
      nlinarith
    have hr : (v / q) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      exact hv
    have hi : (v / q) ^ 2 + √(1 - (v / q) ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by linarith), add_sub_cancel]
    refine ⟨(⟨⟨u, √τ⟩, hwmem⟩, circlePoint (v / q) _ hi), ?_⟩
    rw [eq_vec p]
    refine vec_eq_iff.2 ⟨rfl, ?_, ?_⟩
    · change q * (v / q) = v
      field_simp
    · change √τ * √(1 - (v / q) ^ 2) = m
      have : √τ = 0 := by rw [hτz, Real.sqrt_zero]
      rw [this, zero_mul, hm]
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
    have hspos : 0 < √τ := Real.sqrt_pos.2 hτpos
    have hi : (v / q) ^ 2 + (m / √τ) ^ 2 = 1 := by
      rw [div_pow, div_pow, hs2]
      field_simp
      linarith
    refine ⟨(⟨⟨u, √τ⟩, hwmem⟩, circlePoint (v / q) _ hi), ?_⟩
    rw [eq_vec p]
    refine vec_eq_iff.2 ⟨rfl, ?_, ?_⟩
    · change q * (v / q) = v
      field_simp
    · change √τ * (m / √τ) = m
      field_simp

/-! ### The radial homeomorphism -/

/-- The square of the gauge of the pillow body. -/
def gaugeSq (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (‖p‖ ^ 2 + √((‖p‖ ^ 2) ^ 2 - 4 * p 0 ^ 2 * p 1 ^ 2)) / 2

/-- The gauge of the pillow body: the homogeneous function that is one on its boundary. -/
def gauge (p : EuclideanSpace ℝ (Fin 3)) : ℝ := √(gaugeSq p)

theorem four_mul_le (p : EuclideanSpace ℝ (Fin 3)) :
    4 * p 0 ^ 2 * p 1 ^ 2 ≤ (‖p‖ ^ 2) ^ 2 := by
  rw [norm_sq_eq]
  nlinarith [sq_nonneg (p 0 ^ 2 - p 1 ^ 2), sq_nonneg (p 2),
    mul_nonneg (sq_nonneg (p 2)) (sq_nonneg (p 0)), mul_nonneg (sq_nonneg (p 2)) (sq_nonneg (p 1))]

theorem gaugeSq_nonneg (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ gaugeSq p := by
  unfold gaugeSq
  positivity

theorem gauge_sq (p : EuclideanSpace ℝ (Fin 3)) : gauge p ^ 2 = gaugeSq p :=
  Real.sq_sqrt (gaugeSq_nonneg p)

theorem gauge_nonneg (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ gauge p := Real.sqrt_nonneg _

theorem continuous_gauge : Continuous gauge := by
  have h : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have h0 := h 0
  have h1 := h 1
  unfold gauge gaugeSq
  fun_prop

theorem norm_sq_le_gaugeSq (p : EuclideanSpace ℝ (Fin 3)) : ‖p‖ ^ 2 / 2 ≤ gaugeSq p := by
  unfold gaugeSq
  linarith [Real.sqrt_nonneg ((‖p‖ ^ 2) ^ 2 - 4 * p 0 ^ 2 * p 1 ^ 2)]

theorem gaugeSq_le_norm_sq (p : EuclideanSpace ℝ (Fin 3)) : gaugeSq p ≤ ‖p‖ ^ 2 := by
  have h : √((‖p‖ ^ 2) ^ 2 - 4 * p 0 ^ 2 * p 1 ^ 2) ≤ ‖p‖ ^ 2 := by
    rw [Real.sqrt_le_left (sq_nonneg _)]
    nlinarith [mul_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))]
  unfold gaugeSq
  linarith

theorem gauge_pos {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) : 0 < gauge p := by
  refine Real.sqrt_pos.2 (lt_of_lt_of_le ?_ (norm_sq_le_gaugeSq p))
  have := norm_pos_iff.2 hp
  positivity

theorem gauge_le_norm (p : EuclideanSpace ℝ (Fin 3)) : gauge p ≤ ‖p‖ :=
  le_of_sq_le_sq (by rw [gauge_sq]; exact gaugeSq_le_norm_sq p) (norm_nonneg _)

/-- The gauge is positively homogeneous. -/
theorem gauge_smul {c : ℝ} (hc : 0 ≤ c) (p : EuclideanSpace ℝ (Fin 3)) :
    gauge (c • p) = c * gauge p := by
  have hsq : gaugeSq (c • p) = c ^ 2 * gaugeSq p := by
    simp only [gaugeSq, norm_smul, Real.norm_of_nonneg hc, PiLp.smul_apply, smul_eq_mul]
    rw [show ((c * ‖p‖) ^ 2) ^ 2 - 4 * (c * p 0) ^ 2 * (c * p 1) ^ 2 =
      (c ^ 2) ^ 2 * ((‖p‖ ^ 2) ^ 2 - 4 * p 0 ^ 2 * p 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    ring
  rw [gauge, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc, gauge]

/-- The points of gauge at most one are those of the pillow body. -/
theorem gauge_le_one_iff (p : EuclideanSpace ℝ (Fin 3)) :
    gauge p ≤ 1 ↔
      p 0 ^ 2 ≤ 1 ∧ p 1 ^ 2 ≤ 1 ∧ p 2 ^ 2 ≤ (1 - p 0 ^ 2) * (1 - p 1 ^ 2) := by
  rw [gauge, Real.sqrt_le_one, gaugeSq, div_le_one two_pos]
  set r := ‖p‖ ^ 2
  set D := √(r ^ 2 - 4 * p 0 ^ 2 * p 1 ^ 2)
  have hr : r = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := norm_sq_eq p
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = r ^ 2 - 4 * p 0 ^ 2 * p 1 ^ 2 := Real.sq_sqrt (by linarith [four_mul_le p])
  constructor
  · intro h
    have hr2 : r ≤ 2 := by linarith
    have hkey : r ≤ 1 + p 0 ^ 2 * p 1 ^ 2 := by nlinarith
    have hdd : |p 0 ^ 2 - p 1 ^ 2| ≤ D := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [hr]
      nlinarith [sq_nonneg (p 2), sq_nonneg (p 0), sq_nonneg (p 1)]
    obtain ⟨ha, hb⟩ := abs_le.1 hdd
    refine ⟨by nlinarith [sq_nonneg (p 2)], by nlinarith [sq_nonneg (p 2)], ?_⟩
    rw [hr] at hkey
    linarith
  · rintro ⟨h0, h1, h2⟩
    have hkey : r ≤ 1 + p 0 ^ 2 * p 1 ^ 2 := by rw [hr]; linarith
    have hr2 : r ≤ 2 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    nlinarith

/-- The radial map that turns the gauge into the norm. -/
def radial (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (gauge p / ‖p‖) • p

/-- The inverse of the radial map. -/
def radialInv (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := (‖q‖ / gauge q) • q

theorem norm_radial (p : EuclideanSpace ℝ (Fin 3)) : ‖radial p‖ = gauge p := by
  by_cases hp : p = 0
  · subst hp
    simp [radial, gauge, gaugeSq]
  · have := norm_pos_iff.2 hp
    rw [radial, norm_smul, Real.norm_of_nonneg (div_nonneg (gauge_nonneg p) (norm_nonneg p)),
      div_mul_cancel₀ _ this.ne']

theorem radialInv_radial (p : EuclideanSpace ℝ (Fin 3)) : radialInv (radial p) = p := by
  by_cases hp : p = 0
  · subst hp
    simp [radial, radialInv]
  · have hn := norm_pos_iff.2 hp
    have hg := gauge_pos hp
    rw [radialInv, norm_radial, radial, gauge_smul (by positivity), smul_smul]
    convert one_smul ℝ p
    field_simp

theorem radial_radialInv (q : EuclideanSpace ℝ (Fin 3)) : radial (radialInv q) = q := by
  by_cases hq : q = 0
  · subst hq
    simp [radial, radialInv]
  · have hn := norm_pos_iff.2 hq
    have hg := gauge_pos hq
    rw [radial, radialInv, gauge_smul (by positivity), norm_smul,
      Real.norm_of_nonneg (by positivity), smul_smul]
    convert one_smul ℝ q
    field_simp

theorem continuous_radial : Continuous radial := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p = 0
  · subst hp
    have h0 : radial (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by simp [radial]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_radial]
    refine squeeze_zero gauge_nonneg gauge_le_norm ?_
    simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 3))
  · exact ((continuous_gauge.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hp)).smul continuousAt_id)

/-- The map of the solid torus onto the ball. -/
def ballMap (x : closedBall (0 : ℂ) 1 × Circle) : EuclideanSpace ℝ (Fin 3) :=
  radial (bodyMap x)

theorem continuous_ballMap : Continuous ballMap := continuous_radial.comp continuous_bodyMap

/-- The fibres of the map onto the ball are the orbits of the involution. -/
theorem ballMap_eq_iff (x y : closedBall (0 : ℂ) 1 × Circle) :
    ballMap x = ballMap y ↔ y = x ∨ y = flip x := by
  rw [ballMap, ballMap, (Function.LeftInverse.injective radialInv_radial).eq_iff, bodyMap_eq_iff]

/-- The map onto the ball takes its values in the ball. -/
theorem norm_ballMap_le (x : closedBall (0 : ℂ) 1 × Circle) : ‖ballMap x‖ ≤ 1 := by
  rw [ballMap, norm_radial, gauge_le_one_iff]
  exact bodyMap_mem x

/-- Every point of the ball is a value of the map. -/
theorem exists_ballMap_eq {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ ≤ 1) :
    ∃ x, ballMap x = q := by
  have h : gauge (radialInv q) ≤ 1 := by
    rw [← norm_radial, radial_radialInv]
    exact hq
  obtain ⟨h0, h1, h2⟩ := (gauge_le_one_iff _).1 h
  obtain ⟨x, hx⟩ := exists_bodyMap_eq h0 h1 h2
  exact ⟨x, by rw [ballMap, hx, radial_radialInv]⟩

/-! ### The pillowcase map -/

/-- The unnormalised pillowcase map of the torus. -/
def pillowVec (a b : Circle) : EuclideanSpace ℝ (Fin 3) :=
  vec (a : ℂ).re (b : ℂ).re ((a : ℂ).im * (b : ℂ).im)

/-- The boundary of the solid torus. -/
def boundary (a b : Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(a : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe a).le⟩, b)

theorem continuous_boundary : Continuous fun x : Circle × Circle => boundary x.1 x.2 := by
  unfold boundary
  fun_prop

theorem bodyMap_boundary (a b : Circle) : bodyMap (boundary a b) = pillowVec a b := by
  have h : semiAxis (a : ℂ).re (a : ℂ).im = 1 := by
    have hc : (a : ℂ).im ^ 2 = 1 - (a : ℂ).re ^ 2 := by linarith [circle_re_sq_add_im_sq a]
    rw [semiAxis, hc, kappaSq_add, Real.sqrt_one]
  simp [bodyMap, pillowVec, boundary, h]

theorem gauge_pillowVec (a b : Circle) : gauge (pillowVec a b) = 1 := by
  have ha := circle_re_sq_add_im_sq a
  have hb := circle_re_sq_add_im_sq b
  set A := (a : ℂ).re
  set B := (b : ℂ).re
  have hA : A ^ 2 ≤ 1 := by nlinarith
  have hB : B ^ 2 ≤ 1 := by nlinarith
  have hr : ‖pillowVec a b‖ ^ 2 = 1 + A ^ 2 * B ^ 2 := by
    rw [norm_sq_eq]
    simp only [pillowVec, vec_apply_zero, vec_apply_one, vec_apply_two, mul_pow]
    rw [show (a : ℂ).im ^ 2 = 1 - A ^ 2 by linarith, show (b : ℂ).im ^ 2 = 1 - B ^ 2 by linarith]
    ring
  rw [gauge, Real.sqrt_eq_one, gaugeSq, hr]
  simp only [pillowVec, vec_apply_zero, vec_apply_one]
  rw [show (1 + A ^ 2 * B ^ 2) ^ 2 - 4 * A ^ 2 * B ^ 2 = (1 - A ^ 2 * B ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by nlinarith)]
  ring

theorem pillowVec_ne_zero (a b : Circle) : pillowVec a b ≠ 0 := by
  intro h
  have := gauge_pillowVec a b
  rw [h] at this
  simp [gauge, gaugeSq] at this

/-- The pillowcase map of the torus onto the unit sphere of space. -/
def pillow (x : Circle × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖pillowVec x.1 x.2‖⁻¹ • pillowVec x.1 x.2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (pillowVec_ne_zero _ _))]⟩

theorem coe_pillow (x : Circle × Circle) :
    (pillow x : EuclideanSpace ℝ (Fin 3)) = ‖pillowVec x.1 x.2‖⁻¹ • pillowVec x.1 x.2 := rfl

/-- On the boundary torus the map onto the ball is the pillowcase map. -/
theorem ballMap_boundary (a b : Circle) :
    ballMap (boundary a b) = (pillow (a, b) : EuclideanSpace ℝ (Fin 3)) := by
  rw [ballMap, bodyMap_boundary, radial, gauge_pillowVec, one_div, coe_pillow]

theorem continuous_pillow : Continuous pillow :=
  Continuous.subtype_mk ((continuous_ballMap.comp continuous_boundary).congr
    fun x => ballMap_boundary x.1 x.2) _

/-- A point of the solid torus has norm one in the ball exactly on the boundary torus. -/
theorem norm_ballMap_eq_one_iff (x : closedBall (0 : ℂ) 1 × Circle) :
    ‖ballMap x‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlt : (x.1 : ℂ).re ^ 2 + (x.1 : ℂ).im ^ 2 < 1 := by
      have h1 : ‖(x.1 : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2) hne
      have h2 : ‖(x.1 : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x.1 : ℂ)]
      rw [Complex.sq_norm, Complex.normSq_apply] at h2
      nlinarith
    rw [ballMap, norm_radial] at h
    obtain ⟨-, -, h2⟩ := (gauge_le_one_iff _).1 h.le
    -- a strictly smaller body contains the point
    have hg : gaugeSq (bodyMap x) = 1 := by rw [← gauge_sq, h, one_pow]
    have hc := circle_re_sq_add_im_sq x.2
    set u := (x.1 : ℂ).re with hu
    set s := (x.1 : ℂ).im with hs
    have hq : semiAxis u s ^ 2 < 1 := by
      rw [semiAxis_sq, ← kappaSq_add u]
      have := mul_lt_mul_of_pos_right (show s ^ 2 < 1 - u ^ 2 by linarith) (axisRate_pos u)
      linarith
    rw [gaugeSq, div_eq_one_iff_eq two_ne_zero] at hg
    set r := ‖bodyMap x‖ ^ 2
    set D := √(r ^ 2 - 4 * bodyMap x 0 ^ 2 * bodyMap x 1 ^ 2)
    have hD2 : D ^ 2 = r ^ 2 - 4 * bodyMap x 0 ^ 2 * bodyMap x 1 ^ 2 :=
      Real.sq_sqrt (by linarith [four_mul_le (bodyMap x)])
    have heq : r = 1 + bodyMap x 0 ^ 2 * bodyMap x 1 ^ 2 := by
      have : D = 2 - r := by linarith
      rw [this] at hD2
      nlinarith
    have hr : r = bodyMap x 0 ^ 2 + bodyMap x 1 ^ 2 + bodyMap x 2 ^ 2 := norm_sq_eq _
    simp only [bodyMap, vec_apply_zero, vec_apply_one, vec_apply_two, mul_pow, ← hu, ← hs]
      at hr heq
    set i := (x.2 : ℂ).im
    set w := (x.2 : ℂ).re
    have hzero : s ^ 2 * i ^ 2 = (1 - u ^ 2) * (1 - semiAxis u s ^ 2 * w ^ 2) := by linarith
    by_cases hi : i = 0
    · rw [hi] at hzero hc
      have hw : w ^ 2 = 1 := by linarith
      rw [hw] at hzero
      nlinarith
    · have h1 : s ^ 2 * i ^ 2 < (1 - u ^ 2) * i ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have h2 : (1 - u ^ 2) * i ^ 2 ≤ (1 - u ^ 2) * (1 - semiAxis u s ^ 2 * w ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg w]) (by nlinarith [sq_nonneg s])
      linarith
  · intro h
    have h1 : (x.1 : ℂ).re ^ 2 + (x.1 : ℂ).im ^ 2 = 1 := by
      rw [← Real.sqrt_eq_one, ← Complex.norm_eq_sqrt_sq_add_sq, h]
    have hb : x = boundary (circlePoint _ _ h1) x.2 :=
      Prod.ext (Subtype.ext (Complex.ext rfl rfl)) rfl
    rw [hb, ballMap_boundary]
    exact mem_sphere_zero_iff_norm.1 (pillow _).2

/-- The fibres of the pillowcase map are the orbits of `(a, b) ↦ (a⁻¹, b⁻¹)`. -/
theorem pillow_eq_iff (x y : Circle × Circle) :
    pillow x = pillow y ↔ y = x ∨ y = (x.1⁻¹, x.2⁻¹) := by
  rw [Subtype.ext_iff, ← ballMap_boundary x.1 x.2, ← ballMap_boundary y.1 y.2, ballMap_eq_iff]
  refine or_congr ⟨fun h => ?_, fun h => by rw [h]⟩ ⟨fun h => ?_, fun h => ?_⟩
  · exact Prod.ext (Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) h))
      (congrArg Prod.snd h :)
  · refine Prod.ext (Circle.ext ?_) (congrArg Prod.snd h :)
    rw [Circle.coe_inv_eq_conj]
    exact congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) h
  · subst h
    exact Prod.ext (Subtype.ext (Circle.coe_inv_eq_conj _)) rfl

/-- Every point of the sphere is a value of the pillowcase map. -/
theorem pillow_surjective : Function.Surjective pillow := by
  intro q
  have hq : ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  obtain ⟨x, hx⟩ := exists_ballMap_eq hq.le
  have hw : ‖(x.1 : ℂ)‖ = 1 := (norm_ballMap_eq_one_iff x).1 (by rw [hx, hq])
  have h1 : (x.1 : ℂ).re ^ 2 + (x.1 : ℂ).im ^ 2 = 1 := by
    rw [← Real.sqrt_eq_one, ← Complex.norm_eq_sqrt_sq_add_sq, hw]
  refine ⟨(circlePoint _ _ h1, x.2), Subtype.ext ?_⟩
  rw [← ballMap_boundary, ← hx]
  congr 1

/-! ### The fixed points -/

/-- The two chords of the ball that are the images of the fixed points. -/
def chords : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 = 0 ∧ q 1 ^ 2 = 1 / 2 ∧ q 0 ^ 2 ≤ 1 / 2}

theorem flip_eq_self_iff (x : closedBall (0 : ℂ) 1 × Circle) :
    flip x = x ↔ (x.1 : ℂ).im = 0 ∧ (x.2 : ℂ).im = 0 := by
  constructor
  · intro h
    have h1 : conj (x.1 : ℂ) = (x.1 : ℂ) :=
      congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) h
    have h2 : x.2⁻¹ = x.2 := (congrArg Prod.snd h :)
    refine ⟨Complex.conj_eq_iff_im.1 h1, ?_⟩
    have := congrArg (fun z : Circle => (z : ℂ).im) h2
    simp only [circle_inv_im] at this
    linarith
  · rintro ⟨h1, h2⟩
    refine Prod.ext (Subtype.ext (Complex.conj_eq_iff_im.2 h1)) (circle_ext ?_ ?_)
    · exact circle_inv_re _
    · rw [flip_snd, circle_inv_im, h2, neg_zero]

/-- The fixed arcs go to the two chords. -/
theorem ballMap_image_fixed : ballMap '' {x | flip x = x} = chords := by
  have key : ∀ u v : ℝ, u ^ 2 ≤ 1 → v ^ 2 = kappaSq u →
      gauge (vec u v 0) = √(kappaSq u) ∧
      2 * kappaSq u ^ 2 = u ^ 2 + kappaSq u ∧ ‖vec u v 0‖ ^ 2 = u ^ 2 + kappaSq u := by
    intro u v hu hv
    have hS : √(1 + 8 * u ^ 2) ^ 2 = 1 + 8 * u ^ 2 := Real.sq_sqrt (by positivity)
    have hS1 : 1 ≤ √(1 + 8 * u ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg u])
    have hquad : 2 * kappaSq u ^ 2 = u ^ 2 + kappaSq u := by
      unfold kappaSq
      nlinarith
    have hle : u ^ 2 ≤ kappaSq u := by
      have := kappaSq_pos u
      nlinarith
    have hn : ‖vec u v 0‖ ^ 2 = u ^ 2 + kappaSq u := by
      rw [norm_sq_eq]
      simp [hv]
    refine ⟨?_, hquad, hn⟩
    rw [gauge, gaugeSq, hn]
    simp only [vec_apply_zero, vec_apply_one, hv]
    rw [show (u ^ 2 + kappaSq u) ^ 2 - 4 * u ^ 2 * kappaSq u = (kappaSq u - u ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    congr 1
    ring
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (flip_eq_self_iff x).1 hx
    set u := (x.1 : ℂ).re with hu
    have hw := ball_re_sq_add_im_sq x.1
    have hu1 : u ^ 2 ≤ 1 := by nlinarith
    have hr : (x.2 : ℂ).re ^ 2 = 1 := by
      have := circle_re_sq_add_im_sq x.2
      rw [h2] at this
      linarith
    set v := semiAxis u (x.1 : ℂ).im * (x.2 : ℂ).re with hv
    have hv2 : v ^ 2 = kappaSq u := by
      rw [hv, mul_pow, hr, semiAxis_sq, h1]
      ring
    have hb : bodyMap x = vec u v 0 := by
      rw [bodyMap, ← hu, ← hv, h1, zero_mul]
    obtain ⟨hg, hquad, hn⟩ := key u v hu1 hv2
    have hk := kappaSq_pos u
    have hne : ‖vec u v 0‖ ^ 2 ≠ 0 := by rw [hn]; positivity
    have hg2 : gauge (vec u v 0) ^ 2 = kappaSq u := by rw [hg, Real.sq_sqrt hk.le]
    simp only [chords, mem_ofPred_eq, ballMap, hb, radial, PiLp.smul_apply, vec_apply_zero,
      vec_apply_one, vec_apply_two, smul_eq_mul, mul_zero, mul_pow, div_pow, hg2, hn, true_and]
    constructor
    · rw [hv2, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  · rintro ⟨h2, h1, h0⟩
    -- the point of the fixed arcs over a point of a chord
    set a := q 0
    set c := q 1
    set u := a * √(a ^ 2 + 1 / 2) * √2 with hu
    have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hA : √(a ^ 2 + 1 / 2) ^ 2 = a ^ 2 + 1 / 2 := Real.sq_sqrt (by positivity)
    have hu2 : u ^ 2 = 2 * a ^ 4 + a ^ 2 := by
      rw [hu, mul_pow, mul_pow, hs2, hA]
      ring
    have hk : kappaSq u = a ^ 2 + 1 / 2 := by
      unfold kappaSq
      rw [hu2, show 1 + 8 * (2 * a ^ 4 + a ^ 2) = (4 * a ^ 2 + 1) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      ring
    have hu1 : u ^ 2 ≤ 1 := by nlinarith
    set e : ℝ := c * √2 with he
    have he2 : e ^ 2 = 1 := by rw [he, mul_pow, h1, hs2]; norm_num
    have hwmem : (⟨u, 0⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_mk]
      nlinarith
    have hec : e ^ 2 + (0 : ℝ) ^ 2 = 1 := by rw [he2]; ring
    refine ⟨(⟨_, hwmem⟩, circlePoint e 0 hec), (flip_eq_self_iff _).2 ⟨rfl, rfl⟩, ?_⟩
    set v := semiAxis u 0 * e
    have hv2 : v ^ 2 = kappaSq u := by
      simp only [v, mul_pow, he2, semiAxis_sq]
      ring
    have hb : bodyMap (⟨_, hwmem⟩, circlePoint e 0 hec) = vec u v 0 := by simp [bodyMap, v]
    obtain ⟨hg, hquad, hn⟩ := key u v hu1 hv2
    have hsa : semiAxis u 0 = √(a ^ 2 + 1 / 2) := by simp [semiAxis, hk]
    have hnorm : ‖vec u v 0‖ = √2 * (a ^ 2 + 1 / 2) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hn, hk, hu2, mul_pow, hs2]
      ring
    rw [ballMap, hb, radial, hg, hnorm, hk, eq_vec q, h2]
    have hpos : 0 < a ^ 2 + 1 / 2 := by positivity
    set A := √(a ^ 2 + 1 / 2) with hAdef
    rw [← hA]
    have hA0 : 0 < A := Real.sqrt_pos.2 hpos
    have hs0 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, vec_apply_zero, smul_eq_mul, hu]
      field_simp
      exact rfl
    · simp only [Fin.mk_one, PiLp.smul_apply, vec_apply_one, smul_eq_mul, v, hsa, he]
      field_simp
      exact rfl
    · simp

end Knot.TwoBridgeCover
