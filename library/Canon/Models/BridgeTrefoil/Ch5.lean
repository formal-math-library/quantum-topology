import Canon.Models.BridgeTrefoil.Statement

noncomputable section

open Function Set Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace BridgeTrefoil

open TrefoilR3

/-- A point of `ℝ³` of height `0` whose horizontal part has norm `1` lies on the plane
circle. -/
theorem mem_range_circleR3 {y : ℝ³} (h2 : y 2 = 0) (h : y 0 ^ 2 + y 1 ^ 2 = 1) :
    y ∈ range circleR3 := by
  have hn : ‖(⟨y 0, y 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [h, Real.sqrt_one]
  refine ⟨⟨⟨y 0, y 1⟩, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact h2.symm

/-- The squares of the two horizontal coordinates of a point of the plane circle add to `1`. -/
theorem circleR3_sq_add_sq (z : Circle) : circleR3 z 0 ^ 2 + circleR3 z 1 ^ 2 = 1 := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  show (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1
  nlinarith

/-- Half the round width is the square root of `(c - a)(b - c)`. -/
theorem roundWidth_half (a b c : ℝ) : roundWidth a b c / 2 = √((c - a) * (b - c)) := by
  rw [roundWidth]
  ring

/-- (5b) holds: an affine homeomorphism of `ℝ³` carries the round lens over `[a, b]` onto the
plane circle. -/
theorem holds_owed_5b_affine_circle : owed_5b_affine_circle := by
  intro a b hab
  have hr0 : 0 < (b - a) / 2 := by linarith
  set r : ℝ := (b - a) / 2 with hr
  set μ : ℝ := (a + b) / 2 with hμ
  let Φ : ℝ³ ≃ₜ ℝ³ :=
    { toFun := fun x => !₂[x 0 / r, (x 2 - μ) / r, x 1]
      invFun := fun y => !₂[r * y 0, y 2, r * y 1 + μ]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp <;> field_simp
        ring
      right_inv := fun y => by
        ext i
        fin_cases i <;> simp <;> field_simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨Φ, ?_⟩
  rw [Homeomorph.image_eq_preimage_symm]
  ext y
  change (!₂[r * y 0, y 2, r * y 1 + μ] : ℝ³) ∈ lensSet (roundWidth a b) a b ↔
    y ∈ range circleR3
  have hr2 : r ^ 2 ≠ 0 := by positivity
  constructor
  · intro hx
    have key : ∀ (s : ℝ) (c : ℝ), c ∈ Icc a b →
        lift3 ((s * roundWidth a b c / 2 : ℝ) : ℂ) c = !₂[r * y 0, y 2, r * y 1 + μ] →
        s ^ 2 = 1 → y ∈ range circleR3 := by
      intro s c hc hx hs
      have e0 : s * roundWidth a b c / 2 = r * y 0 := congrArg (· 0) hx
      have e1 : (0 : ℝ) = y 2 := congrArg (· 1) hx
      have e2 : c = r * y 1 + μ := congrArg (· 2) hx
      have hX : 0 ≤ (c - a) * (b - c) := mul_nonneg (by linarith [hc.1]) (by linarith [hc.2])
      have hsq : (roundWidth a b c / 2) ^ 2 = (c - a) * (b - c) := by
        rw [roundWidth_half, Real.sq_sqrt hX]
      refine mem_range_circleR3 e1.symm ?_
      have h' : r ^ 2 * (y 0 ^ 2 + y 1 ^ 2) = r ^ 2 * 1 := by
        have e0' : (r * y 0) ^ 2 = (c - a) * (b - c) := by
          rw [← e0, ← hsq]
          linear_combination (roundWidth a b c / 2) ^ 2 * hs
        have e2' : r * y 1 = c - μ := by linarith
        have : (r * y 0) ^ 2 + (r * y 1) ^ 2 = r ^ 2 := by
          rw [e0', e2', hr, hμ]
          ring
        linear_combination this
      exact mul_left_cancel₀ hr2 h'
    rcases hx with ⟨c, hc, hx⟩ | ⟨c, hc, hx⟩
    · refine key (-1) c hc ?_ (by norm_num)
      rw [← hx]
      congr 1
      push_cast
      ring
    · refine key 1 c hc ?_ (by norm_num)
      rw [← hx]
      congr 1
      push_cast
      ring
  · rintro ⟨z, rfl⟩
    have hpq := circleR3_sq_add_sq z
    set p : ℝ := circleR3 z 0 with hp
    set q : ℝ := circleR3 z 1 with hq
    have h2 : circleR3 z 2 = 0 := rfl
    have hq1 : q ^ 2 ≤ 1 := by nlinarith
    have hqa : -1 ≤ q ∧ q ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
    set c : ℝ := r * q + μ with hc
    have hcI : c ∈ Icc a b := ⟨by nlinarith, by nlinarith⟩
    have hX : (c - a) * (b - c) = (r * |p|) ^ 2 := by
      rw [mul_pow, sq_abs, hc, hr, hμ]
      have : p ^ 2 = 1 - q ^ 2 := by linarith
      rw [this]
      ring
    have hw : roundWidth a b c / 2 = r * |p| := by
      rw [roundWidth_half, hX, Real.sqrt_sq (by positivity)]
    rcases le_or_gt 0 p with hp0 | hp0
    · refine Or.inr ⟨c, hcI, ?_⟩
      have hw' : roundWidth a b c / 2 = r * p := by rw [hw, abs_of_nonneg hp0]
      ext i
      fin_cases i
      · show ((roundWidth a b c : ℂ) / 2).re = r * p
        rw [← hw']
        simp
      · show ((roundWidth a b c : ℂ) / 2).im = circleR3 z 2
        rw [h2]
        simp
      · show c = r * q + μ
        rfl
    · refine Or.inl ⟨c, hcI, ?_⟩
      have hw' : roundWidth a b c / 2 = -(r * p) := by rw [hw, abs_of_neg hp0]; ring
      ext i
      fin_cases i
      · show (-((roundWidth a b c : ℂ) / 2)).re = r * p
        have : (-((roundWidth a b c : ℂ) / 2)).re = -(roundWidth a b c / 2) := by simp
        rw [this, hw']
        ring
      · show (-((roundWidth a b c : ℂ) / 2)).im = circleR3 z 2
        rw [h2]
        simp
      · show c = r * q + μ
        rfl

end BridgeTrefoil
