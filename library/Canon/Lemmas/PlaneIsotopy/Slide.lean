/-
A compactly supported horizontal slide of the plane.
-/
import Canon.Lemmas.PlaneIsotopy.AxisScaling

/-!
# A horizontal slide of the plane

This file constructs an increasing diffeomorphism `PlaneIsotopy.slideFun` of the line which is the
identity outside the interval `[-13/2, 22]` and the translation by `12` on `[-11/2, -4]`, and an
isotopy of the plane, with support in the rectangle `-13/2 ≤ x ≤ 22`, `|y| ≤ b`, which preserves
the second coordinate and at time `1` moves the first coordinate of the points of the strip
`|y| ≤ a` by this diffeomorphism, for given `0 ≤ a < b`.

## Main results

* `PlaneIsotopy.slideFun`, `PlaneIsotopy.deriv_slideFun_pos`: the diffeomorphism of the line.
* `Skein.SurfaceDiagram.exists_slide_of_lt`: the isotopy of the plane.
* `Skein.SurfaceDiagram.exists_slide`: the case `a = 3/2`, `b = 2`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace PlaneIsotopy

/-- An increasing diffeomorphism of the line which is the identity for `x ≤ -13/2` and for
`22 ≤ x` and the translation by `12` on `[-11/2, -4]`: it is glued, by smooth transitions on unit
intervals, from the identity, the translation by `12`, the line of slope `1/2` through `(-3, 9)`,
and the identity again. -/
def slideFun (x : ℝ) : ℝ :=
  (1 - Real.smoothTransition (x - 21)) *
      ((1 - Real.smoothTransition (x + 4)) * (x + 12 * Real.smoothTransition (x + 13 / 2)) +
        Real.smoothTransition (x + 4) * ((x + 3) / 2 + 9)) +
    Real.smoothTransition (x - 21) * x

/-- The slide function is smooth. -/
theorem contDiff_slideFun : ContDiff ℝ ∞ slideFun := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (x - 21) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (x + 4) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have h3 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (x + 13 / 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  exact ((contDiff_const.sub h1).mul (((contDiff_const.sub h2).mul
    (contDiff_id.add (contDiff_const.mul h3))).add
      (h2.mul (((contDiff_id.add contDiff_const).div_const 2).add contDiff_const)))).add
    (h1.mul contDiff_id)

/-- The slide function is the identity up to `-13/2`. -/
theorem slideFun_of_le {x : ℝ} (h : x ≤ -13 / 2) : slideFun x = x := by
  rw [slideFun, Real.smoothTransition.zero_of_nonpos (by linarith : x - 21 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : x + 4 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : x + 13 / 2 ≤ 0)]
  ring

/-- The slide function is the translation by `12` on `[-11/2, -4]`. -/
theorem slideFun_of_mem {x : ℝ} (h : -11 / 2 ≤ x) (h' : x ≤ -4) : slideFun x = x + 12 := by
  rw [slideFun, Real.smoothTransition.zero_of_nonpos (by linarith : x - 21 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : x + 4 ≤ 0),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 13 / 2)]
  ring

/-- The slide function is the identity from `22` on. -/
theorem slideFun_of_ge {x : ℝ} (h : 22 ≤ x) : slideFun x = x := by
  rw [slideFun, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 21)]
  ring

/-- The derivative of the slide function. -/
theorem hasDerivAt_slideFun (x : ℝ) :
    HasDerivAt slideFun
      ((1 - Real.smoothTransition (x - 21)) *
          ((1 - Real.smoothTransition (x + 4)) *
              (1 + 12 * deriv Real.smoothTransition (x + 13 / 2)) +
            Real.smoothTransition (x + 4) * (1 / 2) +
            deriv Real.smoothTransition (x + 4) *
              ((x + 3) / 2 + 9 - (x + 12 * Real.smoothTransition (x + 13 / 2)))) +
        Real.smoothTransition (x - 21) +
        deriv Real.smoothTransition (x - 21) *
          (x - ((1 - Real.smoothTransition (x + 4)) *
              (x + 12 * Real.smoothTransition (x + 13 / 2)) +
            Real.smoothTransition (x + 4) * ((x + 3) / 2 + 9)))) x := by
  have hS : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y =>
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) y |>.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => Real.smoothTransition (x + 13 / 2))
      (deriv Real.smoothTransition (x + 13 / 2)) x := (hS _).comp_add_const x (13 / 2)
  have h2 : HasDerivAt (fun x : ℝ => Real.smoothTransition (x + 4))
      (deriv Real.smoothTransition (x + 4)) x := (hS _).comp_add_const x 4
  have h3 : HasDerivAt (fun x : ℝ => Real.smoothTransition (x - 21))
      (deriv Real.smoothTransition (x - 21)) x := (hS _).comp_sub_const x 21
  have hA : HasDerivAt (fun x : ℝ => x + 12 * Real.smoothTransition (x + 13 / 2))
      (1 + 12 * deriv Real.smoothTransition (x + 13 / 2)) x :=
    (hasDerivAt_id' x).add (h1.const_mul 12)
  have hl : HasDerivAt (fun x : ℝ => (x + 3) / 2 + 9) (1 / 2) x :=
    (((hasDerivAt_id' x).add_const 3).div_const 2).add_const 9
  have hB := ((h2.const_sub 1).mul hA).add (h2.mul hl)
  have hθ := ((h3.const_sub 1).mul hB).add (h3.mul (hasDerivAt_id' x))
  refine HasDerivAt.congr_deriv hθ ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- The slide function has positive derivative. -/
theorem deriv_slideFun_pos (x : ℝ) : 0 < deriv slideFun x := by
  rw [(hasDerivAt_slideFun x).deriv]
  have hd : ∀ y, 0 ≤ deriv Real.smoothTransition y := fun y =>
    Real.smoothTransition.monotone.deriv_nonneg
  have hd0 : ∀ y : ℝ, y < 0 → deriv Real.smoothTransition y = 0 := by
    intro y hy
    have h : Real.smoothTransition =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [h.deriv_eq]
    exact deriv_const y 0
  have hd1 : ∀ y : ℝ, 1 < y → deriv Real.smoothTransition y = 0 := by
    intro y hy
    have h : Real.smoothTransition =ᶠ[nhds y] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [h.deriv_eq]
    exact deriv_const y 1
  have k2 : 0 ≤ deriv Real.smoothTransition (x + 4) *
      ((x + 3) / 2 + 9 - (x + 12 * Real.smoothTransition (x + 13 / 2))) := by
    rcases lt_or_ge (x + 4) 0 with h | h
    · rw [hd0 _ h, zero_mul]
    rcases lt_or_ge 1 (x + 4) with h' | h'
    · rw [hd1 _ h', zero_mul]
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 13 / 2)]
      exact mul_nonneg (hd _) (by linarith)
  have k3 : 0 ≤ deriv Real.smoothTransition (x - 21) *
      (x - ((1 - Real.smoothTransition (x + 4)) *
          (x + 12 * Real.smoothTransition (x + 13 / 2)) +
        Real.smoothTransition (x + 4) * ((x + 3) / 2 + 9))) := by
    rcases lt_or_ge (x - 21) 0 with h | h
    · rw [hd0 _ h, zero_mul]
    rcases lt_or_ge 1 (x - 21) with h' | h'
    · rw [hd1 _ h', zero_mul]
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 4)]
      exact mul_nonneg (hd _) (by linarith)
  have s2 := Real.smoothTransition.nonneg (x + 4)
  have s2' := Real.smoothTransition.le_one (x + 4)
  have s3 := Real.smoothTransition.nonneg (x - 21)
  have s3' := Real.smoothTransition.le_one (x - 21)
  have m1 : 0 ≤ (1 - Real.smoothTransition (x + 4)) *
      (12 * deriv Real.smoothTransition (x + 13 / 2)) :=
    mul_nonneg (by linarith) (mul_nonneg (by norm_num) (hd _))
  have m2 : 0 ≤ (1 - Real.smoothTransition (x - 21)) *
      ((1 - Real.smoothTransition (x + 4)) * (12 * deriv Real.smoothTransition (x + 13 / 2)) +
        deriv Real.smoothTransition (x + 4) *
          ((x + 3) / 2 + 9 - (x + 12 * Real.smoothTransition (x + 13 / 2)))) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.smoothTransition (x - 21)) s2]

/-- The slide function is strictly increasing. -/
theorem strictMono_slideFun : StrictMono slideFun :=
  strictMono_of_deriv_pos deriv_slideFun_pos

/-- The slide function is the identity outside the interval `(-22, 22)`. -/
theorem slideFun_of_le_abs {x : ℝ} (h : 22 ≤ |x|) : slideFun x = x := by
  rcases le_abs'.1 h with h' | h'
  · exact slideFun_of_le (by linarith)
  · exact slideFun_of_ge h'

/-- The slide function is onto. -/
theorem surjective_slideFun : Function.Surjective slideFun := by
  have h := surjective_add_mul_sub contDiff_slideFun (ρ := 22) (fun x hx => slideFun_of_le_abs hx) 1
  have e : (fun x => x + 1 * (slideFun x - x)) = slideFun := by
    funext x
    ring
  rwa [e] at h

end PlaneIsotopy

namespace Skein.SurfaceDiagram

open PlaneIsotopy

/-- **A horizontal slide of the plane.**  Let `0 ≤ a < b`.  There are a compactly supported
isotopy of the plane, given as a diffeomorphism `G` of `ℝ × ℝ²` preserving the time, and an
increasing bijection `θ` of the line, the identity for `x ≤ -13/2` and for `22 ≤ x` and the
translation by `12` on `[-11/2, -4]`, such that `G` is the identity at time `0` and outside the
rectangle `-13/2 ≤ x ≤ 22`, `|y| ≤ b`, never changes the second coordinate, and at time `1` moves
the first coordinate of the points of the strip `|y| ≤ a` by `θ`. -/
theorem exists_slide_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
        (ℝ × EuclideanSpace ℝ (Fin 2))) (θ : ℝ → ℝ),
      (∀ q, (G q).1 = q.1) ∧ (∀ z, G (0, z) = (0, z)) ∧
      (∀ t z, ¬ (-13 / 2 ≤ z 0 ∧ z 0 ≤ 22 ∧ |z 1| ≤ b) → G (t, z) = (t, z)) ∧
      StrictMono θ ∧ Function.Surjective θ ∧ (∀ x, x ≤ -13 / 2 → θ x = x) ∧
      (∀ x, -11 / 2 ≤ x → x ≤ -4 → θ x = x + 12) ∧ (∀ x, 22 ≤ x → θ x = x) ∧
      (∀ z, (G (1, z)).2 1 = z 1) ∧ ∀ z, |z 1| ≤ a → (G (1, z)).2 0 = θ (z 0) := by
  have hb : 0 < b := ha.trans_lt hab
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set lam : ℝ → ℝ := fun η => Real.smoothTransition ((b ^ 2 - η ^ 2) / (b ^ 2 - a ^ 2))
    with hlamdef
  have hlamc : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hlam : ∀ y, 0 ≤ lam y ∧ lam y ≤ 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlam1 : ∀ y : ℝ, |y| ≤ a → lam y = 1 := by
    intro y hy
    have h1 : y ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ hd]
    linarith
  have hlam0 : ∀ y : ℝ, ¬ |y| ≤ b → lam y = 0 := by
    intro y hy
    have h1 : b ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ hb.le (not_le.1 hy).le 2
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨G, hG⟩ := exists_isotopy_of_bijective (h := axisShear slideFun lam 0 1)
    (contDiff_axisShear contDiff_slideFun hlamc 0 1)
    (bijective_axisShear h01 contDiff_slideFun deriv_slideFun_pos
      (fun x hx => slideFun_of_le_abs hx) hlam)
    (exists_hasFDerivAt_axisShear h01 contDiff_slideFun deriv_slideFun_pos hlamc hlam)
  refine ⟨G, slideFun, ?_, ?_, ?_, strictMono_slideFun, surjective_slideFun,
    fun x hx => slideFun_of_le hx, fun x h h' => slideFun_of_mem h h',
    fun x hx => slideFun_of_ge hx, ?_, ?_⟩
  · rintro ⟨t, z⟩
    rw [hG]
  · intro z
    rw [hG]
    simp [axisShear]
  · intro t z hz
    rw [hG]
    have h : Real.smoothTransition t * lam (z 1) * (slideFun (z 0) - z 0) = 0 := by
      by_cases h1 : |z 1| ≤ b
      · have h2 : ¬ (-13 / 2 ≤ z 0 ∧ z 0 ≤ 22) := fun h2 => hz ⟨h2.1, h2.2, h1⟩
        have h3 : slideFun (z 0) = z 0 := by
          by_cases h4 : -13 / 2 ≤ z 0
          · exact slideFun_of_ge (le_of_lt (not_le.1 fun h5 => h2 ⟨h4, h5⟩))
          · exact slideFun_of_le (le_of_lt (not_le.1 h4))
        rw [h3, sub_self, mul_zero]
      · rw [hlam0 _ h1, mul_zero, zero_mul]
    simp [axisShear, h]
  · intro z
    rw [hG]
    exact axisShear_apply_of_ne slideFun lam 1 (by decide) 1 z
  · intro z hz
    rw [hG]
    show axisShear slideFun lam 0 1 1 z 0 = slideFun (z 0)
    rw [axisShear_apply_self, Real.smoothTransition.one, hlam1 _ hz]
    ring

/-- **A horizontal slide of the plane** with support in the rectangle `-13/2 ≤ x ≤ 22`,
`|y| ≤ 2`, which at time `1` moves the first coordinate of the points of the strip `|y| ≤ 3/2`
by an increasing bijection `θ` of the line. -/
theorem exists_slide :
    ∃ (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
        (ℝ × EuclideanSpace ℝ (Fin 2))) (θ : ℝ → ℝ),
      (∀ q, (G q).1 = q.1) ∧ (∀ z, G (0, z) = (0, z)) ∧
      (∀ t z, ¬ (-13 / 2 ≤ z 0 ∧ z 0 ≤ 22 ∧ |z 1| ≤ 2) → G (t, z) = (t, z)) ∧
      StrictMono θ ∧ Function.Surjective θ ∧ (∀ x, x ≤ -13 / 2 → θ x = x) ∧
      (∀ x, -11 / 2 ≤ x → x ≤ -4 → θ x = x + 12) ∧ (∀ x, 22 ≤ x → θ x = x) ∧
      (∀ z, (G (1, z)).2 1 = z 1) ∧ ∀ z, |z 1| ≤ 3 / 2 → (G (1, z)).2 0 = θ (z 0) :=
  exists_slide_of_lt (by norm_num) (by norm_num)

end Skein.SurfaceDiagram
