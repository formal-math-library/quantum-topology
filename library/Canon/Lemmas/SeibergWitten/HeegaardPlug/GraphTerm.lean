/-
Bounds for the change of the almost complex structure across a surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphFrame

/-!
# The almost complex structure across a surface

We bound the change of the almost complex structure in the normal planes of the surface that a curve
sweeps out. In a neck the field changes fast. Then the change is known up to a bounded error.
-/

open Complex Set
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ u u' μ C : ℝ} {v x y g v' ζ : ℂ}

theorem norm_graphTerm_le (hσ : |σ| = 1) (hC : 1 ≤ C) (hv : ‖v‖ ≤ 1) (hu : |u| ≤ 1) (hx : ‖x‖ ≤ C)
    (hy : ‖y‖ ≤ C) (hg : ‖g‖ ≤ C) (hv' : ‖v'‖ ≤ C) (hu' : |u'| ≤ C) :
    ‖graphTerm σ u v x y g v' u'‖ ≤ 10 * C ^ 3 := by
  have hσ' : ‖(σ : ℂ)‖ = 1 := by rw [norm_real, Real.norm_eq_abs, hσ]
  have h1 : ‖g * conj v‖ ≤ C * 1 := norm_mul_le_of_le hg ((norm_conj v).trans_le hv)
  have h2 : ‖I * v'‖ ≤ 1 * C := norm_mul_le_of_le norm_I.le hv'
  have h3 : ‖u' * (I * y)‖ ≤ C * (1 * C) :=
    norm_mul_le_of_le ((norm_real _).trans_le hu') (norm_mul_le_of_le norm_I.le hy)
  have h4 : ‖g * conj y‖ ≤ C * C := norm_mul_le_of_le hg ((norm_conj y).trans_le hy)
  have h5 : ‖u * (g * conj y)‖ ≤ 1 * (C * C) := norm_mul_le_of_le ((norm_real _).trans_le hu) h4
  have h6 : ‖conj v' * y‖ ≤ C * C := norm_mul_le_of_le ((norm_conj v').trans_le hv') hy
  have h7 : ‖((conj v' * y).im : ℂ) * y‖ ≤ C * C * C :=
    norm_mul_le_of_le ((norm_real _).trans_le ((abs_im_le_norm _).trans h6)) hy
  have h8 : ‖((conj v' * y).re + (conj v * (g * conj y)).im + u' : ℂ)‖ ≤ C * C + 1 * (C * C) + C :=
    norm_add_le_of_le (norm_add_le_of_le ((norm_real _).trans_le ((abs_re_le_norm _).trans h6))
      ((norm_real _).trans_le ((abs_im_le_norm _).trans
        (norm_mul_le_of_le ((norm_conj v).trans_le hv) h4)))) ((norm_real _).trans_le hu')
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
    (norm_add_le_of_le h1 h2) h3) h5) h7) (norm_mul_le_of_le (norm_mul_le_of_le hσ'.le h8)
      hx)).trans ?_
  have h9 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have h10 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  calc _ = 2 * C + 3 * C ^ 2 + 3 * C ^ 3 := by ring
    _ ≤ _ := by linarith

/-- In the neck the field changes fast along the curve, and so does the almost complex structure. -/
theorem norm_graphTerm_add_le {c l : ℝ} (hσ : |σ| = 1) (hC : 1 ≤ C) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hv : v.im = 0) (hu : u ∈ Icc (1 / 2) 1) (hvu : ‖v‖ ^ 2 + u ^ 2 = 1)
    (hg : u - σ * (conj v * x).im ≠ 0) (hx : ‖x‖ ≤ C * μ) (hy : ‖graphSlope σ u v x‖ ≤ C)
    (hζ : ‖ζ‖ ≤ C * μ) (hu' : |u'| ≤ C / μ) (hl : c * l = u' * (1 + ζ.im)) :
    ‖c * graphTerm σ u v x (graphSlope σ u v x) 0 (l * I) 0 + u' / u ^ 2‖ ≤ 23 * C ^ 4 := by
  obtain ⟨h1, h2⟩ := graphSlope_of_real hσ hv hg
  set y := graphSlope σ u v x
  have h3 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have h4 : v.re ^ 2 = 1 - u ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hv] at hvu
    linarith
  have h5 : graphTerm σ u v x y 0 (l * I) 0 = -l * (1 + y.re * y + x.re * x) := by
    have e1 : (conj (l * I : ℂ) * y).im = -l * y.re := by simp
    have e2 : (conj (l * I : ℂ) * y).re = l * (-σ * x.re) := by rw [← h1]; simp
    rw [graphTerm, e1, e2]
    have e3 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast h3
    push_cast
    simp only [zero_mul, mul_zero, zero_im, ofReal_zero, add_zero]
    linear_combination -l * x.re * x * e3 + l * I_sq
  have h6 : c * graphTerm σ u v x y 0 (l * I) 0 + u' / u ^ 2 =
      -u' * ((y.re ^ 2 - v.re ^ 2 / u ^ 2 : ℝ) + ((y.re * y.im : ℝ) * I + x.re * x) +
        ζ.im * (1 + y.re * y + x.re * x)) := by
    have e1 : (c * l : ℂ) = u' * (1 + ζ.im) := by exact_mod_cast hl
    have e2 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0
    have e3 : (y.re * y : ℂ) = (y.re ^ 2 : ℝ) + (y.re * y.im : ℝ) * I := by
      push_cast
      linear_combination -(y.re : ℂ) * re_add_im y
    rw [h5, h4, e3]
    push_cast
    field_simp
    linear_combination -(1 + y.re * (y.re + y.im * I) + x.re * x) * u ^ 2 * e1
  have h7 : |u⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos (by linarith [hu.1] : 0 < u)]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hu.1])
  have h8 : ‖v‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg v)).1 (by linarith [sq_nonneg u])
  have hv1 : |v.re| ≤ 1 := (abs_re_le_norm v).trans h8
  have hx1 : |x.re| ≤ C * μ := (abs_re_le_norm x).trans hx
  have hx2 : |x.im| ≤ C * μ := (abs_im_le_norm x).trans hx
  have hy1 : |y.re| ≤ C := (abs_re_le_norm y).trans hy
  have hu1 : |u| ≤ 1 := by rw [abs_of_pos] <;> linarith [hu.1, hu.2]
  have hm {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hCμ : C * μ ≤ C := mul_le_of_le_one_right (by linarith) hμ1
  have h9 : |y.re - v.re / u| ≤ 6 * C ^ 2 * μ := by
    have e1 : y.re - v.re / u = (v.re * (x.re * x.re) + σ * (x.im * (u + v.re * y.re))) * u⁻¹ := by
      field_simp
      linear_combination h2
    rw [e1]
    refine (hm ((abs_add_le _ _).trans (add_le_add (hm hv1 (hm hx1 (hx1.trans hCμ))) (hm hσ.le
      (hm hx2 ((abs_add_le _ _).trans (add_le_add hu1 (hm hv1 hy1))))))) h7).trans ?_
    calc _ = 4 * (C ^ 2 * μ) + 2 * (C * μ) := by ring
      _ ≤ 4 * (C ^ 2 * μ) + 2 * (C ^ 2 * μ) := by
          gcongr
          exact le_self_pow₀ hC two_ne_zero
      _ = _ := by ring
  have h10 : |y.re ^ 2 - v.re ^ 2 / u ^ 2| ≤ 18 * C ^ 3 * μ := by
    have e1 : y.re ^ 2 - v.re ^ 2 / u ^ 2 = (y.re - v.re / u) * (y.re + v.re * u⁻¹) := by
      field_simp
      ring
    rw [e1]
    refine (hm h9 ((abs_add_le _ _).trans (add_le_add hy1 (hm hv1 h7)))).trans ?_
    calc _ = 6 * (C ^ 3 * μ) + 12 * (C ^ 2 * μ) := by ring
      _ ≤ 6 * (C ^ 3 * μ) + 12 * (C ^ 3 * μ) := by gcongr; norm_num
      _ = _ := by ring
  have h11 : |y.im| ≤ C * μ := by rw [h1, abs_mul, abs_neg, hσ, one_mul]; exact hx1
  have h12 : ‖(y.re * y.im : ℝ) * I‖ ≤ C * (C * μ) := by
    rw [norm_mul, norm_I, mul_one]
    exact (norm_real _).trans_le (hm hy1 h11)
  have h13 : ‖(x.re : ℂ) * x‖ ≤ C * (C * μ) :=
    norm_mul_le_of_le ((norm_real _).trans_le (hx1.trans hCμ)) hx
  have h14 : ‖(ζ.im * (1 + y.re * y + x.re * x) : ℂ)‖ ≤ C * μ * (1 + C * C + C * C) :=
    norm_mul_le_of_le ((norm_real _).trans_le ((abs_im_le_norm ζ).trans hζ)) (norm_add_le_of_le
      (norm_add_le_of_le norm_one.le (norm_mul_le_of_le ((norm_real _).trans_le hy1) hy))
        (h13.trans (by gcongr)))
  rw [h6]
  refine (norm_mul_le_of_le ((norm_neg _).trans_le ((norm_real _).trans_le hu')) (norm_add_le_of_le
    (norm_add_le_of_le ((norm_real _).trans_le h10) (norm_add_le_of_le h12 h13)) h14)).trans ?_
  calc _ = 20 * C ^ 4 + 2 * C ^ 3 + C ^ 2 := by field_simp; ring
    _ ≤ 20 * C ^ 4 + 2 * C ^ 4 + C ^ 4 := by gcongr <;> norm_num
    _ = _ := by ring

/-- The same, for both vectors of the frame. -/
theorem norm_neckTerm_sub_le {l : ℝ} (hσ : |σ| = 1) (hC : 1 ≤ C) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hv : v.im = 0) (hu : u ∈ Icc (1 / 2) 1) (hvu : ‖v‖ ^ 2 + u ^ 2 = 1)
    (hg : u - σ * (conj v * x).im ≠ 0) (hx : ‖x‖ ≤ C * μ) (hy : ‖graphSlope σ u v x‖ ≤ C)
    (hζ : ‖ζ‖ ≤ C * μ) (hl : |l| ≤ C / μ) {b : ℂ} (hb : b = 1 ∨ b = I) :
    ‖graphTerm σ u v x (graphSlope σ u v x) 0 ((-((graphFrame u ζ b).im * l) : ℝ) * I) 0 -
      (b.im * (l / u ^ 2) : ℝ)‖ ≤ 23 * C ^ 4 := by
  obtain rfl | rfl := hb
  · rw [graphFrame_apply, ← ofReal_inv]
    simp [graphTerm]
    positivity
  · have h := norm_graphTerm_add_le (c := 1) (l := -((1 + ζ.im) * l)) (u' := -l) hσ hC hμ hμ1 hv hu
      hvu hg hx hy hζ (by rwa [abs_neg]) (by ring)
    rw [graphFrame_apply]
    convert h using 2
    simp [neg_div, sub_eq_add_neg]

end SeibergWitten.HeegaardPlug
