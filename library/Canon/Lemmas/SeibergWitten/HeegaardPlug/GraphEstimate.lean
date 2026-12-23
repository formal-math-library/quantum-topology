/-
The frame of the normal planes of a surface in its linearised equation.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphFrame

/-!
# Changes of the frame

The frame of the normal planes changes along the surface that a curve sweeps out. In the linearised
equation of the surface this gives a term of order zero. We show that it is near that of a wall.

## Main definition

* `SeibergWitten.HeegaardPlug.graphRate`: the rate at which the frame changes.
-/

open Complex
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The derivative of `turnFrame ν ∘ graphFrame u ζ` in the frame `turnFrame ν`, if the quarter turn
changes at the rate `g`. -/
def graphRate (u u' : ℝ) (ζ ζ' g b : ℂ) : ℂ :=
  frameRate g (graphFrame u ζ b) + (b.im * ζ' - b.re * (u' / u ^ 2 : ℝ))

variable {σ u u' μ α C : ℝ} {v x ζ ζ' g : ℂ}

theorem graphCoord_graphRate (hu : u ≠ 0) (hζ : 1 + ζ.im ≠ 0) (u' : ℝ) (ζ' g b : ℂ) :
    graphCoord u ζ (graphRate u u' ζ ζ' g b) = -b.re * (g.im / 2 + u' / u) + b.im *
      ⟨u * (g.re * (1 + ζ.im) + ζ'.re - g.im * ζ.re - ζ'.im / (1 + ζ.im) * ζ.re),
        g.im / 2 + ζ'.im / (1 + ζ.im)⟩ := by
  obtain ⟨r, rfl⟩ : ∃ r, u' = r * u ^ 2 := ⟨u' / u ^ 2, by field_simp⟩
  have hr : r * u ^ 2 / u = r * u := by field_simp
  rw [graphCoord_apply, graphRate, graphFrame_apply, frameRate, ← ofReal_inv,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hu), ← ofReal_div, hr]
  apply Complex.ext
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

theorem graphCoord_graphTurn (hσ : |σ| = 1) (hu0 : u ≠ 0) (hu : ‖v‖ ^ 2 + u ^ 2 = 1)
    (hg : u - σ * (conj v * x).im ≠ 0) (hζ : 1 + (graphShear σ u v x).im ≠ 0) (e : ℂ) :
    graphCoord u (graphShear σ u v x) (graphTurn σ u v x (graphSlope σ u v x) e) =
      I * graphCoord u (graphShear σ u v x) e := by
  conv_lhs => rw [← graphFrame_graphCoord hu0 hζ e]
  rw [graphTurn_graphFrame hσ hu0 hu hg, graphCoord_graphFrame hu0 hζ]

theorem norm_graphCoord_le (hu : |u| ≤ 1) (hζ : ‖ζ‖ ≤ 1 / 2) (e : ℂ) :
    ‖graphCoord u ζ e‖ ≤ 4 * ‖e‖ := by
  have h1 : |ζ.im| ≤ 1 / 2 := (abs_im_le_norm ζ).trans hζ
  have h2 : |ζ.re| ≤ 1 / 2 := (abs_re_le_norm ζ).trans hζ
  have h3 : 1 / 2 ≤ 1 + ζ.im := by linarith [neg_le_of_abs_le h1]
  have h4 := abs_re_le_norm e
  have h5 := abs_im_le_norm e
  have h6 : |e.im / (1 + ζ.im)| ≤ 2 * ‖e‖ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + ζ.im), div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg e]
  have h7 : |u * (e.re - e.im * ζ.re / (1 + ζ.im))| ≤ 2 * ‖e‖ := by
    rw [abs_mul, mul_div_right_comm]
    calc _ ≤ 1 * (‖e‖ + 2 * ‖e‖ * (1 / 2)) := by
          gcongr
          refine (abs_sub _ _).trans (add_le_add h4 ?_)
          rw [abs_mul]
          gcongr
      _ = 2 * ‖e‖ := by ring
  rw [graphCoord_apply]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  linarith

theorem norm_graph_sub_le (hσ : |σ| = 1) (hu : u ∈ Set.Icc (1 / 2) 1) (hv : ‖v‖ ^ 2 + u ^ 2 = 1)
    (h : u - σ * (conj v * x).im ≠ 0) (hμ : 0 < μ) (hC : 1 ≤ C) (hζ : graphShear σ u v x = ζ)
    (hζ1 : ‖ζ‖ ≤ 1 / 2) (hζ2 : ‖ζ‖ ≤ C * μ) (hα : |α| ≤ C * μ) (hg : ‖g‖ ≤ C / μ)
    (hu' : |u'| ≤ C / μ) (hζ' : ‖ζ'‖ ≤ C) (hgu : |g.re * (u - 1)| ≤ C) {θ : ℂ →L[ℝ] ℂ}
    (hθ : ‖θ 1‖ ≤ C) (hθI : ‖θ I + u' / u ^ 2‖ ≤ C) {m c : ℝ} (hm : |m - (g.im / 2 + u' / u)| ≤ C)
    (hc : |2 * c - g.re| ≤ C) (b : ℂ) :
    ‖(1 + α * I)⁻¹ * graphCoord u ζ (graphTurn σ u v x (graphSlope σ u v x)
      (graphRate u u' ζ ζ' g b) - α * graphRate u u' ζ ζ' g b + θ b) -
        (c * (b - conj b) - m * I * conj b)‖ ≤
        20 * C ^ 2 * ‖b‖ := by
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have hi : |ζ.im| ≤ 1 / 2 := (abs_im_le_norm ζ).trans hζ1
  have hζ0 : 1 / 2 ≤ 1 + ζ.im := by linarith [neg_le_of_abs_le hi]
  have hα1 : (1 + α * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  set ε := ζ'.im / (1 + ζ.im) with hε
  set X := u * (g.re * (1 + ζ.im) + ζ'.re - g.im * ζ.re - ε * ζ.re) with hX
  set k := g.im / 2 + u' / u with hk
  have h1 : (1 + α * I)⁻¹ * graphCoord u ζ (graphTurn σ u v x (graphSlope σ u v x)
      (graphRate u u' ζ ζ' g b) - α * graphRate u u' ζ ζ' g b + θ b) -
        (c * (b - conj b) - m * I * conj b) =
      b.re * ((m - k) * I) + b.im * ((X - 2 * c) * I + (m - k) - ε +
        α * I * (1 + α * I)⁻¹ * (u' / u)) + (1 + α * I)⁻¹ * graphCoord u ζ
          (b.re * θ 1 + b.im * (θ I + u' / u ^ 2)) := by
    have hw := inv_mul_cancel₀ hα1
    have h3 : graphCoord u ζ (θ b) = graphCoord u ζ (b.re * θ 1 + b.im * (θ I + u' / u ^ 2)) -
        b.im * (u' / u) := by
      have h4 : graphCoord u ζ ((u' / u ^ 2 : ℝ) : ℂ) = u' / u := by
        rw [graphCoord_apply, ← ofReal_div]
        apply Complex.ext
        · rw [ofReal_re, ofReal_im, ofReal_re]
          field_simp
          ring
        · simp only [ofReal_im, zero_div]
      have h5 : b.re * θ 1 + b.im * (θ I + u' / u ^ 2) = θ b + b.im * (u' / u ^ 2 : ℝ) := by
        rw [map_eq_re_im θ b]
        push_cast
        ring
      rw [h5, map_add, map_ofReal_mul, h4, add_sub_cancel_right]
    have h5 := graphCoord_graphTurn hσ hu0 hv h (by rw [hζ]; linarith)
      (graphRate u u' ζ ζ' g b)
    rw [hζ] at h5
    rw [map_add, map_sub, h5, map_ofReal_mul, h3, graphCoord_graphRate hu0 (by linarith)]
    generalize (1 + α * I : ℂ)⁻¹ = w at *
    have h6 : (⟨u * (g.re * (1 + ζ.im) + ζ'.re - g.im * ζ.re - ε * ζ.re), g.im / 2 + ε⟩ : ℂ) =
        X + (g.im / 2 + ε : ℝ) * I := by
      rw [← mk_eq_add_mul_I]
    rw [← hε, h6]
    have h7 : conj b = b.re - b.im * I := by apply Complex.ext <;> simp
    have h8 : b - (b.re - b.im * I) = 2 * b.im * I := by
      apply Complex.ext <;> simp
      ring
    rw [h7, h8, hk]
    push_cast
    linear_combination (norm := ring_nf) (I * (-b.re * (g.im / 2 + u' / u) + b.im *
      (X + (g.im / 2 + ε) * I)) - b.im * (u' / u)) * hw
    simp only [I_sq, I_pow_three]
    ring
  have hb1 := abs_re_le_norm b
  have hb2 := abs_im_le_norm b
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  have hw : ‖(1 + α * I : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ((le_abs_self _).trans ?_)
    simpa using abs_re_le_norm (1 + α * I : ℂ)
  have h2 : |ε| ≤ 2 * C := by
    rw [hε, abs_div, abs_of_pos (by linarith : 0 < 1 + ζ.im), div_le_iff₀ (by linarith)]
    refine ((abs_im_le_norm ζ').trans hζ').trans ?_
    linarith [mul_le_mul_of_nonneg_left hζ0 (by linarith : 0 ≤ 2 * C)]
  have h3 (a b : ℝ) (ha : |a| ≤ C / μ) (hb : |b| ≤ C * μ) : |a * b| ≤ C ^ 2 := by
    rw [abs_mul]
    calc _ ≤ C / μ * (C * μ) := by gcongr
      _ = C ^ 2 := by field_simp
  have h4 : |X - 2 * c| ≤ 6 * C ^ 2 := by
    have e : X - 2 * c = g.re * (u - 1) - (2 * c - g.re) + u * (g.re * ζ.im + ζ'.re - g.im * ζ.re -
      ε * ζ.re) := by rw [hX]; ring
    have e1 := h3 _ _ ((abs_re_le_norm g).trans hg) ((abs_im_le_norm ζ).trans hζ2)
    have e2 := h3 _ _ ((abs_im_le_norm g).trans hg) ((abs_re_le_norm ζ).trans hζ2)
    have e3 : |ε * ζ.re| ≤ 2 * C * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul h2 ((abs_re_le_norm ζ).trans hζ1) (abs_nonneg _) (by linarith)
    have e4 : |g.re * ζ.im + ζ'.re - g.im * ζ.re - ε * ζ.re| ≤
        C ^ 2 + C + C ^ 2 + 2 * C * (1 / 2) :=
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add e1 ((abs_re_le_norm ζ').trans hζ'))) e2)) e3)
    have e5 : |u * (g.re * ζ.im + ζ'.re - g.im * ζ.re - ε * ζ.re)| ≤ 1 * (C ^ 2 + C + C ^ 2 +
        2 * C * (1 / 2)) := by
      rw [abs_mul, abs_of_pos (by linarith [hu.1] : 0 < u)]
      exact mul_le_mul hu.2 e4 (abs_nonneg _) zero_le_one
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hgu hc))
      e5).trans ?_)
    linarith
  have h5 : ‖α * I * (1 + α * I)⁻¹ * (u' / u)‖ ≤ 2 * C ^ 2 := by
    have e : |u' * α| ≤ C ^ 2 := h3 _ _ hu' hα
    have e1 : |u⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_pos (by linarith [hu.1] : 0 < u)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hu.1])
    calc _ = |u' * α| * |u⁻¹| * ‖(1 + α * I : ℂ)⁻¹‖ := by
          simp only [norm_mul, norm_div, norm_real, norm_I, Real.norm_eq_abs, abs_mul, abs_inv]
          ring
      _ ≤ C ^ 2 * 2 * 1 := by gcongr
      _ = 2 * C ^ 2 := by ring
  rw [h1]
  have h6 : ‖b.re * ((m - k) * I) + b.im * ((X - 2 * c) * I + (m - k) - ε +
      α * I * (1 + α * I)⁻¹ * (u' / u))‖ ≤ 12 * C ^ 2 * ‖b‖ := by
    have e1 : ‖((m - k) * I : ℂ)‖ ≤ C := by simpa [← ofReal_sub] using hm
    have e2 : ‖((X - 2 * c) * I : ℂ)‖ ≤ 6 * C ^ 2 := by
      rw [norm_mul, norm_I, mul_one]
      exact_mod_cast h4
    have e3 : ‖(m - k : ℂ)‖ ≤ C := by simpa [← ofReal_sub] using hm
    have e4 : ‖(ε : ℂ)‖ ≤ 2 * C := by simpa using h2
    have e5 := norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le e2 e3) e4) h5
    refine (norm_add_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le hb1) e1)
      (norm_mul_le_of_le ((norm_real _).trans_le hb2) e5)).trans ?_
    calc _ = (8 * C ^ 2 + 4 * C) * ‖b‖ := by ring
      _ ≤ 12 * C ^ 2 * ‖b‖ := by gcongr; linarith
  have h7 : ‖(1 + α * I)⁻¹ * graphCoord u ζ (b.re * θ 1 + b.im * (θ I + u' / u ^ 2))‖ ≤
      8 * C ^ 2 * ‖b‖ := by
    have e1 := norm_add_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le hb1) hθ)
      (norm_mul_le_of_le ((norm_real _).trans_le hb2) hθI)
    refine (norm_mul_le_of_le hw ((norm_graphCoord_le (by rw [abs_of_pos] <;> linarith [hu.1, hu.2])
      hζ1 _).trans (mul_le_mul_of_nonneg_left e1 (by norm_num)))).trans ?_
    calc _ = 8 * C * ‖b‖ := by ring
      _ ≤ 8 * C ^ 2 * ‖b‖ := by gcongr
  refine (norm_add_le_of_le h6 h7).trans_eq (by ring)

end SeibergWitten.HeegaardPlug
