/-
Frames along the surfaces that are holomorphic for a moving field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnFrame

/-!
# Frames along surfaces

A curve in a three-manifold that moves with the time sweeps out a surface. If the surface is
holomorphic for the almost complex structure of a moving field, then its slopes are determined by
the field and the velocity of the curve. We find a frame of the normal planes of such a surface in
which their complex structure is the multiplication by `I`.

## Main definitions

* `SeibergWitten.HeegaardPlug.graphSlope`: the slope of the curve.
* `SeibergWitten.HeegaardPlug.graphFrame`: the frame.
* `SeibergWitten.HeegaardPlug.graphCoord`: the coordinates in the frame.
* `SeibergWitten.HeegaardPlug.graphTurn`: the complex structure of the normal planes.
* `SeibergWitten.HeegaardPlug.graphTerm`: its change, if the field and the metric change.
-/

open Complex
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The length of the tangent vector that follows the field `(v, u)`, if the curve moves with the
velocity `x`. -/
def graphScale (σ u : ℝ) (v x : ℂ) : ℝ := (1 + ‖x‖ ^ 2) / (u - σ * (conj v * x).im)

/-- The slope of the curve. -/
def graphSlope (σ u : ℝ) (v x : ℂ) : ℂ := graphScale σ u v x * v - σ * I * x

/-- The shear of the frame. -/
def graphShear (σ u : ℝ) (v x : ℂ) : ℂ := (graphScale σ u v x * v.im * v - σ * (v * x)) / u

/-- The frame. -/
def graphFrame (u : ℝ) (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (u⁻¹ : ℂ) + imCLM.smulRight (I + ζ)

/-- The coordinates in the frame. -/
def graphCoord (u : ℝ) (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (u : ℂ) + imCLM.smulRight (⟨-(u * ζ.re / (1 + ζ.im)), (1 + ζ.im)⁻¹⟩ : ℂ)

/-- The complex structure of the normal plane of the surface with the slopes `x` and `y`. -/
def graphTurn (σ u : ℝ) (v x y e : ℂ) : ℂ :=
  u * (I * e) - (conj v * e).im * y - σ * (conj v * e).re * x

/-- The change of the almost complex structure in the normal plane, if the field changes by
`(v', u')` and the quarter turn at the rate `g`. -/
def graphTerm (σ u : ℝ) (v x y g v' : ℂ) (u' : ℝ) : ℂ :=
  g * conj v + I * v' - u' * (I * y) - u * (g * conj y) + (conj v' * y).im * y +
    σ * ((conj v' * y).re + (conj v * (g * conj y)).im + u') * x

variable {σ u : ℝ} {v x : ℂ}

theorem graphFrame_apply (u : ℝ) (ζ b : ℂ) :
    graphFrame u ζ b = b.re * (u : ℂ)⁻¹ + b.im * (I + ζ) := by
  simp [graphFrame, mul_add]

theorem graphTurn_graphFrame (hσ : |σ| = 1) (hu0 : u ≠ 0) (hu : ‖v‖ ^ 2 + u ^ 2 = 1)
    (hg : u - σ * (conj v * x).im ≠ 0) (b : ℂ) :
    graphTurn σ u v x (graphSlope σ u v x) (graphFrame u (graphShear σ u v x) b) =
      graphFrame u (graphShear σ u v x) (I * b) := by
  have h1 : graphScale σ u v x * (u - σ * (conj v * x).im) = 1 + ‖x‖ ^ 2 := by
    rw [graphScale, div_mul_cancel₀ _ hg]
  have h2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have h3 : graphTurn σ u v x (graphSlope σ u v x) (u : ℂ)⁻¹ = I + graphShear σ u v x := by
    have := ofReal_ne_zero.2 hu0
    rw [← ofReal_inv]
    apply Complex.ext <;> simp [graphTurn, graphShear, graphSlope] <;> field_simp <;> ring
  have h4 (e : ℂ) : graphTurn σ u v x (graphSlope σ u v x)
      (graphTurn σ u v x (graphSlope σ u v x) e) = -e := by
    simp only [graphTurn, graphSlope]
    generalize graphScale σ u v x = c at *
    rw [Complex.sq_norm, normSq_apply] at h1 hu
    apply Complex.ext <;> simp at h1 ⊢
    · linear_combination -e.re * hu - e.re * (v.re * v.re + v.im * v.im) * h1 +
        e.re * (v.re * v.re + v.im * v.im) * (x.re * x.re + x.im * x.im) * h2
    · linear_combination -e.im * hu - e.im * (v.re * v.re + v.im * v.im) * h1 +
        e.im * (v.re * v.re + v.im * v.im) * (x.re * x.re + x.im * x.im) * h2
  have h5 (y : ℂ) (r s : ℝ) (a b : ℂ) : graphTurn σ u v x y (r * a + s * b) =
      r * graphTurn σ u v x y a + s * graphTurn σ u v x y b := by
    apply Complex.ext <;> simp [graphTurn] <;> ring
  rw [graphFrame_apply, graphFrame_apply, h5, ← h3, h4, h3]
  simp
  ring

theorem im_conj_mul_graphSlope (σ u : ℝ) (v x : ℂ) :
    (conj v * graphSlope σ u v x).im = -σ * (conj v * x).re := by
  simp [graphSlope]
  ring

theorem add_re_conj_mul_graphSlope (hσ : |σ| = 1) (hu : ‖v‖ ^ 2 + u ^ 2 = 1)
    (hg : u - σ * (conj v * x).im ≠ 0) : u + (conj v * graphSlope σ u v x).re =
      (1 + (conj v * x).re ^ 2) / (u - σ * (conj v * x).im) := by
  have h1 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rw [eq_div_iff hg]
  have h : graphScale σ u v x * (u - σ * (conj v * x).im) = 1 + ‖x‖ ^ 2 := by
    rw [graphScale, div_mul_cancel₀ _ hg]
  simp only [graphSlope]
  generalize graphScale σ u v x = c at *
  rw [Complex.sq_norm, normSq_apply] at h hu
  simp at h ⊢
  linear_combination (v.re * v.re + v.im * v.im) * h + hu -
    (v.re * x.im - v.im * x.re) ^ 2 * h1

theorem graphCoord_apply (u : ℝ) (ζ e : ℂ) : graphCoord u ζ e =
    ⟨u * (e.re - e.im * ζ.re / (1 + ζ.im)), e.im / (1 + ζ.im)⟩ := by
  apply Complex.ext <;> simp [graphCoord] <;> ring

theorem graphCoord_graphFrame (hu : u ≠ 0) {ζ : ℂ} (hζ : 1 + ζ.im ≠ 0) (b : ℂ) :
    graphCoord u ζ (graphFrame u ζ b) = b := by
  rw [graphFrame_apply, graphCoord_apply, ← ofReal_inv]
  apply Complex.ext <;> simp <;> field_simp
  ring

theorem graphFrame_graphCoord (hu : u ≠ 0) {ζ : ℂ} (hζ : 1 + ζ.im ≠ 0) (e : ℂ) :
    graphFrame u ζ (graphCoord u ζ e) = e := by
  obtain ⟨r, hr⟩ : ∃ r, e.im = r * (1 + ζ.im) := ⟨_, (div_mul_cancel₀ _ hζ).symm⟩
  have h : e.im * ζ.re / (1 + ζ.im) = r * ζ.re := by rw [hr]; field_simp
  rw [graphFrame_apply, graphCoord_apply, ← ofReal_inv, h, hr, mul_div_cancel_right₀ _ hζ]
  apply Complex.ext
  · simp
    field_simp
    ring
  · simp [hr]

/-- The slope of a curve that is holomorphic for the field `(v, u)`. -/
theorem eq_graphSlope (hσ : |σ| = 1) {c : ℝ} (hc : 0 < c) {y : ℂ} (h : c * v = y + σ * (I * x))
    (h' : c * u = 1 - σ * (conj x * y).im) :
    0 < u - σ * (conj v * x).im ∧ y = graphSlope σ u v x := by
  have h1 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have h2 : y = c * v - σ * I * x := by rw [h]; ring
  have h3 : c * (u - σ * (conj v * x).im) = 1 + ‖x‖ ^ 2 := by
    rw [mul_sub, h', h2, Complex.sq_norm, normSq_apply]
    simp
    linear_combination (x.re * x.re + x.im * x.im) * h1
  have h4 : 0 < u - σ * (conj v * x).im :=
    pos_of_mul_pos_right (h3 ▸ by positivity) hc.le
  exact ⟨h4, by rw [graphSlope, graphScale, ← h3, mul_div_cancel_right₀ _ h4.ne', h2]⟩

/-- The slope of the curve, if the field has no component along the strip. -/
theorem graphSlope_of_real {σ u : ℝ} {v x : ℂ} (hσ : |σ| = 1) (hv : v.im = 0)
    (hg : u - σ * (conj v * x).im ≠ 0) :
    (graphSlope σ u v x).im = -σ * x.re ∧ (graphSlope σ u v x).re * u -
      σ * x.im * (u + v.re * (graphSlope σ u v x).re) = v.re * (1 + x.re ^ 2) := by
  have h1 : graphScale σ u v x * (u - σ * (conj v * x).im) = 1 + ‖x‖ ^ 2 := by
    rw [graphScale, div_mul_cancel₀ _ hg]
  have h2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  simp only [graphSlope]
  generalize graphScale σ u v x = c at *
  rw [Complex.sq_norm, normSq_apply] at h1
  constructor
  · simp [hv]
  · simp [hv] at h1 ⊢
    linear_combination v.re * h1 - v.re * x.im ^ 2 * h2

section Structure

variable {c : ℝ} {ν y : ℂ} {ξ' : ℂ →L[ℝ] ℂ} {J J' : ℂ × ℂ →L[ℝ] ℂ × ℂ}

theorem lineTurn_tangent (hν : 0 < ν.im) (hc : c ≠ 0)
    (hξ : ∀ a, ξ' a = turnFrame ν (c * (a.im * x - a.re * y)))
    (hJ : ∀ a, J a = let y := lineTurn σ ν (turnFrame ν v, u) (c * a.1, a.2); (y.1 / c, y.2)) :
    (J (1, ξ' 1)).1 = ⟨(conj v * y).im, -σ * (u + (conj v * y).re)⟩ := by
  rw [hξ, hJ]
  have := ofReal_ne_zero.2 hc
  have h (r : ℝ) (z : ℂ) : z / (r : ℂ) = (r⁻¹ : ℝ) * z := by rw [ofReal_inv]; ring
  simp only [lineTurn_turnFrame hν, h]
  apply Complex.ext <;> simp <;> field_simp
  ring

theorem lineTurn_normal (hν : 0 < ν.im) (hc : c ≠ 0)
    (hξ : ∀ a, ξ' a = turnFrame ν (c * (a.im * x - a.re * y)))
    (hJ : ∀ a, J a = let y := lineTurn σ ν (turnFrame ν v, u) (c * a.1, a.2); (y.1 / c, y.2))
    (e : ℂ) : (J (0, turnFrame ν e)).2 - ξ' (J (0, turnFrame ν e)).1 =
      turnFrame ν (graphTurn σ u v x y e) := by
  have h (r : ℝ) (z : ℂ) : z / (r : ℂ) = (r⁻¹ : ℝ) * z := by rw [ofReal_inv]; ring
  simp only [hξ, hJ, lineTurn_turnFrame hν, ← map_sub, h]
  congr 1
  rw [graphTurn]
  apply Complex.ext <;> simp <;> field_simp <;> ring

theorem lineTurn_term (hc : c ≠ 0) {g v' : ℂ} {u' : ℝ}
    (hξ : ∀ a, ξ' a = turnFrame ν (c * (a.im * x - a.re * y)))
    (hJ : ∀ a b, J' (a, turnFrame ν b) =
      let y := (σ * ((conj v' * b).re + (conj v * (g * conj b)).im) * I - (conj v' * b).im -
          σ * u' * I * (c * a),
        turnFrame ν (u' * (I * b) + u * (g * conj b) + (c * a : ℂ).re * (g * conj v + I * v') -
          σ * (c * a : ℂ).im * v'))
      (y.1 / c, y.2)) :
    (J' (1, ξ' 1)).2 - ξ' (J' (1, ξ' 1)).1 = turnFrame ν (c * graphTerm σ u v x y g v' u') := by
  have h (r : ℝ) (z : ℂ) : z / (r : ℂ) = (r⁻¹ : ℝ) * z := by rw [ofReal_inv]; ring
  simp only [hξ, hJ, ← map_sub, h]
  congr 1
  rw [graphTerm]
  apply Complex.ext <;> simp <;> field_simp <;> ring

end Structure

end SeibergWitten.HeegaardPlug
