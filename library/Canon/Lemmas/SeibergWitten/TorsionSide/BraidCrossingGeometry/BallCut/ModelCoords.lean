/-
The coordinates of the model of a box as the sum at two balls.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelProfile
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.TurnCurve

/-!
# Latitude and direction

A point `(c + i S, η)` of the unit sphere off the poles and off the southern meridian `η = 0`,
`c < 0` has a latitude `x = S / ρ` and a direction `u = η / (ρ + c)`.  The gains send these to
the spread latitude `f` and a rescaled direction; an angle and a ratio send those to a point of
the sphere off the circle `ζ = 0`.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.latLong`, `BallCut.unLatLong`: latitude and direction.
* `SeibergWitten.TorsionSide.BallCut.gainMap`, `BallCut.aimPoint`: the two steps.
* `SeibergWitten.TorsionSide.BallCut.modelTurns`: the turns of the model.
* `SeibergWitten.TorsionSide.BallCut.lineSlope`, `BallCut.modelRatio`: the ratio that sends the
  turns to the straight strands.

## Main results

* `SeibergWitten.TorsionSide.BallCut.latLong_unLatLong`, `BallCut.unLatLong_latLong`: latitude
  and direction are coordinates.
-/

open Set Complex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The distance from the axis of the poles. -/
def poleDist (v : ℂ × ℂ) : ℝ :=
  √(‖v.2‖ ^ 2 + v.1.re ^ 2)

/-- Latitude and direction. -/
def latLong (v : ℂ × ℂ) : ℝ × ℂ :=
  (v.1.im / poleDist v, (poleDist v + v.1.re)⁻¹ • v.2)

/-- The share of the north of a direction. -/
def northShare (u : ℂ) : ℝ :=
  (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2)

/-- The point of given latitude and direction. -/
def unLatLong (p : ℝ × ℂ) : ℂ × ℂ :=
  ((√(1 + p.1 ^ 2))⁻¹ • ((northShare p.2 : ℂ) + p.1 * I),
    ((√(1 + p.1 ^ 2))⁻¹ * (2 / (1 + ‖p.2‖ ^ 2))) • p.2)

/-- The gains of latitude and direction. -/
def gainMap (p : ℝ × ℂ) : ℝ × ℂ :=
  (spread (axisGain (northShare p.2)) p.1, (axisGain (northShare p.2) + 1) • p.2)

/-- The point at angle `σ` over the direction `W`. -/
def aimPoint (σ : ℝ) (W : ℂ) : ℂ × ℂ :=
  ((√(1 + ‖W‖ ^ 2))⁻¹ • exp (σ * I), (√(1 + ‖W‖ ^ 2))⁻¹ • W)

/-- The size of `ζ` on a straight strand at angle `σ`. -/
def lineRadius (σ : ℝ) : ℝ :=
  (Real.cos σ + √(Real.cos σ ^ 2 + 48)) / 8

/-- The size of `η / ‖ζ‖` on a straight strand at angle `σ`. -/
def lineSlope (σ : ℝ) : ℝ :=
  √(1 - lineRadius σ ^ 2) / lineRadius σ

/-- Latitude and direction, after the gains, of the upper turn at `W = v ^ 2`. -/
def turnImage (e W : ℝ) : ℝ × ℂ :=
  gainMap (latLong (toBall (√(turnSq e W), ((√W / √(turnSq e W) : ℝ) : ℂ))))

/-- The two turns of the model, in the box. -/
def modelTurns (e : ℝ) : Set (ℝ × ℂ) :=
  {p | ∃ τ v : ℝ, (τ = 1 ∨ τ = -1) ∧
    p = (τ * √(turnSq e (v ^ 2)), ((τ * (v / √(turnSq e (v ^ 2))) : ℝ) : ℂ))}

/-- The ratio at a spread latitude: the cosine of its angle near `0`, elsewhere the one that
sends the turn to the strand. -/
def modelRatio (e R f : ℝ) : ℝ :=
  if |f| < 1 / 4 then (√(1 + f ^ 2))⁻¹
  else lineSlope (turnAngle R f) /
    ‖(turnImage e (Function.invFunOn (fun W => (turnImage e W).1) (Ioi 0) |f|)).2‖

theorem northShare_le_one (u : ℂ) : northShare u ≤ 1 := by
  rw [northShare, div_le_one (by positivity)]
  linarith [sq_nonneg ‖u‖]

theorem contDiff_northShare : ContDiff ℝ ∞ northShare :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).div (contDiff_const.add (contDiff_norm_sq ℝ))
    fun u => by positivity

theorem contDiff_unLatLong : ContDiff ℝ ∞ unLatLong := by
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => (√(1 + p.1 ^ 2))⁻¹ :=
    ((contDiff_const.add (contDiff_fst.pow 2)).sqrt fun p => by positivity).inv fun p =>
      (Real.sqrt_pos.2 (by positivity)).ne'
  refine (hn.smul ((ofRealCLM.contDiff.comp (contDiff_northShare.comp contDiff_snd)).add
    ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))).prodMk ((hn.mul
    (contDiff_const.div (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd))
      fun p => ?_)).smul contDiff_snd)
  show (1 : ℝ) + ‖p.2‖ ^ 2 ≠ 0
  positivity

theorem poleDist_unLatLong (p : ℝ × ℂ) : poleDist (unLatLong p) = (√(1 + p.1 ^ 2))⁻¹ := by
  have hn : 0 ≤ (√(1 + p.1 ^ 2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hp : (1 : ℝ) + ‖p.2‖ ^ 2 ≠ 0 := by positivity
  rw [poleDist]
  convert Real.sqrt_sq hn using 2
  simp only [unLatLong, northShare, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_re, add_re,
    ofReal_re, mul_re, I_re, I_im, ofReal_im, smul_eq_mul, mul_zero, mul_one, sub_zero, add_zero]
  field_simp
  ring

theorem latLong_unLatLong (p : ℝ × ℂ) : latLong (unLatLong p) = p := by
  have hn : 0 < (√(1 + p.1 ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hp : (1 : ℝ) + ‖p.2‖ ^ 2 ≠ 0 := by positivity
  have hre : (unLatLong p).1.re = (√(1 + p.1 ^ 2))⁻¹ * northShare p.2 := by simp [unLatLong]
  have him : (unLatLong p).1.im = (√(1 + p.1 ^ 2))⁻¹ * p.1 := by simp [unLatLong]
  rw [latLong, poleDist_unLatLong, hre, him]
  refine Prod.ext (mul_div_cancel_left₀ _ hn.ne') ?_
  show _ • (unLatLong p).2 = _
  rw [unLatLong, smul_smul, show ((√(1 + p.1 ^ 2))⁻¹ + (√(1 + p.1 ^ 2))⁻¹ * northShare p.2)⁻¹ *
      ((√(1 + p.1 ^ 2))⁻¹ * (2 / (1 + ‖p.2‖ ^ 2))) = 1 by
    rw [show (√(1 + p.1 ^ 2))⁻¹ + (√(1 + p.1 ^ 2))⁻¹ * northShare p.2 =
        (√(1 + p.1 ^ 2))⁻¹ * (2 / (1 + ‖p.2‖ ^ 2)) by
      rw [northShare]; field_simp; ring]
    exact inv_mul_cancel₀ (mul_ne_zero hn.ne' (div_ne_zero two_ne_zero hp)), one_smul]

theorem unLatLong_latLong {v : ℂ × ℂ} (hv : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1)
    (hd : 0 < poleDist v + v.1.re) : unLatLong (latLong v) = v := by
  obtain ⟨⟨c, S⟩, η⟩ := v
  set ρ := poleDist (⟨c, S⟩, η) with hρdef
  replace hd : 0 < ρ + c := hd
  have hρ2 : ρ ^ 2 = ‖η‖ ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hρ : 0 < ρ := by
    rcases (show 0 ≤ ρ from Real.sqrt_nonneg _).eq_or_lt with h | h
    · exfalso; nlinarith [sq_nonneg ‖η‖]
    · exact h
  have hS : S ^ 2 + ρ ^ 2 = 1 := by
    rw [hρ2, ← Complex.normSq_eq_norm_sq η]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, normSq_mk] at hv
    linarith
  have hn : (√(1 + (S / ρ) ^ 2))⁻¹ = ρ := by
    rw [show 1 + (S / ρ) ^ 2 = (1 / ρ) ^ 2 by field_simp; linarith,
      Real.sqrt_sq (by positivity), one_div, inv_inv]
  have hu : 1 + ‖(ρ + c)⁻¹ • η‖ ^ 2 = 2 * ρ / (ρ + c) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    linarith
  have hν : northShare ((ρ + c)⁻¹ • η) = c / ρ := by
    rw [northShare, hu, show 1 - ‖(ρ + c)⁻¹ • η‖ ^ 2 = 2 - 2 * ρ / (ρ + c) by linarith]
    field_simp
    ring
  simp only [unLatLong, latLong, ← hρdef, hn, hν, hu]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp
    field_simp
  · simp
    field_simp
  · rw [smul_smul]
    convert one_smul ℝ η
    field_simp

theorem contDiffAt_latLong {v : ℂ × ℂ} (hd : 0 < poleDist v + v.1.re) :
    ContDiffAt ℝ ∞ latLong v := by
  have hρ : ‖v.2‖ ^ 2 + v.1.re ^ 2 ≠ 0 := fun h => by
    have hre : v.1.re = 0 := by nlinarith [sq_nonneg ‖v.2‖, sq_nonneg v.1.re]
    rw [poleDist, h, hre] at hd
    simp at hd
  have hdist : ContDiffAt ℝ ∞ poleDist v :=
    ((contDiffAt_snd.norm_sq ℝ).add ((reCLM.contDiff.contDiffAt.comp v contDiffAt_fst).pow 2)).sqrt
      hρ
  exact ((imCLM.contDiff.contDiffAt.comp v contDiffAt_fst).div hdist
    (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) hρ.symm))).prodMk
      (((hdist.add (reCLM.contDiff.contDiffAt.comp v contDiffAt_fst)).inv hd.ne').smul
        contDiffAt_snd)

theorem norm_aimPoint (σ : ℝ) (W : ℂ) :
    ‖(aimPoint σ W).1‖ ^ 2 + ‖(aimPoint σ W).2‖ ^ 2 = 1 := by
  have h : (0 : ℝ) < 1 + ‖W‖ ^ 2 := by positivity
  simp only [aimPoint, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt h.le, norm_exp_ofReal_mul_I, mul_one]
  field_simp

end SeibergWitten.TorsionSide.BallCut

end
