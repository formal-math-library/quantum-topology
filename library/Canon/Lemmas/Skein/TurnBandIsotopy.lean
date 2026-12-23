/-
Isotopies of the turning bands of the torus chart onto bands along a horizontal circle.
-/
import Canon.Lemmas.Skein.TorusTurn
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Knot.StandardCurves

/-!
# Laying a turning band of the torus chart flat

The turning bands of `Canon.Lemmas.Skein.TorusTurn` run around a meridian of the torus chart,
the circle of radius `2` about the point `(0, 0, 4)` in the plane `y = 0`.  Here such a band is
moved by an isotopy onto a thin band along a circle about the origin in the plane `z = 0`, where
framed knots of `ℝ³` are easy to compare.

The isotopy has two steps.  The honest band and the thin band along its core with the same
transverse derivative are isotopic, since the class of a framed link depends only on the cores
and the sides (`Skein.FramedLink.isotopic_of_core_eq`).  Then the core is deformed along the
straight-line homotopy `Skein.HopfTriple.layCurve` from the meridian to the circle of radius `ρ`
in the plane `z = 0`, which is an embedded circle at every time, together with a field
`Skein.HopfTriple.layField` that stays transverse to it
(`Skein.FramedLink.bandIsotopic_curveBand_family`).

## Main results

* `Skein.HopfTriple.exists_pos_isotopic_turnBand_lay`: the general statement, for a turning band
  and a field given by two coefficient functions.
* `Skein.HopfTriple.exists_pos_isotopic_turnBand_uniform`: the band with one full right-handed
  twist around the meridian is isotopic to the thin band along the circle of radius `2` whose
  field `-cos θ e_ρ + sin θ e_z` turns once about the circle.
* `Skein.SkeinModule.mk_turnBand_flat`: the flat band around the meridian is a trivial framed
  knot, of class `-(A² + A⁻²) [∅]`.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.HopfTriple

open Skein.TorusChart

/-- The straight-line homotopy from the meridian of the torus chart to a horizontal circle: at
time `u` the point of angle `θ` is
`(1 - u) • (2 sin θ, 0, 4 + 2 cos θ) + u • (ρ cos θ, ρ sin θ, 0)`.  This is the point
`P + cos θ • A + sin θ • B` of the ellipse with centre `P = (0, 0, 4 (1 - u))` and axes
`A = (ρ u, 0, 2 (1 - u))`, `B = (2 (1 - u), ρ u, 0)`. -/
def layCurve (ρ u θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ * u * cos θ + 2 * (1 - u) * sin θ, ρ * u * sin θ, (1 - u) * (4 + 2 * cos θ)]

/-- A field along the curve `layCurve ρ u`: the combination `F u θ • N + G u θ • W` of the
vector `N = cos θ • A + sin θ • B` from the centre of the ellipse to the point of angle `θ` and of
the vector `W = (0, 1 - u, u)`, which together with the axes `A` and `B` spans `ℝ³`. -/
def layField (ρ : ℝ) (F G : ℝ → ℝ → ℝ) (u θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[F u θ * (ρ * u * cos θ + 2 * (1 - u) * sin θ), F u θ * (ρ * u * sin θ) + G u θ * (1 - u),
    F u θ * (2 * (1 - u) * cos θ) + G u θ * u]

/-- The first coordinate of a point of the homotopy `layCurve`. -/
@[simp] theorem layCurve_apply_zero (ρ u θ : ℝ) :
    layCurve ρ u θ 0 = ρ * u * cos θ + 2 * (1 - u) * sin θ := rfl

/-- The second coordinate of a point of the homotopy `layCurve`. -/
@[simp] theorem layCurve_apply_one (ρ u θ : ℝ) : layCurve ρ u θ 1 = ρ * u * sin θ := rfl

/-- The third coordinate of a point of the homotopy `layCurve`. -/
@[simp] theorem layCurve_apply_two (ρ u θ : ℝ) :
    layCurve ρ u θ 2 = (1 - u) * (4 + 2 * cos θ) := rfl

/-- The first coordinate of the field `layField`. -/
@[simp] theorem layField_apply_zero (ρ : ℝ) (F G : ℝ → ℝ → ℝ) (u θ : ℝ) :
    layField ρ F G u θ 0 = F u θ * (ρ * u * cos θ + 2 * (1 - u) * sin θ) := rfl

/-- The second coordinate of the field `layField`. -/
@[simp] theorem layField_apply_one (ρ : ℝ) (F G : ℝ → ℝ → ℝ) (u θ : ℝ) :
    layField ρ F G u θ 1 = F u θ * (ρ * u * sin θ) + G u θ * (1 - u) := rfl

/-- The third coordinate of the field `layField`. -/
@[simp] theorem layField_apply_two (ρ : ℝ) (F G : ℝ → ℝ → ℝ) (u θ : ℝ) :
    layField ρ F G u θ 2 = F u θ * (2 * (1 - u) * cos θ) + G u θ * u := rfl

/-- The homotopy is smooth in the time and the angle together. -/
theorem contDiff_layCurve (ρ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => layCurve ρ p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ * p.1 * cos p.2 + 2 * (1 - p.1) * sin p.2
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ * p.1 * sin p.2
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * (4 + 2 * cos p.2)
    fun_prop

/-- The field is smooth in the time and the angle together when its coefficients are. -/
theorem contDiff_layField (ρ : ℝ) {F G : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => layField ρ F G p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      F p.1 p.2 * (ρ * p.1 * cos p.2 + 2 * (1 - p.1) * sin p.2)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2 * (ρ * p.1 * sin p.2) + G p.1 p.2 * (1 - p.1)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      F p.1 p.2 * (2 * (1 - p.1) * cos p.2) + G p.1 p.2 * p.1
    fun_prop

/-- Each curve of the homotopy is closed. -/
theorem periodic_layCurve (ρ u : ℝ) : Function.Periodic (layCurve ρ u) (2 * π) := by
  intro θ
  simp only [layCurve, cos_add_two_pi, sin_add_two_pi]

/-- The field is periodic when its coefficients are. -/
theorem periodic_layField (ρ : ℝ) {F G : ℝ → ℝ → ℝ} {u : ℝ}
    (hF : Function.Periodic (F u) (2 * π)) (hG : Function.Periodic (G u) (2 * π)) :
    Function.Periodic (layField ρ F G u) (2 * π) := by
  intro θ
  simp only [layField, cos_add_two_pi, sin_add_two_pi, hF θ, hG θ]

/-- At every time `u ∈ [0, 1]` the curve of the homotopy is an embedded circle. -/
theorem layCurve_eq_imp {ρ u : ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : layCurve ρ u s = layCurve ρ u t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [layCurve_apply_zero, layCurve_apply_one, layCurve_apply_two] at h0 h1 h2
  have hds : u * (sin s - sin t) = 0 := by
    have : ρ * (u * (sin s - sin t)) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left hρ.ne'
  have hdc : (1 - u) * (cos s - cos t) = 0 := by linear_combination h2 / 2
  have p1 : 0 < ρ ^ 2 * u ^ 2 + (1 - u) := by
    rcases eq_or_lt_of_le hu.2 with e | e
    · subst e
      simp only [one_pow, mul_one, sub_self, add_zero]
      positivity
    · have := sq_nonneg (ρ * u)
      nlinarith
  have p2 : 0 < 2 * (1 - u) ^ 2 + u := by nlinarith [sq_nonneg (u - 3 / 4)]
  have ec : (cos s - cos t) * (ρ ^ 2 * u ^ 2 + (1 - u)) = 0 := by
    linear_combination (ρ * u) * h0 - (2 * (1 - u) * ρ) * hds + hdc
  have es : (sin s - sin t) * (2 * (1 - u) ^ 2 + u) = 0 := by
    linear_combination (1 - u) * h0 - (ρ * u) * hdc + hds
  have ec' : cos t = cos s := by
    have := (mul_eq_zero.1 ec).resolve_right p1.ne'
    linarith
  have es' : sin t = sin s := by
    have := (mul_eq_zero.1 es).resolve_right p2.ne'
    linarith
  obtain ⟨k, hk⟩ := exists_int_of_cos_eq_of_sin_eq ec' es'
  exact ⟨k, by linarith⟩

/-- The velocity of the curves of the homotopy: `-sin θ • A + cos θ • B`. -/
theorem hasDerivAt_layCurve (ρ u θ : ℝ) :
    HasDerivAt (layCurve ρ u)
      (!₂[-(ρ * u * sin θ) + 2 * (1 - u) * cos θ, ρ * u * cos θ, -((1 - u) * (2 * sin θ))] :
        EuclideanSpace ℝ (Fin 3)) θ := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · show HasDerivAt (fun s : ℝ => ρ * u * cos s + 2 * (1 - u) * sin s)
      (-(ρ * u * sin θ) + 2 * (1 - u) * cos θ) θ
    exact (((hasDerivAt_cos θ).const_mul (ρ * u)).add
      ((hasDerivAt_sin θ).const_mul (2 * (1 - u)))).congr_deriv (by ring)
  · show HasDerivAt (fun s : ℝ => ρ * u * sin s) (ρ * u * cos θ) θ
    exact (hasDerivAt_sin θ).const_mul (ρ * u)
  · show HasDerivAt (fun s : ℝ => (1 - u) * (4 + 2 * cos s)) (-((1 - u) * (2 * sin θ))) θ
    exact ((((hasDerivAt_cos θ).const_mul 2).const_add 4).const_mul (1 - u)).congr_deriv
      (by ring)

/-- At every time `u ∈ [0, 1]` the field is transverse to the curve wherever its two coefficients
do not vanish together: the vectors `A`, `B`, `W` have determinant `ρ² u³ + 4 (1 - u)³ > 0`. -/
theorem linearIndependent_lay {ρ u : ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc (0 : ℝ) 1)
    {F G : ℝ → ℝ → ℝ} {θ : ℝ} (hFG : F u θ ≠ 0 ∨ G u θ ≠ 0) :
    LinearIndependent ℝ ![deriv (layCurve ρ u) θ, layField ρ F G u θ] := by
  rw [(hasDerivAt_layCurve ρ u θ).deriv, LinearIndependent.pair_iff]
  intro α β h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    layField_apply_zero, layField_apply_one, layField_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h1 h2
  have hD : 0 < ρ ^ 2 * u ^ 3 + 4 * (1 - u) ^ 3 := by
    have hn : 0 ≤ 4 * (1 - u) ^ 3 := by
      have := pow_nonneg (sub_nonneg.2 hu.2) 3
      linarith
    rcases eq_or_lt_of_le hu.1 with e | e
    · subst e
      norm_num
    · have : 0 < ρ ^ 2 * u ^ 3 := by positivity
      linarith
  have ea : (-(α * sin θ) + β * F u θ * cos θ) * (ρ ^ 2 * u ^ 3 + 4 * (1 - u) ^ 3) = 0 := by
    linear_combination (ρ * u ^ 2) * h0 - (2 * u * (1 - u)) * h1 + (2 * (1 - u) ^ 2) * h2
  have eb : (α * cos θ + β * F u θ * sin θ) * (ρ ^ 2 * u ^ 3 + 4 * (1 - u) ^ 3) = 0 := by
    linear_combination (2 * (1 - u) ^ 2) * h0 + (ρ * u ^ 2) * h1 - (ρ * u * (1 - u)) * h2
  have ec : (β * G u θ) * (ρ ^ 2 * u ^ 3 + 4 * (1 - u) ^ 3) = 0 := by
    linear_combination (-(2 * ρ * u * (1 - u))) * h0 + (4 * (1 - u) ^ 2) * h1 +
      (ρ ^ 2 * u ^ 2) * h2
  have ea' := (mul_eq_zero.1 ea).resolve_right hD.ne'
  have eb' := (mul_eq_zero.1 eb).resolve_right hD.ne'
  have ec' := (mul_eq_zero.1 ec).resolve_right hD.ne'
  have hα : α = 0 := by
    linear_combination (-sin θ) * ea' + cos θ * eb' - α * (sin_sq_add_cos_sq θ)
  have hβF : β * F u θ = 0 := by
    linear_combination cos θ * ea' + sin θ * eb' - (β * F u θ) * (sin_sq_add_cos_sq θ)
  refine ⟨hα, ?_⟩
  rcases hFG with hf | hg
  · exact (mul_eq_zero.1 hβF).resolve_right hf
  · exact (mul_eq_zero.1 ec').resolve_right hg

/-- The transverse derivative of a turning band of the torus chart along its core: at the point
of angle `θ = 2π s` of the meridian it is a quarter of `S • e_r + (π / 5) (4 + 2 cos θ) C • e_y`,
where `e_r = (sin θ, 0, cos θ)` points away from the centre of the meridian and `C`, `S` are taken
at `10 (s - round s)`. -/
theorem fderiv_turnBand_core {C S : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S)
    (hC1 : ∀ t, 1 ≤ |t| → C t = 1) (hS1 : ∀ t, 1 ≤ |t| → S t = 0) (s : ℝ) :
    fderiv ℝ (torusChart ∘ turnCore C S) (s, 0) (0, 1) =
      !₂[S (10 * (s - round s)) / 4 * sin (2 * π * s),
        (4 + 2 * cos (2 * π * s)) * (π / 20 * C (10 * (s - round s))),
        S (10 * (s - round s)) / 4 * cos (2 * π * s)] := by
  have hd : DifferentiableAt ℝ (turnCore C S) (s, 0) :=
    (contDiff_turnCore hC hS hC1 hS1).differentiable (by simp) _
  have hv : fderiv ℝ (turnCore C S) (s, 0) (0, 1) =
      !₂[0, C (10 * (s - round s)) / 4, S (10 * (s - round s)) / 4] := by
    have h0 := hasDerivAt_line_apply hd (0, 1) 0
    have h1 := hasDerivAt_line_apply hd (0, 1) 1
    have h2 := hasDerivAt_line_apply hd (0, 1) 2
    simp only [turnCore_apply_zero, turnCore_apply_one, turnCore_apply_two, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, mul_one,
      zero_add] at h0 h1 h2
    have e0 : HasDerivAt (fun _ : ℝ => 10 * s) 0 0 := hasDerivAt_const _ _
    have e1 : HasDerivAt (fun t : ℝ => t / 4 * C (10 * (s - round s)))
        (C (10 * (s - round s)) / 4) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).div_const 4).mul_const (C (10 * (s - round s)))
      exact this.congr_deriv (by ring)
    have e2 : HasDerivAt (fun t : ℝ => t / 4 * S (10 * (s - round s)))
        (S (10 * (s - round s)) / 4) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).div_const 4).mul_const (S (10 * (s - round s)))
      exact this.congr_deriv (by ring)
    ext k
    fin_cases k
    · exact h0.unique e0
    · exact h1.unique e1
    · exact h2.unique e2
  rw [fderiv_comp _ (differentiableAt_torusChart _) hd, ContinuousLinearMap.comp_apply, hv,
    fderiv_torusChart_apply]
  have hr : radius 0 = 2 := by simp [radius]
  have ha : π * (10 * s) / 5 = 2 * π * s := by ring
  ext k
  fin_cases k
  · simp [hr, ha]
  · simp [hr, ha]
    left
    ring
  · simp [hr, ha]

/-- At time `1` the curve is the circle of radius `ρ` about the origin in the plane `z = 0`. -/
theorem layCurve_one (ρ θ : ℝ) :
    layCurve ρ 1 θ = !₂[ρ * cos θ, ρ * sin θ, 0] := by
  ext k
  fin_cases k <;> simp [layCurve]

/-- At time `1` the field is `F 1 θ` times the position vector plus `G 1 θ` times the vertical
unit vector. -/
theorem layField_one (ρ : ℝ) (F G : ℝ → ℝ → ℝ) (θ : ℝ) :
    layField ρ F G 1 θ = !₂[F 1 θ * (ρ * cos θ), F 1 θ * (ρ * sin θ), G 1 θ] := by
  ext k
  fin_cases k <;> simp [layField]

/-- **A turning band of the torus chart is isotopic to a thin band along a horizontal circle.**
Let `C`, `S` describe a turning band around the meridian of the torus chart, let `ρ > 0`, and let
`F`, `G` be smooth coefficient functions, periodic in the angle and never vanishing together for
times in `[0, 1]`, such that at time `0` the field `layField ρ F G 0` is four times the transverse
derivative of the turning band along its core.  Then for all small `w > 0`, the framed knot swept
out by the turning band is isotopic to every framed knot whose points are the
`ρ (cos θ, sin θ, 0) + a • (F 1 θ • ρ (cos θ, sin θ, 0) + G 1 θ • (0, 0, 1))` with `|a| ≤ w`. -/
theorem exists_pos_isotopic_turnBand_lay {ρ : ℝ} (hρ : 0 < ρ) {C S : ℝ → ℝ}
    (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S) (hsq : ∀ t, C t ^ 2 + S t ^ 2 = 1)
    (hC1 : ∀ t, 1 ≤ |t| → C t = 1) (hS1 : ∀ t, 1 ≤ |t| → S t = 0) {F G : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2)
    (hFp : ∀ u, Function.Periodic (F u) (2 * π)) (hGp : ∀ u, Function.Periodic (G u) (2 * π))
    (hFG : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, F u θ ≠ 0 ∨ G u θ ≠ 0)
    (hF0 : ∀ θ, F 0 θ = S (10 * (θ / (2 * π) - round (θ / (2 * π)))) / 2)
    (hG0 : ∀ θ, G 0 θ =
      π / 5 * (4 + 2 * cos θ) * C (10 * (θ / (2 * π) - round (θ / (2 * π))))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∀ L K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (L : Set (EuclideanSpace ℝ (Fin 3))) =
          bandSet (fun _ : Fin 1 => torusChart ∘ turnCore C S) →
        (K : Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ θ a : ℝ, |a| ≤ w ∧
          (!₂[ρ * cos θ, ρ * sin θ, 0] : EuclideanSpace ℝ (Fin 3)) +
            a • (!₂[F 1 θ * (ρ * cos θ), F 1 θ * (ρ * sin θ), G 1 θ] :
              EuclideanSpace ℝ (Fin 3)) = x} →
        L.IsotopicB K := by
  set Cf : ℝ → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun u _ θ => layCurve ρ u θ with hCf
  set Vf : ℝ → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u _ θ => layField ρ F G u θ with hVf
  have hCc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Cf p.1 i p.2 := fun _ => contDiff_layCurve ρ
  have hVc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Vf p.1 i p.2 :=
    fun _ => contDiff_layField ρ hF hG
  have hCp : ∀ u i, Function.Periodic (Cf u i) (2 * π) := fun u _ => periodic_layCurve ρ u
  have hVp : ∀ u i, Function.Periodic (Vf u i) (2 * π) :=
    fun u _ => periodic_layField ρ (hFp u) (hGp u)
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Cf u i s = Cf u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) :=
    fun u hu i j s t h => ⟨Subsingleton.elim i j, layCurve_eq_imp hρ hu h⟩
  have hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, LinearIndependent ℝ ![deriv (Cf u i) t, Vf u i t] :=
    fun u hu _ t => linearIndependent_lay hρ hu (hFG u hu t)
  obtain ⟨ε, hε, hband⟩ := NormalBand.exists_pos_band_family (c := Cf) (v := Vf) Real.two_pi_pos
    (fun i => (hCc i).of_le (by exact_mod_cast le_top))
    (fun i => (hVc i).of_le (by exact_mod_cast le_top)) hCp hVp hinj hind
  refine ⟨ε, hε, fun w hw hwε L K hL hK => ?_⟩
  have hCu : ∀ u i, ContDiff ℝ ∞ (Cf u i) := fun u i =>
    (hCc i).comp (contDiff_const.prodMk contDiff_id)
  have hVu : ∀ u i, ContDiff ℝ ∞ (Vf u i) := fun u i =>
    (hVc i).comp (contDiff_const.prodMk contDiff_id)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb0 : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (curveBand (Cf 0) (Vf 0) w) :=
    isBandFamily_curveBand (hCu 0) (hVu 0) (hCp 0) (hVp 0) hw hwε (hband 0 h0mem).1
      (hband 0 h0mem).2
  let K₀ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet (curveBand (Cf 0) (Vf 0) w), 1, _, hb0, rfl⟩
  have e1 : K₀.IsotopicB L := by
    refine FramedLink.isotopic_of_core_eq hb0 (isBandFamily_turnBand hC hS hsq hC1 hS1)
      (fun i s => ?_) (fun i s => ?_) rfl hL
    · rw [curveBand_zero_right]
      show torusChart (turnCore C S (s, 0)) = layCurve ρ 0 (2 * π * s)
      have ha : π * (10 * s) / 5 = 2 * π * s := by ring
      ext k
      fin_cases k <;> simp [layCurve, radius, ha]
    · refine ⟨1 / (4 * w), by positivity, 0, ?_⟩
      have hpi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
      have hs : 2 * π * s / (2 * π) = s := mul_div_cancel_left₀ s hpi
      rw [fderiv_turnBand_core hC hS hC1 hS1 s,
        (hasFDerivAt_curveBand (hCu 0) (hVu 0) w i (s, 0)).fderiv]
      simp only [ContinuousLinearMap.comp_apply, bandScale_apply, NormalBand.bandDeriv_apply,
        mul_zero, zero_smul, zero_add, mul_one, hVf]
      ext k
      fin_cases k
      · simp [hF0, hs]
        field_simp
      · simp [hF0, hG0, hs]
        field_simp
        ring
      · simp [hF0, hs]
        field_simp
  have e2 : K₀.BandIsotopic K := by
    refine FramedLink.bandIsotopic_curveBand_family hCc hVc hCp hVp hw hwε hband rfl
      (hK.trans ?_)
    rw [bandSet_curveBand _ _ hw]
    ext x
    constructor
    · rintro ⟨θ, a, ha, rfl⟩
      exact ⟨0, θ, a, ha, by simp only [hCf, hVf, layCurve_one, layField_one]⟩
    · rintro ⟨-, θ, a, ha, rfl⟩
      exact ⟨θ, a, ha, by simp only [hCf, hVf, layCurve_one, layField_one]⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ e1) e2.isotopic

/-- A continuous choice of the angle of a turning band with one full twist, as a function of the
angle `θ` along the meridian: if `ψ` is `0` before `-1` and `2π` after `1`, then
`twistLift ψ θ` is `ψ (10 (x - round x))` plus `2π round x`, where `x = θ / 2π`.  It grows by
`2π` when `θ` does. -/
def twistLift (ψ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ + (ψ (10 * (θ / (2 * π) - round (θ / (2 * π)))) -
    2 * π * (θ / (2 * π) - round (θ / (2 * π))))

/-- The lifted angle is a smooth function. -/
theorem contDiff_twistLift {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ t, t ≤ -1 → ψ t = 0)
    (h1 : ∀ t, 1 ≤ t → ψ t = 2 * π) : ContDiff ℝ ∞ (twistLift ψ) := by
  have hper : ContDiff ℝ ∞ fun τ : ℝ =>
      (fun x : ℝ => ψ (10 * x) - 2 * π * x) (τ - round τ) := by
    refine Real.contDiff_comp_sub_round (f := fun x : ℝ => ψ (10 * x) - 2 * π * x)
      ((hψ.comp (contDiff_const.mul contDiff_id)).sub (contDiff_const.mul contDiff_id))
      (by norm_num : (1 / 10 : ℝ) < 1 / 2) fun x hx1 hx2 => ?_
    show ψ (10 * (x - 1)) - 2 * π * (x - 1) = ψ (10 * x) - 2 * π * x
    rw [h0 _ (by linarith), h1 _ (by linarith)]
    ring
  exact contDiff_id.add (hper.comp (contDiff_id.div_const (2 * π)))

/-- The lifted angle grows by a full turn along the meridian. -/
theorem twistLift_add_two_pi (ψ : ℝ → ℝ) (θ : ℝ) :
    twistLift ψ (θ + 2 * π) = twistLift ψ θ + 2 * π := by
  have hpi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  have e : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by
    field_simp
  unfold twistLift
  rw [e, round_add_one]
  push_cast
  ring_nf

/-- The lifted angle differs from the periodic angle by a multiple of a full turn. -/
theorem twistLift_eq (ψ : ℝ → ℝ) (θ : ℝ) :
    twistLift ψ θ = ψ (10 * (θ / (2 * π) - round (θ / (2 * π)))) +
      (round (θ / (2 * π)) : ℤ) * (2 * π) := by
  have hpi : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  unfold twistLift
  field_simp
  ring

/-- The cosine of the lifted angle is the cosine of the periodic angle. -/
theorem cos_twistLift (ψ : ℝ → ℝ) (θ : ℝ) :
    cos (twistLift ψ θ) = cos (ψ (10 * (θ / (2 * π) - round (θ / (2 * π))))) := by
  rw [twistLift_eq, Real.cos_add_int_mul_two_pi]

/-- The sine of the lifted angle is the sine of the periodic angle. -/
theorem sin_twistLift (ψ : ℝ → ℝ) (θ : ℝ) :
    sin (twistLift ψ θ) = sin (ψ (10 * (θ / (2 * π) - round (θ / (2 * π))))) := by
  rw [twistLift_eq, Real.sin_add_int_mul_two_pi]

/-- **The band with one full twist around the meridian, laid flat.**  Let `ψ` be a smooth angle
equal to `0` before `-1` and to `2π` after `1`, so that the turning band with cross-sections along
`(cos ψ, sin ψ)` makes one full right-handed turn about its core.  For all small `w > 0`, the
framed knot it sweeps out is isotopic to every framed knot whose points are the
`(2 cos θ, 2 sin θ, 0) + a • (-cos θ • e_ρ + sin θ • e_z)` with `|a| ≤ w`, where
`e_ρ = (cos θ, sin θ, 0)` and `e_z = (0, 0, 1)`: the thin band along the circle of radius `2`
whose field turns once about the circle.  The angle of the field is deformed linearly from the
lifted angle `twistLift ψ θ` to `θ - π / 2`. -/
theorem exists_pos_isotopic_turnBand_uniform {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ t, t ≤ -1 → ψ t = 0) (h1 : ∀ t, 1 ≤ t → ψ t = 2 * π) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∀ L' K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (fun _ : Fin 1 =>
          torusChart ∘ turnCore (fun t => cos (ψ t)) fun t => sin (ψ t)) →
        (K : Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ θ a : ℝ, |a| ≤ w ∧
          (!₂[2 * cos θ, 2 * sin θ, 0] : EuclideanSpace ℝ (Fin 3)) +
            a • (!₂[-(cos θ * cos θ), -(cos θ * sin θ), sin θ] :
              EuclideanSpace ℝ (Fin 3)) = x} →
        L'.IsotopicB K := by
  have hκ : ∀ θ : ℝ, 0 < π / 5 * (4 + 2 * cos θ) := fun θ => by
    have := neg_one_le_cos θ
    have := pi_pos
    have h : 0 < 4 + 2 * cos θ := by linarith
    positivity
  have hcs : ∀ t : ℝ, 1 ≤ |t| → cos (ψ t) = 1 ∧ sin (ψ t) = 0 := fun t ht => by
    rcases le_abs'.1 ht with h | h
    · rw [h0 t h, cos_zero, sin_zero]
      exact ⟨rfl, rfl⟩
    · rw [h1 t h, cos_two_pi, sin_two_pi]
      exact ⟨rfl, rfl⟩
  have hΘ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * twistLift ψ p.2 + p.1 * (p.2 - π / 2) := by
    have := (contDiff_twistLift hψ h0 h1).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact ((contDiff_const.sub contDiff_fst).mul this).add
      (contDiff_fst.mul (contDiff_snd.sub contDiff_const))
  have hΘp : ∀ u θ : ℝ, (1 - u) * twistLift ψ (θ + 2 * π) + u * (θ + 2 * π - π / 2) =
      (1 - u) * twistLift ψ θ + u * (θ - π / 2) + 2 * π := fun u θ => by
    rw [twistLift_add_two_pi]
    ring
  obtain ⟨ε, hε, hiso⟩ := exists_pos_isotopic_turnBand_lay (ρ := 2) (by norm_num)
    (C := fun t => cos (ψ t)) (S := fun t => sin (ψ t)) (Real.contDiff_cos.comp hψ)
    (Real.contDiff_sin.comp hψ) (fun t => cos_sq_add_sin_sq _) (fun t ht => (hcs t ht).1)
    (fun t ht => (hcs t ht).2)
    (F := fun u θ => sin ((1 - u) * twistLift ψ θ + u * (θ - π / 2)) / 2)
    (G := fun u θ => ((1 - u) * (π / 5 * (4 + 2 * cos θ)) + u) *
      cos ((1 - u) * twistLift ψ θ + u * (θ - π / 2)))
    ((Real.contDiff_sin.comp hΘ).div_const 2)
    (ContDiff.mul (by fun_prop) (Real.contDiff_cos.comp hΘ))
    (fun u θ => by
      show sin ((1 - u) * twistLift ψ (θ + 2 * π) + u * (θ + 2 * π - π / 2)) / 2 = _
      rw [hΘp, sin_add_two_pi])
    (fun u θ => by
      show ((1 - u) * (π / 5 * (4 + 2 * cos (θ + 2 * π))) + u) *
        cos ((1 - u) * twistLift ψ (θ + 2 * π) + u * (θ + 2 * π - π / 2)) = _
      rw [hΘp, cos_add_two_pi, cos_add_two_pi])
    (fun u hu θ => by
      by_cases hs : sin ((1 - u) * twistLift ψ θ + u * (θ - π / 2)) = 0
      · right
        have hc : cos ((1 - u) * twistLift ψ θ + u * (θ - π / 2)) ≠ 0 := fun hc => by
          have := sin_sq_add_cos_sq ((1 - u) * twistLift ψ θ + u * (θ - π / 2))
          rw [hs, hc] at this
          norm_num at this
        have h1 := hκ θ
        have hpos : 0 < (1 - u) * (π / 5 * (4 + 2 * cos θ)) + u := by
          rcases eq_or_lt_of_le hu.1 with e | e
          · subst e
            simpa using h1
          · have : 0 ≤ (1 - u) * (π / 5 * (4 + 2 * cos θ)) :=
              mul_nonneg (sub_nonneg.2 hu.2) h1.le
            linarith
        exact mul_ne_zero hpos.ne' hc
      · left
        exact div_ne_zero hs (by norm_num))
    (fun θ => by simp [sin_twistLift])
    (fun θ => by simp [cos_twistLift])
  refine ⟨ε, hε, fun w hw hwε L' K hL' hK => hiso w hw hwε L' K hL' (hK.trans ?_)⟩
  have e : ∀ θ : ℝ, (!₂[-(cos θ * cos θ), -(cos θ * sin θ), sin θ] : EuclideanSpace ℝ (Fin 3)) =
      !₂[sin ((1 - 1) * twistLift ψ θ + 1 * (θ - π / 2)) / 2 * (2 * cos θ),
        sin ((1 - 1) * twistLift ψ θ + 1 * (θ - π / 2)) / 2 * (2 * sin θ),
        ((1 - 1) * (π / 5 * (4 + 2 * cos θ)) + 1) *
          cos ((1 - 1) * twistLift ψ θ + 1 * (θ - π / 2))] := fun θ => by
    have e1 : (1 - 1) * twistLift ψ θ + 1 * (θ - π / 2) = θ - π / 2 := by ring
    rw [e1, sin_sub_pi_div_two, cos_sub_pi_div_two]
    ext k
    fin_cases k <;> simp
    · ring
    · ring
  simp only [e]

end Skein.HopfTriple

namespace Skein.SkeinModule

open Skein.TorusChart Skein.HopfTriple

/-- **The flat band around a meridian of the torus chart is a trivial framed knot**: its class in
the skein module of `ℝ³` is `-(A² + A⁻²) [∅]`.  The band is laid onto a thin vertical cylinder over
the circle of radius `3/2`, which is a thinner copy of the tilted band of angle `π / 2`. -/
theorem mk_turnBand_flat (R : Type*) [CommRing R] (A : Rˣ)
    {L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (fun _ : Fin 1 => torusChart ∘ turnCore (fun _ => 1) fun _ => 0)) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) := by
  have hκ : ∀ θ : ℝ, 0 < π / 5 * (4 + 2 * cos θ) := fun θ => by
    have := neg_one_le_cos θ
    have := pi_pos
    have h : 0 < 4 + 2 * cos θ := by linarith
    positivity
  obtain ⟨ε, hε, hiso⟩ := exists_pos_isotopic_turnBand_lay (ρ := 3 / 2) (by norm_num)
    (C := fun _ => 1) (S := fun _ => 0) contDiff_const contDiff_const (fun t => by norm_num)
    (fun _ _ => rfl) (fun _ _ => rfl) (F := fun _ _ => 0)
    (G := fun u θ => (1 - u) * (π / 5 * (4 + 2 * cos θ)) + u) contDiff_const (by fun_prop)
    (fun u θ => rfl) (fun u θ => by simp only [cos_add_two_pi])
    (fun u hu θ => Or.inr (by
      have h1 := hκ θ
      rcases eq_or_lt_of_le hu.1 with e | e
      · subst e
        simpa using h1.ne'
      · have : 0 ≤ (1 - u) * (π / 5 * (4 + 2 * cos θ)) :=
          mul_nonneg (sub_nonneg.2 hu.2) h1.le
        exact (by linarith : 0 < (1 - u) * (π / 5 * (4 + 2 * cos θ)) + u).ne'))
    (fun θ => by simp) (fun θ => by simp)
  set c : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun _ θ => !₂[3 / 2 * cos θ, 3 / 2 * sin θ, 0] with hc
  set v : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ => !₂[0, 0, 1] with hv
  have hcv : curveBand c v (1 / 2) = fun _ : Fin 1 => fun p => id (tiltedBand (π / 2) p) := by
    funext i p
    rw [id, tiltedBand_pi_div_two]
    ext k
    fin_cases k <;> simp [curveBand, hc, hv]
    ring
  have hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (curveBand c v (1 / 2)) := by
    rw [hcv]
    exact isBandFamily_tiltedBand (π / 2)
  set w : ℝ := min ε (1 / 2) with hw
  have hw0 : 0 < w := lt_min hε (by norm_num)
  have hwε : w ≤ ε := min_le_left _ _
  have hw2 : w ≤ 1 / 2 := min_le_right _ _
  let K₁ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet (curveBand c v (1 / 2)), 1, _, hb, rfl⟩
  let K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet (curveBand c v w), 1, _, isBandFamily_curveBand_of_le hw0 hw2 hb, rfl⟩
  have e1 : L.IsotopicB K := by
    refine hiso w hw0 hwε L K hL ?_
    show bandSet (curveBand c v w) = _
    rw [bandSet_curveBand _ _ hw0]
    ext x
    constructor
    · rintro ⟨-, θ, a, ha, rfl⟩
      exact ⟨θ, a, ha, by simp [hc, hv]⟩
    · rintro ⟨θ, a, ha, rfl⟩
      exact ⟨0, θ, a, ha, by simp [hc, hv]⟩
  have e2 : K₁.BandIsotopic K := FramedLink.bandIsotopic_curveBand_of_le hw0 hw2 hb rfl rfl
  rw [mk_eq_of_isotopic _ R A e1, ← mk_eq_of_isotopic _ R A e2.isotopic]
  exact mk_tiltedBand _ R A isOrientedBall_id (π / 2) (congrArg bandSet hcv)

end Skein.SkeinModule
