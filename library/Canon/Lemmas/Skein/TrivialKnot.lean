/-
The trivial framed knot in a coordinate ball, with the framing of a vertical cylinder.
-/
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The trivial framed knot as a vertical cylinder

The relation removing a trivial component of a framed link is stated for the standard flat
annulus in a coordinate ball.  A curve of a surface `F` that bounds a disc gives, in the
thickened surface `F × ℝ`, a vertical cylinder instead.  This file joins the two by an explicit
isotopy of bands: the annulus around the circle of radius `3/2` is tilted from the horizontal
position to the vertical one.

## Main definitions and results

* `Skein.tiltedBand a`: the band around the circle of radius `3/2` in `ℝ³` whose cross-sections
  make the angle `a` with the horizontal plane.
* `Skein.isBandFamily_tiltedBand`: it is an embedded annulus.
* `Skein.SkeinModule.mk_tiltedBand`: in the skein module, the class of the image of a tilted band
  under an oriented coordinate ball is `-(A² + A⁻²)` times the class of the empty link.
* `Skein.ballReflection`: the reflection `(x, y, z) ↦ (x, -y, z)` of `ℝ³`; it reverses the
  standard orientation and maps every tilted band onto itself.
* `Skein.SkeinModule.mk_tiltedBand_of_bijective`: the same value for the image of a tilted band
  under any smooth map of `ℝ³` with invertible differential that is injective on the standard
  cube, whether it preserves or reverses orientation.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein

/-- The band in `ℝ³` around the circle of radius `3/2` in the plane `z = 0` whose cross-sections
are segments of length `1` making the angle `a` with that plane: the point `(s, t)` goes to
`(ρ cos 2πs, ρ sin 2πs, (t / 2) sin a)` with `ρ = 3/2 + (t / 2) cos a`.  For `a = 0` this is the
standard flat annulus, for `a = π / 2` a vertical cylinder. -/
def tiltedBand (a : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 / 2 + p.2 / 2 * cos a) * cos (2 * π * p.1),
    (3 / 2 + p.2 / 2 * cos a) * sin (2 * π * p.1), p.2 / 2 * sin a]

/-- The radius of a point of a tilted band is at least `1`. -/
theorem one_le_tiltedBand_radius {a t : ℝ} (ht : |t| ≤ 1) : 1 ≤ 3 / 2 + t / 2 * cos a := by
  have h1 := abs_cos_le_one a
  have h2 : |t * cos a| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ ht (abs_nonneg _) h1
  rw [abs_le] at h2
  linarith [h2.1]

/-- Two points of the strip with the same image under a tilted band have the same second
coordinate, and first coordinates differing by an integer. -/
theorem tiltedBand_eq_imp {a s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : tiltedBand a (s, t) = tiltedBand a (s', t')) : t = t' ∧ ∃ k : ℤ, s' = s + k := by
  have e0 : (3 / 2 + t / 2 * cos a) * cos (2 * π * s) =
      (3 / 2 + t' / 2 * cos a) * cos (2 * π * s') :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have e1 : (3 / 2 + t / 2 * cos a) * sin (2 * π * s) =
      (3 / 2 + t' / 2 * cos a) * sin (2 * π * s') :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have e2 : t / 2 * sin a = t' / 2 * sin a :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have hρ := one_le_tiltedBand_radius (a := a) ht
  have hρ' := one_le_tiltedBand_radius (a := a) ht'
  set ρ := 3 / 2 + t / 2 * cos a with hρdef
  set ρ' := 3 / 2 + t' / 2 * cos a with hρ'def
  have hsq : ρ ^ 2 = ρ' ^ 2 := by
    have h1 := cos_sq_add_sin_sq (2 * π * s)
    have h2 := cos_sq_add_sin_sq (2 * π * s')
    calc ρ ^ 2 = (ρ * cos (2 * π * s)) ^ 2 + (ρ * sin (2 * π * s)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, h1, mul_one]
      _ = (ρ' * cos (2 * π * s')) ^ 2 + (ρ' * sin (2 * π * s')) ^ 2 := by rw [e0, e1]
      _ = ρ' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, h2, mul_one]
  have hρeq : ρ = ρ' := by
    have := sq_eq_sq_iff_abs_eq_abs ρ ρ' |>.1 hsq
    rwa [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this
  have hc : (t - t') * cos a = 0 := by
    have : ρ - ρ' = 0 := sub_eq_zero.2 hρeq
    rw [hρdef, hρ'def] at this
    linarith
  have hs : (t - t') * sin a = 0 := by linarith
  have htt : t = t' := by
    have h3 := cos_sq_add_sin_sq a
    have : (t - t') * (cos a ^ 2 + sin a ^ 2) = 0 := by
      have e : (t - t') * (cos a ^ 2 + sin a ^ 2) =
        (t - t') * cos a * cos a + (t - t') * sin a * sin a := by ring
      rw [e, hc, hs]; ring
    rw [h3, mul_one] at this
    exact sub_eq_zero.1 this
  refine ⟨htt, ?_⟩
  rw [← hρeq] at e0 e1
  have hρ0 : ρ ≠ 0 := by linarith
  have c0 := mul_left_cancel₀ hρ0 e0
  have c1 := mul_left_cancel₀ hρ0 e1
  have hang := Real.Angle.cos_sin_inj c0 c1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  refine ⟨-k, ?_⟩
  have hpi := Real.pi_pos
  have : 2 * π * (s - s') = 2 * π * k := by linarith
  have := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) this
  push_cast
  linarith

/-- If the differential at `p` of a map from the plane to `ℝ³` kills the vector `v`, then each
coordinate of the map has derivative zero along the line through `p` with direction `v`. -/
theorem hasDerivAt_apply_line_of_fderiv_eq_zero {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {p v : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (hv : fderiv ℝ f p v = 0) (i : Fin 3) :
    HasDerivAt (fun τ : ℝ => f (p + τ • v) i) 0 0 := by
  have hℓ : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h1 : HasFDerivAt f (fderiv ℝ f p) ((fun τ : ℝ => p + τ • v) 0) := by
    simpa using hf.hasFDerivAt
  have h2 := h1.comp_hasDerivAt 0 hℓ
  rw [hv] at h2
  have h3 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    0 h2
  exact h3

/-- The tilted band is smooth in the angle and the point of the plane together. -/
theorem contDiff_tiltedBand :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => tiltedBand q.1 q.2) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (3 / 2 + q.2.2 / 2 * cos q.1) * cos (2 * π * q.2.1)
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (3 / 2 + q.2.2 / 2 * cos q.1) * sin (2 * π * q.2.1)
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 / 2 * sin q.1
    fun_prop

/-- Each tilted band is a smooth map. -/
theorem contDiff_tiltedBand_apply (a : ℝ) : ContDiff ℝ ∞ (tiltedBand a) :=
  contDiff_tiltedBand.comp (contDiff_const.prodMk contDiff_id)

/-- Each tilted band is a differentiable map. -/
theorem differentiable_tiltedBand (a : ℝ) : Differentiable ℝ (tiltedBand a) :=
  (contDiff_tiltedBand_apply a).differentiable (by simp)

/-- The differential of a tilted band is injective at every point of the strip. -/
theorem injective_fderiv_tiltedBand {a s t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ (tiltedBand a) (s, t)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨v₁, v₂⟩ := v
  have hρ := one_le_tiltedBand_radius (a := a) ht
  set ρ := 3 / 2 + t / 2 * cos a with hρdef
  have key := hasDerivAt_apply_line_of_fderiv_eq_zero (differentiable_tiltedBand a (s, t)) hv
  -- the radius and the angle along the line
  have hr : HasDerivAt (fun τ : ℝ => 3 / 2 + (t + τ * v₂) / 2 * cos a) (v₂ / 2 * cos a) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_add t).div_const 2).mul_const (cos a)
      |>.const_add (3 / 2)
    simpa using this
  have hθ : HasDerivAt (fun τ : ℝ => 2 * π * (s + τ * v₁)) (2 * π * v₁) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add s).const_mul (2 * π)
    simpa using this
  have h0 : HasDerivAt (fun τ : ℝ => (3 / 2 + (t + τ * v₂) / 2 * cos a) * cos (2 * π * (s + τ * v₁)))
      (v₂ / 2 * cos a * cos (2 * π * s) + ρ * (-sin (2 * π * s) * (2 * π * v₁))) 0 := by
    have := hr.fun_mul hθ.cos
    simpa [hρdef] using this
  have h1 : HasDerivAt (fun τ : ℝ => (3 / 2 + (t + τ * v₂) / 2 * cos a) * sin (2 * π * (s + τ * v₁)))
      (v₂ / 2 * cos a * sin (2 * π * s) + ρ * (cos (2 * π * s) * (2 * π * v₁))) 0 := by
    have := hr.fun_mul hθ.sin
    simpa [hρdef] using this
  have h2 : HasDerivAt (fun τ : ℝ => (t + τ * v₂) / 2 * sin a) (v₂ / 2 * sin a) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_add t).div_const 2).mul_const (sin a)
    simpa using this
  have k0 := (key 0).unique (by simpa [tiltedBand] using h0)
  have k1 := (key 1).unique (by simpa [tiltedBand] using h1)
  have k2 := (key 2).unique (by simpa [tiltedBand] using h2)
  have hcs := cos_sq_add_sin_sq (2 * π * s)
  have hcs' := cos_sq_add_sin_sq a
  -- radial and angular parts
  have hrad : v₂ / 2 * cos a = 0 := by
    have : v₂ / 2 * cos a * (cos (2 * π * s) ^ 2 + sin (2 * π * s) ^ 2) = 0 := by
      linear_combination (-cos (2 * π * s)) * k0 - sin (2 * π * s) * k1
    rwa [hcs, mul_one] at this
  have hang : ρ * (2 * π * v₁) = 0 := by
    have : ρ * (2 * π * v₁) * (cos (2 * π * s) ^ 2 + sin (2 * π * s) ^ 2) = 0 := by
      linear_combination sin (2 * π * s) * k0 - cos (2 * π * s) * k1
    rwa [hcs, mul_one] at this
  have hv₂ : v₂ = 0 := by
    have : v₂ / 2 * (cos a ^ 2 + sin a ^ 2) = 0 := by
      linear_combination cos a * hrad - sin a * k2
    rw [hcs', mul_one] at this
    linarith
  have hv₁ : v₁ = 0 := by
    have hpi := Real.pi_pos
    have h3 : ρ * (2 * π) ≠ 0 := by positivity
    have : ρ * (2 * π) * v₁ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h3
  rw [hv₁, hv₂]
  rfl

/-- A tilted band has period `1` in the first variable. -/
theorem tiltedBand_add_one (a s t : ℝ) : tiltedBand a (s + 1, t) = tiltedBand a (s, t) := by
  simp only [tiltedBand, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- Each tilted band is an embedded annulus in `ℝ³`. -/
theorem isBandFamily_tiltedBand (a : ℝ) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun _ : Fin 1 => tiltedBand a := by
  refine ⟨fun _ => ?_, fun _ s t => tiltedBand_add_one a s t, fun _ s t ht => ?_,
    fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim i j, tiltedBand_eq_imp ht ht' h⟩,
    fun _ s t _ => BoundarylessManifold.isInteriorPoint⟩
  · exact (contDiff_tiltedBand_apply a).contMDiff
  · rw [mfderiv_eq_fderiv]
    exact injective_fderiv_tiltedBand ht

/-- The tilted bands lie in the standard ball. -/
theorem tiltedBand_mem_standardBall (a : ℝ) {s t : ℝ} (ht : |t| ≤ 1) :
    tiltedBand a (s, t) ∈ standardBall := by
  have hρ := one_le_tiltedBand_radius (a := a) ht
  have hρ2 : 3 / 2 + t / 2 * cos a ≤ 2 := by
    have h1 := abs_cos_le_one a
    have h2 : |t * cos a| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ ht (abs_nonneg _) h1
    rw [abs_le] at h2
    linarith [h2.2]
  intro k
  fin_cases k
  · show |(3 / 2 + t / 2 * cos a) * cos (2 * π * s)| ≤ 3
    rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith [abs_cos_le_one (2 * π * s), abs_nonneg (cos (2 * π * s))]
  · show |(3 / 2 + t / 2 * cos a) * sin (2 * π * s)| ≤ 3
    rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith [abs_sin_le_one (2 * π * s), abs_nonneg (sin (2 * π * s))]
  · show |t / 2 * sin a| ≤ 3
    rw [abs_mul]
    have h1 := abs_sin_le_one a
    have h2 : |t / 2| ≤ 1 := by
      rw [abs_div, abs_two]
      linarith
    nlinarith [abs_nonneg (sin a), abs_nonneg (t / 2)]

/-- The tilted band of angle `0` sweeps out the standard flat annulus. -/
theorem bandSet_tiltedBand_zero :
    bandSet (fun _ : Fin 1 => tiltedBand 0) = standardAnnulus := by
  ext p
  simp only [bandSet, mem_ofPred_eq, standardAnnulus]
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    have h1 := cos_sq_add_sin_sq (2 * π * s)
    rw [abs_le] at ht
    have e0 : tiltedBand 0 (s, t) 0 = (3 / 2 + t / 2) * cos (2 * π * s) := by
      simp [tiltedBand]
    have e1 : tiltedBand 0 (s, t) 1 = (3 / 2 + t / 2) * sin (2 * π * s) := by
      simp [tiltedBand]
    have e2 : tiltedBand 0 (s, t) 2 = 0 := by
      simp [tiltedBand]
    have e3 : tiltedBand 0 (s, t) 0 * tiltedBand 0 (s, t) 0 +
        tiltedBand 0 (s, t) 1 * tiltedBand 0 (s, t) 1 = (3 / 2 + t / 2) ^ 2 := by
      rw [e0, e1]
      linear_combination (3 / 2 + t / 2) ^ 2 * h1
    refine ⟨e2, ?_, ?_⟩
    · rw [e3]; nlinarith [ht.1, ht.2]
    · rw [e3]; nlinarith [ht.1, ht.2]
  · rintro ⟨h2, h3, h4⟩
    set z : ℂ := ⟨p 0, p 1⟩ with hz
    have hn : ‖z‖ ^ 2 = p 0 * p 0 + p 1 * p 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hn1 : 1 ≤ ‖z‖ := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [norm_nonneg z]
    have hn2 : ‖z‖ ≤ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn1
      linarith
    refine ⟨0, Complex.arg z / (2 * π), 2 * ‖z‖ - 3, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · have hpi := Real.pi_pos
      have harg : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by
        field_simp
      ext k
      fin_cases k
      · show (3 / 2 + (2 * ‖z‖ - 3) / 2 * cos 0) * cos (2 * π * (Complex.arg z / (2 * π))) = p 0
        rw [harg, cos_zero, Complex.cos_arg hz0]
        have : ‖z‖ ≠ 0 := by linarith
        field_simp
        ring
      · show (3 / 2 + (2 * ‖z‖ - 3) / 2 * cos 0) * sin (2 * π * (Complex.arg z / (2 * π))) = p 1
        rw [harg, cos_zero, Complex.sin_arg]
        have : ‖z‖ ≠ 0 := by linarith
        field_simp
        ring
      · show (2 * ‖z‖ - 3) / 2 * sin 0 = p 2
        rw [sin_zero, mul_zero, h2]

/-- The tilted band of angle `π / 2` is the vertical cylinder over the circle of radius `3/2`. -/
theorem tiltedBand_pi_div_two (p : ℝ × ℝ) :
    tiltedBand (π / 2) p =
      !₂[3 / 2 * cos (2 * π * p.1), 3 / 2 * sin (2 * π * p.1), p.2 / 2] := by
  simp [tiltedBand]

/-! ### The reflection of the ball -/

/-- The matrix of the reflection of `ℝ³` in the plane `y = 0`. -/
def ballReflectionMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- The reflection has determinant `-1`. -/
theorem det_ballReflectionMatrix : ballReflectionMatrix.det = -1 := by
  simp [ballReflectionMatrix, Matrix.det_fin_three]

/-- The reflection of `ℝ³` in the plane `y = 0`, as a linear map: it sends `(x, y, z)` to
`(x, -y, z)`. -/
def ballReflectionLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLpLin 2 2 ballReflectionMatrix

/-- The reflection has determinant `-1` as a linear map. -/
theorem det_ballReflectionLin : LinearMap.det ballReflectionLin = -1 := by
  unfold ballReflectionLin
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_ballReflectionMatrix]

/-- The reflection sends `(x, y, z)` to `(x, -y, z)`. -/
theorem ballReflectionLin_apply (p : EuclideanSpace ℝ (Fin 3)) :
    ballReflectionLin p = !₂[p 0, -p 1, p 2] := by
  ext k
  fin_cases k <;>
    simp [ballReflectionLin, ballReflectionMatrix, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_three]

/-- The reflection of `ℝ³` in the plane `y = 0`, `(x, y, z) ↦ (x, -y, z)`, as a continuous linear
equivalence. -/
def ballReflection : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.equivOfDetNeZero ballReflectionLin
    (by rw [det_ballReflectionLin]; norm_num)).toContinuousLinearEquiv

/-- The reflection sends `(x, y, z)` to `(x, -y, z)`. -/
theorem ballReflection_apply (p : EuclideanSpace ℝ (Fin 3)) :
    ballReflection p = !₂[p 0, -p 1, p 2] :=
  ballReflectionLin_apply p

/-- The reflection maps the standard cube into itself. -/
theorem ballReflection_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    ballReflection p ∈ standardBall := by
  intro k
  rw [ballReflection_apply]
  fin_cases k
  · simpa using hp 0
  · simpa using hp 1
  · simpa using hp 2

/-- The reflection reverses the standard orientation of `ℝ³`. -/
theorem preserves_neg_ballReflection :
    (Manifold.Orientation.euclidean 3).Preserves (-(Manifold.Orientation.euclidean 3))
      ballReflection := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv ballReflection
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hmap : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      ballReflection.toLinearEquiv
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      -Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
    have : (ballReflection.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = ballReflectionLin := by
      ext p : 1
      rfl
    rw [this, det_ballReflectionLin]
    norm_num
  rw [hmap, ← Manifold.Orientation.neg_ofModel] at h
  exact h

/-- The reflection maps a tilted band onto itself, reversing the direction of its core. -/
theorem ballReflection_tiltedBand (a s t : ℝ) :
    ballReflection (tiltedBand a (s, t)) = tiltedBand a (-s, t) := by
  rw [ballReflection_apply]
  simp [tiltedBand]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SkeinModule

variable [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

omit [IsManifold I ∞ M] in
/-- The image of a tilted band under a smooth map of `ℝ³` with invertible differential that is
injective on the standard cube is an embedded annulus in the interior of the manifold. -/
theorem isBandFamily_comp_tiltedBand_of_bijective {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x))
    (hinj : InjOn φ standardBall) (a : ℝ) :
    IsBandFamily I fun _ : Fin 1 => fun p => φ (tiltedBand a p) := by
  have hsub : bandSet (fun _ : Fin 1 => tiltedBand a) ⊆ standardBall := by
    rintro x ⟨-, s, t, ht, rfl⟩
    exact tiltedBand_mem_standardBall a ht
  exact (isBandFamily_tiltedBand a).comp_of_injOn hφ (hinj.mono hsub) (fun x _ => (hbij x).1)
    fun x _ => (hφ.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv (hbij x).2
      BoundarylessManifold.isInteriorPoint

/-- The image of a tilted band under an oriented coordinate ball is an embedded annulus in the
interior of the manifold. -/
theorem isBandFamily_comp_tiltedBand {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) (a : ℝ) :
    IsBandFamily I fun _ : Fin 1 => fun p => φ (tiltedBand a p) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  refine isBandFamily_comp_tiltedBand_of_bijective h1 (fun x => ?_) h3 a
  obtain ⟨B, hB, -⟩ := h2 x
  have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) = ⇑B := funext fun v => (hB v).symm
  rw [this]
  exact B.bijective

/-- **The trivial framed knot as a tilted annulus.**  Let `φ` be an oriented coordinate ball of
`M`.  A framed link swept out by the image under `φ` of a tilted band, for instance of the
vertical cylinder `Skein.tiltedBand (π / 2)`, has the class `-(A² + A⁻²) [∅]` in the skein
module. -/
theorem mk_tiltedBand [T2Space M] [IsManifold I ∞ M] {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) (a : ℝ)
    {L : FramedLink I M}
    (hL : (L : Set M) = bandSet fun _ : Fin 1 => fun p => φ (tiltedBand a p)) :
    mk o R A L =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o R A ∅) := by
  have hset : bandSet (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  let L₀ : FramedLink I M :=
    ⟨φ '' standardAnnulus, 1, _, isBandFamily_comp_tiltedBand hφ 0, hset.symm⟩
  have htriv : IsTrivialUnion o ∅ L₀ :=
    ⟨φ, hφ, by simp, by
      show φ '' standardAnnulus = (∅ : Set M) ∪ φ '' standardAnnulus
      rw [empty_union]⟩
  have hiso : L₀.BandIsotopic L := by
    refine ⟨1, fun u _ p => φ (tiltedBand (u * a) p), fun _ => ?_,
      fun u _ => isBandFamily_comp_tiltedBand hφ (u * a), ?_, ?_⟩
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => tiltedBand (q.1 * a) q.2 :=
        contDiff_tiltedBand.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
      exact hφ.1.comp h1.contMDiff
    · show φ '' standardAnnulus = bandSet fun _ : Fin 1 => fun p => φ (tiltedBand (0 * a) p)
      rw [zero_mul, hset]
    · show (L : Set M) = bandSet fun _ : Fin 1 => fun p => φ (tiltedBand (1 * a) p)
      rw [one_mul, hL]
  rw [← mk_eq_of_isotopic o R A hiso.isotopic]
  exact mk_trivialUnion o R A htriv

/-- **The trivial framed knot in a ball, whatever the orientation.**  Let `φ` be a smooth map of
`ℝ³` into the oriented manifold `M` whose differential is invertible at every point and which is
injective on the standard cube.  A framed link swept out by the image under `φ` of a tilted
band, for instance of the vertical cylinder `Skein.tiltedBand (π / 2)`, has the class
`-(A² + A⁻²) [∅]` in the skein module: if `φ` reverses orientation, it becomes an oriented
coordinate ball after the reflection `(x, y, z) ↦ (x, -y, z)`, which maps the band onto itself. -/
theorem mk_tiltedBand_of_bijective [T2Space M] {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x))
    (hinj : InjOn φ standardBall) (a : ℝ) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet fun _ : Fin 1 => fun p => φ (tiltedBand a p)) :
    mk o R A L =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o R A ∅) := by
  have hprop : ∀ o' : Manifold.Orientation I M,
      (Manifold.Orientation.euclidean 3).PreservesAt o' φ 0 →
        (Manifold.Orientation.euclidean 3).Preserves o' φ := fun o' h x =>
    h.of_isPreconnected isPreconnected_univ (fun y _ => (hφ y).of_le (by simp))
      (fun y _ => hbij y) (mem_univ 0) (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o (hbij 0)
    with h | h
  · exact mk_tiltedBand o R A ⟨hφ, hprop o h, hinj⟩ a hL
  · have hrev : (Manifold.Orientation.euclidean 3).Preserves (-o) φ := hprop (-o) h
    have hball : IsOrientedBall o (φ ∘ ballReflection) := by
      refine ⟨hφ.comp ballReflection.contDiff.contMDiff, fun x => ?_, ?_⟩
      · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (ballReflection x) :=
          hφ.mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ballReflection x :=
          (ballReflection.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
        have h1 : (-(Manifold.Orientation.euclidean 3)).PreservesAt o φ (ballReflection x) :=
          Manifold.Orientation.preservesAt_neg_left_iff.2 (hrev _)
        exact h1.comp (preserves_neg_ballReflection x) hd1 hd2
      · intro p hp q hq hpq
        exact ballReflection.injective
          (hinj (ballReflection_mem_standardBall hp) (ballReflection_mem_standardBall hq) hpq)
    refine mk_tiltedBand o R A hball a ?_
    rw [hL]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨i, -s, t, ht, ?_⟩
      simp only [Function.comp_apply]
      rw [ballReflection_tiltedBand, neg_neg]
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨i, -s, t, ht, ?_⟩
      simp only [Function.comp_apply]
      rw [ballReflection_tiltedBand]

end SkeinModule

end Skein
