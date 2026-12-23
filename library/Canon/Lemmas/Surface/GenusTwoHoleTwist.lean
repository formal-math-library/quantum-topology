/-
A Dehn twist of the standard surface of genus two whose square is not homotopic to the identity,
and which commutes with the half turn about the first axis.
-/
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.Circle

/-!
# A twist round a hole of the standard surface of genus two

The standard surface of genus two lies over the unit disc with two round holes of radius `1 / 6`
about `(-1 / 2, 0)` and `(1 / 2, 0)`.  The part of the surface over the round annulus between
the radii `1 / 6` and `1 / 3` about `(1 / 2, 0)` is a tube round the second hole: an embedded
annulus (`Surface.HoleTwist.tube`) whose core is the boundary circle of the hole, where the two
sheets meet.  The twist of the tube is an orientation-preserving diffeomorphism
`Surface.HoleTwist.twist` of the surface: a Dehn twist about the boundary circle of the hole.

* The square of the twist is not homotopic to the identity
  (`Surface.HoleTwist.not_homotopic_twist_mul_twist`): it carries the meridian
  `Surface.HoleTwist.meridian`, a loop through the hole on which the angle round the centre of
  the hole is constant, to a loop on which this angle has degree `-2`.  So the square of its
  mapping class is not trivial (`Surface.HoleTwist.mk_twist_mul_mk_twist_ne_one`).
* The half turn `(x, y, z) ↦ (x, -y, -z)` maps the tube to itself and commutes with the twist
  (`Surface.HoleTwist.twist_mul_standardRotDiffeo`).
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.HoleTwist

open StandardModel Hyperelliptic

/-! ### Smooth functions on the standard surface -/

/-- The position of a point of the standard surface relative to the centre of a hole depends
smoothly on the point. -/
theorem contMDiff_holeVector (g : ℕ) (i : Fin g) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (holeVector g i) := by
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      Complex.equivRealProdCLM.symm (x 0 - holeCentre g i, x 1) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const).prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)
  have h2 : holeVector g i = (fun x : EuclideanSpace ℝ (Fin 3) =>
      Complex.equivRealProdCLM.symm (x 0 - holeCentre g i, x 1)) ∘ Subtype.val := by
    funext q
    apply Complex.ext <;> simp [holeVector]
  rw [h2]
  exact h.contMDiff.comp (contMDiff_standard_val g)

/-- The distance of a point of the standard surface from the centre of a hole depends smoothly
on the point. -/
theorem contMDiff_norm_holeVector (g : ℕ) (i : Fin g) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun q : standard g => ‖holeVector g i q‖ := fun q =>
  ContMDiffAt.comp q (contDiffAt_norm ℝ (holeVector_ne_zero g i q)).contMDiffAt
    (contMDiff_holeVector g i q)

/-- The angle of a point of the standard surface round the centre of a hole depends smoothly on
the point. -/
theorem contMDiff_holeAngle (g : ℕ) (i : Fin g) :
    ContMDiff (𝓡 2) (𝓡 1) ∞ (holeAngle g i) := by
  have := finrank_real_complex_fact'
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      fun q : standard g => holeVector g i q / (‖holeVector g i q‖ : ℂ) := by
    intro q
    have hq := holeVector_ne_zero g i q
    have hd : ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) (holeVector g i q) := by
      have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖⁻¹ : ℝ) • w) (holeVector g i q) :=
        ((contDiffAt_norm ℝ hq).inv (norm_ne_zero_iff.2 hq)).smul contDiffAt_id
      have h2 : (fun w : ℂ => w / (‖w‖ : ℂ)) = fun w : ℂ => (‖w‖⁻¹ : ℝ) • w := by
        funext w
        rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
      rw [h2]
      exact h1
    exact ContMDiffAt.comp q hd.contMDiffAt (contMDiff_holeVector g i q)
  exact h.codRestrict_sphere _

/-- The coordinates of a point of the standard surface depend smoothly on the point. -/
theorem contMDiff_coord (g : ℕ) (k : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun q : standard g => (q : EuclideanSpace ℝ (Fin 3)) k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp (contMDiff_standard_val g)

/-! ### The tube -/

/-- The profile of the standard surface of genus two, written out. -/
theorem profile_two (x y : ℝ) :
    profile 2 x y = (1 - x ^ 2 - y ^ 2) *
      (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) := by
  unfold profile
  rw [Fin.prod_univ_two]
  norm_num

/-- The centre of the second hole of the standard surface of genus two. -/
theorem holeCentre_two_one : holeCentre 2 1 = 1 / 2 := by
  unfold holeCentre
  norm_num

/-- The factor of the profile of genus two that does not vanish near the second hole: the
product of the factors of the unit disc and of the first hole. -/
def outer (x y : ℝ) : ℝ := (1 - x ^ 2 - y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36)

/-- The real and imaginary parts of a point of the unit circle. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-- The real part of a point of the unit circle lies between `-1` and `1`. -/
theorem re_mem_Icc (z : Circle) : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
  have hz := re_sq_add_im_sq z
  constructor <;> nlinarith [sq_nonneg ((z : ℂ).im)]

/-- The outer factor is positive at the points of the plane at distance at most `1 / 3` from
the centre of the second hole. -/
theorem outer_pos {r a b : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) (hab : a ^ 2 + b ^ 2 = 1) :
    0 < outer (1 / 2 + r * a) (r * b) := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  unfold outer
  have h1 : 0 < 1 - (1 / 2 + r * a) ^ 2 - (r * b) ^ 2 := by
    have : (1 / 2 + r * a) ^ 2 + (r * b) ^ 2 = 1 / 4 + r * a + r ^ 2 := by
      linear_combination r ^ 2 * hab
    nlinarith [mul_le_mul_of_nonneg_left ha2 hr0]
  have h2 : 0 < (1 / 2 + r * a + 1 / 2) ^ 2 + (r * b) ^ 2 - 1 / 36 := by
    have : (1 / 2 + r * a + 1 / 2) ^ 2 + (r * b) ^ 2 = 1 + 2 * (r * a) + r ^ 2 := by
      linear_combination r ^ 2 * hab
    nlinarith [mul_le_mul_of_nonneg_left ha1 hr0]
  positivity

/-- The signed height `2 t - 1` in the tube: negative on the lower sheet, zero on the boundary
circle of the hole, positive on the upper sheet. -/
def level (t : ℝ) : ℝ := 2 * t - 1

/-- The radius `1 / 6 + v² / 6` of the circle of the tube at the signed height `v`. -/
def radius (v : ℝ) : ℝ := 1 / 6 + v ^ 2 / 6

/-- The radius is positive. -/
theorem radius_pos (v : ℝ) : 0 < radius v := by
  unfold radius
  positivity

/-- The signed height of a point of the segment `[0, 1]` lies between `-1` and `1`. -/
theorem level_mem_Icc (t : Icc (0 : ℝ) 1) : level t ∈ Icc (-1 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  unfold level
  constructor <;> linarith

/-- The radius of a circle of the tube is at most `1 / 3`. -/
theorem radius_le (t : Icc (0 : ℝ) 1) : radius (level t) ≤ 1 / 3 := by
  have h := level_mem_Icc t
  unfold radius
  nlinarith [h.1, h.2]

/-- The square of the third coordinate of the point of the tube over the point `1 / 2 + r w` of
the plane, `r` the radius at the signed height `v`, divided by `v²`. -/
def slope (w : ℂ) (v : ℝ) : ℝ :=
  1 / 6 * (radius v + 1 / 6) * outer (1 / 2 + radius v * w.re) (radius v * w.im)

/-- The slope is positive on the tube. -/
theorem slope_pos (z : Circle) (t : Icc (0 : ℝ) 1) : 0 < slope z (level t) := by
  have h1 := radius_pos (level t)
  have h2 := outer_pos h1.le (radius_le t) (re_sq_add_im_sq z)
  unfold slope
  positivity

/-- The formula of the tube, for a point `w` of the plane and a height `t`. -/
def tubeFormula (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 + radius (level q.2) * q.1.re, radius (level q.2) * q.1.im,
    level q.2 * Real.sqrt (slope q.1 (level q.2))]

/-- The point of `ℝ³` at the angle `p.1` and the height `p.2` of the tube. -/
def tubeParam (p : Circle × Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 3) :=
  tubeFormula ((p.1 : ℂ), (p.2 : ℝ))

/-- The points of the tube lie on the standard surface of genus two. -/
theorem tubeParam_mem (p : Circle × Icc (0 : ℝ) 1) : tubeParam p ∈ standard 2 := by
  change (tubeParam p) 2 ^ 2 = profile 2 ((tubeParam p) 0) ((tubeParam p) 1)
  simp only [tubeParam, tubeFormula, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [profile_two, mul_pow, Real.sq_sqrt (slope_pos p.1 p.2).le]
  unfold slope outer
  have hz := re_sq_add_im_sq p.1
  have hr : radius (level p.2) = 1 / 6 + level p.2 ^ 2 / 6 := rfl
  set r := radius (level p.2)
  set a := (p.1 : ℂ).re
  set b := (p.1 : ℂ).im
  have h3 : (1 / 2 + r * a - 1 / 2) ^ 2 + (r * b) ^ 2 - 1 / 36 = (r - 1 / 6) * (r + 1 / 6) := by
    linear_combination r ^ 2 * hz
  rw [h3]
  have h4 : level p.2 ^ 2 = 6 * (r - 1 / 6) := by rw [hr]; ring
  rw [h4]
  ring

/-- The tube round the second hole of the standard surface of genus two: the part of the
surface over the round annulus about `(1 / 2, 0)` between the radii `1 / 6` and `1 / 3`,
parametrised by the closed annulus `Circle × [0, 1]`.  The height `0` is the circle of radius
`1 / 3` on the lower sheet, the height `1 / 2` the boundary circle of the hole and the height
`1` the circle of radius `1 / 3` on the upper sheet. -/
def tube (p : Circle × Icc (0 : ℝ) 1) : standard 2 :=
  ⟨tubeParam p, tubeParam_mem p⟩

/-- The position of a point of the tube relative to the centre of the hole. -/
theorem holeVector_tube (p : Circle × Icc (0 : ℝ) 1) :
    holeVector 2 1 (tube p) = radius (level p.2) • (p.1 : ℂ) := by
  apply Complex.ext
  · change (tubeParam p) 0 - holeCentre 2 1 = _
    rw [holeCentre_two_one]
    simp [tubeParam, tubeFormula]
  · change (tubeParam p) 1 = _
    simp [tubeParam, tubeFormula]

/-- The distance of a point of the tube from the centre of the hole is the radius of its
circle. -/
theorem norm_holeVector_tube (p : Circle × Icc (0 : ℝ) 1) :
    ‖holeVector 2 1 (tube p)‖ = radius (level p.2) := by
  rw [holeVector_tube, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (radius_pos _).le]

/-- The angle of a point of the tube round the centre of the hole is its first coordinate. -/
theorem holeAngle_tube (p : Circle × Icc (0 : ℝ) 1) : holeAngle 2 1 (tube p) = p.1 := by
  apply Circle.ext
  change holeVector 2 1 (tube p) / (‖holeVector 2 1 (tube p)‖ : ℂ) = p.1
  rw [norm_holeVector_tube, holeVector_tube, Complex.real_smul,
    mul_div_cancel_left₀ _ (by exact_mod_cast (radius_pos _).ne')]

/-- The formula of the tube is smooth on the open set where the slope is positive. -/
theorem contDiffOn_tubeFormula :
    ContDiffOn ℝ ∞ tubeFormula {q : ℂ × ℝ | 0 < slope q.1 (level q.2)} := by
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hlevel : ContDiff ℝ ∞ fun q : ℂ × ℝ => level q.2 := by
    unfold level
    fun_prop
  have hradius : ContDiff ℝ ∞ fun q : ℂ × ℝ => radius (level q.2) := by
    unfold radius
    fun_prop
  have hslope : ContDiff ℝ ∞ fun q : ℂ × ℝ => slope q.1 (level q.2) := by
    unfold slope outer
    fun_prop
  unfold tubeFormula
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add (hradius.mul hre)).contDiffOn
  · exact (hradius.mul him).contDiffOn
  · refine hlevel.contDiffOn.mul (hslope.contDiffOn.sqrt fun q hq => ?_)
    have hq' : 0 < slope q.1 (level q.2) := hq
    exact hq'.ne'

/-- The tube, as a map into `ℝ³`, is smooth. -/
theorem contMDiff_tubeParam :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ tubeParam := by
  have := finrank_real_complex_fact'
  have hz : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => (p.1 : ℂ) :=
    (contMDiff_coe_sphere (E := ℂ)).comp contMDiff_fst
  have ht : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hψ : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ × ℝ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => ((p.1 : ℂ), (p.2 : ℝ)) :=
    hz.prodMk_space ht
  exact contDiffOn_tubeFormula.contMDiffOn.comp_contMDiff hψ fun p => slope_pos p.1 p.2

/-- The tube is a smooth map into the standard surface. -/
theorem contMDiff_tube : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ tube :=
  contMDiff_standard_of_comp_val 2 contMDiff_tubeParam

/-! ### The differential of the tube -/

/-- The function on the standard surface of genus two which on the tube is the slope. -/
def slopeAt (q : standard 2) : ℝ :=
  1 / 6 * (‖holeVector 2 1 q‖ + 1 / 6) *
    outer ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)

/-- On the tube, the function is the slope. -/
theorem slopeAt_tube (p : Circle × Icc (0 : ℝ) 1) : slopeAt (tube p) = slope p.1 (level p.2) := by
  unfold slopeAt slope
  rw [norm_holeVector_tube]
  rfl

/-- The function which on the tube is the slope is smooth on the surface. -/
theorem contMDiff_slopeAt : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ slopeAt := by
  have hx := contMDiff_coord 2 0
  have hy := contMDiff_coord 2 1
  unfold slopeAt outer
  exact (contMDiff_const.mul ((contMDiff_norm_holeVector 2 1).add contMDiff_const)).mul
    (((contMDiff_const.sub (hx.pow 2)).sub (hy.pow 2)).mul
      ((((hx.add contMDiff_const).pow 2).add (hy.pow 2)).sub contMDiff_const))

/-- Coordinates near the tube which undo its parametrisation: the angle round the centre of the
hole, and the height in the tube. -/
def polar (q : standard 2) : Circle × ℝ :=
  (holeAngle 2 1 q,
    (1 + (q : EuclideanSpace ℝ (Fin 3)) 2 * (Real.sqrt (slopeAt q))⁻¹) / 2)

/-- The coordinates undo the parametrisation of the tube. -/
theorem polar_tube (p : Circle × Icc (0 : ℝ) 1) : polar (tube p) = (p.1, (p.2 : ℝ)) := by
  refine Prod.ext (holeAngle_tube p) ?_
  have hs := slope_pos p.1 p.2
  change (1 + level p.2 * Real.sqrt (slope p.1 (level p.2)) *
    (Real.sqrt (slopeAt (tube p)))⁻¹) / 2 = p.2
  rw [slopeAt_tube, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne']
  unfold level
  ring

/-- The tube is injective. -/
theorem injective_tube : Injective tube := by
  intro p q h
  have h1 := polar_tube p
  rw [h, polar_tube] at h1
  exact Prod.ext (congrArg Prod.fst h1).symm (Subtype.ext (congrArg Prod.snd h1).symm)

/-- The coordinates are smooth at the points of the tube. -/
theorem contMDiffAt_polar (p : Circle × Icc (0 : ℝ) 1) :
    ContMDiffAt (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ polar (tube p) := by
  have hs : 0 < slopeAt (tube p) := by
    rw [slopeAt_tube]
    exact slope_pos p.1 p.2
  have h1 : ContDiffAt ℝ ∞ (fun h : ℝ => (Real.sqrt h)⁻¹) (slopeAt (tube p)) :=
    (Real.contDiffAt_sqrt hs.ne').inv (Real.sqrt_pos.2 hs).ne'
  have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ ((fun h : ℝ => (Real.sqrt h)⁻¹) ∘ slopeAt) (tube p) :=
    ContMDiffAt.comp (tube p) h1.contMDiffAt (contMDiff_slopeAt (tube p))
  exact (contMDiff_holeAngle 2 1 (tube p)).prodMk
    ((contMDiffAt_const.add ((contMDiff_coord 2 2 (tube p)).mul h2)).div_const 2)

/-- The differential of the tube is invertible at every point, the boundary circles included. -/
theorem bijective_mfderiv_tube (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p) := by
  have hL : MDifferentiableAt (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) polar (tube p) :=
    (contMDiffAt_polar p).mdifferentiableAt (by simp)
  have he : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p :=
    contMDiff_tube.mdifferentiableAt (by simp)
  -- the inclusion of the closed annulus into the open cylinder has a smooth left inverse
  have hproj : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1) :=
    contMDiffOn_projIcc
  obtain ⟨R, hR, hRq⟩ : ∃ R : Circle × ℝ → Circle × Icc (0 : ℝ) 1,
      ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) ∞ R
        (Prod.snd ⁻¹' Icc (0 : ℝ) 1) ∧
      ∀ q : Circle × Icc (0 : ℝ) 1, R (q.1, (q.2 : ℝ)) = q :=
    ⟨fun q => (q.1, projIcc (0 : ℝ) 1 zero_le_one q.2),
      contMDiffOn_fst.prodMk (hproj.comp contMDiffOn_snd fun _ h => h),
      fun q => Prod.ext rfl (projIcc_val zero_le_one q.2)⟩
  have hcomp : R ∘ (polar ∘ tube) = id :=
    funext fun q => (congrArg R (polar_tube q)).trans (hRq q)
  have hmem : ∀ q, (polar ∘ tube) q ∈ (Prod.snd ⁻¹' Icc (0 : ℝ) 1 : Set (Circle × ℝ)) := by
    intro q
    change (polar (tube q)).2 ∈ Icc (0 : ℝ) 1
    rw [polar_tube]
    exact q.2.2
  obtain ⟨A, hA⟩ : ∃ A, HasMFDerivWithinAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) R
      (Prod.snd ⁻¹' Icc (0 : ℝ) 1) ((polar ∘ tube) p) A :=
    ⟨_, (hR.mdifferentiableOn (by simp) _ (hmem p)).hasMFDerivWithinAt⟩
  have h0 := (hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp p hA
    (hasMFDerivWithinAt_univ.2 (hL.comp p he).hasMFDerivAt) fun q _ => hmem q)).mfderiv
  rw [hcomp, mfderiv_id] at h0
  have hι : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (polar ∘ tube) p) := by
    intro v w hvw
    exact (DFunLike.congr_fun h0 v).trans
      ((congrArg (⇑A) hvw).trans (DFunLike.congr_fun h0 w).symm)
  have h1 := mfderiv_comp p hL he
  have hinj : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p) := by
    intro v w hvw
    apply hι
    rw [h1]
    change mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) polar (tube p)
        (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p v) =
      mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) polar (tube p)
        (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p w)
    rw [hvw]
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : _ →ₗ[ℝ] _)) hdim).1 hinj⟩

/-! ### The twist -/

/-- Some orientation-preserving diffeomorphism of the standard surface of genus two is the twist
by one turn of the tube round the hole and the identity off the tube. -/
theorem exists_twist :
    ∃ f : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2)),
      (∀ p, (f : standard 2 ≃ₜ standard 2) (tube p) = tube (AnnulusTwist.twist 1 p)) ∧
        ∀ x, x ∉ range tube → (f : standard 2 ≃ₜ standard 2) x = x :=
  AnnulusExtension.exists_twist (standardOrientation 2) injective_tube contMDiff_tube
    bijective_mfderiv_tube (disjoint_empty _)

/-- The twist round the hole: the orientation-preserving diffeomorphism of the standard surface
of genus two which rotates the circle at the height `t` of the tube round the hole by the angle
`2π ρ(t)`, where `ρ` rises from `0` to `1`, and which is the identity off the tube.  It is a Dehn
twist about the boundary circle of the hole; whether it is the right-handed or the left-handed
one for the orientation of the surface is not decided here. -/
def twist : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2)) :=
  exists_twist.choose

/-- On the tube, the twist is the twist of the annulus by one turn. -/
theorem twist_tube (p : Circle × Icc (0 : ℝ) 1) :
    (twist : standard 2 ≃ₜ standard 2) (tube p) = tube (AnnulusTwist.twist 1 p) :=
  exists_twist.choose_spec.1 p

/-- Off the tube, the twist is the identity. -/
theorem twist_of_notMem {x : standard 2} (hx : x ∉ range tube) :
    (twist : standard 2 ≃ₜ standard 2) x = x :=
  exists_twist.choose_spec.2 x hx

/-! ### The meridian -/

/-- The factor of the profile that does not vanish along the meridian. -/
def meridianFactor (x : ℝ) : ℝ := (1 + x) * (x - 1 / 3) * ((x + 1 / 2) ^ 2 - 1 / 36)

/-- The factor is positive to the right of the hole. -/
theorem meridianFactor_pos {x : ℝ} (h1 : 2 / 3 ≤ x) : 0 < meridianFactor x := by
  unfold meridianFactor
  have h3 : 0 < (x + 1 / 2) ^ 2 - 1 / 36 := by nlinarith
  have h4 : 0 < 1 + x := by linarith
  have h5 : 0 < x - 1 / 3 := by linarith
  positivity

/-- Along the segment of the first axis between the hole and the unit circle, the profile is a
square times the factor. -/
theorem profile_meridian (z : Circle) :
    profile 2 (5 / 6 + (z : ℂ).re / 6) 0 =
      ((z : ℂ).im / 6) ^ 2 * meridianFactor (5 / 6 + (z : ℂ).re / 6) := by
  rw [profile_two]
  unfold meridianFactor
  linear_combination (-(1 / 36 : ℝ) * (1 + (5 / 6 + (z : ℂ).re / 6)) *
    ((5 / 6 + (z : ℂ).re / 6) - 1 / 3) * ((5 / 6 + (z : ℂ).re / 6 + 1 / 2) ^ 2 - 1 / 36)) *
      re_sq_add_im_sq z

/-- The point of the meridian at the angle `z`: over the segment of the first axis between the
hole and the unit circle, on the upper sheet when the imaginary part of `z` is positive and on
the lower sheet when it is negative. -/
def meridianParam (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[5 / 6 + (z : ℂ).re / 6, 0,
    (z : ℂ).im / 6 * Real.sqrt (meridianFactor (5 / 6 + (z : ℂ).re / 6))]

/-- The points of the meridian lie on the standard surface of genus two. -/
theorem meridianParam_mem (z : Circle) : meridianParam z ∈ standard 2 := by
  have hre := re_mem_Icc z
  have hF : 0 ≤ meridianFactor (5 / 6 + (z : ℂ).re / 6) :=
    (meridianFactor_pos (by linarith [hre.1])).le
  change (meridianParam z) 2 ^ 2 = profile 2 ((meridianParam z) 0) ((meridianParam z) 1)
  simp only [meridianParam, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [profile_meridian, mul_pow, Real.sq_sqrt hF]

/-- The meridian is continuous. -/
theorem continuous_meridianParam : Continuous meridianParam := by
  unfold meridianParam meridianFactor
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    fun_prop
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    fun_prop

/-- The meridian of the hole: the loop of the standard surface of genus two over the segment of
the first axis between the hole and the unit circle, out on the upper sheet and back on the
lower one.  It runs once through the tube. -/
def meridian : C(Circle, standard 2) :=
  ⟨fun z => ⟨meridianParam z, meridianParam_mem z⟩, continuous_meridianParam.subtype_mk _⟩

/-- The position of a point of the meridian relative to the centre of the hole: on the positive
real axis. -/
theorem holeVector_meridian (z : Circle) :
    holeVector 2 1 (meridian z) = ((1 / 3 + (z : ℂ).re / 6 : ℝ) : ℂ) := by
  apply Complex.ext
  · change (meridianParam z) 0 - holeCentre 2 1 = _
    rw [holeCentre_two_one]
    simp only [meridianParam, PiLp.toLp_apply, Matrix.cons_val_zero, Complex.ofReal_re]
    ring
  · change (meridianParam z) 1 = _
    simp [meridianParam]

/-- The distance of a point of the meridian from the centre of the hole. -/
theorem norm_holeVector_meridian (z : Circle) :
    ‖holeVector 2 1 (meridian z)‖ = 1 / 3 + (z : ℂ).re / 6 := by
  have hre := re_mem_Icc z
  rw [holeVector_meridian, Complex.norm_real, Real.norm_of_nonneg (by linarith [hre.1])]

/-- The angle round the centre of the hole is constant on the meridian. -/
theorem holeAngle_meridian (z : Circle) : holeAngle 2 1 (meridian z) = 1 := by
  have hre := re_mem_Icc z
  apply Circle.ext
  change holeVector 2 1 (meridian z) / (‖holeVector 2 1 (meridian z)‖ : ℂ) = ((1 : Circle) : ℂ)
  rw [norm_holeVector_meridian, holeVector_meridian, Circle.coe_one]
  exact div_self (by exact_mod_cast (by linarith [hre.1] : (1 / 3 + (z : ℂ).re / 6 : ℝ) ≠ 0))

/-- The points of the meridian with positive real part of the angle miss the tube: they are too
far from the centre of the hole. -/
theorem meridian_notMem_of_re_pos {z : Circle} (hz : 0 < (z : ℂ).re) :
    meridian z ∉ range tube := by
  rintro ⟨p, hp⟩
  have h1 := norm_holeVector_tube p
  rw [hp, norm_holeVector_meridian] at h1
  have h2 := radius_le p.2
  linarith

/-- The height in the tube of the point of the meridian at the angle `z`, when the real part of
`z` is not positive. -/
def meridianHeight (z : Circle) : ℝ :=
  (1 + (z : ℂ).im / Real.sqrt (1 - (z : ℂ).re)) / 2

/-- The signed height of the point of the meridian at the angle `z`, squared. -/
theorem im_div_sqrt_sq {z : Circle} (hz : (z : ℂ).re ≤ 0) :
    ((z : ℂ).im / Real.sqrt (1 - (z : ℂ).re)) ^ 2 = 1 + (z : ℂ).re := by
  have h1 : (0 : ℝ) < 1 - (z : ℂ).re := by linarith
  rw [div_pow, Real.sq_sqrt h1.le, div_eq_iff h1.ne']
  linear_combination re_sq_add_im_sq z

/-- The height of a point of the meridian in the tube lies in the segment `[0, 1]`. -/
theorem meridianHeight_mem {z : Circle} (hz : (z : ℂ).re ≤ 0) :
    meridianHeight z ∈ Icc (0 : ℝ) 1 := by
  have h := im_div_sqrt_sq hz
  have hre := re_mem_Icc z
  unfold meridianHeight
  constructor <;> nlinarith [hre.1]

/-- The part of the meridian where the real part of the angle is not positive lies on the tube,
at the angle `1`. -/
theorem meridian_eq_tube {z : Circle} (hz : (z : ℂ).re ≤ 0) :
    meridian z = tube (1, ⟨meridianHeight z, meridianHeight_mem hz⟩) := by
  have h1 : (0 : ℝ) < 1 - (z : ℂ).re := by linarith
  have hsq := im_div_sqrt_sq hz
  have hre := re_mem_Icc z
  set v := (z : ℂ).im / Real.sqrt (1 - (z : ℂ).re) with hv
  have hlevel : level (meridianHeight z) = v := by
    unfold level meridianHeight
    ring
  have hradius : radius v = 1 / 3 + (z : ℂ).re / 6 := by
    unfold radius
    rw [hsq]
    ring
  have hF : 0 < meridianFactor (5 / 6 + (z : ℂ).re / 6) :=
    meridianFactor_pos (by linarith [hre.1])
  have hslope : slope (1 : ℂ) v =
      (1 - (z : ℂ).re) / 36 * meridianFactor (5 / 6 + (z : ℂ).re / 6) := by
    unfold slope outer meridianFactor
    rw [hradius]
    simp only [Complex.one_re, Complex.one_im]
    ring
  have hz3 : v * Real.sqrt (slope (1 : ℂ) v) =
      (z : ℂ).im / 6 * Real.sqrt (meridianFactor (5 / 6 + (z : ℂ).re / 6)) := by
    rw [hslope, Real.sqrt_mul (by positivity), Real.sqrt_div h1.le,
      show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), hv]
    field_simp
  apply Subtype.ext
  change meridianParam z = tubeFormula (((1 : Circle) : ℂ), meridianHeight z)
  unfold tubeFormula meridianParam
  simp only [Circle.coe_one, Complex.one_re, Complex.one_im, mul_one, mul_zero]
  rw [hlevel, hz3, hradius]
  congr 2
  ring

/-! ### The square of the twist on the meridian -/

/-- The square of the twist, on the tube: the circle at the height `t` is rotated by two turns
of the profile. -/
theorem holeAngle_twist_twist_tube (p : Circle × Icc (0 : ℝ) 1) :
    holeAngle 2 1 ((twist : standard 2 ≃ₜ standard 2)
        ((twist : standard 2 ≃ₜ standard 2) (tube p))) =
      p.1 * Circle.exp (4 * Real.pi * AnnulusTwist.profile p.2) := by
  rw [twist_tube, twist_tube, holeAngle_tube, AnnulusTwist.twist_apply,
    AnnulusTwist.twist_apply, mul_assoc, ← Circle.exp_add]
  change p.1 * Circle.exp (2 * Real.pi * 1 * AnnulusTwist.profile p.2 +
    2 * Real.pi * 1 * AnnulusTwist.profile p.2) = _
  rw [show 2 * Real.pi * 1 * AnnulusTwist.profile p.2 +
    2 * Real.pi * 1 * AnnulusTwist.profile p.2 = 4 * Real.pi * AnnulusTwist.profile p.2 by ring]

/-- The angle round the centre of the hole, along the image of the meridian under the square of
the twist. -/
def twistedAngle : C(Circle, Circle) :=
  (holeAngle 2 1).comp
    ((((twist * twist : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) : C(standard 2, standard 2)).comp meridian)

/-- The angle along the image of the meridian, at a point. -/
theorem twistedAngle_apply (z : Circle) :
    twistedAngle z = holeAngle 2 1 ((twist : standard 2 ≃ₜ standard 2)
      ((twist : standard 2 ≃ₜ standard 2) (meridian z))) :=
  rfl

/-- On the part of the meridian in the tube the angle turns twice with the profile of the
twist. -/
theorem twistedAngle_of_re_nonpos {z : Circle} (hz : (z : ℂ).re ≤ 0) :
    twistedAngle z = Circle.exp (4 * Real.pi * AnnulusTwist.profile (meridianHeight z)) := by
  rw [twistedAngle_apply, meridian_eq_tube hz, holeAngle_twist_twist_tube, one_mul]

/-- On the part of the meridian off the tube the angle stays `1`. -/
theorem twistedAngle_of_re_nonneg {z : Circle} (hz : 0 ≤ (z : ℂ).re) : twistedAngle z = 1 := by
  rcases hz.eq_or_lt with h0 | hpos
  · -- the two end points of the part in the tube
    have hz' : (z : ℂ).re ≤ 0 := h0.symm.le
    have him : (z : ℂ).im ^ 2 = 1 := by
      have := re_sq_add_im_sq z
      rw [← h0] at this
      linarith
    have hh : meridianHeight z = (1 + (z : ℂ).im) / 2 := by
      unfold meridianHeight
      rw [← h0, sub_zero, Real.sqrt_one, div_one]
    rw [twistedAngle_of_re_nonpos hz', hh]
    have h1 : (z : ℂ).im = 1 ∨ (z : ℂ).im = -1 := by
      have : ((z : ℂ).im - 1) * ((z : ℂ).im + 1) = 0 := by linear_combination him
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h1 with h1 | h1
    · rw [h1, AnnulusTwist.profile_of_ge (by norm_num), mul_one,
        show 4 * Real.pi = ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Circle.exp_int_mul_two_pi]
    · rw [h1, AnnulusTwist.profile_of_le (by norm_num), mul_zero, Circle.exp_zero]
  · rw [twistedAngle_apply, twist_of_notMem (meridian_notMem_of_re_pos hpos),
      twist_of_notMem (meridian_notMem_of_re_pos hpos), holeAngle_meridian]

/-- The degree of a self-map `f` of the circle which on an arc from `a` to `b` is the
exponential of a real function `G`, with `G a = n · 2π` and `G b = 0`, and which is constant `1`
on the complementary arc from `b` to `a + 2π`, is `-n`. -/
theorem degree_eq_neg_of_arc {f : C(Circle, Circle)} {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hba : b ≤ a + 2 * Real.pi) (hG : ContinuousOn G (Icc a b)) (n : ℤ)
    (h1 : ∀ s ∈ Icc a b, f (Circle.exp s) = Circle.exp (G s))
    (h2 : ∀ s ∈ Icc b (a + 2 * Real.pi), f (Circle.exp s) = 1)
    (hGa : G a = n * (2 * Real.pi)) (hGb : G b = 0) : Circle.degree f = -n := by
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have : PreconnectedSpace (Icc b (a + 2 * Real.pi)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  have : Nonempty (Icc b (a + 2 * Real.pi)) := ⟨⟨b, le_rfl, hba⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
    (F := fun s : Icc a b => F s) (G := fun s : Icc a b => G s)
    (F.continuous.comp continuous_subtype_val)
    (hG.comp_continuous continuous_subtype_val fun s => s.2)
    fun s => by rw [hF, h1 s s.2]
  obtain ⟨m', hm'⟩ := Circle.exists_int_of_exp_eq
    (F := fun s : Icc b (a + 2 * Real.pi) => F s)
    (G := fun _ : Icc b (a + 2 * Real.pi) => (0 : ℝ))
    (F.continuous.comp continuous_subtype_val) continuous_const
    fun s => by rw [hF, h2 s s.2, Circle.exp_zero]
  have ea : F a = G a + m * (2 * Real.pi) := hm ⟨a, le_rfl, hab⟩
  have eb : F b = G b + m * (2 * Real.pi) := hm ⟨b, hab, le_rfl⟩
  have eb' : F b = 0 + m' * (2 * Real.pi) := hm' ⟨b, le_rfl, hba⟩
  have e2 : F (a + 2 * Real.pi) = 0 + m' * (2 * Real.pi) := hm' ⟨a + 2 * Real.pi, hba, le_rfl⟩
  refine Circle.degree_eq_of_lift F.continuous hF (t := a) ?_
  rw [e2, ea, hGa]
  push_cast
  linarith

/-- The angle round the centre of the hole has degree `-2` along the image of the meridian
under the square of the twist. -/
theorem degree_twistedAngle : Circle.degree twistedAngle = -2 := by
  have hpi := Real.pi_pos
  have hre : ∀ s : ℝ, ((Circle.exp s : Circle) : ℂ).re = Real.cos s := fun s => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ s : ℝ, ((Circle.exp s : Circle) : ℂ).im = Real.sin s := fun s => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hcos : ∀ s ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), Real.cos s ≤ 0 := fun s hs =>
    Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])
  have hG : ContinuousOn (fun s : ℝ => 4 * Real.pi *
      AnnulusTwist.profile ((1 + Real.sin s / Real.sqrt (1 - Real.cos s)) / 2))
      (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
    have hprof := AnnulusTwist.contDiff_profile.continuous
    have hdiv : ContinuousOn (fun s : ℝ => Real.sin s / Real.sqrt (1 - Real.cos s))
        (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
      exact (Real.sqrt_pos.2 (by linarith [hcos s hs])).ne'
    exact continuousOn_const.mul (hprof.comp_continuousOn
      ((continuousOn_const.add hdiv).div_const 2))
  refine degree_eq_neg_of_arc (a := Real.pi / 2) (b := 3 * Real.pi / 2) (by linarith)
    (by linarith) hG 2 (fun s hs => ?_) (fun s hs => ?_) ?_ ?_
  · have h := twistedAngle_of_re_nonpos (z := Circle.exp s) (by rw [hre]; exact hcos s hs)
    rw [h]
    unfold meridianHeight
    rw [hre, him]
  · refine twistedAngle_of_re_nonneg ?_
    rw [hre, ← Real.cos_sub_two_pi]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])
  · rw [Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, Real.sqrt_one, div_one,
      AnnulusTwist.profile_of_ge (by norm_num)]
    push_cast
    ring
  · have h1 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have h2 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    rw [h1, h2, sub_zero, Real.sqrt_one, div_one, AnnulusTwist.profile_of_le (by norm_num),
      mul_zero]

/-- **The square of the twist round the hole is not homotopic to the identity.**  It carries the
meridian, on which the angle round the centre of the hole is constant, to a loop on which this
angle has degree `-2`. -/
theorem not_homotopic_twist_mul_twist :
    ¬ (((twist * twist : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
      standard 2 ≃ₜ standard 2) : C(standard 2, standard 2)).Homotopic
        (ContinuousMap.id (standard 2)) := by
  intro h
  have h1 : twistedAngle.Homotopic
      ((holeAngle 2 1).comp ((ContinuousMap.id (standard 2)).comp meridian)) :=
    (ContinuousMap.Homotopic.refl (holeAngle 2 1)).comp
      (h.comp (ContinuousMap.Homotopic.refl meridian))
  have h2 : (holeAngle 2 1).comp ((ContinuousMap.id (standard 2)).comp meridian) =
      ContinuousMap.const Circle (1 : Circle) := by
    ext z : 1
    exact holeAngle_meridian z
  rw [h2] at h1
  have h3 := Circle.degree_eq_of_homotopic h1
  rw [degree_twistedAngle, Circle.degree_const] at h3
  norm_num at h3

/-- The square of the mapping class of the twist round the hole is not trivial. -/
theorem mk_twist_mul_mk_twist_ne_one :
    (QuotientGroup.mk twist * QuotientGroup.mk twist :
      Mod (standardOrientation 2) (∅ : Set (standard 2))) ≠ 1 := by
  intro h
  rw [← QuotientGroup.mk_mul] at h
  have h1 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup (standardOrientation 2) ∅)
      ((twist * twist : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2))) :
        standard 2 ≃ₜ standard 2) 1 := (QuotientGroup.eq_one_iff _).1 h
  exact not_homotopic_twist_mul_twist h1.homotopic

/-! ### The half turn commutes with the twist -/

/-- The profile of the twist of the annulus is symmetric about the middle height. -/
theorem profile_one_sub (t : ℝ) :
    AnnulusTwist.profile (1 - t) = 1 - AnnulusTwist.profile t := by
  have h := Real.smoothTransition.pos_denom (3 * t - 1)
  unfold AnnulusTwist.profile Real.smoothTransition
  rw [show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring, sub_sub_cancel]
  set a := expNegInvGlue (3 * t - 1)
  set b := expNegInvGlue (1 - (3 * t - 1))
  rw [eq_sub_iff_add_eq, add_comm b a, ← add_div, add_comm b a, div_self h.ne']

/-- The symmetry of the closed annulus which reverses both the circle and the segment. -/
def flip (p : Circle × Icc (0 : ℝ) 1) : Circle × Icc (0 : ℝ) 1 :=
  (p.1⁻¹, ⟨1 - p.2, by linarith [p.2.2.2], by linarith [p.2.2.1]⟩)

/-- The symmetry of the annulus commutes with the twist of the annulus by one turn. -/
theorem twist_flip (p : Circle × Icc (0 : ℝ) 1) :
    AnnulusTwist.twist 1 (flip p) = flip (AnnulusTwist.twist 1 p) := by
  rw [AnnulusTwist.twist_apply, AnnulusTwist.twist_apply]
  refine Prod.ext ?_ rfl
  change p.1⁻¹ * Circle.exp (2 * Real.pi * 1 * AnnulusTwist.profile (1 - p.2)) =
    (p.1 * Circle.exp (2 * Real.pi * 1 * AnnulusTwist.profile p.2))⁻¹
  rw [profile_one_sub, mul_inv, ← Circle.exp_neg,
    show 2 * Real.pi * 1 * (1 - AnnulusTwist.profile p.2) =
      2 * Real.pi + -(2 * Real.pi * 1 * AnnulusTwist.profile p.2) by ring,
    Circle.exp_add, Circle.exp_two_pi, one_mul]

/-- The slope does not change under the symmetry. -/
theorem slope_conj_neg (w : ℂ) (v : ℝ) : slope ((starRingEnd ℂ) w) (-v) = slope w v := by
  unfold slope outer radius
  simp only [Complex.conj_re, Complex.conj_im]
  ring

/-- The half turn `(x, y, z) ↦ (x, -y, -z)` maps the tube to itself, by the symmetry of the
annulus. -/
theorem standardRot_tube (p : Circle × Icc (0 : ℝ) 1) :
    standardRot 2 (tube p) = tube (flip p) := by
  apply Subtype.ext
  rw [coe_standardRot]
  change _ = tubeFormula (((p.1⁻¹ : Circle) : ℂ), 1 - (p.2 : ℝ))
  change !₂[(tubeFormula ((p.1 : ℂ), (p.2 : ℝ))) 0, -(tubeFormula ((p.1 : ℂ), (p.2 : ℝ))) 1,
    -(tubeFormula ((p.1 : ℂ), (p.2 : ℝ))) 2] = _
  have hl : level (1 - (p.2 : ℝ)) = -level p.2 := by
    unfold level
    ring
  have hr : radius (-level p.2) = radius (level p.2) := by
    unfold radius
    ring
  unfold tubeFormula
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
  rw [hl, hr, slope_conj_neg]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The half turn maps the complement of the tube to itself. -/
theorem standardRot_mem_range_tube {x : standard 2} (hx : standardRot 2 x ∈ range tube) :
    x ∈ range tube := by
  obtain ⟨p, hp⟩ := hx
  refine ⟨flip p, ?_⟩
  rw [← standardRot_tube, hp, standardRot_standardRot]

/-- The twist round the hole commutes with the half turn, at every point. -/
theorem twist_standardRot (x : standard 2) :
    (twist : standard 2 ≃ₜ standard 2) (standardRot 2 x) =
      standardRot 2 ((twist : standard 2 ≃ₜ standard 2) x) := by
  by_cases hx : x ∈ range tube
  · obtain ⟨p, rfl⟩ := hx
    rw [standardRot_tube, twist_tube, twist_tube, twist_flip, standardRot_tube]
  · rw [twist_of_notMem hx, twist_of_notMem fun h => hx (standardRot_mem_range_tube h)]

/-- **The twist round the hole commutes with the half turn** `(x, y, z) ↦ (x, -y, -z)` in the
group of orientation-preserving diffeomorphisms of the standard surface of genus two. -/
theorem twist_mul_standardRotDiffeo :
    twist * standardRotDiffeo 2 = standardRotDiffeo 2 * twist := by
  apply Subtype.ext
  ext x : 1
  exact twist_standardRot x

end Surface.HoleTwist
