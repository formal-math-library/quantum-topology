/-
A tube round the separating section of the standard surface of genus two, and its twist.
-/
import Canon.Lemmas.Surface.GenusTwoHoleTwist
import Canon.Lemmas.Surface.GenusTwoCurves
import Canon.Lemmas.PlanarDomain.Polar

/-!
# A twist about the separating curve of the standard surface of genus two

The plane `x = 0` cuts the standard surface of genus two
`z² = (1 - x² - y²) ((x + 1/2)² + y² - 1/36) ((x - 1/2)² + y² - 1/36)` into its two handles.  The
part of the surface between the planes `x = -1/4` and `x = 1/4` is a tube round this section: an
embedded annulus (`Surface.SepTwist.tube`), sliced by the planes `x = const` into circles, whose
core is the section `x = 0` (`Surface.SepTwist.tube_core`).  The twist of the tube is an
orientation-preserving diffeomorphism `Surface.SepTwist.twist` of the surface: a Dehn twist about
a separating curve.

* `Surface.SepTwist.height`: the function `2 x + 1/2` on the surface, which is the height in the
  tube; the tube is the part of the surface where it lies in `[0, 1]`
  (`Surface.SepTwist.mem_range_tube_iff`), so that the tube separates the surface.
* `Surface.SepTwist.exists_family`: a smooth family of rotations of the circles of the tube,
  by whole turns near its two ends, extends by the identity to a smooth family of diffeomorphisms
  of the surface.

This file contains lemmas only; the definitions are auxiliary constructions for them.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.SepTwist

open StandardModel Hyperelliptic HoleTwist

/-! ### The tube -/

/-- The product of the two factors of the profile of genus two that belong to the holes. -/
def pair (x y : ℝ) : ℝ :=
  ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)

/-- The profile of the standard surface of genus two is the factor of the unit disc times the
product of the factors of the holes. -/
theorem profile_two_eq (x y : ℝ) : profile 2 x y = (1 - x ^ 2 - y ^ 2) * pair x y :=
  profile_two x y

/-- Between the two holes, for `|x| < 1 / 3`, the product of the factors of the holes is
positive. -/
theorem pair_pos {x : ℝ} (hx : x ^ 2 < 1 / 9) (y : ℝ) : 0 < pair x y := by
  have h1 : -(1 / 3) < x := by nlinarith
  have h2 : x < 1 / 3 := by nlinarith
  have h3 : 0 < (x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by nlinarith [sq_nonneg y]
  have h4 : 0 < (x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by nlinarith [sq_nonneg y]
  exact mul_pos h3 h4

/-- The first coordinate `(2 t - 1) / 4` of the circle of the tube at the height `t`. -/
def abscissa (t : ℝ) : ℝ := (2 * t - 1) / 4

/-- The circles of the tube lie between the planes `x = -1/4` and `x = 1/4`. -/
theorem abscissa_sq_lt (t : Icc (0 : ℝ) 1) : abscissa t ^ 2 < 1 / 9 := by
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  unfold abscissa
  nlinarith

/-- The radius `√(1 - x²)` of the section of the unit ball by the plane at the abscissa `x`. -/
def radius (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/-- The square of the radius. -/
theorem radius_sq {x : ℝ} (hx : x ^ 2 < 1 / 9) : radius x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by linarith)

/-- The radius is positive between the holes. -/
theorem radius_pos {x : ℝ} (hx : x ^ 2 < 1 / 9) : 0 < radius x :=
  Real.sqrt_pos.2 (by linarith)

/-- The formula of the tube, for a point `w` of the plane and a height `t`. -/
def tubeFormula (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[abscissa q.2, radius (abscissa q.2) * q.1.re,
    radius (abscissa q.2) * q.1.im *
      Real.sqrt (pair (abscissa q.2) (radius (abscissa q.2) * q.1.re))]

/-- The point of `ℝ³` at the angle `p.1` and the height `p.2` of the tube. -/
def tubeParam (p : Circle × Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 3) :=
  tubeFormula ((p.1 : ℂ), (p.2 : ℝ))

/-- The points of the tube lie on the standard surface of genus two. -/
theorem tubeParam_mem (p : Circle × Icc (0 : ℝ) 1) : tubeParam p ∈ standard 2 := by
  change (tubeParam p) 2 ^ 2 = profile 2 ((tubeParam p) 0) ((tubeParam p) 1)
  simp only [tubeParam, tubeFormula, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hx := abscissa_sq_lt p.2
  rw [profile_two_eq, mul_pow, Real.sq_sqrt (pair_pos hx _).le]
  have hz := re_sq_add_im_sq p.1
  have hr := radius_sq hx
  linear_combination
    (pair (abscissa p.2) (radius (abscissa p.2) * (p.1 : ℂ).re) * radius (abscissa p.2) ^ 2) * hz +
      pair (abscissa p.2) (radius (abscissa p.2) * (p.1 : ℂ).re) * hr

/-- The tube round the separating section of the standard surface of genus two: the part of the
surface between the planes `x = -1/4` and `x = 1/4`, parametrised by the closed annulus
`Circle × [0, 1]`.  The circle at the height `t` is the section of the surface by the plane
`x = (2 t - 1) / 4`. -/
def tube (p : Circle × Icc (0 : ℝ) 1) : standard 2 :=
  ⟨tubeParam p, tubeParam_mem p⟩

/-- The first coordinate of a point of the tube. -/
theorem tube_coord_zero (p : Circle × Icc (0 : ℝ) 1) :
    (tube p : EuclideanSpace ℝ (Fin 3)) 0 = abscissa p.2 := rfl

/-- The second coordinate of a point of the tube. -/
theorem tube_coord_one (p : Circle × Icc (0 : ℝ) 1) :
    (tube p : EuclideanSpace ℝ (Fin 3)) 1 = radius (abscissa p.2) * (p.1 : ℂ).re := rfl

/-- The third coordinate of a point of the tube. -/
theorem tube_coord_two (p : Circle × Icc (0 : ℝ) 1) :
    (tube p : EuclideanSpace ℝ (Fin 3)) 2 = radius (abscissa p.2) * (p.1 : ℂ).im *
      Real.sqrt (pair (abscissa p.2) (radius (abscissa p.2) * (p.1 : ℂ).re)) := rfl

/-- The formula of the tube is smooth between the holes. -/
theorem contDiffOn_tubeFormula :
    ContDiffOn ℝ ∞ tubeFormula {q : ℂ × ℝ | abscissa q.2 ^ 2 < 1 / 9} := by
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hx : ContDiff ℝ ∞ fun q : ℂ × ℝ => abscissa q.2 := by
    unfold abscissa
    fun_prop
  have hr : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => radius (abscissa q.2))
      {q : ℂ × ℝ | abscissa q.2 ^ 2 < 1 / 9} := by
    unfold radius
    refine (contDiff_const.sub (hx.pow 2)).contDiffOn.sqrt fun q hq => ?_
    have hq' : abscissa q.2 ^ 2 < 1 / 9 := hq
    linarith
  have hy : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => radius (abscissa q.2) * q.1.re)
      {q : ℂ × ℝ | abscissa q.2 ^ 2 < 1 / 9} := hr.mul hre.contDiffOn
  have hpair : ContDiffOn ℝ ∞
      (fun q : ℂ × ℝ => pair (abscissa q.2) (radius (abscissa q.2) * q.1.re))
      {q : ℂ × ℝ | abscissa q.2 ^ 2 < 1 / 9} := by
    unfold pair
    exact ((((hx.contDiffOn.add contDiffOn_const).pow 2).add (hy.pow 2)).sub contDiffOn_const).mul
      ((((hx.contDiffOn.sub contDiffOn_const).pow 2).add (hy.pow 2)).sub contDiffOn_const)
  unfold tubeFormula
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact hx.contDiffOn
  · exact hy
  · exact (hr.mul him.contDiffOn).mul (hpair.sqrt fun q hq => (pair_pos hq _).ne')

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
  exact contDiffOn_tubeFormula.contMDiffOn.comp_contMDiff hψ fun p => abscissa_sq_lt p.2

/-- The tube is a smooth map into the standard surface. -/
theorem contMDiff_tube : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ tube :=
  contMDiff_standard_of_comp_val 2 contMDiff_tubeParam

/-- The core circle of the tube is the section of the surface by the plane `x = 0`. -/
theorem tube_core (z : Circle) :
    tube (z, ⟨1 / 2, by norm_num, by norm_num⟩) = GenusTwo.sepLoop z := by
  apply Subtype.ext
  change tubeFormula ((z : ℂ), (1 / 2 : ℝ)) = GenusTwo.sepParam z
  have hx : abscissa (1 / 2) = 0 := by
    unfold abscissa
    norm_num
  have hr : radius 0 = 1 := by
    unfold radius
    norm_num
  have hp : Real.sqrt (pair 0 (z : ℂ).re) = (z : ℂ).re ^ 2 + 2 / 9 := by
    have : pair 0 (z : ℂ).re = ((z : ℂ).re ^ 2 + 2 / 9) ^ 2 := by
      unfold pair
      ring
    rw [this, Real.sqrt_sq (by positivity)]
  unfold tubeFormula GenusTwo.sepParam
  simp only [hx, hr, one_mul, hp]

/-! ### The differential of the tube -/

/-- The height in the tube, as a function on the surface: `2 x + 1/2`. -/
def height (q : standard 2) : ℝ := 2 * (q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2

/-- The height function is continuous. -/
theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The height function, on the tube. -/
theorem height_tube (p : Circle × Icc (0 : ℝ) 1) : height (tube p) = p.2 := by
  unfold height
  rw [tube_coord_zero]
  unfold abscissa
  ring

/-- The position of a point of the surface in its section by a plane `x = const`, rescaled in
the third coordinate: on the tube it is the radius of the section times the angle. -/
def sepVector (q : standard 2) : ℂ :=
  ⟨(q : EuclideanSpace ℝ (Fin 3)) 1,
    (q : EuclideanSpace ℝ (Fin 3)) 2 *
      (Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹⟩

/-- The rescaled position of a point of the tube. -/
theorem sepVector_tube (p : Circle × Icc (0 : ℝ) 1) :
    sepVector (tube p) = (radius (abscissa p.2) : ℂ) * (p.1 : ℂ) := by
  have hx := abscissa_sq_lt p.2
  have hs := Real.sqrt_pos.2 (pair_pos hx (radius (abscissa p.2) * (p.1 : ℂ).re))
  apply Complex.ext
  · change (tube p : EuclideanSpace ℝ (Fin 3)) 1 = _
    rw [tube_coord_one]
    simp
  · change (tube p : EuclideanSpace ℝ (Fin 3)) 2 * (Real.sqrt (pair
      ((tube p : EuclideanSpace ℝ (Fin 3)) 0) ((tube p : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹ = _
    rw [tube_coord_zero, tube_coord_one, tube_coord_two, mul_assoc, mul_inv_cancel₀ hs.ne']
    simp

/-- Coordinates near the tube which undo its parametrisation: the angle in the section by a
plane `x = const`, and the height. -/
def polar (q : standard 2) : Circle × ℝ :=
  (PlanarDomain.dir (sepVector q), height q)

/-- The coordinates undo the parametrisation of the tube. -/
theorem polar_tube (p : Circle × Icc (0 : ℝ) 1) : polar (tube p) = (p.1, (p.2 : ℝ)) := by
  refine Prod.ext ?_ (height_tube p)
  change PlanarDomain.dir (sepVector (tube p)) = p.1
  rw [sepVector_tube]
  exact PlanarDomain.dir_mul_coe (radius_pos (abscissa_sq_lt p.2)) p.1

/-- The tube is injective. -/
theorem injective_tube : Injective tube := by
  intro p q h
  have h1 := polar_tube p
  rw [h, polar_tube] at h1
  exact Prod.ext (congrArg Prod.fst h1).symm (Subtype.ext (congrArg Prod.snd h1).symm)

/-- The rescaled position is smooth at the points of the tube. -/
theorem contMDiffAt_sepVector (p : Circle × Icc (0 : ℝ) 1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ sepVector (tube p) := by
  have hx := abscissa_sq_lt p.2
  have hpos : 0 < pair ((tube p : EuclideanSpace ℝ (Fin 3)) 0)
      ((tube p : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [tube_coord_zero]
    exact pair_pos hx _
  have h0 := contMDiff_coord 2 0
  have h1 := contMDiff_coord 2 1
  have h2 := contMDiff_coord 2 2
  have hpair : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun q : standard 2 =>
      pair ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) := by
    unfold pair
    exact ((((h0.add contMDiff_const).pow 2).add (h1.pow 2)).sub contMDiff_const).mul
      ((((h0.sub contMDiff_const).pow 2).add (h1.pow 2)).sub contMDiff_const)
  have hinv : ContDiffAt ℝ ∞ (fun h : ℝ => (Real.sqrt h)⁻¹)
      (pair ((tube p : EuclideanSpace ℝ (Fin 3)) 0) ((tube p : EuclideanSpace ℝ (Fin 3)) 1)) :=
    (Real.contDiffAt_sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
  have him : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q : standard 2 =>
      (q : EuclideanSpace ℝ (Fin 3)) 2 * (Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
        ((q : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹) (tube p) :=
    (h2 (tube p)).mul (ContMDiffAt.comp (g := fun h : ℝ => (Real.sqrt h)⁻¹)
      (f := fun q : standard 2 =>
        pair ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1))
      (tube p) hinv.contMDiffAt (hpair (tube p)))
  have hprod : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : standard 2 =>
      ((q : EuclideanSpace ℝ (Fin 3)) 1,
        (q : EuclideanSpace ℝ (Fin 3)) 2 * (Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
          ((q : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹)) (tube p) :=
    (h1 (tube p)).prodMk_space him
  have hcomp : sepVector = (fun x : ℝ × ℝ => Complex.equivRealProdCLM.symm x) ∘
      fun q : standard 2 => ((q : EuclideanSpace ℝ (Fin 3)) 1,
        (q : EuclideanSpace ℝ (Fin 3)) 2 * (Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
          ((q : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹) := by
    funext q
    apply Complex.ext <;> simp [sepVector]
  rw [hcomp]
  exact ContMDiffAt.comp (tube p) Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt hprod

/-- The coordinates are smooth at the points of the tube. -/
theorem contMDiffAt_polar (p : Circle × Icc (0 : ℝ) 1) :
    ContMDiffAt (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ polar (tube p) := by
  have hne : sepVector (tube p) ≠ 0 := by
    rw [sepVector_tube]
    exact mul_ne_zero (by exact_mod_cast (radius_pos (abscissa_sq_lt p.2)).ne') p.1.coe_ne_zero
  have h1 : ContMDiffAt (𝓡 2) (𝓡 1) ∞ (PlanarDomain.dir ∘ sepVector) (tube p) :=
    ContMDiffAt.comp (tube p) (PlanarDomain.contMDiffAt_dir hne) (contMDiffAt_sepVector p)
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ height := by
    unfold height
    exact (contMDiff_const.mul (contMDiff_coord 2 0)).add contMDiff_const
  exact h1.prodMk (h2 (tube p))

/-- The differential of the tube is invertible at every point, the boundary circles included. -/
theorem bijective_mfderiv_tube (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p) := by
  obtain ⟨κ, hκ, hid⟩ : ∃ κ : Circle × ℝ → Circle × Icc (0 : ℝ) 1,
      ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) 1 κ
        ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ q : Circle × Icc (0 : ℝ) 1, κ (q.1, (q.2 : ℝ)) = q :=
    ⟨Prod.map id (projIcc (0 : ℝ) 1 zero_le_one),
      ContMDiffOn.prodMap contMDiffOn_id contMDiffOn_projIcc,
      fun q => Prod.ext rfl (projIcc_val zero_le_one q.2)⟩
  have hmem : ∀ q : Circle × Icc (0 : ℝ) 1,
      polar (tube q) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := by
    intro q
    rw [polar_tube]
    exact ⟨mem_univ _, q.2.2⟩
  have hst : (univ : Set (Circle × Icc (0 : ℝ) 1)) ⊆
      (polar ∘ tube) ⁻¹' ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) := by
    intro q _
    exact hmem q
  have hcomp : κ ∘ (polar ∘ tube) = id := by
    funext q
    change κ (polar (tube q)) = q
    rw [polar_tube]
    exact hid q
  have hL : MDifferentiableAt (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) polar (tube p) :=
    (contMDiffAt_polar p).mdifferentiableAt (by simp)
  have he : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p :=
    contMDiff_tube.mdifferentiableAt (by simp)
  have hK := (hκ.mdifferentiableOn one_ne_zero (polar (tube p)) (hmem p)).hasMFDerivWithinAt
  have hM := HasMFDerivAt.comp p hL.hasMFDerivAt he.hasMFDerivAt
  have h0 := HasMFDerivWithinAt.comp (f := polar ∘ tube) p hK hM.hasMFDerivWithinAt hst
  have h1 := (hasMFDerivWithinAt_univ.1 h0).mfderiv
  rw [hcomp, mfderiv_id] at h1
  have hinj : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p) := by
    intro v w hvw
    have hv := DFunLike.congr_fun h1 v
    have hw := DFunLike.congr_fun h1 w
    refine hv.trans (Eq.trans ?_ hw.symm)
    change mfderivWithin ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) κ
        ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) (polar (tube p))
        (mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) polar (tube p)
          (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p v)) =
      mfderivWithin ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) κ
        ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) (polar (tube p))
        (mfderiv (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) polar (tube p)
          (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p w))
    rw [hvw]
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) tube p
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : _ →ₗ[ℝ] _)) hdim).1 hinj⟩

/-! ### The tube separates the surface -/

/-- The norm of the rescaled position of a point of the surface between the holes is the radius
of its section. -/
theorem norm_sepVector {q : standard 2}
    (hx : ((q : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 < 1 / 9) :
    ‖sepVector q‖ = radius ((q : EuclideanSpace ℝ (Fin 3)) 0) := by
  have hmem := (GenusTwo.mem_iff _).1 q.2
  have hpair := pair_pos hx ((q : EuclideanSpace ℝ (Fin 3)) 1)
  have hs := Real.sqrt_pos.2 hpair
  have hsq : Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
      ((q : EuclideanSpace ℝ (Fin 3)) 1)) ^ 2 =
      pair ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) :=
    Real.sq_sqrt hpair.le
  refine (sq_eq_sq₀ (norm_nonneg _) (radius_pos hx).le).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply, radius_sq hx]
  change (q : EuclideanSpace ℝ (Fin 3)) 1 * (q : EuclideanSpace ℝ (Fin 3)) 1 +
    (q : EuclideanSpace ℝ (Fin 3)) 2 * (Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
      ((q : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹ *
    ((q : EuclideanSpace ℝ (Fin 3)) 2 * (Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
      ((q : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹) = 1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2
  have h2 : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
      (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) *
        Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
          ((q : EuclideanSpace ℝ (Fin 3)) 1)) ^ 2 := by
    rw [hsq]
    exact hmem
  field_simp
  linear_combination h2

/-- **The tube is the part of the surface between the planes `x = -1/4` and `x = 1/4`**: a point
of the surface lies on the tube exactly when its height lies in `[0, 1]`.  So the surface without
the tube falls into the two parts `x < -1/4` and `x > 1/4`. -/
theorem mem_range_tube_iff (q : standard 2) : q ∈ range tube ↔ height q ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [height_tube]
    exact p.2.2
  · intro hq
    have hxt : abscissa (height q) = (q : EuclideanSpace ℝ (Fin 3)) 0 := by
      unfold abscissa height
      ring
    have hx : ((q : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 < 1 / 9 := by
      have := abscissa_sq_lt ⟨height q, hq⟩
      rwa [hxt] at this
    have hρ := radius_pos hx
    have hnorm := norm_sepVector hx
    have hne : sepVector q ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      exact hρ.ne hnorm
    have hpair := pair_pos hx ((q : EuclideanSpace ℝ (Fin 3)) 1)
    have hs := Real.sqrt_pos.2 hpair
    have hre : radius ((q : EuclideanSpace ℝ (Fin 3)) 0) *
        (PlanarDomain.dir (sepVector q) : ℂ).re = (q : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [PlanarDomain.coe_dir hne, hnorm, Complex.div_ofReal_re]
      change radius ((q : EuclideanSpace ℝ (Fin 3)) 0) *
        ((q : EuclideanSpace ℝ (Fin 3)) 1 / radius ((q : EuclideanSpace ℝ (Fin 3)) 0)) = _
      field_simp
    have him : radius ((q : EuclideanSpace ℝ (Fin 3)) 0) *
        (PlanarDomain.dir (sepVector q) : ℂ).im = (q : EuclideanSpace ℝ (Fin 3)) 2 *
          (Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
            ((q : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹ := by
      rw [PlanarDomain.coe_dir hne, hnorm, Complex.div_ofReal_im]
      change radius ((q : EuclideanSpace ℝ (Fin 3)) 0) *
        ((q : EuclideanSpace ℝ (Fin 3)) 2 * (Real.sqrt (pair ((q : EuclideanSpace ℝ (Fin 3)) 0)
          ((q : EuclideanSpace ℝ (Fin 3)) 1)))⁻¹ / radius ((q : EuclideanSpace ℝ (Fin 3)) 0)) = _
      field_simp
    refine ⟨(PlanarDomain.dir (sepVector q), ⟨height q, hq⟩), Subtype.ext ?_⟩
    refine GenusTwo.vec3_ext ?_ ?_ ?_
    · rw [tube_coord_zero]
      exact hxt
    · rw [tube_coord_one]
      change radius (abscissa (height q)) * (PlanarDomain.dir (sepVector q) : ℂ).re = _
      rw [hxt, hre]
    · rw [tube_coord_two]
      change radius (abscissa (height q)) * (PlanarDomain.dir (sepVector q) : ℂ).im *
        Real.sqrt (pair (abscissa (height q)) (radius (abscissa (height q)) *
          (PlanarDomain.dir (sepVector q) : ℂ).re)) = _
      rw [hxt, hre, him, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

/-! ### The twist -/

/-- Some orientation-preserving diffeomorphism of the standard surface of genus two is the twist
by one turn of the tube round the separating section and the identity off the tube. -/
theorem exists_twist :
    ∃ f : diffeoGroup (standardOrientation 2) (∅ : Set (standard 2)),
      (∀ p, (f : standard 2 ≃ₜ standard 2) (tube p) = tube (AnnulusTwist.twist 1 p)) ∧
        ∀ x, x ∉ range tube → (f : standard 2 ≃ₜ standard 2) x = x :=
  AnnulusExtension.exists_twist (standardOrientation 2) injective_tube contMDiff_tube
    bijective_mfderiv_tube (disjoint_empty _)

/-- The twist about the separating section: the orientation-preserving diffeomorphism of the
standard surface of genus two which rotates the circle at the height `t` of the tube, the
section of the surface by the plane `x = (2 t - 1) / 4`, by the angle `2π ρ(t)`, where `ρ` rises
from `0` to `1`, and which is the identity off the tube.  It is a Dehn twist about the section
`x = 0`, a curve that separates the surface into its two handles; whether it is the right-handed
or the left-handed one for the orientation of the surface is not decided here. -/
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

end Surface.SepTwist
