/-
A Morse function on the product of a circle and a three-sphere.
-/
import Canon.Lemmas.Kirby.DottedCircle
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Models.Published5.ClosingFunction.Quadratic

/-!
# A Morse function on the product of a circle and a three-sphere

The function `(u, y) ↦ -(3 + Re u) y₃` on `S¹ × S³` has the critical points `(±1, ±e₃)`, of index
zero, one, three and four, and `{f < 0}` is the product of the circle and an open hemisphere.
-/

open Filter Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.CircleSphere

open Export.Manifold.DiagQuadratic Kirby.DottedCircle Manifold

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The function `(u, y) ↦ -(3 + Re u) y₃`. -/
def height (q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  -((3 + (q.1 : ℂ).re) * (q.2 : EuclideanSpace ℝ (Fin 4)) 3)

/-- Coordinates around the critical point `(-s, -t e₃)`, where `s` and `t` are signs. -/
def coord (s t : ℝ) (q : ℂ × EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q.1.im / √(2 * (1 - s * q.1.re)), q.2 0 * √((3 + q.1.re) / (2 * (1 - t * q.2 3))),
    q.2 1 * √((3 + q.1.re) / (2 * (1 - t * q.2 3))),
    q.2 2 * √((3 + q.1.re) / (2 * (1 - t * q.2 3)))]

/-- The component of the inverse of the coordinates in the plane. -/
def planeInv (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (s * (2 * x 0 ^ 2 - 1) : ℝ) + (2 * x 0 * √(1 - x 0 ^ 2) : ℝ) * Complex.I

/-- The square of the distance from the critical point in the sphere. -/
def sphereNorm (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / (3 + s * (2 * x 0 ^ 2 - 1))

/-- The component of the inverse of the coordinates in `ℝ⁴`. -/
def spaceInv (s t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 1 * √(4 * (1 - sphereNorm s x) / (3 + s * (2 * x 0 ^ 2 - 1))),
    x 2 * √(4 * (1 - sphereNorm s x) / (3 + s * (2 * x 0 ^ 2 - 1))),
    x 3 * √(4 * (1 - sphereNorm s x) / (3 + s * (2 * x 0 ^ 2 - 1))), t * (2 * sphereNorm s x - 1)]

/-- The weights of the function in the coordinates. -/
def weight (s t : ℝ) : Fin 4 → ℝ := ![2 * s * t, -2 * t, -2 * t, -2 * t]

section

variable {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
  {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The equation of the circle. -/
theorem re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (u : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  linarith

/-- The equation of the sphere. -/
theorem sum_sq (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq y.1
  rw [mem_sphere_zero_iff_norm.1 y.2, one_pow, Fin.sum_univ_four] at h
  exact h.symm

/-- The factor of the function is positive. -/
theorem factor_pos (u : Circle) : 0 < 3 + (u : ℂ).re := by
  nlinarith [re_sq_add_im_sq u, sq_nonneg (u : ℂ).im]

include hs in
/-- The square of the first coordinate. -/
theorem coord_zero_sq (h1 : s * (q.1 : ℂ).re < 1) :
    coord s t (q.1, q.2) 0 ^ 2 = (1 + s * (q.1 : ℂ).re) / 2 := by
  have h := re_sq_add_im_sq q.1
  have h3 : 0 < 2 * (1 - s * (q.1 : ℂ).re) := by linarith
  show ((q.1 : ℂ).im / √(2 * (1 - s * (q.1 : ℂ).re))) ^ 2 = _
  rw [div_pow, Real.sq_sqrt h3.le, div_eq_div_iff h3.ne' two_ne_zero]
  linear_combination 2 * h + 2 * (q.1 : ℂ).re ^ 2 * hs

include ht in
/-- The sum of the squares of the other coordinates. -/
theorem coord_sq_add (h2 : t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    coord s t (q.1, q.2) 1 ^ 2 + coord s t (q.1, q.2) 2 ^ 2 + coord s t (q.1, q.2) 3 ^ 2 =
      (3 + (q.1 : ℂ).re) * ((1 + t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3) / 2) := by
  have h := sum_sq q.2
  have hp := factor_pos q.1
  have h3 : 0 < 2 * (1 - t * q.2.1 3) := by linarith
  show (q.2.1 0 * √((3 + (q.1 : ℂ).re) / (2 * (1 - t * q.2.1 3)))) ^ 2 +
    (q.2.1 1 * √((3 + (q.1 : ℂ).re) / (2 * (1 - t * q.2.1 3)))) ^ 2 +
      (q.2.1 2 * √((3 + (q.1 : ℂ).re) / (2 * (1 - t * q.2.1 3)))) ^ 2 = _
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← add_mul, ← add_mul,
    mul_div_assoc', div_eq_iff h3.ne']
  linear_combination (3 + (q.1 : ℂ).re) * h + (3 + (q.1 : ℂ).re) * q.2.1 3 ^ 2 * ht

include hs ht in
/-- The function in the coordinates. -/
theorem height_eq_quad (h1 : s * (q.1 : ℂ).re < 1)
    (h2 : t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    height q = t * (3 - s) + quad (weight s t) (coord s t (q.1, q.2)) := by
  have e0 := coord_zero_sq (t := t) hs h1
  have e1 := coord_sq_add (s := s) ht h2
  rw [quad_apply, Fin.sum_univ_four]
  simp only [weight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [e0, height]
  linear_combination 2 * t * e1 - (q.1 : ℂ).re * t * hs + ((3 + (q.1 : ℂ).re) * q.2.1 3) * ht

include hs in
/-- The inverse of the first coordinate. -/
theorem planeInv_coord (h1 : s * (q.1 : ℂ).re < 1) :
    planeInv s (coord s t (q.1, q.2)) = q.1 := by
  have e0 := coord_zero_sq (t := t) hs h1
  have h3 : 0 < 2 * (1 - s * (q.1 : ℂ).re) := by linarith
  have h4 := Real.sqrt_pos.2 h3
  have h5 : √((1 - s * (q.1 : ℂ).re) / 2) = √(2 * (1 - s * (q.1 : ℂ).re)) / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by linarith) (by positivity), div_mul_div_comm,
      Real.mul_self_sqrt h3.le]
    ring
  have h6 : coord s t (q.1, q.2) 0 = (q.1 : ℂ).im / √(2 * (1 - s * (q.1 : ℂ).re)) := rfl
  apply Complex.ext
  · simp only [planeInv, e0, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
    linear_combination (q.1 : ℂ).re * hs
  · simp only [planeInv, e0, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
    rw [show 1 - (1 + s * (q.1 : ℂ).re) / 2 = (1 - s * (q.1 : ℂ).re) / 2 by ring, h5, h6]
    field_simp
    ring

include hs ht in
/-- The inverse of the other coordinates. -/
theorem spaceInv_coord (h1 : s * (q.1 : ℂ).re < 1)
    (h2 : t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    spaceInv s t (coord s t (q.1, q.2)) = q.2 := by
  have e0 := coord_zero_sq (t := t) hs h1
  have e1 := coord_sq_add (s := s) ht h2
  have hp := factor_pos q.1
  have h3 : 0 < 2 * (1 - t * q.2.1 3) := by linarith
  have h4 : 3 + s * (2 * coord s t (q.1, q.2) 0 ^ 2 - 1) = 3 + (q.1 : ℂ).re := by
    rw [e0]
    linear_combination (q.1 : ℂ).re * hs
  have h5 : sphereNorm s (coord s t (q.1, q.2)) = (1 + t * q.2.1 3) / 2 := by
    rw [sphereNorm, h4, e1, mul_div_cancel_left₀ _ hp.ne']
  have h6 : √((3 + (q.1 : ℂ).re) / (2 * (1 - t * q.2.1 3))) *
      √(4 * (1 - (1 + t * q.2.1 3) / 2) / (3 + (q.1 : ℂ).re)) = 1 := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_one,
      show 4 * (1 - (1 + t * q.2.1 3) / 2) = 2 * (1 - t * q.2.1 3) by ring, div_mul_div_comm,
      mul_comm, div_self (by positivity)]
  ext i
  fin_cases i
  · show q.2.1 0 * _ * _ = _
    rw [h4, h5, mul_assoc, h6, mul_one]
    rfl
  · show q.2.1 1 * _ * _ = _
    rw [h4, h5, mul_assoc, h6, mul_one]
    rfl
  · show q.2.1 2 * _ * _ = _
    rw [h4, h5, mul_assoc, h6, mul_one]
    rfl
  · show t * (2 * sphereNorm s (coord s t (q.1, q.2)) - 1) = q.2.1 3
    rw [h5]
    linear_combination q.2.1 3 * ht

end

variable {s t : ℝ}

/-- The component of the inverse of the coordinates in the plane is differentiable. -/
theorem differentiableAt_planeInv {x : EuclideanSpace ℝ (Fin 4)} (hx : x 0 ^ 2 < 1) :
    DifferentiableAt ℝ (planeInv s) x := by
  have h1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 4) => √(1 - x 0 ^ 2)) x :=
    DifferentiableAt.sqrt (f := fun x : EuclideanSpace ℝ (Fin 4) => 1 - x 0 ^ 2) (by fun_prop)
      (sub_pos.2 hx).ne'
  unfold planeInv
  fun_prop

/-- The component of the inverse of the coordinates in `ℝ⁴` is differentiable. -/
theorem differentiableAt_spaceInv {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < 3 + s * (2 * x 0 ^ 2 - 1)) (hx' : sphereNorm s x < 1) :
    DifferentiableAt ℝ (spaceInv s t) x := by
  have h : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x i) x := fun i =>
    (contDiff_coord i).contDiffAt
  have hA : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => 3 + s * (2 * x 0 ^ 2 - 1)) x :=
    contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_const.mul ((h 0).pow 2)).sub
      contDiffAt_const))
  have hN : ContDiffAt ℝ ∞ (sphereNorm s) x :=
    ((((h 1).pow 2).add ((h 2).pow 2)).add ((h 3).pow 2)).div hA hx.ne'
  have hr : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) =>
      √(4 * (1 - sphereNorm s x) / (3 + s * (2 * x 0 ^ 2 - 1)))) x :=
    ((contDiffAt_const.mul (contDiffAt_const.sub hN)).div hA hx.ne').sqrt
      (div_pos (by linarith) hx).ne'
  refine ContDiffAt.differentiableAt (n := ∞) (contDiffAt_euclidean.2 fun i => ?_) (by simp)
  fin_cases i
  · exact (h 1).mul hr
  · exact (h 2).mul hr
  · exact (h 3).mul hr
  · exact contDiffAt_const.mul ((contDiffAt_const.mul hN).sub contDiffAt_const)

variable {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The domain of the coordinates is open. -/
theorem eventually_lt (h1 : s * (q.1 : ℂ).re < 1)
    (h2 : t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    ∀ᶠ p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in 𝓝 q,
      s * (p.1 : ℂ).re < 1 ∧ t * (p.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1 := by
  have c1 : Continuous fun p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    s * (p.1 : ℂ).re := by fun_prop
  have c2 : Continuous fun p : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    t * (p.2 : EuclideanSpace ℝ (Fin 4)) 3 := by fun_prop
  exact (c1.continuousAt.eventually_lt continuousAt_const h1).and
    (c2.continuousAt.eventually_lt continuousAt_const h2)

/-- The coordinates are smooth. -/
theorem contMDiffAt_coord (h1 : s * (q.1 : ℂ).re < 1)
    (h2 : t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    ContMDiffAt ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞
      (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => coord s t (q.1, q.2)) q := by
  have hre : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => q.1.re :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => q.1.im :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have hy : ∀ i : Fin 4, ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 4) => q.2 i := fun i =>
    (contDiff_coord i).comp contDiff_snd
  have h3 : 0 < 2 * (1 - s * (q.1 : ℂ).re) := by linarith
  have h4 : 0 < 2 * (1 - t * q.2.1 3) := by linarith
  have hr : ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 4) =>
      √((3 + q.1.re) / (2 * (1 - t * q.2 3)))) ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 4))) :=
    ((contDiffAt_const.add hre.contDiffAt).div (contDiffAt_const.mul (contDiffAt_const.sub
      (contDiffAt_const.mul (hy 3).contDiffAt))) h4.ne').sqrt (div_pos (factor_pos q.1) h4).ne'
  refine contMDiffAt_coords (G := coord s t) (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  · exact him.contDiffAt.div ((contDiffAt_const.mul (contDiffAt_const.sub
      (contDiffAt_const.mul hre.contDiffAt))).sqrt h3.ne') (Real.sqrt_pos.2 h3).ne'
  · exact (hy 0).contDiffAt.mul hr
  · exact (hy 1).contDiffAt.mul hr
  · exact (hy 2).contDiffAt.mul hr

/-- The coordinates are local coordinates. -/
theorem bijective_mfderiv_coord (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (h1 : s * (q.1 : ℂ).re < 1)
    (h2 : t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 3)) (𝓡 4)
      (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => coord s t (q.1, q.2)) q) := by
  set φ : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) :=
    fun q => coord s t (q.1, q.2)
  have hd : MDifferentiableAt ((𝓡 1).prod (𝓡 3)) (𝓡 4) φ q :=
    (contMDiffAt_coord h1 h2).mdifferentiableAt (by simp)
  have hU := eventually_lt h1 h2
  have e0 := coord_zero_sq (t := t) hs h1
  have e1 : φ q 0 ^ 2 < 1 := by
    rw [e0]
    linarith
  have e2 : 3 + s * (2 * φ q 0 ^ 2 - 1) = 3 + (q.1 : ℂ).re := by
    rw [e0]
    linear_combination (q.1 : ℂ).re * hs
  have e3 : sphereNorm s (φ q) < 1 := by
    rw [sphereNorm, e2, coord_sq_add (s := s) ht h2, mul_div_cancel_left₀ _ (factor_pos q.1).ne']
    linarith
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {β : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → F} {ψ : EuclideanSpace ℝ (Fin 4) → F}
      (_ : DifferentiableAt ℝ ψ (φ q)) (_ : β =ᶠ[𝓝 q] ψ ∘ φ)
      {v w : TangentSpace ((𝓡 1).prod (𝓡 3)) q}
      (_ : mfderiv ((𝓡 1).prod (𝓡 3)) (𝓡 4) φ q v = mfderiv ((𝓡 1).prod (𝓡 3)) (𝓡 4) φ q w),
      mfderiv ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, F) β q v = mfderiv ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, F) β q w := by
    intro F _ _ β ψ hψ hβ v w hvw
    rw [hβ.mfderiv_eq, mfderiv_comp q hψ.mdifferentiableAt hd]
    exact congrArg (mfderiv (𝓡 4) 𝓘(ℝ, F) ψ (φ q)) hvw
  have hinj : Function.Injective (mfderiv ((𝓡 1).prod (𝓡 3)) (𝓡 4) φ q) := by
    intro v w hvw
    have f1 := key (β := fun q => (q.1 : ℂ)) (differentiableAt_planeInv (s := s) e1)
      (by filter_upwards [hU] with p hp using (planeInv_coord hs hp.1).symm) hvw
    have f2 := key (β := fun q => (q.2 : EuclideanSpace ℝ (Fin 4)))
      (differentiableAt_spaceInv (s := s) (t := t) (e2 ▸ factor_pos q.1) e3)
      (by filter_upwards [hU] with p hp using (spaceInv_coord hs ht hp.1 hp.2).symm) hvw
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have g1 := mfderiv_comp q (I := (𝓡 1).prod (𝓡 3)) (I' := 𝓡 1) (I'' := 𝓘(ℝ, ℂ))
      (g := fun z : Circle => (z : ℂ)) (f := Prod.fst)
      ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)).mdifferentiableAt (by simp))
      mdifferentiableAt_fst
    have g2 := mfderiv_comp q (I := (𝓡 1).prod (𝓡 3)) (I' := 𝓡 3)
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (g := (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _)) (f := Prod.snd)
      ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)) mdifferentiableAt_snd
    rw [mfderiv_fst] at g1
    rw [mfderiv_snd] at g2
    refine Prod.ext (HigherBord.injective_mfderiv_circle_coe q.1 ?_)
      (injective_mfderiv_coe_sphere q.2 ?_)
    · exact ((DFunLike.congr_fun g1 v).symm.trans f1).trans (DFunLike.congr_fun g1 w)
    · exact ((DFunLike.congr_fun g2 v).symm.trans f2).trans (DFunLike.congr_fun g2 w)
  have hdim : Module.finrank ℝ (TangentSpace ((𝓡 1).prod (𝓡 3)) q) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (φ q)) := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
    simp
  have : FiniteDimensional ℝ (TangentSpace ((𝓡 1).prod (𝓡 3)) q) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) (φ q)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (mfderiv ((𝓡 1).prod (𝓡 3)) (𝓡 4) φ q).toLinearMap)).1 hinj⟩

/-- The origin of the coordinates. -/
theorem coord_eq_zero_iff (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (h1 : s * (q.1 : ℂ).re < 1)
    (h2 : t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    coord s t (q.1, q.2) = 0 ↔
      s * (q.1 : ℂ).re = -1 ∧ t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = -1 := by
  have e0 := coord_zero_sq (t := t) hs h1
  have e1 := coord_sq_add (s := s) ht h2
  have hp := factor_pos q.1
  constructor
  · intro h
    simp only [h, PiLp.zero_apply] at e0 e1
    refine ⟨by linarith, ?_⟩
    have := (mul_eq_zero.1 (show (3 + (q.1 : ℂ).re) * ((1 + t * q.2.1 3) / 2) = 0 by
      rw [← e1]; ring)).resolve_left hp.ne'
    linarith
  · rintro ⟨h3, h4⟩
    rw [h3, add_neg_cancel, zero_div] at e0
    rw [h4, add_neg_cancel, zero_div, mul_zero] at e1
    have k1 := sq_nonneg (coord s t (q.1, q.2) 1)
    have k2 := sq_nonneg (coord s t (q.1, q.2) 2)
    have k3 := sq_nonneg (coord s t (q.1, q.2) 3)
    have z1 : coord s t (q.1, q.2) 1 ^ 2 = 0 := by linarith
    have z2 : coord s t (q.1, q.2) 2 ^ 2 = 0 := by linarith
    have z3 : coord s t (q.1, q.2) 3 ^ 2 = 0 := by linarith
    ext i
    fin_cases i
    exacts [(pow_eq_zero_iff two_ne_zero).1 e0, (pow_eq_zero_iff two_ne_zero).1 z1,
      (pow_eq_zero_iff two_ne_zero).1 z2, (pow_eq_zero_iff two_ne_zero).1 z3]

/-- The function in the coordinates, near a point. -/
theorem height_eventuallyEq (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (h1 : s * (q.1 : ℂ).re < 1)
    (h2 : t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1) :
    height =ᶠ[𝓝 q] fun p => t * (3 - s) + quad (weight s t) (coord s t (p.1, p.2)) := by
  filter_upwards [eventually_lt h1 h2] with p hp using height_eq_quad hs ht hp.1 hp.2

/-- Every point lies in the domain of some of the coordinates. -/
theorem exists_sign (q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ s t : ℝ, s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ s * (q.1 : ℂ).re < 1 ∧
      t * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1 := by
  have key : ∀ a : ℝ, ∃ s : ℝ, s ^ 2 = 1 ∧ s * a < 1 := fun a => by
    rcases le_total a 0 with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  obtain ⟨s, hs, h1⟩ := key (q.1 : ℂ).re
  obtain ⟨t, ht, h2⟩ := key ((q.2 : EuclideanSpace ℝ (Fin 4)) 3)
  exact ⟨s, t, hs, ht, h1, h2⟩

/-- The function is smooth. -/
theorem contMDiff_height : ContMDiff ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ height := fun q => by
  obtain ⟨s, t, hs, ht, h1, h2⟩ := exists_sign q
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (height_eventuallyEq hs ht h1 h2)
  exact ((contDiff_const.add (contDiff_quad (weight s t))).contMDiff _).comp q
    (contMDiffAt_coord h1 h2)

/-- No weight is zero. -/
theorem weight_ne_zero (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (i : Fin 4) : weight s t i ≠ 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  fin_cases i <;> simp [weight, hs0, ht0]

/-- The critical points are `(±1, ±e₃)`. -/
theorem isCriticalPoint_height_iff : IsCriticalPoint ((𝓡 1).prod (𝓡 3)) height q ↔
    (q.1 : ℂ).re ^ 2 = 1 ∧ (q.2 : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
  obtain ⟨s, t, hs, ht, h1, h2⟩ := exists_sign q
  rw [isCriticalPoint_iff_of_quad (weight_ne_zero hs ht) (contMDiffAt_coord h1 h2)
    (bijective_mfderiv_coord hs ht h1 h2) (height_eventuallyEq hs ht h1 h2),
    coord_eq_zero_iff hs ht h1 h2]
  have key : ∀ {a b : ℝ}, a ^ 2 = 1 → a * b < 1 → (a * b = -1 ↔ b ^ 2 = 1) := fun {a b} ha hb => by
    rw [show b ^ 2 = (a * b) * (a * b) by rw [← sq, mul_pow, ha, one_mul], mul_self_eq_one_iff,
      or_iff_right hb.ne]
  rw [key hs h1, key ht h2]

/-- The number of negative weights. -/
theorem ncard_weight_neg {s t : ℝ} {n : ℕ} {A : Finset (Fin 4)} (hA : A.card = n)
    (h : ∀ i, weight s t i < 0 ↔ i ∈ A) : {i | weight s t i < 0}.ncard = n := by
  rw [← hA, ← ncard_coe_finset]
  exact congrArg ncard (ext h)

/-- The critical points are non-degenerate, with index zero, one, three and four and these
values. -/
theorem morse_height (hq : IsCriticalPoint ((𝓡 1).prod (𝓡 3)) height q) :
    IsNondegenerateCriticalPointB ((𝓡 1).prod (𝓡 3)) height q ∧
      ((q.1 : ℂ).re = 1 ∧ (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = 1 ∧
          morseIndexB ((𝓡 1).prod (𝓡 3)) height q = 0 ∧ height q = -4 ∨
        (q.1 : ℂ).re = -1 ∧ (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = 1 ∧
          morseIndexB ((𝓡 1).prod (𝓡 3)) height q = 1 ∧ height q = -2 ∨
        (q.1 : ℂ).re = -1 ∧ (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = -1 ∧
          morseIndexB ((𝓡 1).prod (𝓡 3)) height q = 3 ∧ height q = 2 ∨
        (q.1 : ℂ).re = 1 ∧ (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = -1 ∧
          morseIndexB ((𝓡 1).prod (𝓡 3)) height q = 4 ∧ height q = 4) := by
  obtain ⟨h1, h2⟩ := isCriticalPoint_height_iff.1 hq
  have hs : (-(q.1 : ℂ).re) ^ 2 = 1 := by rwa [neg_sq]
  have ht : (-(q.2 : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 = 1 := by rwa [neg_sq]
  have h3 : -(q.1 : ℂ).re * (q.1 : ℂ).re = -1 := by linarith
  have h4 : -(q.2 : EuclideanSpace ℝ (Fin 4)) 3 * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 = -1 := by
    linarith
  have h5 : -(q.1 : ℂ).re * (q.1 : ℂ).re < 1 := by linarith
  have h6 : -(q.2 : EuclideanSpace ℝ (Fin 4)) 3 * (q.2 : EuclideanSpace ℝ (Fin 4)) 3 < 1 := by
    linarith
  have h0 := (coord_eq_zero_iff hs ht h5 h6).2 ⟨h3, h4⟩
  refine ⟨isNondegenerateCriticalPointB_of_quad (weight_ne_zero hs ht)
    BoundarylessManifold.isInteriorPoint (contMDiffAt_coord h5 h6)
    (bijective_mfderiv_coord hs ht h5 h6) (height_eventuallyEq hs ht h5 h6) h0, ?_⟩
  have hi := morseIndexB_of_quad BoundarylessManifold.isInteriorPoint (contMDiffAt_coord h5 h6)
    (bijective_mfderiv_coord hs ht h5 h6) (height_eventuallyEq hs ht h5 h6) h0
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h1) with h7 | h7 <;>
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h2) with h8 | h8 <;> rw [h7, h8] at hi
  · refine Or.inl ⟨h7, h8, hi.trans (ncard_weight_neg (A := ∅) rfl fun i => ?_), ?_⟩
    · fin_cases i <;> norm_num [weight]
    · rw [height, h7, h8]
      norm_num
  · refine Or.inr (Or.inr (Or.inr ⟨h7, h8, hi.trans (ncard_weight_neg (A := Finset.univ) rfl
      fun i => ?_), ?_⟩))
    · fin_cases i <;> norm_num [weight]
    · rw [height, h7, h8]
      norm_num
  · refine Or.inr (Or.inl ⟨h7, h8, hi.trans (ncard_weight_neg (A := {0}) rfl fun i => ?_), ?_⟩)
    · fin_cases i <;> norm_num [weight]
    · rw [height, h7, h8]
      norm_num
  · refine Or.inr (Or.inr (Or.inl ⟨h7, h8, hi.trans (ncard_weight_neg (A := {1, 2, 3}) rfl
      fun i => ?_), ?_⟩))
    · fin_cases i <;> norm_num [weight] <;> decide
    · rw [height, h7, h8]
      norm_num

end Published5.CircleSphere

end
