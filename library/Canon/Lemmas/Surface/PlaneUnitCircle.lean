/-
Unit circles in the plane as closed curves: velocities, determinants of velocities, common
points, and the circle run through several times.
-/
import Canon.Lemmas.Surface.ClosedCurveVelocity

/-!
# Unit circles in the plane as closed curves

The plane is `EuclideanSpace ℝ (Fin 2)`, read as the complex numbers through
`ClosedCurve.planeEquiv`.

* `ClosedCurve.unitCircleAt c`: the unit circle with centre `c`, run through once
  counterclockwise; it is injective, its velocity at `s` is `s i`, and the determinant of the
  velocities of two such circles at `s` and `t` is `Re s Im t - Im s Re t`.
* `ClosedCurve.unitCircleAt_zero_eq_one_add_I_iff`: the circles with centres `0` and `1 + i` meet
  exactly at `1` and at `i`; `ClosedCurve.unitCircleAt_zero_ne_three`: the circles with centres
  `0` and `3` do not meet.
* `ClosedCurve.unitCirclePow n`: the unit circle with centre `0` run through `n` times; for
  `n = 2` every point has at most two preimages, for `n = 4` the point `1` has at least three.
* `ClosedCurve.encard_preimage_sumElim`: the number of preimages of a point under
  `f ⊔ g : A ⊔ B → C` is the sum of the numbers of its preimages under `f` and under `g`.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace ClosedCurve

/-- The number of preimages of a point under `f ⊔ g : A ⊔ B → C` is the sum of the numbers of its
preimages under `f` and under `g`. -/
theorem encard_preimage_sumElim {A B C : Type*} (f : A → C) (g : B → C) (p : C) :
    (Sum.elim f g ⁻¹' {p}).encard = (f ⁻¹' {p}).encard + (g ⁻¹' {p}).encard := by
  have h : Sum.elim f g ⁻¹' {p} = Sum.inl '' (f ⁻¹' {p}) ∪ Sum.inr '' (g ⁻¹' {p}) := by
    ext (a | b) <;> simp
  have hd : Disjoint (Sum.inl '' (f ⁻¹' {p}) : Set (A ⊕ B)) (Sum.inr '' (g ⁻¹' {p})) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact Sum.inr_ne_inl hb
  rw [h, Set.encard_union_eq hd, Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]

/-- The complex plane as the model plane of surfaces, `z ↦ (Re z, Im z)`. -/
def planeEquiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The first coordinate of `planeEquiv z` is the real part of `z`. -/
theorem planeEquiv_apply_zero (z : ℂ) : planeEquiv z 0 = z.re := by simp [planeEquiv]

/-- The second coordinate of `planeEquiv z` is the imaginary part of `z`. -/
theorem planeEquiv_apply_one (z : ℂ) : planeEquiv z 1 = z.im := by simp [planeEquiv]

/-- The inclusion of the unit circle into the complex plane is smooth. -/
theorem contMDiff_circle_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  haveI := finrank_real_complex_fact'
  contMDiff_coe_sphere (E := ℂ)

/-- The squares of the real and imaginary parts of a point of the unit circle add up to `1`. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [← h]
  ring

/-! ### The unit circle with a given centre -/

/-- The unit circle with centre `c` in the plane, run through once counterclockwise. -/
def unitCircleAt (c : ℂ) : ClosedCurve (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun z : Circle => planeEquiv ((z : ℂ) + c),
    (planeEquiv.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.comp
      contMDiff_circle_coe⟩

/-- The unit circle with centre `c` takes `z` to the point `z + c` of the plane. -/
theorem unitCircleAt_apply (c : ℂ) (z : Circle) : unitCircleAt c z = planeEquiv ((z : ℂ) + c) :=
  rfl

/-- Two unit circles, with centres `c` and `c'`, agree at the points `s` and `t` exactly when the
complex numbers `s + c` and `t + c'` are equal. -/
theorem unitCircleAt_eq_iff (c c' : ℂ) (s t : Circle) :
    unitCircleAt c s = unitCircleAt c' t ↔ (s : ℂ) + c = t + c' :=
  planeEquiv.injective.eq_iff

/-- A unit circle in the plane is injective. -/
theorem unitCircleAt_injective (c : ℂ) : Function.Injective (unitCircleAt c) := fun z w h =>
  Circle.coe_injective (add_right_cancel ((unitCircleAt_eq_iff c c z w).1 h))

/-- Every point of the plane has at most one preimage under a unit circle. -/
theorem encard_preimage_unitCircleAt_le (c : ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    (unitCircleAt c ⁻¹' {p}).encard ≤ 1 :=
  Set.encard_le_one_iff.2 fun _ _ ha hb => unitCircleAt_injective c (ha.trans hb.symm)

/-- The velocity of a unit circle at `s` is `s i`. -/
theorem velocity_unitCircleAt (c : ℂ) (s : Circle) :
    (unitCircleAt c).velocity s = planeEquiv ((s : ℂ) * Complex.I) := by
  have hg : HasDerivAt (fun u : ℝ => (s : ℂ) * Complex.exp (u * Complex.I) + c)
      ((s : ℂ) * Complex.I) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.const_mul
      (s : ℂ)).add_const c
    simpa using this
  have hf : HasDerivAt (fun u : ℝ => unitCircleAt c (s * Circle.exp u))
      (planeEquiv ((s : ℂ) * Complex.I)) 0 :=
    planeEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  unfold ClosedCurve.velocity
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  simp

/-- The determinant of the velocities of two unit circles at `s` and at `t`. -/
theorem velocityDet_unitCircleAt (c c' : ℂ) (s t : Circle) :
    (unitCircleAt c).velocityDet (unitCircleAt c') s t =
      (s : ℂ).re * (t : ℂ).im - (s : ℂ).im * (t : ℂ).re := by
  simp only [velocityDet, velocity_unitCircleAt, planeEquiv_apply_zero, planeEquiv_apply_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- The unit circles with centres `0` and `1 + i` meet at `1` and at `i`, and nowhere else. -/
theorem unitCircleAt_zero_eq_one_add_I_iff (s t : Circle) :
    unitCircleAt 0 s = unitCircleAt (1 + Complex.I) t ↔
      ((s : ℂ) = 1 ∧ (t : ℂ) = -Complex.I) ∨ ((s : ℂ) = Complex.I ∧ (t : ℂ) = -1) := by
  rw [unitCircleAt_eq_iff, add_zero]
  constructor
  · intro h
    have hre : (s : ℂ).re = (t : ℂ).re + 1 := by simpa using congrArg Complex.re h
    have him : (s : ℂ).im = (t : ℂ).im + 1 := by simpa using congrArg Complex.im h
    have hs := re_sq_add_im_sq s
    have ht := re_sq_add_im_sq t
    rw [hre, him] at hs
    have hsum : (t : ℂ).re + (t : ℂ).im = -1 := by nlinarith
    have hprod : (t : ℂ).re * (t : ℂ).im = 0 := by nlinarith
    rcases mul_eq_zero.1 hprod with h0 | h0
    · have h1 : (t : ℂ).im = -1 := by linarith
      exact Or.inl ⟨Complex.ext (by simp [hre, h0]) (by simp [him, h1]),
        Complex.ext (by simp [h0]) (by simp [h1])⟩
    · have h1 : (t : ℂ).re = -1 := by linarith
      exact Or.inr ⟨Complex.ext (by simp [hre, h1]) (by simp [him, h0]),
        Complex.ext (by simp [h1]) (by simp [h0])⟩
  · rintro (⟨hs, ht⟩ | ⟨hs, ht⟩) <;> rw [hs, ht] <;> ring

/-- The point `1` lies on the unit circles with centres `0` and `1 + i`: it is the point of
parameter `1` of the first and of parameter `-i` of the second. -/
theorem unitCircleAt_zero_one_eq :
    unitCircleAt 0 1 = unitCircleAt (1 + Complex.I) (Circle.exp (-(π / 2))) := by
  refine (unitCircleAt_zero_eq_one_add_I_iff _ _).2 (Or.inl ⟨Circle.coe_one, ?_⟩)
  rw [Circle.coe_exp]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- The unit circles with centres `0` and `3` do not meet. -/
theorem unitCircleAt_zero_ne_three (s t : Circle) : unitCircleAt 0 s ≠ unitCircleAt 3 t := by
  rw [Ne, unitCircleAt_eq_iff, add_zero]
  intro h
  have hre : (s : ℂ).re = (t : ℂ).re + 3 := by simpa using congrArg Complex.re h
  have hs := re_sq_add_im_sq s
  have ht := re_sq_add_im_sq t
  nlinarith [sq_nonneg (s : ℂ).im, sq_nonneg (t : ℂ).im, sq_nonneg ((t : ℂ).re + 1)]

/-! ### The unit circle run through several times -/

/-- The unit circle with centre `0`, run through `n` times: `z ↦ z ^ n`. -/
def unitCirclePow (n : ℕ) : ClosedCurve (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun z : Circle => planeEquiv ((z : ℂ) ^ n),
    (planeEquiv.contDiff.comp (contDiff_id.pow n)).contMDiff.comp contMDiff_circle_coe⟩

/-- The unit circle run through `n` times takes `z` to the point `z ^ n` of the plane. -/
theorem unitCirclePow_apply (n : ℕ) (z : Circle) : unitCirclePow n z = planeEquiv ((z : ℂ) ^ n) :=
  rfl

/-- The unit circle with centre `3` does not meet the unit circle with centre `0`, however often
the latter is run through. -/
theorem unitCirclePow_ne_unitCircleAt_three (n : ℕ) (s t : Circle) :
    unitCirclePow n s ≠ unitCircleAt 3 t := by
  rw [Ne, unitCirclePow_apply, unitCircleAt_apply, planeEquiv.injective.eq_iff]
  intro h
  have hre : ((s ^ n : Circle) : ℂ).re = (t : ℂ).re + 3 := by
    rw [Circle.coe_pow, h]; simp
  have hs := re_sq_add_im_sq (s ^ n)
  have ht := re_sq_add_im_sq t
  nlinarith [sq_nonneg ((s ^ n : Circle) : ℂ).im, sq_nonneg (t : ℂ).im,
    sq_nonneg ((t : ℂ).re + 1)]

/-- Every point of the plane has at most two preimages under the circle run through twice. -/
theorem encard_preimage_unitCirclePow_two_le (p : EuclideanSpace ℝ (Fin 2)) :
    (unitCirclePow 2 ⁻¹' {p}).encard ≤ 2 := by
  rcases (unitCirclePow 2 ⁻¹' {p}).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · rw [he, Set.encard_empty]
    exact zero_le
  · have hsub : unitCirclePow 2 ⁻¹' {p} ⊆ {z, z * Circle.exp π} := by
      intro w hw
      have h1 : (w : ℂ) ^ 2 = (z : ℂ) ^ 2 :=
        planeEquiv.injective ((show unitCirclePow 2 w = p from hw).trans
          (show unitCirclePow 2 z = p from hz).symm)
      have h2 : ((w : ℂ) - z) * ((w : ℂ) + z) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (Circle.coe_injective (sub_eq_zero.1 h3))
      · refine Or.inr (Circle.coe_injective ?_)
        rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
        linear_combination h3
    calc (unitCirclePow 2 ⁻¹' {p}).encard ≤ ({z, z * Circle.exp π} : Set Circle).encard :=
          Set.encard_le_encard hsub
      _ ≤ ({z * Circle.exp π} : Set Circle).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; norm_num

/-- The point `1` of the plane has more than two preimages under the circle run through four
times: `1`, `i` and `-1` are among them. -/
theorem two_lt_encard_preimage_unitCirclePow_four :
    2 < (unitCirclePow 4 ⁻¹' {planeEquiv 1}).encard := by
  have hI : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hπ : ((Circle.exp π : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I
  have h1 : (1 : Circle) ≠ Circle.exp (π / 2) := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    simp [hI] at this
  have h2 : (1 : Circle) ≠ Circle.exp π := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    simp [hπ] at this
    norm_num at this
  have h3 : Circle.exp (π / 2) ≠ Circle.exp π := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).im) h
    simp [hI, hπ] at this
  have hsub : ({1, Circle.exp (π / 2), Circle.exp π} : Set Circle) ⊆
      unitCirclePow 4 ⁻¹' {planeEquiv 1} := by
    rintro w (rfl | rfl | rfl)
    · show planeEquiv (((1 : Circle) : ℂ) ^ 4) = planeEquiv 1
      simp
    · show planeEquiv (((Circle.exp (π / 2) : Circle) : ℂ) ^ 4) = planeEquiv 1
      rw [hI, Complex.I_pow_four]
    · show planeEquiv (((Circle.exp π : Circle) : ℂ) ^ 4) = planeEquiv 1
      rw [hπ]; norm_num
  have h4 : ({1, Circle.exp (π / 2), Circle.exp π} : Set Circle).encard = 3 :=
    Set.encard_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
  calc (2 : ℕ∞) < 3 := by norm_num
    _ = ({1, Circle.exp (π / 2), Circle.exp π} : Set Circle).encard := h4.symm
    _ ≤ _ := Set.encard_le_encard hsub

end ClosedCurve
