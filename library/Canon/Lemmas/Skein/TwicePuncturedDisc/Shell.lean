/-
The torus shell around the outer loop of the thickened twice-punctured disc.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.Skein.TorusShellTwist
import Canon.Lemmas.Skein.TwicePuncturedDisc.Collar

/-!
# The torus shell around the outer loop

The thickened torus `(Circle × Circle) × ℝ` is mapped into the thickened twice-punctured disc as
the complement of the core in an open solid torus around the outer loop: in the coordinates
`(z, q, x)` of the collar covering, the point `((a, b), t)` goes to the point whose angle along
the collar is the argument of `a` and whose position `(z, q)` in the plane across the collar has
polar radius `exp t` and polar angle minus the argument of `b`.  So the curves of slope `(1, 0)`
run along the outer loop, the curve of slope `(0, 1)` is a meridian of the solid torus, and the
height of the thickened torus grows away from the core.

The map `Skein.TwicePuncturedDisc.shell` is smooth, injective and orientation-preserving, and a
meridian pushed towards the core bounds a disc which misses everything further out: in the
skein module, multiplying on the right by the class of the meridian before applying the shell
multiplies by `-(A² + A⁻²)`.  These are the hypotheses of the twist formula
`Skein.thread_comp_torusSlopeBand_one_one`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.shell`: the map; `shell_exp`: in the coordinates of the collar.
* `contMDiff_shell`, `injective_shell`, `preserves_shell`: smooth, injective,
  orientation-preserving.
* `Skein.TwicePuncturedDisc.helixBand`, `shell_torusSlopeBand`: the bands over the slope curves
  of the torus, seen in the collar covering.
* `Skein.TwicePuncturedDisc.map_shell_mul_meridian`: the meridian relation.
-/

open scoped Manifold ContDiff
open Set Real TopologicalSpace Function

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The point of the plane with polar radius `collarRadius q` in the direction of a unit vector
`(c, s)` lies in the interior of the twice-punctured disc. -/
theorem collar_mem_interior_of_sq_add_sq (q : ℝ) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    !₂[collarRadius q * c, collarRadius q * s] ∈ Opens.interior twicePuncturedDisc := by
  obtain ⟨t, rfl, rfl⟩ := exists_cos_eq_sin_eq h
  exact collar_mem_interior q _

/-- The coordinates of a point of the unit circle are those of a unit vector. -/
theorem circle_re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  linarith

/-- The torus shell around the outer loop: the point `((a, b), t)` of the thickened torus is
sent to the point of the thickened twice-punctured disc whose polar angle is the argument of
`a`, and whose height `z` and radial parameter `q` are `exp t` times the real part and minus
`exp t` times the imaginary part of `b`. -/
def shell (x : (Circle × Circle) × ℝ) : Opens.interior twicePuncturedDisc × ℝ :=
  (toDisc !₂[collarRadius (-(Real.exp x.2 * (x.1.2 : ℂ).im)) * (x.1.1 : ℂ).re,
      collarRadius (-(Real.exp x.2 * (x.1.2 : ℂ).im)) * (x.1.1 : ℂ).im],
    Real.exp x.2 * (x.1.2 : ℂ).re)

/-- The torus shell in the coordinates of the collar covering. -/
theorem shell_exp (θ φ t : ℝ) :
    shell ((Circle.exp θ, Circle.exp φ), t) =
      collarCover !₂[Real.exp t * cos φ, -(Real.exp t * sin φ), θ / (2 * π)] := by
  have hpi := pi_pos
  have h : 2 * π * (θ / (2 * π)) = θ := by field_simp
  unfold shell collarCover
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine Prod.ext ?_ ?_
  · simp [h]
  · simp

/-- Every point of the thickened torus has angles. -/
theorem exists_exp_eq (x : (Circle × Circle) × ℝ) :
    ∃ θ φ : ℝ, x = ((Circle.exp θ, Circle.exp φ), x.2) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1.1
  obtain ⟨φ, hφ⟩ := Circle.exp_surjective x.1.2
  exact ⟨θ, φ, by rw [hθ, hφ]⟩

/-- The torus shell is smooth. -/
theorem contMDiff_shell :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ shell := by
  have ht : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => Real.exp q.2) :=
    Real.contDiff_exp.contMDiff.comp contMDiff_snd
  have ha : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.1 : ℂ)) :=
    PlanarDomain.contMDiff_coe_circle.comp (contMDiff_fst.comp contMDiff_fst)
  have hb : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ)) :=
    PlanarDomain.contMDiff_coe_circle.comp (contMDiff_snd.comp contMDiff_fst)
  have hare : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.1 : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp ha
  have haim : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.1 : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp ha
  have hbre : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hb
  have hbim : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hb
  have hr : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => collarRadius (-(Real.exp q.2 * (q.1.2 : ℂ).im))) :=
    (contDiff_collarRadius.comp contDiff_neg).contMDiff.comp (ht.mul hbim)
  refine ContMDiff.prodMk ?_ (ht.mul hbre)
  refine (ContMDiff.subtypeVal_comp_iff (Opens.interior twicePuncturedDisc) _).1 ?_
  have e : (Subtype.val ∘ fun x : (Circle × Circle) × ℝ =>
      toDisc !₂[collarRadius (-(Real.exp x.2 * (x.1.2 : ℂ).im)) * (x.1.1 : ℂ).re,
        collarRadius (-(Real.exp x.2 * (x.1.2 : ℂ).im)) * (x.1.1 : ℂ).im]) =
      fun x : (Circle × Circle) × ℝ =>
        (!₂[collarRadius (-(Real.exp x.2 * (x.1.2 : ℂ).im)) * (x.1.1 : ℂ).re,
          collarRadius (-(Real.exp x.2 * (x.1.2 : ℂ).im)) * (x.1.1 : ℂ).im] :
          EuclideanSpace ℝ (Fin 2)) :=
    funext fun x => coe_toDisc (collar_mem_interior_of_sq_add_sq _ (circle_re_sq_add_im_sq _))
  rw [e]
  have hpi : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 2 → ℝ) ∞
      (fun x : (Circle × Circle) × ℝ =>
        ![collarRadius (-(Real.exp x.2 * (x.1.2 : ℂ).im)) * (x.1.1 : ℂ).re,
          collarRadius (-(Real.exp x.2 * (x.1.2 : ℂ).im)) * (x.1.1 : ℂ).im]) := by
    refine contMDiff_pi_space.2 fun i => ?_
    fin_cases i
    · exact hr.mul hare
    · exact hr.mul haim
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contMDiff.comp hpi

/-- The torus shell is injective. -/
theorem injective_shell : Injective shell := by
  intro x x' h
  obtain ⟨θ, φ, hx⟩ := exists_exp_eq x
  obtain ⟨θ', φ', hx'⟩ := exists_exp_eq x'
  have hpi := pi_pos
  rw [hx, hx', shell_exp, shell_exp, isLatticeCover_collarCover.2.2.2,
    mem_collarLattice_iff] at h
  obtain ⟨k, h0, h1, h2⟩ := h
  simp only [PiLp.sub_apply] at h0 h1 h2
  simp at h0 h1 h2
  have hE := Real.exp_pos x.2
  have hE' := Real.exp_pos x'.2
  have hsq : Real.exp x.2 ^ 2 = Real.exp x'.2 ^ 2 := by
    have hp := sin_sq_add_cos_sq φ
    have hq := sin_sq_add_cos_sq φ'
    have e1 : Real.exp x.2 * cos φ = Real.exp x'.2 * cos φ' := by linarith
    have e2 : Real.exp x.2 * sin φ = Real.exp x'.2 * sin φ' := by linarith
    have : Real.exp x.2 ^ 2 = (Real.exp x.2 * cos φ) ^ 2 + (Real.exp x.2 * sin φ) ^ 2 := by
      linear_combination (-(Real.exp x.2 ^ 2)) * hp
    rw [this, e1, e2]
    linear_combination (Real.exp x'.2 ^ 2) * hq
  have hexp : Real.exp x.2 = Real.exp x'.2 := by nlinarith
  have ht : x.2 = x'.2 := Real.exp_injective hexp
  have hc : cos φ = cos φ' := by
    have e1 : Real.exp x.2 * cos φ = Real.exp x'.2 * cos φ' := by linarith
    rw [hexp] at e1
    exact mul_left_cancel₀ hE'.ne' e1
  have hs : sin φ = sin φ' := by
    have e2 : Real.exp x.2 * sin φ = Real.exp x'.2 * sin φ' := by linarith
    rw [hexp] at e2
    exact mul_left_cancel₀ hE'.ne' e2
  have hb : Circle.exp φ = Circle.exp φ' := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs]
  have ha : Circle.exp θ = Circle.exp θ' := by
    have hθ : θ = θ' + k * (2 * π) := by
      field_simp at h2
      linarith
    rw [hθ]
    simp [Circle.exp_add]
  rw [hx, hx', ha, hb, ht]

/-! ### Orientation -/

/-- The shell in the coordinates of the covering of the thickened torus by `ℝ³` and of the
collar covering. -/
def shellChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (p 2) * cos (π / 5 * p 1), -(Real.exp (p 2) * sin (π / 5 * p 1)), p 0 / 10]

/-- The first coordinate of the shell in coordinates. -/
theorem shellChart_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    shellChart p 0 = Real.exp (p 2) * cos (π / 5 * p 1) := by
  simp [shellChart]

/-- The second coordinate of the shell in coordinates. -/
theorem shellChart_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    shellChart p 1 = -(Real.exp (p 2) * sin (π / 5 * p 1)) := by
  simp [shellChart]

/-- The third coordinate of the shell in coordinates. -/
theorem shellChart_apply_two (p : EuclideanSpace ℝ (Fin 3)) : shellChart p 2 = p 0 / 10 := by
  simp [shellChart]

/-- The shell composed with the covering of the thickened torus is the collar covering composed
with the shell in coordinates. -/
theorem shell_comp_cover :
    shell ∘ TorusChart.thickTorusCover = collarCover ∘ shellChart := by
  funext p
  have hpi := pi_pos
  have h0 : (π / 5 * p 0 + 0 * p 1) / (2 * π) = p 0 / 10 := by
    field_simp
    ring
  have h1 : 0 * p 0 + π / 5 * p 1 = π / 5 * p 1 := by ring
  simp only [comp_apply, TorusChart.thickTorusCover, Prod.map_apply, shell_exp, h0, h1]
  rfl

/-- The shell in coordinates is smooth. -/
theorem contDiff_shellChart : ContDiff ℝ ∞ shellChart := by
  rw [contDiff_euclidean]
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hE : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.exp (p 2) :=
    Real.contDiff_exp.comp h2
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, shellChart_apply_zero]
    exact hE.mul (contDiff_cos.comp (contDiff_const.mul h1))
  · simp only [Fin.mk_one, shellChart_apply_one]
    exact (hE.mul (contDiff_sin.comp (contDiff_const.mul h1))).neg
  · simp only [Fin.reduceFinMk, shellChart_apply_two]
    exact h0.div_const _

/-- The matrix of the derivative of the shell in coordinates. -/
def shellJacobian (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -(Real.exp (p 2) * (π / 5 * sin (π / 5 * p 1))), Real.exp (p 2) * cos (π / 5 * p 1);
    0, -(Real.exp (p 2) * (π / 5 * cos (π / 5 * p 1))), -(Real.exp (p 2) * sin (π / 5 * p 1));
    1 / 10, 0, 0]

/-- The determinant of the derivative of the shell in coordinates is positive. -/
theorem det_shellJacobian_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < (shellJacobian p).det := by
  have hpi := pi_pos
  have hE := Real.exp_pos (p 2)
  have h : (shellJacobian p).det = π / 50 * Real.exp (p 2) ^ 2 := by
    simp only [shellJacobian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    have hcs := sin_sq_add_cos_sq (π / 5 * p 1)
    linear_combination (π / 50 * Real.exp (p 2) ^ 2) * hcs
  rw [h]
  positivity

/-- The derivative of the shell in coordinates. -/
theorem hasFDerivAt_shellChart (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt shellChart (Matrix.toLpLin 2 2 (shellJacobian p)).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hV : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => π / 5 * x 1)
      ((π / 5) • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    h1.const_mul (π / 5)
  have hE := h2.exp
  have hC := hV.cos
  have hS := hV.sin
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp only [Fin.zero_eta, shellChart_apply_zero]
    refine (hE.fun_mul hC).congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.mk_one, shellChart_apply_one]
    refine (hE.fun_mul hS).fun_neg.congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.reduceFinMk, shellChart_apply_two]
    have h10 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0 / 10)
        ((1 / 10 : ℝ) •
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
      (h0.const_mul (1 / 10 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by ring)
    refine h10.congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The determinant of the derivative of the shell in coordinates is positive. -/
theorem det_fderiv_shellChart_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ shellChart p).det := by
  rw [(hasFDerivAt_shellChart p).fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 (shellJacobian p)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (shellJacobian p) := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  exact det_shellJacobian_pos p

/-- The torus shell carries the orientation of the thickened torus to the orientation of the
thickened twice-punctured disc. -/
theorem preserves_shell :
    (thickenedOrientation Surface.torusOrientation).Preserves (thickenedOrientation orientation)
      shell := by
  intro q
  obtain ⟨p, rfl⟩ := TorusChart.surjective_thickTorusCover q
  refine Manifold.Orientation.PreservesAt.of_comp_right (TorusChart.preserves_thickTorusCover p)
    ?_ (contMDiff_shell.mdifferentiableAt (by simp))
    (TorusChart.contMDiff_thickTorusCover.mdifferentiableAt (by simp))
  rw [shell_comp_cover]
  exact Manifold.Orientation.PreservesAt.comp (preserves_collarCover (shellChart p))
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_shellChart_pos p))
    (contMDiff_collarCover.mdifferentiableAt (by simp))
    (contDiff_shellChart.contMDiff.mdifferentiableAt (by simp))

/-! ### The slope bands in the collar covering -/

/-- The band over the curve of slope `(p, q)` of the shell, in the coordinates of the collar
covering: a helix of radius `exp t` around the third axis, which turns `q` times, clockwise in
the plane of the first two coordinates, while the third coordinate advances by `p`. -/
def helixBand (p q : ℤ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp x.2 * cos (2 * π * q * x.1), -(Real.exp x.2 * sin (2 * π * q * x.1)), p * x.1]

/-- The shell carries the band over the curve of slope `(p, q)` of the torus to the image of the
helix band under the collar covering. -/
theorem shell_torusSlopeBand (p q : ℤ) (x : ℝ × ℝ) :
    shell (torusSlopeBand p q x) = collarCover (helixBand p q x) := by
  have hpi := pi_pos
  have h : 2 * π * p * x.1 / (2 * π) = p * x.1 := by field_simp
  unfold torusSlopeBand helixBand
  rw [shell_exp, h]

/-! ### The meridian relation -/

/-- The shell carries the points of the thickened torus over the meridian `a = 1`, at the heights
between `log (1 / 8)` and `log (1 / 4)`, to the flat annulus of radii `1 / 8` and `1 / 4` about
the third axis in the coordinates of the collar covering. -/
theorem shell_image_meridian :
    shell '' (range (Torus.slopeParam 0 1) ×ˢ Icc (Real.log (1 / 8)) (Real.log (1 / 4))) =
      collarCover '' ((fun p : EuclideanSpace ℝ (Fin 3) => 0 + (1 / 8 : ℝ) • p) ''
        standardAnnulus) := by
  have hpi := pi_pos
  ext y
  constructor
  · rintro ⟨x, ⟨⟨s, hs⟩, hx2⟩, rfl⟩
    have hx : x = ((Circle.exp (2 * π * (0 : ℤ) * s), Circle.exp (2 * π * (1 : ℤ) * s)), x.2) :=
      Prod.ext hs.symm rfl
    have h1 : (1 / 8 : ℝ) ≤ Real.exp x.2 := by
      have := Real.exp_le_exp.2 hx2.1
      rwa [Real.exp_log (by norm_num)] at this
    have h2 : Real.exp x.2 ≤ 1 / 4 := by
      have := Real.exp_le_exp.2 hx2.2
      rwa [Real.exp_log (by norm_num)] at this
    have hcs := sin_sq_add_cos_sq (2 * π * (1 : ℤ) * s)
    have e3 : 8 * (Real.exp x.2 * cos (2 * π * (1 : ℤ) * s)) *
          (8 * (Real.exp x.2 * cos (2 * π * (1 : ℤ) * s))) +
        -(8 * (Real.exp x.2 * sin (2 * π * (1 : ℤ) * s))) *
          -(8 * (Real.exp x.2 * sin (2 * π * (1 : ℤ) * s))) = 64 * Real.exp x.2 ^ 2 := by
      linear_combination 64 * Real.exp x.2 ^ 2 * hcs
    refine ⟨_, ⟨!₂[8 * (Real.exp x.2 * cos (2 * π * (1 : ℤ) * s)),
      -(8 * (Real.exp x.2 * sin (2 * π * (1 : ℤ) * s))), 0], ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e3]
      nlinarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e3]
      nlinarith
    · rw [hx, shell_exp]
      congr 1
      ext k
      fin_cases k <;> simp
  · rintro ⟨_, ⟨p, ⟨hp2, hp1, hp4⟩, rfl⟩, rfl⟩
    set ρ : ℝ := Real.sqrt (p 0 * p 0 + p 1 * p 1) with hρdef
    have hρsq : ρ ^ 2 = p 0 * p 0 + p 1 * p 1 :=
      Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    have hρnn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ1 : 1 ≤ ρ := by nlinarith
    have hρ2 : ρ ≤ 2 := by nlinarith
    have hρ0 : 0 < ρ := by linarith
    obtain ⟨s, hc, hsn⟩ := exists_cos_eq_sin_eq (a := p 0 / ρ) (b := -(p 1 / ρ)) (by
      field_simp
      linarith)
    refine ⟨((Circle.exp (2 * π * (0 : ℤ) * s), Circle.exp (2 * π * (1 : ℤ) * s)),
      Real.log (ρ / 8)), ⟨⟨s, rfl⟩, ?_, ?_⟩, ?_⟩
    · exact Real.log_le_log (by norm_num) (by linarith)
    · exact Real.log_le_log (by positivity) (by linarith)
    · rw [shell_exp, Real.exp_log (by positivity)]
      have e1 : (2 : ℝ) * π * ((1 : ℤ) : ℝ) * s = 2 * π * s := by simp
      rw [e1, hc, hsn]
      congr 1
      ext k
      fin_cases k
      · simp
        field_simp
      · simp
        field_simp
      · simp [hp2]

/-- The meridian relation for the torus shell: in the skein module of the thickened
twice-punctured disc, applying the shell after multiplying on the right by the class of the
curve of slope `(0, 1)` of the torus is multiplying by `-(A² + A⁻²)`.  The meridian, pushed below
everything else, bounds a disc across the solid torus inside the shell. -/
theorem map_shell_mul_meridian {R : Type*} [CommRing R] (A : Rˣ)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation orientation) R A shell (x * torusThreaded R A (0, 1)) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation orientation) R A shell x := by
  classical
  -- the meridian band, at the heights between `log (1 / 8)` and `log (1 / 4)`
  set m : ℝ := (Real.log (1 / 4) + Real.log (1 / 8)) / 2 with hm
  set r : ℝ := (Real.log (1 / 4) - Real.log (1 / 8)) / 2 with hr
  have hr0 : 0 < r := by
    have : Real.log (1 / 8) < Real.log (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [hr]
    linarith
  have hlog4 : Real.log (1 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hcop : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
  set bm : Fin 1 → ℝ × ℝ → (Circle × Circle) × ℝ :=
    fun _ => verticalBand (Torus.slopeParam 0 1) (fun _ => m) r with hbm
  have hband : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) bm :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => Torus.slopeParam 0 1)
      (m := fun _ => m) (r := fun _ => r) (fun _ => hr0)
      (fun _ => Torus.contMDiff_slopeParam 0 1) (fun _ => Torus.periodic_slopeParam 0 1)
      (fun _ t => Torus.mfderiv_slopeParam_ne_zero (Or.inr one_ne_zero) t)
      (fun _ t t' e => (Torus.slopeParam_eq_iff hcop).1 e)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
  set M₀ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
    ⟨bandSet bm, ⟨1, bm, hband, rfl⟩⟩ with hM₀
  have hM₀set : (M₀ : Set ((Circle × Circle) × ℝ)) =
      range (Torus.slopeParam 0 1) ×ˢ Icc (Real.log (1 / 8)) (Real.log (1 / 4)) := by
    have h1 : (M₀ : Set ((Circle × Circle) × ℝ)) = bandSet bm := rfl
    rw [h1, hbm, bandSet_verticalBand_const_const (fun _ : Fin 1 => Torus.slopeParam 0 1) m hr0,
      iUnion_const]
    congr 2 <;> rw [hm, hr] <;> ring
  have hM₀mk : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A M₀ =
      torusThreaded R A (0, 1) := by
    rw [← thread_X (thickenedOrientation Surface.torusOrientation) A hband M₀ rfl,
      torusThreaded_of_isCoprime R A hcop, ← range_slopeParam_eq_torusCurve]
    have h := thread_verticalBand_const Surface.torusOrientation A
      (Torus.contMDiff_slopeParam 0 1) (Torus.periodic_slopeParam 0 1)
      (fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inr one_ne_zero) t)
      (fun t t' e => (Torus.slopeParam_eq_iff hcop).1 e)
      (fun _ => BoundarylessManifold.isInteriorPoint) m hr0 (Polynomial.X : Polynomial R)
    rw [Polynomial.aeval_X] at h
    exact h
  haveI : T2Space (Circle × Circle) := inferInstance
  -- reduction to the classes of framed links
  set c : R := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) with hc
  set Φ := SkeinModule.map (thickenedOrientation Surface.torusOrientation)
    (thickenedOrientation orientation) R A shell with hΦ
  have key : Φ.comp (LinearMap.mulRight R (torusThreaded R A (0, 1))) = c • Φ := by
    refine SkeinModule.hom_ext _ R A fun L => ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply]
    -- push the link to positive heights
    set L₁ := L.stack ∅ with hL₁
    have hL₁mk : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁ :=
      (SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.stack_empty_isotopic L)).symm
    have hL₁pos : ∀ p ∈ (L₁ : Set ((Circle × Circle) × ℝ)), 0 < p.2 := by
      intro p hp
      rw [hL₁, FramedLink.coe_stack] at hp
      rcases hp with ⟨q, -, rfl⟩ | ⟨q, hq, -⟩
      · exact Height.up_pos _
      · exact absurd hq (by simp)
    have hdisj : Disjoint (L₁ : Set ((Circle × Circle) × ℝ))
        (M₀ : Set ((Circle × Circle) × ℝ)) := by
      rw [Set.disjoint_left]
      intro p hp hp'
      rw [hM₀set] at hp'
      linarith [hL₁pos p hp, hp'.2.2]
    set U := L₁.union M₀ with hU
    have hUset : (U : Set ((Circle × Circle) × ℝ)) =
        (L₁ : Set ((Circle × Circle) × ℝ)) ∪ (M₀ : Set ((Circle × Circle) × ℝ)) :=
      FramedLink.coe_union hdisj
    have hmul : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁ *
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A M₀ =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A U := by
      refine SkeinAlgebra.mk_mul_mk_of_above Surface.torusOrientation R A (fun p hp q hq _ => ?_)
        hUset
      rw [hM₀set] at hq
      linarith [hL₁pos p hp, hq.2.2]
    rw [hL₁mk, ← hM₀mk, hmul, hΦ, SkeinModule.map_mk contMDiff_shell injective_shell
      preserves_shell, SkeinModule.map_mk contMDiff_shell injective_shell preserves_shell]
    have htriv : IsTrivialUnion (thickenedOrientation orientation) (L₁.map shell)
        (U.map shell) := by
      refine isLatticeCover_collarCover.isTrivialUnion preserves_collarCover 0
        (l := 1 / 8) (by norm_num) (collarLattice_coord_lt (by norm_num)) ?_ ?_
      · rw [FramedLink.coe_map contMDiff_shell injective_shell preserves_shell,
          Set.disjoint_left]
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨x, hx, hxy⟩
        obtain ⟨θ, φ, hxe⟩ := exists_exp_eq x
        have hx2 := hL₁pos x hx
        rw [hxe, shell_exp, isLatticeCover_collarCover.2.2.2, mem_collarLattice_iff] at hxy
        obtain ⟨k, h0, h1, -⟩ := hxy
        have hp0 := abs_le.1 (hp 0)
        have hp1 := abs_le.1 (hp 1)
        have he : 1 < Real.exp x.2 := Real.one_lt_exp_iff.2 hx2
        have hcs := sin_sq_add_cos_sq φ
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.smul_apply, smul_eq_mul, zero_add] at h0 h1
        have e0 : Real.exp x.2 * cos φ = 1 / 8 * p 0 := by linarith
        have e1 : Real.exp x.2 * sin φ = -(1 / 8 * p 1) := by linarith
        have hsq : Real.exp x.2 ^ 2 = (1 / 8 * p 0) ^ 2 + (1 / 8 * p 1) ^ 2 := by
          rw [← e0, ← neg_sq (1 / 8 * p 1), ← e1]
          linear_combination (-(Real.exp x.2 ^ 2)) * hcs
        nlinarith
      · rw [FramedLink.coe_map contMDiff_shell injective_shell preserves_shell,
          FramedLink.coe_map contMDiff_shell injective_shell preserves_shell, hUset,
          Set.image_union, hM₀set, shell_image_meridian]
    rw [SkeinModule.mk_trivialUnion _ R A htriv, hc, neg_smul]
    congr 2
    ring
  have := LinearMap.congr_fun key x
  rwa [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply] at this

end Skein.TwicePuncturedDisc
