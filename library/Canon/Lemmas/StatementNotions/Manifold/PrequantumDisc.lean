/-
The prequantum line bundle of the unit disc.
-/
import Canon.Lemmas.StatementNotions.Manifold.OpensOneForm
import Canon.QuantumRep.SUn.Prequantum

/-!
# The prequantum line bundle of the unit disc

The unit disc with the coordinates `a` and `b` and the area form `da ∧ db` has a trivial line bundle
with a connection that has the curvature `-√-1 da ∧ db`.  Its circle bundle is an open part of the
space with the coordinates `x`, `y` and `z`: the circle rotates this space about the third axis, and
the projection is `a = x² + y² - 2` and `b = z`.  The connection form is
`(x dy - y dx) / (x² + y²) - a db`.

## Main definitions

* `StatementNotions.PrequantumDisc.disc`, `StatementNotions.PrequantumDisc.total`
* `StatementNotions.PrequantumDisc.proj`, `StatementNotions.PrequantumDisc.coef`
* `StatementNotions.PrequantumDisc.unitSection`: the sections of constant length one.

## Main results

* `StatementNotions.PrequantumDisc.curvature`
* `StatementNotions.PrequantumDisc.covDeriv_unitSection`
* `StatementNotions.PrequantumDisc.covDeriv_covDeriv_unitSection`
-/

open Manifold QuantumRep.SUn TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace StatementNotions.PrequantumDisc

/-- The open unit disc. -/
def disc : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The map `(x, y, z) ↦ (x² + y² - 2, z)`. -/
def projMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 ^ 2 + p 1 ^ 2 - 2, p 2]

theorem contDiff_projMap : ContDiff ℝ ∞ projMap := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).sub contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- The derivative of the projection. -/
theorem fderiv_projMap (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ projMap p v = !₂[2 * p 0 * v 0 + 2 * p 1 * v 1, v 2] := by
  have h : ∀ i, HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have h1 := (contDiff_projMap.differentiable (by simp) p).hasFDerivAt.hasLineDerivAt v
  ext i
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).unique ?_
  fin_cases i
  · refine ((((h 0).pow 2).add ((h 1).pow 2)).sub_const 2).congr_deriv ?_
    simp
  · exact h 2

/-- The open part of the space over the disc. -/
def total : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨projMap ⁻¹' Metric.ball 0 1, Metric.isOpen_ball.preimage contDiff_projMap.continuous⟩

theorem one_lt_of_mem_total {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ total) :
    1 < p 0 ^ 2 + p 1 ^ 2 := by
  have h1 : ‖projMap p‖ < 1 := mem_ball_zero_iff.1 hp
  have h2 := (EuclideanSpace.norm_sq_eq (projMap p)).symm.trans_lt
    ((sq_lt_one_iff₀ (norm_nonneg _)).2 h1)
  simp only [projMap, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h2
  simp at h2
  nlinarith [sq_nonneg (p 2), sq_nonneg (p 0 ^ 2 + p 1 ^ 2 - 2)]

/-- The projection to the disc. -/
def proj (p : total) : disc :=
  ⟨projMap p, p.2⟩

theorem contMDiff_proj : ContMDiff (𝓡 3) (𝓡 2) ∞ proj :=
  contMDiff_opens_iff.2 (contDiff_projMap.comp_contMDiff contMDiff_subtype_val)

theorem mfderiv_proj (p : total) : mfderiv (𝓡 3) (𝓡 2) proj p = fderiv ℝ projMap p.1 :=
  mfderiv_eq_of_val (contMDiff_proj.mdifferentiableAt (by simp))
    (hasMFDerivAt_restrict (contDiff_projMap.differentiable (by simp) _))

theorem surjective_mfderiv_proj (p : total) :
    Function.Surjective (mfderiv (𝓡 3) (𝓡 2) proj p) := by
  rw [mfderiv_proj]
  intro (v : EuclideanSpace ℝ (Fin 2))
  have h1 := (zero_lt_one.trans (one_lt_of_mem_total p.2)).ne'
  refine ⟨!₂[v 0 * p.1 0 / (2 * (p.1 0 ^ 2 + p.1 1 ^ 2)),
    v 0 * p.1 1 / (2 * (p.1 0 ^ 2 + p.1 1 ^ 2)), v 1], (fderiv_projMap _ _).trans ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

/-- The rotation about the third axis. -/
def rotate (c : ℂ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[c.re * p 0 - c.im * p 1, c.im * p 0 + c.re * p 1, p 2]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a p => by
        ext i
        fin_cases i <;> simp <;> ring }

theorem rotate_apply (c : ℂ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotate c p = !₂[c.re * p 0 - c.im * p 1, c.im * p 0 + c.re * p 1, p 2] := rfl

theorem re_sq_add_im_sq (c : Circle) : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe c
  rwa [Complex.normSq_apply, ← sq, ← sq] at this

theorem projMap_rotate (c : Circle) (p : EuclideanSpace ℝ (Fin 3)) :
    projMap (rotate c p) = projMap p := by
  ext i
  fin_cases i
  · simp [projMap, rotate_apply]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * re_sq_add_im_sq c
  · simp [projMap, rotate_apply]

instance : MulAction Circle total where
  smul c p := ⟨rotate c p.1, by
    change projMap (rotate c p.1) ∈ Metric.ball 0 1
    rw [projMap_rotate]
    exact p.2⟩
  one_smul p := Subtype.ext (PiLp.ext fun i => by
    change rotate (1 : Circle) p.1 i = _
    fin_cases i <;> simp [rotate_apply])
  mul_smul a b p := Subtype.ext (PiLp.ext fun i => by
    change rotate (a * b : Circle) p.1 i = rotate a (rotate b p.1) i
    fin_cases i <;> simp [rotate_apply] <;> ring)

/-- The complex coordinate `x + √-1 y`. -/
def w (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨p 0, p 1⟩

theorem w_rotate (c : ℂ) (p : EuclideanSpace ℝ (Fin 3)) : w (rotate c p) = c * w p := by
  apply Complex.ext <;> simp [w, rotate_apply, add_comm]

theorem w_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ total) : w p ≠ 0 := fun h => by
  have h1 := one_lt_of_mem_total hp
  rw [show p 0 = 0 from congrArg Complex.re h, show p 1 = 0 from congrArg Complex.im h] at h1
  norm_num at h1

theorem free (c : Circle) (p : total) (h : c • p = p) : c = 1 :=
  Circle.ext (mul_right_cancel₀ (w_ne_zero p.2) (((w_rotate c p.1).symm.trans
    (congrArg (fun q : total => w q.1) h)).trans (one_mul _).symm))

theorem proj_eq_iff (p q : total) : proj p = proj q ↔ ∃ c : Circle, c • p = q := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => hc ▸ Subtype.ext (projMap_rotate c p.1).symm⟩
  have h1 : projMap p.1 = projMap q.1 := congrArg Subtype.val h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  simp only [projMap] at h2 h3
  simp at h2 h3
  have h4 : ‖w q.1 / w p.1‖ = 1 := by
    have h5 : ‖w q.1‖ ^ 2 = ‖w p.1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [w]
      linarith
    rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h5,
      div_self (norm_ne_zero_iff.2 (w_ne_zero p.2))]
  obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = w q.1 / w p.1 :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 h4⟩, rfl⟩
  have h5 : w (rotate c p.1) = w q.1 := by
    rw [w_rotate, hc, div_mul_cancel₀ _ (w_ne_zero p.2)]
  refine ⟨c, Subtype.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i
  · exact congrArg Complex.re h5
  · exact congrArg Complex.im h5
  · exact h3

theorem surjective_proj : Function.Surjective proj := fun v => by
  have h1 : v.1 0 ^ 2 + v.1 1 ^ 2 < 1 := by
    have h1 := (EuclideanSpace.norm_sq_eq v.1).symm.trans_lt
      ((sq_lt_one_iff₀ (norm_nonneg _)).2 (mem_ball_zero_iff.1 v.2))
    simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  have h2 : 0 ≤ v.1 0 + 2 := by nlinarith [sq_nonneg (v.1 1)]
  have h3 : projMap !₂[√(v.1 0 + 2), 0, v.1 1] = v.1 := by
    ext i
    fin_cases i
    · simp [projMap, Real.sq_sqrt h2]
    · simp [projMap]
  exact ⟨⟨!₂[√(v.1 0 + 2), 0, v.1 1], (congrArg (· ∈ disc) h3).mpr v.2⟩, Subtype.ext h3⟩

/-- The rotation by an angle. -/
def rotation (q : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rotate (Circle.exp q.1) q.2

theorem contDiff_rotation : ContDiff ℝ ∞ rotation := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (Circle.exp q.1 : ℂ) :=
    (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp)
  have hre := Complex.reCLM.contDiff.comp hc
  have him := Complex.imCLM.contDiff.comp hc
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hre.mul (h 0)).sub (him.mul (h 1))
  · exact (him.mul (h 0)).add (hre.mul (h 1))
  · exact h 2

theorem contMDiff_rotation :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × total => Circle.exp q.1 • q.2 := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      fun q : ℝ × total => (q.1, q.2.1) :=
    contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × total => rotation (q.1, q.2.1) :=
    contDiff_rotation.comp_contMDiff h1
  exact contMDiff_opens_iff.2 h2

/-- The coefficients of the connection form `(x dy - y dx) / (x² + y²) - (x² + y² - 2) dz`. -/
def coef (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ![-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2), 2 - p 0 ^ 2 - p 1 ^ 2] i

theorem contDiffOn_coef (i : Fin 3) : ContDiffOn ℝ ∞ (coef i) total := by
  have h : ∀ i, ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) total := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have h1 := ((h 0).pow 2).add ((h 1).pow 2)
  have h2 : ∀ p ∈ (total : Set (EuclideanSpace ℝ (Fin 3))), p 0 ^ 2 + p 1 ^ 2 ≠ 0 := fun p hp =>
    (zero_lt_one.trans (one_lt_of_mem_total hp)).ne'
  fin_cases i
  · exact (h 1).neg.div h1 h2
  · exact (h 0).div h1 h2
  · exact (contDiffOn_const.sub ((h 0).pow 2)).sub ((h 1).pow 2)

/-- The derivatives of the coefficients. -/
theorem fderiv_coef {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ total) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : fderiv ℝ (coef i) p v =
      ![(p 1 * (2 * p 0 * v 0 + 2 * p 1 * v 1) - v 1 * (p 0 ^ 2 + p 1 ^ 2)) /
          (p 0 ^ 2 + p 1 ^ 2) ^ 2,
        (v 0 * (p 0 ^ 2 + p 1 ^ 2) - p 0 * (2 * p 0 * v 0 + 2 * p 1 * v 1)) /
          (p 0 ^ 2 + p 1 ^ 2) ^ 2, -(2 * p 0 * v 0 + 2 * p 1 * v 1)] i := by
  have h : ∀ i, HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have h0 : ∀ i, (p + (0 : ℝ) • v) i = p i := fun i => by simp
  have hne : (p + (0 : ℝ) • v) 0 ^ 2 + (p + (0 : ℝ) • v) 1 ^ 2 ≠ 0 := by
    rw [h0, h0]
    exact (zero_lt_one.trans (one_lt_of_mem_total hp)).ne'
  have h1 := ((h 0).pow 2).add ((h 1).pow 2)
  have hd : DifferentiableAt ℝ (coef i) p :=
    ((contDiffOn_coef i).contDiffAt (total.isOpen.mem_nhds hp)).differentiableAt (by simp)
  rw [← hd.lineDeriv_eq_fderiv]
  fin_cases i
  · refine ((h 1).neg.div h1 hne).deriv.trans ?_
    simp
    ring
  · refine ((h 0).div h1 hne).deriv.trans ?_
    simp
  · refine (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub ((h 0).pow 2)).sub ((h 1).pow 2)).deriv.trans ?_
    simp
    ring

theorem hasDerivAt_rotation (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => rotation (t, p)) !₂[-p 1, p 0, 0] 0 := by
  have h1 : (fun t : ℝ => rotation (t, p)) = fun t => Real.cos t • !₂[p 0, p 1, 0] +
      Real.sin t • !₂[-p 1, p 0, 0] + !₂[0, 0, p 2] := funext fun t => by
    have h2 : ((Circle.exp t : Circle) : ℂ) = ⟨Real.cos t, Real.sin t⟩ := by
      rw [Circle.coe_exp, Complex.exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ext i
    unfold rotation
    rw [rotate_apply, h2]
    fin_cases i <;> simp <;> ring
  rw [h1]
  refine ((((Real.hasDerivAt_cos 0).smul_const _).add
    ((Real.hasDerivAt_sin 0).smul_const _)).add_const _).congr_deriv ?_
  simp

/-- The derivative of the rotation at the angle zero. -/
theorem mfderiv_exp_smul (p : total) :
    (mfderiv 𝓘(ℝ) (𝓡 3) (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      !₂[-p.1 1, p.1 0, 0] := by
  have h1 : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t : ℝ => Circle.exp t • p :=
    contMDiff_opens_iff.2 (contDiff_rotation.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t : ℝ => rotation (t, p.1)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (!₂[-p.1 1, p.1 0, 0] : EuclideanSpace ℝ (Fin 3))) :=
    (hasDerivAt_rotation p.1).hasFDerivAt.hasMFDerivAt
  exact (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1)
    (mfderiv_eq_of_val (h1.mdifferentiableAt (by simp)) h2)).trans (one_smul ℝ _)

theorem form_vertical (p : total) : oneForm coef p
    (mfderiv 𝓘(ℝ) (𝓡 3) (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ)) = 1 := by
  refine (congrArg (oneForm coef p) (mfderiv_exp_smul p)).trans ((oneForm_apply _ _ _).trans ?_)
  have h1 := (zero_lt_one.trans (one_lt_of_mem_total p.2)).ne'
  simp [Fin.sum_univ_three, coef, dx]
  field_simp
  ring

theorem form_invariant (c : Circle) (p : total) (v : EuclideanSpace ℝ (Fin 3)) :
    oneForm coef (c • p) (mfderiv (𝓡 3) (𝓡 3) (fun q => c • q) p v) = oneForm coef p v := by
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ fun q : total => c • q :=
    contMDiff_opens_iff.2 ((rotate c).contDiff.comp_contMDiff contMDiff_subtype_val)
  have h2 : mfderiv (𝓡 3) (𝓡 3) (fun q => c • q) p = rotate c := 
    (mfderiv_eq_of_val (h1.mdifferentiableAt (by simp))
      (hasMFDerivAt_restrict (f := rotate c) (rotate c).differentiableAt)).trans
      (rotate c).fderiv
  refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    oneForm coef (c • p) (T v)) h2).trans ?_
  rw [oneForm_apply, oneForm_apply]
  have h3 := re_sq_add_im_sq c
  have h4 := (zero_lt_one.trans (one_lt_of_mem_total p.2)).ne'
  have h5 : ((c : ℂ).re * p.1 0 - (c : ℂ).im * p.1 1) ^ 2 +
      ((c : ℂ).im * p.1 0 + (c : ℂ).re * p.1 1) ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 := by
    linear_combination (p.1 0 ^ 2 + p.1 1 ^ 2) * h3
  change ∑ i, coef i (rotate c p.1) * dx i (rotate c v) = _
  rw [rotate_apply, rotate_apply]
  simp [Fin.sum_univ_three, coef, dx]
  rw [h5, sub_sub, h5, sub_sub]
  field_simp
  linear_combination (p.1 0 * v 1 - p.1 1 * v 0) * h3

/-- The area form of the plane. -/
def area : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (dx 0).smulRight (dx 1) - (dx 1).smulRight (dx 0)

theorem area_apply (v w : EuclideanSpace ℝ (Fin 2)) : area v w = v 0 * w 1 - v 1 * w 0 := by
  simp [area, dx]

theorem sum_fderiv_coef {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ total)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, (fderiv ℝ (coef i) p x * dx i y - fderiv ℝ (coef i) p y * dx i x) =
      -area (fderiv ℝ projMap p x) (fderiv ℝ projMap p y) := by
  have h1 := (zero_lt_one.trans (one_lt_of_mem_total hp)).ne'
  rw [fderiv_projMap, fderiv_projMap, area_apply]
  simp only [fderiv_coef hp, Fin.sum_univ_three, dx]
  simp
  field_simp
  ring

theorem curvature {X Y : Π p : total, TangentSpace (𝓡 3) p}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle (𝓡 3) total))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 3) total))
    (p : total) : (id (mfderiv (𝓡 3) 𝓘(ℝ) (fun q => oneForm coef q (Y q)) p (X p)) : ℝ) -
        (id (mfderiv (𝓡 3) 𝓘(ℝ) (fun q => oneForm coef q (X q)) p (Y p)) : ℝ) -
          oneForm coef p (VectorField.mlieBracket (𝓡 3) X Y p) =
      -area (mfderiv (𝓡 3) (𝓡 2) proj p (X p)) (mfderiv (𝓡 3) (𝓡 2) proj p (Y p)) := by
  refine (dOneForm hX hY contDiffOn_coef p).trans ?_
  rw [mfderiv_proj]
  exact sum_fderiv_coef p.2 (X p) (Y p)

/-- The phase of the complex coordinate, conjugated. -/
def phase (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ‖w p‖⁻¹ • conj (w p)

theorem contDiff_w : ContDiff ℝ ∞ w := by
  have h : ∀ i, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact Complex.equivRealProdCLM.symm.contDiff.comp ((h 0).prodMk (h 1))

theorem contDiffAt_phase {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ total) :
    ContDiffAt ℝ ∞ phase p :=
  ((contDiff_w.contDiffAt.norm ℝ (w_ne_zero hp)).inv (norm_ne_zero_iff.2 (w_ne_zero hp))).smul
    (Complex.conjCLE.contDiff.comp contDiff_w).contDiffAt

theorem phase_rotate (c : Circle) (p : EuclideanSpace ℝ (Fin 3)) :
    phase (rotate c p) * c = phase p := by
  rw [phase, w_rotate, map_mul, norm_mul, Circle.norm_coe, one_mul, phase]
  have h1 : conj (c : ℂ) * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  rw [Complex.real_smul, Complex.real_smul]
  linear_combination ((‖w p‖⁻¹ : ℝ) * conj (w p)) * h1

/-- Lifts of the coordinate fields of the disc. -/
def lift (i : Fin 2) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ![!₂[p 0 / (2 * (p 0 ^ 2 + p 1 ^ 2)), p 1 / (2 * (p 0 ^ 2 + p 1 ^ 2)), 0], !₂[0, 0, 1]] i

theorem fderiv_projMap_lift {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ total) (i : Fin 2) :
    fderiv ℝ projMap p (lift i p) = EuclideanSpace.single i 1 := by
  have h1 := (zero_lt_one.trans (one_lt_of_mem_total hp)).ne'
  rw [fderiv_projMap]
  ext j
  fin_cases i <;> fin_cases j <;> simp [lift]
  field_simp

/-- The lifts are smooth. -/
theorem contDiffOn_lift (i : Fin 2) : ContDiffOn ℝ ∞ (lift i) total := by
  have h : ∀ i, ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) total := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have h1 := contDiffOn_const (c := (2 : ℝ)).mul (((h 0).pow 2).add ((h 1).pow 2))
  have h2 : ∀ p ∈ (total : Set (EuclideanSpace ℝ (Fin 3))), 2 * (p 0 ^ 2 + p 1 ^ 2) ≠ 0 :=
    fun p hp => mul_ne_zero two_ne_zero (zero_lt_one.trans (one_lt_of_mem_total hp)).ne'
  fin_cases i
  · refine contDiffOn_euclidean.2 fun j => ?_
    fin_cases j
    exacts [(h 0).div h1 h2, (h 1).div h1 h2, contDiffOn_const]
  · exact contDiffOn_const

/-- The lifts are smooth vector fields. -/
theorem contMDiff_lift (i : Fin 2) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun p : total => (⟨p, lift i p.1⟩ : TangentBundle (𝓡 3) total) :=
  contMDiff_field fun j p => contMDiffAt_subtype_iff.2 (((dx j).contDiff.comp_contDiffOn
    (contDiffOn_lift i)).contDiffAt (total.isOpen.mem_nhds p.2)).contMDiffAt

/-- The lifts commute. -/
theorem mlieBracket_lift (p : total) :
    VectorField.mlieBracket (𝓡 3) (fun p : total => (lift 0 p.1 : TangentSpace (𝓡 3) p))
      (fun p : total => (lift 1 p.1 : TangentSpace (𝓡 3) p)) p = 0 := by
  have h1 : ∀ i j, (id (mfderiv (𝓡 3) 𝓘(ℝ) (fun q : total => dx i (lift j q.1)) p
      (lift (1 - j) p.1)) : ℝ) = 0 := fun i j => by
    have h2 : DifferentiableAt ℝ (fun q => dx i (lift j q)) p.1 :=
      (dx i).differentiableAt.comp p.1 (((contDiffOn_lift j).contDiffAt
        (total.isOpen.mem_nhds p.2)).differentiableAt (by simp))
    have h3 : (fun t : ℝ => dx i (lift j (p.1 + t • lift (1 - j) p.1))) =
        fun _ => dx i (lift j p.1) := by
      funext t
      fin_cases j <;> simp [lift]
    have h4 : fderiv ℝ (fun q => dx i (lift j q)) p.1 (lift (1 - j) p.1) = 0 := by
      rw [← h2.lineDeriv_eq_fderiv]
      exact (congrArg (fun f : ℝ → ℝ => deriv f 0) h3).trans (deriv_const _ _)
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T (lift (1 - j) p.1))
      (hasMFDerivAt_restrict h2).mfderiv).trans h4
  refine PiLp.ext fun i => (dx_mlieBracket (contMDiff_lift 0) (contMDiff_lift 1) i p).trans ?_
  exact (congrArg₂ (· - ·) (h1 i 1) (h1 i 0)).trans (sub_zero _)

theorem oneForm_lift (p : total) (i : Fin 2) :
    oneForm coef p (lift i p.1) = ![0, 2 - p.1 0 ^ 2 - p.1 1 ^ 2] i := by
  rw [oneForm_apply]
  fin_cases i <;> simp [lift, coef, dx, Fin.sum_univ_three]
  ring

theorem fderiv_phase_lift {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ total) (i : Fin 2) :
    fderiv ℝ phase p (lift i p) = 0 := by
  let r (t : ℝ) : ℝ := 1 + t * ![(2 * (p 0 ^ 2 + p 1 ^ 2))⁻¹, 0] i
  have h1 : ∀ t : ℝ, w (p + t • lift i p) = r t • w p := fun t => by
    refine Complex.ext ((?_ : _ = r t * p 0).trans (Complex.smul_re (r t) (w p)).symm)
      ((?_ : _ = r t * p 1).trans (Complex.smul_im (r t) (w p)).symm) <;>
    fin_cases i <;> simp [w, lift, r, div_eq_mul_inv] <;> ring
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r t :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simp))
  have h3 : (fun t : ℝ => phase (p + t • lift i p)) =ᶠ[𝓝 0] fun _ => phase p := by
    filter_upwards [h2] with t ht
    have h4 : conj (r t • w p) = r t • conj (w p) := map_smul Complex.conjCLE.toLinearEquiv _ _
    rw [phase, h1, norm_smul, Real.norm_of_nonneg ht.le, h4, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ ht.ne', one_mul, phase]
  rw [← ((contDiffAt_phase hp).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  exact h3.deriv_eq.trans (deriv_const _ _)

/-- The section of constant length one of the power `k`. -/
def unitSection (k : ℕ) (p : total) : ℂ :=
  phase p ^ k

theorem contMDiff_unitSection (k : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (unitSection k) := fun p =>
  contMDiffAt_subtype_iff.2 ((contDiffAt_phase p.2).pow k).contMDiffAt

theorem unitSection_smul (k : ℕ) (c : Circle) (p : total) :
    unitSection k (c • p) * (c : ℂ) ^ k = unitSection k p :=
  (mul_pow _ _ _).symm.trans (congrArg (· ^ k) (phase_rotate c p.1))

/-- The derivative of the section of constant length along the fibres. -/
theorem mfderiv_unitSection_vertical (k : ℕ) (p : total) :
    (id (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (unitSection k) p
      (mfderiv 𝓘(ℝ) (𝓡 3) (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ))) : ℂ) =
        -(k * Complex.I) * unitSection k p := by
  have h1 := ((contDiffAt_phase p.2).pow k).differentiableAt (by simp)
  have h2 : rotation (0, p.1) = p.1 := by
    unfold rotation
    rw [Circle.exp_zero]
    exact congrArg Subtype.val (one_smul Circle p)
  have h3 : (fun t : ℝ => phase (rotation (t, p.1)) ^ k) =
      fun t : ℝ => phase p.1 ^ k * Complex.exp (-(k * Complex.I) * t) := funext fun t => by
    rw [← phase_rotate (Circle.exp t) p.1, mul_pow, Circle.coe_exp, ← Complex.exp_nat_mul,
      mul_assoc, ← Complex.exp_add, show k * (t * Complex.I) + -(k * Complex.I) * t = 0 by ring,
      Complex.exp_zero, mul_one]
    rfl
  have h4 := h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_rotation p.1) h2.symm
  have h5 : HasDerivAt (fun t : ℝ => phase p.1 ^ k * Complex.exp (-(k * Complex.I) * t))
      (-(k * Complex.I) * phase p.1 ^ k) 0 := by
    refine (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      (-(k * Complex.I))).cexp.const_mul (phase p.1 ^ k)).congr_deriv ?_
    simp [mul_comm]
  refine (congrArg₂ (fun (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) v => T v)
    (hasMFDerivAt_restrict (f := fun q => phase q ^ k) h1).mfderiv (mfderiv_exp_smul p)).trans ?_
  exact h4.unique (h5.congr_of_eventuallyEq (.of_forall (congrFun h3)))

theorem norm_unitSection (k : ℕ) (p : total) : ‖unitSection k p‖ = 1 := by
  rw [unitSection, norm_pow, phase, norm_smul, RCLike.norm_conj, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (w_ne_zero p.2)), one_pow]

/-- The connection form of the power `k` in the section of constant length one. -/
def potentialForm (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) : ℂ :=
  ![0, -(Complex.I * k * projMap p 0)] i

/-- The covariant derivatives of a multiple of the section of constant length. -/
theorem covDeriv_mul_unitSection {f : EuclideanSpace ℝ (Fin 3) → ℂ} {p : total}
    (hf : DifferentiableAt ℝ f p.1) (k : ℕ) (i : Fin 2) :
    covDeriv (𝓡 3) (oneForm coef) k (fun q => f q * unitSection k q) p (lift i p.1) =
      (fderiv ℝ f p.1 (lift i p.1) + potentialForm k p i * f p) * unitSection k p := by
  have hp := (contDiffAt_phase p.2).differentiableAt (by simp)
  have h1 := hf.hasFDerivAt.mul (hp.hasFDerivAt.pow k)
  have h2 : (id (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun q : total => f q * unitSection k q) p
      (lift i p.1)) : ℂ) = fderiv ℝ f p.1 (lift i p.1) * unitSection k p := by
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => T (lift i p.1))
      ((hasMFDerivAt_restrict (f := fun q => f q * phase q ^ k) h1.differentiableAt).mfderiv.trans
        h1.fderiv)).trans ?_
    simp [fderiv_phase_lift p.2, unitSection, mul_comm]
  rw [covDeriv, h2, oneForm_lift]
  fin_cases i
  · simp [potentialForm]
  · simp [potentialForm, projMap]
    ring

/-- The covariant derivatives of the section of constant length. -/
theorem covDeriv_unitSection (k : ℕ) (p : total) (i : Fin 2) :
    covDeriv (𝓡 3) (oneForm coef) k (unitSection k) p (lift i p.1) =
      potentialForm k p i * unitSection k p := by
  simpa using covDeriv_mul_unitSection (f := fun _ => 1) (p := p) (differentiableAt_const _) k i

/-- The second covariant derivatives of the section of constant length. -/
theorem covDeriv_covDeriv_unitSection (k : ℕ) (z : ℂ) (p : total) (i j : Fin 2) :
    covDeriv (𝓡 3) (oneForm coef) k (fun q => z * covDeriv (𝓡 3) (oneForm coef) k (unitSection k) q
      (lift j q.1)) p (lift i p.1) =
        z * (potentialForm k p i * potentialForm k p j - !![0, Complex.I * k; 0, 0] i j) *
          unitSection k p := by
  let c : ℂ := -(z * ![0, Complex.I * k] j)
  have h0 : (fun q => z * potentialForm k q j) = fun q => c * (projMap q 0 : ℂ) := by
    funext q
    fin_cases j <;> simp [potentialForm, c]
    ring
  have h1 : HasFDerivAt (fun q => (projMap q 0 : ℂ)) (Complex.ofRealCLM ∘L
      EuclideanSpace.proj (𝕜 := ℝ) 0 ∘L fderiv ℝ projMap p.1) p.1 :=
    (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp p.1
      (contDiff_projMap.differentiable (by simp) p.1).hasFDerivAt
  have h2 := h0 ▸ h1.const_mul c
  simp only [covDeriv_unitSection, ← mul_assoc]
  refine (covDeriv_mul_unitSection h2.differentiableAt k i).trans ?_
  have h3 : fderiv ℝ (fun q => z * potentialForm k q j) p.1 (lift i p.1) =
      c * ((fderiv ℝ projMap p.1 (lift i p.1)) 0 : ℝ) :=
    congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => T (lift i p.1)) h2.fderiv
  refine congrArg (· * unitSection k p) ?_
  rw [h3, fderiv_projMap_lift p.2]
  fin_cases i <;> fin_cases j <;> simp [c, potentialForm]
  ring

end StatementNotions.PrequantumDisc

end
