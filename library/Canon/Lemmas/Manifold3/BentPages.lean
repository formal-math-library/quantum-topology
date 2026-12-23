/-
The pages `‖x‖ = const` numbered by a function of the logarithm of the radius.
-/
import Canon.Lemmas.Manifold3.SphericalPages

/-!
# Spherical pages with another angle

On three-space without the origin the map `x ↦ exp (i f (log ‖x‖))` is a fibre bundle over the
circle when `f` is a homeomorphism of the line.  Where `f` is differentiable, the derivative of the
map is that of the distance times the derivative of `f`, and the map is smooth only where `f` is.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace Manifold3.SphericalPages

open RadialForm

/-- The angle `exp (i f (log ‖x‖))`. -/
def bentPages (f : ℝ → ℝ) (x : puncturedSpace) : ℂ :=
  Complex.exp (Complex.I * f (Real.log ‖(x : Space3)‖))

/-- The angle has norm one. -/
theorem norm_bentPages (f : ℝ → ℝ) (x : puncturedSpace) : ‖bentPages f x‖ = 1 := by
  rw [bentPages, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The angle is smooth if `f` is. -/
theorem contMDiffAt_bentPages {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : puncturedSpace) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (bentPages f) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : Space3 => f (Real.log ‖y‖)) (x : Space3) :=
    hf.contDiffAt.comp _ ((contDiffAt_norm ℝ x.2).log (norm_ne_zero_iff.2 x.2))
  have h2 : ContDiffAt ℝ ∞ (fun y : Space3 => Complex.exp (Complex.I * f (Real.log ‖y‖)))
      (x : Space3) :=
    Complex.contDiff_exp.contDiffAt.comp _
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h1))
  exact h2.contMDiffAt.comp x (contMDiff_subtype_val x)

/-- The derivative of the angle. -/
theorem mfderiv_bentPages {f : ℝ → ℝ} {a : ℝ} {x : puncturedSpace}
    (hf : HasDerivAt f a (Real.log ‖(x : Space3)‖)) (v : TangentSpace (𝓡 3) x) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bentPages f) x v) =
      bentPages f x * (Complex.I *
        (a * (⟪(x : Space3), (show Space3 from v)⟫ / ‖(x : Space3)‖ ^ 2) : ℝ)) := by
  have hx : (x : Space3) ≠ 0 := x.2
  have hn : HasFDerivAt (fun y : Space3 => ‖y‖)
      (‖(x : Space3)‖⁻¹ • innerSL ℝ (x : Space3)) (x : Space3) := by
    have h1 := (hasStrictFDerivAt_norm_sq (x : Space3)).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · exact (Real.sqrt_sq (norm_nonneg y)).symm
    · ext v
      simp [Real.sqrt_sq (norm_nonneg (x : Space3))]
      ring
  have hg : HasFDerivAt (fun y : Space3 => Complex.exp (Complex.I * f (Real.log ‖y‖)))
      (Complex.exp (Complex.I * f (Real.log ‖(x : Space3)‖)) • (Complex.I • Complex.ofRealCLM.comp
        (a • ‖(x : Space3)‖⁻¹ • ‖(x : Space3)‖⁻¹ • innerSL ℝ (x : Space3)))) (x : Space3) :=
    (((Complex.ofRealCLM.hasFDerivAt).comp (x : Space3)
      (hf.comp_hasFDerivAt (x : Space3) (hn.log (norm_ne_zero_iff.2 hx)))).const_smul
        Complex.I).cexp
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bentPages f) x =
      (fderiv ℝ (fun y : Space3 => Complex.exp (Complex.I * f (Real.log ‖y‖))) (x : Space3)).comp
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : puncturedSpace → Space3) x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hg.differentiableAt.mdifferentiableAt
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [hd, mfderiv_opens_subtype_val, hg.fderiv]
  show Complex.exp (Complex.I * f (Real.log ‖(x : Space3)‖)) • (Complex.I • ((a *
    (‖(x : Space3)‖⁻¹ * (‖(x : Space3)‖⁻¹ * ⟪(x : Space3), (show Space3 from v)⟫)) : ℝ) : ℂ)) = _
  rw [smul_eq_mul, smul_eq_mul, bentPages]
  congr 4
  field_simp

/-- The angle is a fibre bundle of the complement of the empty binding over the circle if `f` is a
homeomorphism of the line: the points move on the rays so that `f (log ‖x‖)` grows at unit speed. -/
theorem exists_isFiberBundle_bentPages (f : ℝ ≃ₜ ℝ) :
    ∃ p : ↥((⋃ i, range (noBinding i))ᶜ) → Circle,
      (∀ x, (p x : ℂ) = bentPages f x) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
  let e : ↥((⋃ i, range (noBinding i))ᶜ) → Space3 := fun x => (x.1 : Space3)
  have he : Continuous e := continuous_subtype_val.comp continuous_subtype_val
  have hne : ∀ x, e x ≠ 0 := fun x => x.1.2
  let l : ↥((⋃ i, range (noBinding i))ᶜ) → ℝ := fun x => Real.log ‖e x‖
  have hl : Continuous l := he.norm.log fun x => norm_ne_zero_iff.2 (hne x)
  let r : ℝ → ↥((⋃ i, range (noBinding i))ᶜ) → ℝ := fun s x => f.symm (s + f (l x)) - l x
  let T : ℝ → ↥((⋃ i, range (noBinding i))ᶜ) → ↥((⋃ i, range (noBinding i))ᶜ) := fun s x =>
    ⟨⟨Real.exp (r s x) • e x, smul_ne_zero (Real.exp_pos _).ne' (hne x)⟩, by simp⟩
  have hT : ∀ s x, l (T s x) = f.symm (s + f (l x)) := fun s x => by
    show Real.log ‖Real.exp (r s x) • e x‖ = _
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.log_mul (Real.exp_pos _).ne'
      (norm_ne_zero_iff.2 (hne x)), Real.log_exp]
    exact sub_add_cancel _ _
  refine ⟨fun x => Circle.exp (f (l x)), fun x => ?_,
    isFiberBundle_of_flow _ (Circle.exp.continuous.comp (f.continuous.comp hl)) T ?_ (fun x => ?_)
      (fun s t x => ?_) fun s x => ?_⟩
  · rw [Circle.coe_exp, bentPages, mul_comm]
  · have hr : Continuous fun q : ℝ × ↥((⋃ i, range (noBinding i))ᶜ) => r q.1 q.2 :=
      (f.symm.continuous.comp (continuous_fst.add (f.continuous.comp (hl.comp continuous_snd)))).sub
        (hl.comp continuous_snd)
    exact (((Real.continuous_exp.comp hr).smul (he.comp continuous_snd)).subtype_mk _).subtype_mk _
  · exact Subtype.ext (Subtype.ext (by simp [T, r, e]))
  · refine Subtype.ext (Subtype.ext ?_)
    show Real.exp (f.symm (s + f (l (T t x))) - l (T t x)) • Real.exp (r t x) • e x =
      Real.exp (r (s + t) x) • e x
    rw [hT, smul_smul, ← Real.exp_add, f.apply_symm_apply]
    congr 2
    simp only [r, add_assoc]
    ring
  · show Circle.exp (f (l (T s x))) = _
    rw [hT, f.apply_symm_apply, Circle.exp_add]

end Manifold3.SphericalPages
