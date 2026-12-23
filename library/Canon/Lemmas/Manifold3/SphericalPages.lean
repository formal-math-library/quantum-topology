/-
The pages `‖x‖ = const` on three-space without the origin.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.CircleFlow
import Canon.Lemmas.Manifold3.PageStokes
import Canon.Lemmas.Manifold3.RadialForm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical pages

On three-space without the origin the map `x ↦ exp (i log ‖x‖)` is a fibre bundle over the circle
whose fibres are unions of spheres, permuted by the dilations.  By Stokes no one-form has a differential that is positive on
all these spheres, while the standard form restricts to a form with `α ∧ dα > 0`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Module Manifold

namespace Manifold3.SphericalPages

open RadialForm

/-- Three-space without the origin. -/
def puncturedSpace : TopologicalSpace.Opens Space3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The angle `exp (i log ‖x‖)`. -/
noncomputable def sphericalPages (x : puncturedSpace) : ℂ :=
  Complex.exp (Complex.I * Real.log ‖(x : Space3)‖)

/-- The link with no component. -/
def noBinding : Knot.Link (𝓡 3) puncturedSpace 0 where
  toFun := Fin.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

/-- The tube with no component. -/
def noTube : Knot.Tube noBinding where
  toFun := Fin.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_injective' i := i.elim0
  injective' i := i.elim0
  core' i := i.elim0

/-- The standard one-form off the origin. -/
noncomputable def puncturedForm :
    (x : puncturedSpace) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) (𝓡 3) (Subtype.val : puncturedSpace → Space3)
    (radialForm (fun _ => 1) fun _ => 1)

/-- The standard one-form off the origin is smooth. -/
theorem isSmoothForm_puncturedForm : IsSmoothForm (𝓡 3) puncturedForm :=
  (isSmoothForm_radialForm contDiff_const contDiff_const).pullback contMDiff_subtype_val

/-- The standard one-form off the origin has `α ∧ dα > 0`. -/
theorem wedge_puncturedForm_pos (x : puncturedSpace)
    (b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x))
    (hb : b.orientation = ((Orientation.euclidean 3).restrictOpens puncturedSpace).toFun x) :
    0 < Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) puncturedForm
      (Manifold.extDeriv (𝓡 3) puncturedForm) x
        (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) := by
  have hdet := (orientation_eq_euclidean_iff (show Basis _ ℝ Space3 from b) (x : Space3)).1 hb
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply] at hdet
  have hS := isSmoothForm_radialForm (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ))
    contDiff_const contDiff_const
  have h : Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) puncturedForm
      (Manifold.extDeriv (𝓡 3) puncturedForm) =
      Manifold.pullback (𝓡 3) (𝓡 3) (Subtype.val : puncturedSpace → Space3)
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
          (radialForm (fun _ => 1) fun _ => 1)
          (Manifold.extDeriv (𝓡 3) (radialForm (fun _ => 1) fun _ => 1))) := by
    rw [puncturedForm, extDeriv_pullback hS contMDiff_subtype_val]
    exact (pullback_wedgeOne _ _ _ _).symm
  refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun (congrFun h x)
    (fun i => b (finCongr finrank_euclideanSpace_fin.symm i))).symm
  rw [Manifold.pullback_apply]
  have hv : (fun i => mfderiv (𝓡 3) (𝓡 3) (Subtype.val : puncturedSpace → Space3) x
      (b (finCongr finrank_euclideanSpace_fin.symm i))) =
      (![(b (finCongr finrank_euclideanSpace_fin.symm 0) : Space3),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] : Fin 3 → Space3) := by
    funext i
    rw [mfderiv_opens_subtype_val]
    fin_cases i <;> rfl
  refine lt_of_lt_of_eq ?_ ((congrArg (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
    (radialForm (fun _ => 1) fun _ => 1)
      (Manifold.extDeriv (𝓡 3) (radialForm (fun _ => 1) fun _ => 1)) (x : Space3)) hv).trans
        (wedge_radialForm (x : Space3) _ _ _ (hasDerivAt_const _ _) (hasDerivAt_const _ _))).symm
  refine mul_pos (by norm_num) ?_
  have key : ∀ u v w : Space3, 0 < u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 +
      v 0 * w 1 * u 2 + w 0 * u 1 * v 2 - w 0 * v 1 * u 2 →
      0 < u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := fun u v w h => lt_of_lt_of_eq h (by ring)
  exact key _ _ _ hdet

/-- The angle is smooth, of norm one, and turns by `⟪x, v⟫ / ‖x‖ ^ 2` along `v`. -/
theorem sphericalPages_spec (x : puncturedSpace) :
    (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ sphericalPages x ∧ ‖sphericalPages x‖ = 1) ∧
      ∀ v : TangentSpace (𝓡 3) x,
        (starRingEnd ℂ (sphericalPages x) *
            (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) sphericalPages x v)).im =
          ⟪(x : Space3), (show Space3 from v)⟫ / ‖(x : Space3)‖ ^ 2 := by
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
  set g : Space3 → ℂ := fun y => Complex.exp (Complex.I * Real.log ‖y‖) with hg
  have hgd : HasFDerivAt g
      (Complex.exp (Complex.I * Real.log ‖(x : Space3)‖) • (Complex.I • Complex.ofRealCLM.comp
        (‖(x : Space3)‖⁻¹ • ‖(x : Space3)‖⁻¹ • innerSL ℝ (x : Space3)))) (x : Space3) :=
    (((Complex.ofRealCLM.hasFDerivAt).comp (x : Space3)
      (hn.log (norm_ne_zero_iff.2 hx))).const_smul Complex.I).cexp
  have hgs : ContDiffAt ℝ ∞ g (x : Space3) := by
    have h1 : ContDiffAt ℝ ∞ (fun y : Space3 => Real.log ‖y‖) (x : Space3) :=
      (contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.2 hx)
    exact Complex.contDiff_exp.contDiffAt.comp _
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h1))
  refine ⟨⟨hgs.contMDiffAt.comp x (contMDiff_subtype_val x), ?_⟩, fun v => ?_⟩
  · rw [sphericalPages, mul_comm, Complex.norm_exp_ofReal_mul_I]
  · have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) sphericalPages x =
        (fderiv ℝ g (x : Space3)).comp
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : puncturedSpace → Space3) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x hgd.differentiableAt.mdifferentiableAt
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [hd, mfderiv_opens_subtype_val, hgd.fderiv]
    show (starRingEnd ℂ (sphericalPages x) * (Complex.exp (Complex.I * Real.log ‖(x : Space3)‖) •
      (Complex.I • ((‖(x : Space3)‖⁻¹ *
        (‖(x : Space3)‖⁻¹ * ⟪(x : Space3), (show Space3 from v)⟫) : ℝ) : ℂ)))).im = _
    have hc : starRingEnd ℂ (Complex.exp (Complex.I * Real.log ‖(x : Space3)‖)) *
        Complex.exp (Complex.I * Real.log ‖(x : Space3)‖) = 1 := by
      rw [Complex.conj_mul', mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      simp
    rw [sphericalPages, smul_eq_mul, ← mul_assoc, hc, one_mul, smul_eq_mul]
    simp
    field_simp

/-- The angle is a fibre bundle of the complement of the empty binding over the circle: dilating
by `exp s` turns it by `s`. -/
theorem exists_isFiberBundle_sphericalPages :
    ∃ p : ↥((⋃ i, range (noBinding i))ᶜ) → Circle,
      (∀ x, (p x : ℂ) = sphericalPages x) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
  let e : ↥((⋃ i, range (noBinding i))ᶜ) → Space3 := fun x => (x.1 : Space3)
  have he : Continuous e := continuous_subtype_val.comp continuous_subtype_val
  have hne : ∀ x, e x ≠ 0 := fun x => x.1.2
  let T : ℝ → ↥((⋃ i, range (noBinding i))ᶜ) → ↥((⋃ i, range (noBinding i))ᶜ) := fun s x =>
    ⟨⟨Real.exp s • e x, smul_ne_zero (Real.exp_pos s).ne' (hne x)⟩, by simp⟩
  refine ⟨fun x => Circle.exp (Real.log ‖e x‖), fun x => ?_,
    isFiberBundle_of_flow _ (Circle.exp.continuous.comp
      (he.norm.log fun x => norm_ne_zero_iff.2 (hne x))) T ?_ (fun x => ?_)
      (fun s t x => ?_) fun s x => ?_⟩
  · rw [Circle.coe_exp, sphericalPages, mul_comm]
  · exact (((Real.continuous_exp.comp continuous_fst).smul
      (he.comp continuous_snd)).subtype_mk _).subtype_mk _
  · exact Subtype.ext (Subtype.ext (by simp [T, e]))
  · exact Subtype.ext (Subtype.ext (by simp [T, e, smul_smul, Real.exp_add]))
  · show Circle.exp (Real.log ‖Real.exp s • e x‖) = _
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.log_mul (Real.exp_pos s).ne'
      (norm_ne_zero_iff.2 (hne x)), Real.log_exp, Circle.exp_add]

/-- By Stokes, the differential of a smooth one-form is not positive on every positive frame
along the spheres. -/
theorem exists_frame_extDeriv_nonpos
    {α : (x : puncturedSpace) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 3) α) :
    ∃ (x : puncturedSpace) (b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)),
      b.orientation = ((Orientation.euclidean 3).restrictOpens puncturedSpace).toFun x ∧
      (∀ k : Fin 3, (k : ℕ) < 2 →
        ⟪(x : Space3), (show Space3 from b (finCongr finrank_euclideanSpace_fin.symm k))⟫ = 0) ∧
      0 < ⟪(x : Space3), (show Space3 from b (finCongr finrank_euclideanSpace_fin.symm 2))⟫ ∧
      Manifold.extDeriv (𝓡 3) α x ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1)] ≤ 0 := by
  by_contra! hall
  let F : ℝ × ℝ → Space3 := fun p =>
    !₂[Real.sin p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2, Real.cos p.1]
  have hF : ∀ p, ‖F p‖ = 1 := fun p => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [F, Fin.sum_univ_three, mul_pow]
    nlinarith [Real.sin_sq_add_cos_sq p.1, Real.sin_sq_add_cos_sq p.2]
  let Φ : ℝ × ℝ → puncturedSpace := fun p =>
    ⟨F p, fun h => zero_ne_one ((norm_eq_zero.2 h).symm.trans (hF p))⟩
  have hFs : ContDiff ℝ ∞ F := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Φ := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff puncturedSpace Φ p).1 hFs.contMDiff.contMDiffAt
  have hd : ∀ p v, (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p v) = fderiv ℝ F p v :=
    fun p v => by
      have h := mfderiv_comp p
        ((contMDiff_subtype_val (n := 1) (Φ p)).mdifferentiableAt one_ne_zero)
        (hΦ.mdifferentiableAt (x := p) (by simp))
      rw [show Subtype.val ∘ Φ = F from rfl, mfderiv_eq_fderiv, mfderiv_opens_subtype_val] at h
      exact (DFunLike.congr_fun h v).symm
  have hF1 : ∀ p : ℝ × ℝ, fderiv ℝ F p (1, 0) =
      !₂[Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1] := fun p => by
    have h : HasDerivAt (fun s : ℝ => F (s, p.2))
        (!₂[Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1] : Space3)
        p.1 := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_pi.2 fun j => ?_)
      fin_cases j
      · simpa using (Real.hasDerivAt_sin p.1).mul_const (Real.cos p.2)
      · simpa using (Real.hasDerivAt_sin p.1).mul_const (Real.sin p.2)
      · simpa using Real.hasDerivAt_cos p.1
    have h' := (hFs.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h'.unique h
  have hF2 : ∀ p : ℝ × ℝ, fderiv ℝ F p (0, 1) =
      !₂[-(Real.sin p.1 * Real.sin p.2), Real.sin p.1 * Real.cos p.2, 0] := fun p => by
    have h : HasDerivAt (fun t : ℝ => F (p.1, t))
        (!₂[-(Real.sin p.1 * Real.sin p.2), Real.sin p.1 * Real.cos p.2, 0] : Space3) p.2 := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_pi.2 fun j => ?_)
      fin_cases j
      · simpa using (Real.hasDerivAt_cos p.2).const_mul (Real.sin p.1)
      · simpa using (Real.hasDerivAt_sin p.2).const_mul (Real.sin p.1)
      · simpa using hasDerivAt_const p.2 (Real.cos p.1)
    have h' := (hFs.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact h'.unique h
  obtain ⟨t, ht⟩ := PageStokes.exists_edge_lt (Φ := Φ) hα hΦ (a := 0) (b := Real.pi)
    (T := 2 * Real.pi) Real.pi_pos (by positivity)
    (fun p => Subtype.ext (by
      show F _ = F p
      simp [F, Real.sin_add_two_pi, Real.cos_add_two_pi]))
    fun p hp => by
      obtain ⟨⟨hθ0, hθ1⟩, -⟩ := hp
      have hsin : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
      let u : Space3 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p ((1, 0) : ℝ × ℝ)
      let v : Space3 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ p ((0, 1) : ℝ × ℝ)
      have hu : u =
          !₂[Real.cos p.1 * Real.cos p.2, Real.cos p.1 * Real.sin p.2, -Real.sin p.1] :=
        (hd p _).trans (hF1 p)
      have hv : v = !₂[-(Real.sin p.1 * Real.sin p.2), Real.sin p.1 * Real.cos p.2, 0] :=
        (hd p _).trans (hF2 p)
      let l : Fin (finrank ℝ Space3) → Space3 := fun i =>
        ![u, v, F p] (finCongr finrank_euclideanSpace_fin i)
      have hdet : 0 < (Matrix.of fun a c : Fin 3 => (![u, v, F p] c) a).det := by
        refine lt_of_lt_of_eq hsin ?_
        rw [Matrix.det_fin_three]
        simp [hu, hv, F]
        linear_combination -(Real.sin p.1 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2)) *
          Real.sin_sq_add_cos_sq p.1 - Real.sin p.1 * Real.sin_sq_add_cos_sq p.2
      have hlin : LinearIndependent ℝ l := by
        refine (LinearIndependent.comp ?_ _
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))).injective :
          LinearIndependent ℝ (![u, v, F p] ∘ finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ))))
        refine ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2 ?_).1
        refine Ne.isUnit ?_
        rw [Basis.det_apply]
        exact (lt_of_lt_of_eq hdet (congrArg Matrix.det (by
          ext a c; simp [Basis.toMatrix_apply]))).ne'
      have : Nonempty (Fin (finrank ℝ Space3)) := ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
      let b : Basis (Fin (finrank ℝ Space3)) ℝ Space3 :=
        basisOfLinearIndependentOfCardEqFinrank hlin (Fintype.card_fin _)
      have hbi : ∀ k : Fin 3, b (finCongr finrank_euclideanSpace_fin.symm k) = ![u, v, F p] k :=
        fun k => (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) _).trans
          (congrArg ![u, v, F p] (Fin.ext rfl))
      have hb : b.orientation = (Orientation.euclidean 3).toFun (F p) :=
        (orientation_eq_euclidean_iff b (F p)).2 (lt_of_lt_of_eq hdet (congrArg Matrix.det (by
          ext a c; simp only [Matrix.of_apply, hbi])))
      have h := hall (Φ p) b hb (fun k hk => by
        show ⟪F p, b (finCongr finrank_euclideanSpace_fin.symm k)⟫ = 0
        rw [hbi]
        fin_cases k
        · simp [hu, F, PiLp.inner_apply, Fin.sum_univ_three]
          linear_combination Real.sin p.1 * Real.cos p.1 * Real.sin_sq_add_cos_sq p.2
        · simp [hv, F, PiLp.inner_apply, Fin.sum_univ_three]
          ring
        · simp at hk) (by
        show 0 < ⟪F p, b (finCongr finrank_euclideanSpace_fin.symm 2)⟫
        rw [hbi]
        simp [hF])
      refine lt_of_lt_of_eq h (congrArg (Manifold.extDeriv (𝓡 3) α (Φ p)) (funext fun j => ?_))
      fin_cases j
      · exact hbi 0
      · exact hbi 1
  have hend : ∀ θ : ℝ, Real.sin θ = 0 →
      α (Φ (θ, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ (θ, t) ((0, 1) : ℝ × ℝ)] = 0 := fun θ hθ => by
    refine (α (Φ (θ, t))).map_coord_zero 0 ?_
    refine ((hd (θ, t) (0, 1)).trans (hF2 (θ, t))).trans ?_
    show (!₂[-(Real.sin θ * Real.sin t), Real.sin θ * Real.cos t, 0] : Space3) = (0 : Space3)
    ext i
    fin_cases i <;> simp [hθ]
  exact lt_irrefl (0 : ℝ) (lt_of_eq_of_lt (hend 0 Real.sin_zero).symm
    (lt_of_lt_of_eq ht (hend Real.pi Real.sin_pi)))

end Manifold3.SphericalPages
