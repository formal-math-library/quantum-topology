import Canon.Other.Proofs.Lemmas.Manifold.Tube.Reparametrisation
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The twist of a punctured open solid torus

The change of coordinates `(z, x) ↦ (z u⁻ⁿ, x)`, `u = x / |x|`, of the open solid torus without
its core is smooth, is inverse to the one for `-n`, and preserves orientation: read in the angle
it is a shear.

## Main results

* `Canon.reciprocalTwist_reciprocalTwist`
* `Canon.contMDiffAt_reciprocalTwist`
* `Canon.IsOrientedTube.preservesOrientationAt_twist`
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- Twisting by `n` and then by `m` is twisting by `m + n`. -/
theorem reciprocalTwist_reciprocalTwist (m n : ℤ) (p : Circle × ℂ) :
    reciprocalTwist m (reciprocalTwist n p) = reciprocalTwist (m + n) p := by
  refine Prod.ext ?_ rfl
  show p.1 * Circle.exp p.2.arg ^ (-n) * Circle.exp p.2.arg ^ (-m) = p.1 * _
  rw [mul_assoc, ← zpow_add, show -n + -m = -(m + n) by ring]

/-- Twisting by `0` does nothing. -/
theorem reciprocalTwist_zero (p : Circle × ℂ) : reciprocalTwist 0 p = p := by
  simp [reciprocalTwist]

/-- The twist keeps the disc coordinate. -/
@[simp]
theorem reciprocalTwist_snd (n : ℤ) (p : Circle × ℂ) : (reciprocalTwist n p).2 = p.2 := rfl

/-- Near a non-zero number the direction is the exponential of a smooth choice of argument. -/
theorem exists_smooth_arg {x : ℂ} (hx : x ≠ 0) :
    ∃ θ : ℂ → ℝ, ContDiffAt ℝ ∞ θ x ∧ θ x = x.arg ∧
      ∀ᶠ y in 𝓝 x, Circle.exp (θ y) = Circle.exp y.arg := by
  refine ⟨fun y => (Complex.log (y * x⁻¹)).im + x.arg, ?_, by simp [hx], ?_⟩
  · have h : ContDiffAt ℝ ∞ (fun y : ℂ => Complex.log (y * x⁻¹)) x :=
      ((Complex.contDiffAt_log (x := x * x⁻¹)
        (by simp [hx, Complex.one_mem_slitPlane])).restrict_scalars ℝ).comp x
        (contDiffAt_id.mul contDiffAt_const)
    exact (Complex.imCLM.contDiff.contDiffAt.comp x h).add contDiffAt_const
  · filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    refine Circle.ext ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.log_im]
    have h₁ := Complex.norm_mul_exp_arg_mul_I (y * x⁻¹)
    have h₂ := Complex.norm_mul_exp_arg_mul_I x
    have h₃ := Complex.norm_mul_exp_arg_mul_I y
    rw [norm_mul, norm_inv] at h₁
    push_cast at h₁
    have hnx : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
    have hny : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy)
    refine mul_left_cancel₀ hny ?_
    calc (‖y‖ : ℂ) * (Complex.exp ((y * x⁻¹).arg * Complex.I) * Complex.exp (x.arg * Complex.I))
        = ((‖y‖ : ℂ) * (‖x‖ : ℂ)⁻¹ * Complex.exp ((y * x⁻¹).arg * Complex.I)) *
            ((‖x‖ : ℂ) * Complex.exp (x.arg * Complex.I)) := by field_simp
      _ = y := by rw [h₁, h₂, mul_assoc, inv_mul_cancel₀ hx, mul_one]
      _ = _ := h₃.symm

/-- The twist is smooth off the core. -/
theorem contMDiffAt_reciprocalTwist (n : ℤ) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (reciprocalTwist n) p := by
  obtain ⟨θ, hθ, -, he⟩ := exists_smooth_arg hp
  have hev : (fun q : Circle × ℂ => (q.1 * Circle.exp (-(n : ℝ) * θ q.2), q.2)) =ᶠ[𝓝 p]
      reciprocalTwist n := by
    filter_upwards [continuousAt_snd.eventually he] with q hq
    refine Prod.ext ?_ rfl
    show q.1 * Circle.exp (-(n : ℝ) * θ q.2) = q.1 * Circle.exp q.2.arg ^ (-n)
    rw [← hq, ← Circle.exp_zsmul, zsmul_eq_mul]
    push_cast
    rfl
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev.symm
  refine ContMDiffAt.prodMk ?_ contMDiff_snd.contMDiffAt
  refine contMDiff_fst.contMDiffAt.mul ?_
  exact (contMDiff_circleExp.contMDiffAt.comp p
    ((contDiffAt_const.mul hθ).contMDiffAt.comp p contMDiff_snd.contMDiffAt))

/-- The lift of the twist to the coordinates `(t, x, y)`, for a choice `θ` of the argument. -/
def twistShear (n : ℤ) (θ : ℂ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v + (-(n : ℝ) * θ ⟨v 1, v 2⟩) • EuclideanSpace.single 0 (1 : ℝ)

/-- The disc coordinate of a point of the coordinate space. -/
def discCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))

theorem discCoord_apply (v : EuclideanSpace ℝ (Fin 3)) : discCoord v = ⟨v 1, v 2⟩ := by
  apply Complex.ext <;> simp [discCoord, Complex.equivRealProdCLM_symm_apply]

/-- The shear has the disc coordinate of its argument. -/
theorem solidTorusCoord_twistShear (n : ℤ) {θ : ℂ → ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (h : Circle.exp (θ ⟨v 1, v 2⟩) = Circle.exp (Complex.arg ⟨v 1, v 2⟩)) :
    solidTorusCoord (twistShear n θ v) = reciprocalTwist n (solidTorusCoord v) := by
  simp only [solidTorusCoord, twistShear, reciprocalTwist]
  refine Prod.ext ?_ (Complex.ext (by simp) (by simp))
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
  rw [Circle.exp_add, ← h, ← Circle.exp_zsmul, zsmul_eq_mul]
  push_cast
  rfl

/-- The shear is differentiable with Jacobian `1`. -/
theorem det_fderiv_twistShear (n : ℤ) {θ : ℂ → ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hθ : ContDiffAt ℝ ∞ θ ⟨v 1, v 2⟩) :
    DifferentiableAt ℝ (twistShear n θ) v ∧
      LinearMap.det (fderiv ℝ (twistShear n θ) v).toLinearMap = 1 := by
  rw [← discCoord_apply] at hθ
  set g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (-(n : ℝ)) • (fderiv ℝ θ (discCoord v)).comp discCoord
  have hd : HasFDerivAt (twistShear n θ)
      (ContinuousLinearMap.id ℝ _ + g.smulRight (EuclideanSpace.single 0 (1 : ℝ))) v := by
    have h₁ : HasFDerivAt (fun w => -(n : ℝ) * θ (discCoord w)) g v :=
      ((hθ.differentiableAt (by simp)).hasFDerivAt.comp v discCoord.hasFDerivAt).const_mul _
    have h₂ := (hasFDerivAt_id (𝕜 := ℝ) v).add (h₁.smul_const (EuclideanSpace.single 0 (1 : ℝ)))
    exact h₂.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [twistShear, discCoord_apply])
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  have hg : g (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
    simp [g, show discCoord (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 by
      rw [discCoord_apply]; apply Complex.ext <;> simp]
  simp [LinearMap.toMatrix_apply, hg]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

/-- An oriented tube read in coordinates is smooth. -/
theorem IsOrientedTube.contMDiff_comp_coord (hτ : IsOrientedTube o K τ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (τ ∘ solidTorusCoord) := by
  refine hτ.isLocalDiffeomorph.contMDiff.comp ?_
  refine (contMDiff_circleExp.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contMDiff).prodMk ?_
  have : (fun v : EuclideanSpace ℝ (Fin 3) => (⟨v 1, v 2⟩ : ℂ)) = discCoord :=
    funext fun v => (discCoord_apply v).symm
  rw [this]
  exact discCoord.contMDiff

/-- In the coordinates of an oriented tube the twisted tube still preserves orientation. -/
theorem IsOrientedTube.preservesOrientationAt_twist (hτ : IsOrientedTube o K τ) (n : ℤ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : (⟨v 1, v 2⟩ : ℂ) ≠ 0) :
    PreservesOrientationAt (standardOrientation 3) o
      (τ ∘ reciprocalTwist n ∘ solidTorusCoord) v := by
  obtain ⟨θ, hθ, -, he⟩ := exists_smooth_arg hv
  obtain ⟨hd, hdet⟩ := det_fderiv_twistShear n hθ
  have hL : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (twistShear n θ) v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) (𝓡 3) (twistShear n θ) v = fderiv ℝ (twistShear n θ) v from
      hd.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (by rw [hdet]; exact one_pos)
  refine ((hτ.preservesOrientationAt_coord _).comp hL
    (hτ.contMDiff_comp_coord.mdifferentiableAt (by simp)) hd.mdifferentiableAt).congr ?_
  have hc : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) => (⟨w 1, w 2⟩ : ℂ)) v := by
    simp_rw [← discCoord_apply]
    exact discCoord.continuous.continuousAt
  filter_upwards [hc.eventually he] with w hw
  exact congrArg τ (solidTorusCoord_twistShear n hw).symm

end Canon

end
