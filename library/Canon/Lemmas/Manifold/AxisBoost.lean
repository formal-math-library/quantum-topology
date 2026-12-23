/-
Boosts of the closed ball along its first axis, and of its sphere.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereBoost
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.SphereTangent

/-!
# Boosts of the ball

For `|h| < 1` the projective map that carries the origin to `h • e₀` keeps the unit ball of `ℝ⁴`
and carries the plane `x₀ = 0` to the plane `x₀ = h` and segments to segments.  On the sphere it is
an orientation-preserving diffeomorphism.

## Main definitions and results

* `Manifold.ballBoost`: `Manifold.boostVec` along `e₀`, by the velocity `h`.
* `Manifold.axisBoost`: `Manifold.sphereBoost` along `e₀`, by `h`, as a diffeomorphism.
* `Manifold.det_fderiv_ballBoost_pos`, `Manifold.preserves_axisBoost`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Function

noncomputable section

namespace Manifold

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The projective map of the ball that carries the origin to `h • e₀`: the boost along `e₀` with
the parameters `h / √(1 - h²)`, `1 / √(1 - h²)`. -/
def ballBoost (h : ℝ) (z : E4) : E4 :=
  boostVec (EuclideanSpace.single 0 1) (h / √(1 - h ^ 2)) (1 / √(1 - h ^ 2)) z

variable {h : ℝ}

theorem sqrt_one_sub_sq_pos (hh : |h| < 1) : 0 < √(1 - h ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [sq_abs h, abs_nonneg h])

theorem ballBoost_eq (hh : |h| < 1) (z : E4) : ballBoost h z =
    (1 + h * z 0)⁻¹ • !₂[z 0 + h, √(1 - h ^ 2) * z 1, √(1 - h ^ 2) * z 2, √(1 - h ^ 2) * z 3] := by
  have hs := (sqrt_one_sub_sq_pos hh).ne'
  have hd : 1 / √(1 - h ^ 2) + h / √(1 - h ^ 2) * z 0 = (1 + h * z 0) / √(1 - h ^ 2) := by
    field_simp
  ext i
  fin_cases i <;> simp [ballBoost, boostVec, EuclideanSpace.inner_single_left, ← one_div, hd] <;>
    field_simp
  ring

theorem ballBoost_apply (hh : |h| < 1) (z : E4) :
    ballBoost h z = !₂[(z 0 + h) / (1 + h * z 0), √(1 - h ^ 2) * z 1 / (1 + h * z 0),
      √(1 - h ^ 2) * z 2 / (1 + h * z 0), √(1 - h ^ 2) * z 3 / (1 + h * z 0)] := by
  rw [ballBoost_eq hh]
  ext i
  fin_cases i <;> simp [div_eq_inv_mul]

theorem contDiffAt_ballBoost (hh : |h| < 1) {z : E4} (hz : 1 + h * z 0 ≠ 0) :
    ContDiffAt ℝ ∞ (ballBoost h) z := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : E4 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  rw [show ballBoost h = _ from funext (ballBoost_eq hh)]
  refine ((contDiff_const.add (contDiff_const.mul (hc 0))).contDiffAt.inv hz).smul
    (ContDiff.contDiffAt (contDiff_euclidean.2 fun i => ?_))
  fin_cases i <;> simp
  · exact (hc 0).add contDiff_const
  · exact contDiff_const.mul (hc 1)
  · exact contDiff_const.mul (hc 2)
  · exact contDiff_const.mul (hc 3)

/-- The inverse is the opposite boost. -/
theorem ballBoost_neg_ballBoost (hh : |h| < 1) {z : E4} (hz : 1 + h * z 0 ≠ 0) :
    ballBoost (-h) (ballBoost h z) = z := by
  have h1 : 0 < 1 - h ^ 2 := by nlinarith [sq_abs h, abs_nonneg h]
  have hk : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt h1.le
  have hz' : 1 + z 0 * h ≠ 0 := by rwa [mul_comm]
  have hd : 1 + -(h * ((z 0 + h) / (1 + h * z 0))) = (1 - h ^ 2) / (1 + h * z 0) := by
    field_simp; ring
  rw [ballBoost_apply (by rwa [abs_neg]), ballBoost_apply hh]
  ext i
  fin_cases i <;> simp [hd] <;> field_simp
  · ring
  all_goals rw [hk]

/-- The boost keeps the unit sphere and both sides of it. -/
theorem norm_sq_ballBoost (hh : |h| < 1) {z : E4} (hz : 1 + h * z 0 ≠ 0) :
    1 - ‖ballBoost h z‖ ^ 2 = (1 - h ^ 2) / (1 + h * z 0) ^ 2 * (1 - ‖z‖ ^ 2) := by
  have h1 : 0 < 1 - h ^ 2 := by nlinarith [sq_abs h, abs_nonneg h]
  have hk : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt h1.le
  have hz' : 1 + z 0 * h ≠ 0 := by rwa [mul_comm]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  rw [ballBoost_apply hh]
  simp [div_pow, mul_pow, hk]
  field_simp
  ring

theorem denom_pos_of_norm_le (hh : |h| < 1) {z : E4} (hz : ‖z‖ ≤ 1) : 0 < 1 + h * z 0 := by
  have h0 : |z 0| ≤ 1 := (PiLp.norm_apply_le z (0 : Fin 4)).trans hz
  have : |h * z 0| < 1 := by
    rw [abs_mul]
    calc |h| * |z 0| ≤ |h| * 1 := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ < 1 := mul_lt_of_lt_one_left zero_lt_one hh
  linarith [neg_abs_le (h * z 0)]

/-- The parameters of the boost lie on the hyperbola. -/
theorem axisBoost_param (hh : |h| < 1) :
    (1 / √(1 - h ^ 2)) ^ 2 - (h / √(1 - h ^ 2)) ^ 2 = 1 := by
  have hs := (sqrt_one_sub_sq_pos hh).ne'
  have hk : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_abs h, abs_nonneg h])
  field_simp
  exact hk.symm

/-- **The boost of the sphere along `e₀`** as a diffeomorphism. -/
def axisBoost (hh : |h| < 1) :
    sphere (0 : E4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1 where
  toFun := sphereBoost (v := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (by simp)
    (axisBoost_param hh) (one_div_pos.2 (sqrt_one_sub_sq_pos hh))
  invFun := sphereBoost (v := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (by simp)
    (a := -(h / √(1 - h ^ 2))) (by rw [neg_sq]; exact axisBoost_param hh)
    (one_div_pos.2 (sqrt_one_sub_sq_pos hh))
  left_inv p := sphereBoost_sphereBoost_of_neg _ _ _ _ (neg_neg _).symm p
  right_inv p := sphereBoost_sphereBoost_of_neg _ _ _ _ rfl p
  contMDiff_toFun := contMDiff_sphereBoost_apply (v := EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
    (by simp) (axisBoost_param hh) (one_div_pos.2 (sqrt_one_sub_sq_pos hh))
  contMDiff_invFun := contMDiff_sphereBoost_apply (v := EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
    (a := -(h / √(1 - h ^ 2))) (by simp) (by rw [neg_sq]; exact axisBoost_param hh)
    (one_div_pos.2 (sqrt_one_sub_sq_pos hh))

@[simp] theorem coe_axisBoost (hh : |h| < 1) (p : sphere (0 : E4) 1) :
    (axisBoost hh p : E4) = ballBoost h p := rfl

/-- The linear map that agrees with the boost to first order at the pole. -/
def poleMap (h : ℝ) : E4 →L[ℝ] E4 :=
  (√(1 - h ^ 2) / (1 + h)) • ContinuousLinearMap.id ℝ E4 +
    (1 - √(1 - h ^ 2) / (1 + h)) •
      (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))

theorem det_poleMap_pos (hh : |h| < 1) :
    0 < LinearMap.det (poleMap h : E4 →ₗ[ℝ] E4) := by
  have h1 : 0 < 1 - h ^ 2 := by nlinarith [sq_abs h, abs_nonneg h]
  have hl : 0 < √(1 - h ^ 2) / (1 + h) :=
    div_pos (Real.sqrt_pos.2 h1) (by linarith [neg_abs_le h])
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, LinearMap.toMatrix_apply, poleMap, hl]
  · intro i j (hij : i < j)
    fin_cases i <;> fin_cases j <;> simp_all [LinearMap.toMatrix_apply, poleMap]

/-- The boost preserves the orientation of `ℝ⁴`. -/
theorem det_fderiv_ballBoost_pos (hh : |h| < 1) {z : E4} (hz : 0 < 1 + h * z 0) :
    0 < LinearMap.det (fderiv ℝ (ballBoost h) z : E4 →ₗ[ℝ] E4) := by
  have h1 : 0 < 1 - h ^ 2 := by nlinarith [sq_abs h, abs_nonneg h]
  have hk := sqrt_one_sub_sq_pos hh
  set p : E4 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  set A : E4 →L[ℝ] E4 := √(1 - h ^ 2) • ContinuousLinearMap.id ℝ E4 +
    ((1 - √(1 - h ^ 2)) • p).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) with hA
  have e : ballBoost h =
      fun y => (1 + h * p y)⁻¹ • (A y + h • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
    funext y
    rw [ballBoost_eq hh]
    congr 1
    ext i
    fin_cases i <;> simp [hA, p]
    ring
  have hd : HasFDerivAt (fun y => 1 + h * p y) (h • p) z := (p.hasFDerivAt.const_mul h).const_add 1
  have hD : HasFDerivAt (fun y => (1 + h * p y)⁻¹ • (A y + h • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) _ z :=
    ((hasFDerivAt_inv (by simpa [p] using hz.ne')).comp z hd).smul
    (A.hasFDerivAt.add_const (h • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))
  rw [e, hD.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_of_isLowerTriangular]
  · have hi : 0 < (1 + h * z 0)⁻¹ := inv_pos.2 hz
    simp [Fin.prod_univ_four, LinearMap.toMatrix_apply, hA, p, mul_pos hi hk]
    field_simp
    nlinarith
  · intro i j (hij : i < j)
    fin_cases i <;> fin_cases j <;> simp_all [LinearMap.toMatrix_apply, p]

/-- **The boost preserves the orientation of the sphere.** -/
theorem preserves_axisBoost (hh : |h| < 1) :
    (sphereOrientation 3).Preserves (sphereOrientation 3) (axisBoost hh) := by
  have : ConnectedSpace (sphere (0 : E4) 1) := connectedSpace_sphere 3
  set x₀ : sphere (0 : E4) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩ with hx₀
  set lam := √(1 - h ^ 2) / (1 + h) with hlam
  have hh1 : 1 + h ≠ 0 := by linarith [neg_abs_le h]
  have hh2 : h + 1 ≠ 0 := by rwa [add_comm]
  have hfx : axisBoost hh x₀ = x₀ := Subtype.ext (by
    rw [coe_axisBoost, ballBoost_apply hh]
    ext i
    fin_cases i <;> simp [hx₀, add_comm 1 h, hh2])
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (axisBoost hh) x₀ :=
    (axisBoost hh).mdifferentiable (by simp) _
  have hK : HasFDerivAt (ballBoost h) (fderiv ℝ (ballBoost h) (x₀ : E4)) (x₀ : E4) :=
    ((contDiffAt_ballBoost hh (by simpa [hx₀] using hh1)).differentiableAt (by simp)).hasFDerivAt
  have hperp : ∀ w : E4, w 0 = 0 → fderiv ℝ (ballBoost h) (x₀ : E4) w = poleMap h w := by
    intro w hw
    have hline : HasDerivAt (fun s : ℝ => (x₀ : E4) + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (x₀ : E4)
    have h2 : HasDerivAt (fun s : ℝ => (x₀ : E4) + s • poleMap h w) (poleMap h w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (poleMap h w)).const_add (x₀ : E4)
    refine (hK.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique
      (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    show ballBoost h _ = _
    rw [ballBoost_apply hh]
    ext i
    fin_cases i <;> simp [hx₀, poleMap, hw, hh1] <;> field_simp
  have hvf : ∀ v : TangentSpace (𝓡 3) x₀,
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : E4) 1 → E4) (axisBoost hh x₀)
          (mfderiv (𝓡 3) (𝓡 3) (axisBoost hh) x₀ v) =
        poleMap h (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : E4) 1 → E4) x₀ v) := by
    intro v
    have hw : (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : E4) 1 → E4) x₀ v) 0 = 0 := by
      have hm : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : E4) 1 → E4) x₀ v ∈
          (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : E4) 1 → E4) x₀).range := ⟨v, rfl⟩
      rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right] at hm
      simpa [hx₀, EuclideanSpace.inner_single_left] using hm
    rw [← hperp _ hw]
    have hval : MDifferentiableAt (𝓡 3) (𝓡 4) (Subtype.val : sphere (0 : E4) 1 → E4) x₀ :=
      (contMDiff_coe_sphere (m := ∞) x₀).mdifferentiableAt (by simp)
    have e : mfderiv (𝓡 3) (𝓡 4)
        ((Subtype.val : sphere (0 : E4) 1 → E4) ∘ axisBoost hh) x₀ v =
        mfderiv (𝓡 3) (𝓡 4) (ballBoost h ∘ (Subtype.val : sphere (0 : E4) 1 → E4)) x₀ v :=
      rfl
    rw [mfderiv_comp x₀ ((contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp)) hd,
      mfderiv_comp x₀ hK.differentiableAt.mdifferentiableAt hval, mfderiv_eq_fderiv] at e
    exact e
  let A' := ((axisBoost hh).isLocalDiffeomorph x₀).mfderivToContinuousLinearEquiv (by simp)
  have h₀ : (sphereOrientation 3).PreservesAt (sphereOrientation 3) (axisBoost hh) x₀ :=
    ⟨A'.toLinearEquiv, fun v => rfl, by
      have hmap := (map_sphereOrientation_eq_iff 3 x₀ _ A'.toLinearEquiv (poleMap h : E4 →ₗ[ℝ] E4)
        (by rw [hfx]; ext i; fin_cases i <;> simp [hx₀, poleMap]) fun v => hvf v).2
          (det_poleMap_pos hh)
      erw [finCongr_refl, _root_.Orientation.reindex_refl]
      exact hmap⟩
  exact fun x => h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => (axisBoost hh).isLocalDiffeomorph y) (mem_univ x₀) (mem_univ x)

end Manifold

end
