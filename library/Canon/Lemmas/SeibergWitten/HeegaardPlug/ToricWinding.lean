/-
The exponential of the complex time of an ellipsoid.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ToricFrame

/-!
# The complex time of an ellipsoid

The second coordinate of the three-sphere turns with the flow of an ellipsoid. After a change of its
length it is holomorphic for the almost complex structure of the frame, up to the time of the line.

## Main definition

* `SeibergWitten.HeegaardPlug.toricWinding`: the second coordinate, with another length.

## Main result

* `SeibergWitten.HeegaardPlug.mfderiv_toricWinding`: the equation of Cauchy and Riemann.
-/

open Complex Manifold Metric Module
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The space `ℝ⁴`. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The exponential of the complex time, in the second coordinate. -/
private def windingMap (w : ℂ) : ℂ := Real.exp ((cutPrim 1 - cutPrim (‖w‖ ^ 2)) / 2) * w

/-- The exponential of the complex time. -/
def toricWinding (x : sphere (0 : E4) 1) : ℂ := windingMap (pairCoord x.1).2

theorem toricWinding_eq {x : sphere (0 : E4) 1} {z w : ℂ} (hx : x.1 = pairPoint (z, w)) :
    toricWinding x = Real.exp ((cutPrim 1 - cutPrim (‖w‖ ^ 2)) / 2) * w := by
  rw [toricWinding, hx, pairCoord_pairPoint, windingMap]

private theorem contDiff_windingMap : ContDiff ℝ ∞ windingMap := by
  have h := ((contDiff_const (c := cutPrim 1)).sub
    (contDiff_cutPrim.comp (contDiff_norm_sq ℝ (E := ℂ)))).div_const 2
  exact (ofRealCLM.contDiff.comp h.exp).mul contDiff_id

theorem contMDiff_toricWinding : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ toricWinding := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contDiff_windingMap.comp (contDiff_snd.comp pairCoord.contDiff)).contMDiff.comp
    (contMDiff_coe_sphere (n := 3))

private theorem fderiv_windingMap (w b : ℂ) : fderiv ℝ windingMap w b =
    Real.exp ((cutPrim 1 - cutPrim (‖w‖ ^ 2)) / 2) *
      (b - (cutInv (‖w‖ ^ 2) * (conj w * b).re : ℝ) * w) := by
  have h1 := ((((hasDerivAt_cutPrim _).comp_hasFDerivAt w
    (hasFDerivAt_id (𝕜 := ℝ) w).norm_sq).const_sub (cutPrim 1)).mul_const (2⁻¹ : ℝ)).exp
  have h2 := (ofRealCLM.hasFDerivAt.comp w h1).mul (hasFDerivAt_id (𝕜 := ℝ) w)
  refine (congrArg (· b) h2.fderiv).trans ?_
  simp [div_eq_mul_inv]
  ring

private theorem exists_mfderiv_toricWinding (T : ℝ) (x : sphere (0 : E4) 1) :
    ∃ κ : ℂ, ∀ a : Fin 3 → ℝ,
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) toricWinding x (∑ k, a k • toricFrame T k x)) =
        2 * π / T * a 0 * I * toricWinding x + κ * ⟨a 1, a 2⟩ := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨z, w, hx, h⟩ := exists_eq_pairPoint x
  have h1 : toricWinding x = windingMap w := by rw [toricWinding, hx, pairCoord_pairPoint]
  have h2 (a : Fin 3 → ℝ) : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) toricWinding x
      (∑ k, a k • toricFrame T k x)) =
        fderiv ℝ windingMap w (framePair T (z, w) (a 0) ⟨a 1, a 2⟩).2 := by
    have h3 : HasFDerivAt (fun y => windingMap (pairCoord y).2) _ x.1 :=
      (contDiff_windingMap.differentiable (by simp) _).hasFDerivAt.comp x.1
        ((ContinuousLinearMap.snd ℝ ℂ ℂ ∘L pairCoord).hasFDerivAt)
    have h4 := mfderiv_comp x h3.differentiableAt.mdifferentiableAt
      ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv, h3.fderiv] at h4
    refine (DFunLike.congr_fun h4 _).trans ?_
    change fderiv ℝ windingMap (pairCoord x.1).2 (pairCoord (mvfderiv (𝓡 3)
      ((↑) : sphere (0 : E4) 1 → E4) x (∑ k, a k • toricFrame T k x))).2 = _
    rw [mvfderiv_toricFrame hx, hx, pairCoord_pairPoint, pairCoord_pairPoint]
  have h3 := cutInv_mul_add h
  refine ⟨-(Real.exp ((cutPrim 1 - cutPrim (‖w‖ ^ 2)) / 2) *
    √(π / frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2)) * (cutInv (‖z‖ ^ 2) * ‖z‖ ^ 2 : ℝ) * conj z),
      fun a => ?_⟩
  rw [h2, fderiv_windingMap, h1, windingMap]
  simp only [framePair, turn]
  generalize (⟨a 1, a 2⟩ : ℂ) = v
  generalize Real.exp ((cutPrim 1 - cutPrim (‖w‖ ^ 2)) / 2) = E
  generalize √(π / frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2)) = r
  generalize cutInv (‖z‖ ^ 2) = f at *
  generalize cutInv (‖w‖ ^ 2) = g at *
  have h4 : (f * (conj z * z) + g * (conj w * w) : ℂ) = 1 := by
    rw [conj_mul', conj_mul']
    exact_mod_cast h3
  rw [ofReal_mul g, re_eq_add_conj]
  have h5 : ((f * ‖z‖ ^ 2 : ℝ) : ℂ) = f * (conj z * z) := by
    rw [conj_mul']
    push_cast
    rfl
  rw [h5]
  push_cast
  simp only [map_sub, map_mul, map_add, map_div₀, map_pow, conj_I, conj_ofReal, conj_conj,
    map_ofNat]
  linear_combination E * r / 2 *
    (conj z * v * (1 + g * (conj w * w) / 2) + g * w ^ 2 * z * conj v / 2) * h4

/-- The exponential of the complex time is holomorphic, up to the time of the line. -/
theorem mfderiv_toricWinding (T : ℝ) (x : sphere (0 : E4) 1) (v : Fin 3 → ℝ) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) toricWinding x
      (∑ k, (![1, 0, 0] ⨯₃ v) k • toricFrame T k x)) =
        I * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) toricWinding x (∑ k, v k • toricFrame T k x)) +
          2 * π / T * (![1, 0, 0] ⬝ᵥ v : ℝ) * toricWinding x := by
  obtain ⟨κ, hκ⟩ := exists_mfderiv_toricWinding T x
  have h1 : (⟨(![1, 0, 0] ⨯₃ v) 1, (![1, 0, 0] ⨯₃ v) 2⟩ : ℂ) = I * ⟨v 1, v 2⟩ := by
    apply Complex.ext <;> simp [cross_apply]
  have h2 : (![1, 0, 0] ⨯₃ v) 0 = 0 := by simp [cross_apply]
  have h3 : ![1, 0, 0] ⬝ᵥ v = v 0 := by simp [dotProduct, Fin.sum_univ_three]
  rw [hκ, hκ, h1, h2, h3, ofReal_zero]
  linear_combination -(2 * π / T * v 0 * toricWinding x) * I_sq

end SeibergWitten.HeegaardPlug
