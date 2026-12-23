/-
The curvature of vacua where the metric is flat.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumExcess
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The curvature of vacua on flat parts

On a flat part of a three-manifold, the curvature of the vacua of a field `v` without divergence is
the area of the unit sphere, pulled back by the direction of `v` and up to the sign, plus an exact
form: the differential of the curl of `v` divided by the length of `v`.

## Main result

* `SeibergWitten.LargeField.IsVacuumAt.starCurvature_eq_sub`: the curvature.
-/

open Manifold MonopoleFloer Set Topology
open scoped ContDiff Quaternion Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.LargeField

/-- The part of the curvature of a vacuum that is quadratic in the derivatives. -/
private theorem inner_sub_inner_eq (J : ℍ[ℝ]) (η V : Fin 3 → ℝ) {c : ℝ} (hc : c * (V ⬝ᵥ V) = -1) :
    ⟪(4 : ℝ) • (imQ η * (c • (J * imQ V))), J⟫ -
      ⟪(2 : ℝ) • (star (c • (J * imQ V)) * (imQ η * (c • (J * imQ V)))), imQ V⟫ =
        -2 * c * ⟪star J * (imQ η * J), imQ V⟫ := by
  have h1 : imQ V * imQ V = ((-(V ⬝ᵥ V) : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three] <;> ring
  have h2 : ⟪imQ η * (J * imQ V), J⟫ = -⟪star J * (imQ η * J), imQ V⟫ := by
    rw [← mul_assoc, inner_mul_imQ, inner_star_mul, real_inner_comm]
  have h3 : ⟪star (J * imQ V) * (imQ η * (J * imQ V)), imQ V⟫ =
      (V ⬝ᵥ V) * ⟪star J * (imQ η * J), imQ V⟫ := by
    rw [inner_star_mul, mul_assoc J, h1, Quaternion.mul_coe_eq_smul, inner_smul_right, h2]
    exact neg_mul_neg _ _
  have h4 : star (c • (J * imQ V)) = c • star (J * imQ V) := Quaternion.star_smul _ _
  rw [h4]
  simp only [mul_smul_comm, smul_mul_assoc, real_inner_smul_left, h2, h3]
  linear_combination -2 * c * ⟪star J * (imQ η * J), imQ V⟫ * hc

/-- The part of the curvature of a vacuum that is quadratic in the derivatives `a`. -/
private theorem sum_inner_star_mul (a : Fin 3 → Fin 3 → ℝ) (V : Fin 3 → ℝ) {w : Fin 3 → ℝ}
    (hw : ∀ k, w k = a (k + 1) (k + 2) - a (k + 2) (k + 1)) (ha : ∑ i, a i i = 0) (k : Fin 3) :
    2 * ∑ j, ⟪star ((1 / 2 : ℝ) • (imQ (a j) - (w j : ℍ[ℝ]))) * (imQ (Pi.single k 1) *
        ((1 / 2 : ℝ) • (imQ (a j) - (w j : ℍ[ℝ])))), imQ V⟫ =
      V ⬝ᵥ (a (k + 1) ⨯₃ a (k + 2)) - w (k + 2) * (V ⬝ᵥ a (k + 1)) +
        w (k + 1) * (V ⬝ᵥ a (k + 2)) := by
  have h0 : a 2 2 = -a 0 0 - a 1 1 := by
    rw [Fin.sum_univ_three] at ha
    linarith
  have hw0 := hw 0
  have hw1 := hw 1
  have hw2 := hw 2
  simp only [Fin.isValue, zero_add, Fin.reduceAdd] at hw0 hw1 hw2
  fin_cases k <;>
    simp [Fin.sum_univ_three, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hw0, hw1,
      hw2, crossProduct, dotProduct, h0] <;> ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of the inverse of the length of a field. -/
private theorem mdifferentiableAt_inv_sqrt (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {y : Y} (hy : v y ≠ 0) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => (√(v z ⬝ᵥ v z))⁻¹) y ∧ ∀ i,
      frameDeriv e i (fun z => (√(v z ⬝ᵥ v z))⁻¹) y =
        -(v y ⬝ᵥ frameDeriv e i v y) / √(v y ⬝ᵥ v y) ^ 3 := by
  set P : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have h0 : v y ⬝ᵥ v y ≠ 0 := fun h => hy (dotProduct_self_eq_zero.1 h)
  have h1 : HasFDerivAt (fun w : Fin 3 → ℝ => w ⬝ᵥ w)
      (∑ i, (v y i • P i + v y i • P i)) (v y) :=
    HasFDerivAt.fun_sum fun i _ => (P i).hasFDerivAt.mul (P i).hasFDerivAt
  have h2 : √(v y ⬝ᵥ v y) ≠ 0 := fun h => h0 ((Real.sqrt_eq_zero
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).1 h)
  have h3 := (hasDerivAt_inv h2).comp_hasFDerivAt (v y) (h1.sqrt h0)
  have h4 := (hasMFDerivAt_iff_hasFDerivAt.2 h3).comp y
    (hv.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
  refine ⟨h4.mdifferentiableAt, fun i => ?_⟩
  refine (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e i y)) h4.mfderiv).trans ?_
  change (-(√(v y ⬝ᵥ v y) ^ 2)⁻¹ • ((1 / (2 * √(v y ⬝ᵥ v y))) •
    ∑ i, (v y i • P i + v y i • P i))) (frameDeriv e i v y) = _
  simp only [P, dotProduct, Fin.sum_univ_three, smul_apply, add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] at h2 ⊢
  field_simp
  ring

/-- **The curvature of a vacuum** where the frame is flat: the area of the unit sphere, pulled back
by the direction of the field and up to the sign, and an exact part. -/
theorem IsVacuumAt.starCurvature_eq_sub (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {x : MonopoleFloer.Field Y} {y : Y}
    (hx : IsVacuumAt he u v x y) (hy : v y ≠ 0) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hs : ∀ᶠ z in 𝓝 y, ∀ i j k, structureFunction he i j k z = 0)
    (hd : ∀ᶠ z in 𝓝 y, ∑ i, frameDeriv e i v z i = 0) (k : Fin 3) :
    starCurvature he u x.1 y k = -(v y ⬝ᵥ (frameDeriv e (k + 1) v y ⨯₃ frameDeriv e (k + 2) v y)) /
        √(v y ⬝ᵥ v y) ^ 3 -
      frameCurl he (fun i z => frameCurl he (fun j z => v z j) i z / √(v z ⬝ᵥ v z)) k y := by
  have h1 : ∀ᶠ z in 𝓝 y, ∀ i, spinCoeff he i z = 0 := by
    filter_upwards [hs] with z hz i
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hz]
  have h2 (i j : Fin 3) : frameDeriv e i (fun y => v y j) y = frameDeriv e i v y j :=
    frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      (hv.mdifferentiableAt (by simp))
  set w : Fin 3 → Y → ℝ := frameCurl he fun j z => v z j with hw
  have h3 (k : Fin 3) :
      w k y = frameDeriv e (k + 1) v y (k + 2) - frameDeriv e (k + 2) v y (k + 1) := by
    simp [hw, frameCurl, h2, hs.self_of_nhds]
  have hws (k : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (w k) y :=
    (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hv) k).mdifferentiableAt (by simp)
  have h4 (μ : Fin 3 → Y → ℝ) (k : Fin 3) : frameCurl he μ k y =
      frameDeriv e (k + 1) (μ (k + 2)) y - frameDeriv e (k + 2) (μ (k + 1)) y := by
    simp [frameCurl, hs.self_of_nhds]
  obtain ⟨h5, h6⟩ := mdifferentiableAt_inv_sqrt e hv hy
  have h7 (i j : Fin 3) : frameDeriv e i (fun z => w j z / √(v z ⬝ᵥ v z)) y =
      frameDeriv e i (w j) y / √(v y ⬝ᵥ v y) -
        w j y * (v y ⬝ᵥ frameDeriv e i v y) / √(v y ⬝ᵥ v y) ^ 3 := by
    simp only [div_eq_mul_inv]
    rw [frameDeriv_fun_mul e i (hws j) h5, h6]
    ring
  have h8 (j : Fin 3) : vectorJet he v j y =
      (1 / 2 : ℝ) • (imQ (frameDeriv e j v y) - (w j y : ℍ[ℝ])) := by
    have h9 : frameDeriv e j (fun y => imQ (v y)) y = imQ (frameDeriv e j v y) :=
      frameDeriv_clm_apply e j imQCLM (hv.mdifferentiableAt (by simp))
    simp [vectorJet, unitDeriv, h9, leftForm, h1.self_of_nhds, hw]
  have h9 (k : Fin 3) : leftCurvature (fun i j m => structureFunction he i j m y)
      (fun i => spinCoeff he i y) (fun i j => frameDeriv e i (spinCoeff he j) y) k = 0 := by
    have h7 (i j : Fin 3) : frameDeriv e i (spinCoeff he j) y = 0 := by
      rw [frameDeriv_eq_of_eventuallyEq (g := fun _ => 0) (h1.mono fun z hz => hz j)]
      exact frameDeriv_fun_const e i 0 y
    simp [leftCurvature, h7, h1.self_of_nhds]
  have h0 : 0 ≤ v y ⬝ᵥ v y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs0 : √(v y ⬝ᵥ v y) ≠ 0 := fun h =>
    hy (dotProduct_self_eq_zero.1 ((Real.sqrt_eq_zero h0).1 h))
  have hs2 : √(v y ⬝ᵥ v y) ^ 2 = v y ⬝ᵥ v y := Real.sq_sqrt h0
  rw [h4, h7, h7]
  set s := √(v y ⬝ᵥ v y)
  have h10 := hx.mul_dotProduct_starCurvature hdir hn hy (fun _ => Pi.single k 1) (B := fun j _ =>
    -s⁻¹ ^ 2 • (vectorJet he v j y * imQ (v y))) fun j => rfl
  have h11 : -s⁻¹ ^ 2 * (v y ⬝ᵥ v y) = -1 := by
    rw [← hs2]
    field_simp
  simp only [linearCurvature, h9, single_one_dotProduct, smul_zero, Finset.sum_const_zero, add_zero,
    Finset.smul_sum, sum_inner] at h10
  rw [add_sub_assoc, ← Finset.sum_sub_distrib] at h10
  simp only [inner_sub_inner_eq _ _ _ h11] at h10
  have h12 := sum_inner_star_mul (fun i => frameDeriv e i v y) (v y) h3 hd.self_of_nhds k
  simp only [← h8] at h12
  rw [← Finset.mul_sum] at h10
  change s * _ = -(Pi.single k 1 ⬝ᵥ (fun k => frameCurl he w k y) + _) at h10
  rw [single_one_dotProduct, h4] at h10
  refine mul_left_cancel₀ hs0 (h10.trans ?_)
  generalize ∑ i, ⟪star (vectorJet he v i y) * (imQ (Pi.single k 1) * vectorJet he v i y),
    imQ (v y)⟫ = A at h12 ⊢
  field_simp
  linear_combination -h12

end SeibergWitten.LargeField
