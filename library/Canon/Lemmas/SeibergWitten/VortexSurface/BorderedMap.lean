/-
The linearised Seiberg-Witten equations with further unknowns and equations on test fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformlyOnto

/-!
# Linearised equations with further unknowns and equations

We add a term of order zero to the linearised Seiberg-Witten equations, and further unknowns and
equations that are given by test fields. If the formal adjoint of these equations is bounded below
at a connection and a spinor where the linearised equations are uniformly onto, then they are onto
with estimates for slow and fast values.

## Main definition

* `SeibergWitten.VortexSurface.borderedMap`: the equations as a linear map.

## Main results

* `SeibergWitten.VortexSurface.IsUniformlyOnto.isSlowlyOnto_borderedMap`: the estimates.
* `SeibergWitten.VortexSurface.borderSeminorm_borderedMap_sub_le`: the change of the equations.
* `SeibergWitten.VortexSurface.exists_isTestField_of_isSlowlyOnto`: solutions.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A term of order zero as a linear map on test fields. -/
def termMap {R : ℝ → Y → SpinorPair →L[ℝ] SpinorPair}
    (hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : ℝ × Y => R p.1 p.2) : testFields Y →ₗ[ℝ] testFields Y where
  toFun V := ⟨fun t y => R t y (V.1 t y), (isTestField_coe V).clm_apply hR⟩
  map_add' _ _ := Subtype.ext (funext fun t => funext fun y => map_add (R t y) _ _)
  map_smul' c _ := Subtype.ext (funext fun t => funext fun y => map_smul (R t y) c _)

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The product of test fields. -/
def pairingMap (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (η : testFields Y) : testFields Y →ₗ[ℝ] ℝ where
  toFun V := ∫ p : ℝ × Y, ⟪η.1 p.1 p.2, V.1 p.1 p.2⟫ ∂(volume.prod (frameVolume e))
  map_add' V W := by
    have h (V : testFields Y) := (isTestField_coe η).isCompactPath.integrable_inner he
      (isTestField_coe V).isCompactPath
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans (integral_add (h V) (h W))
    exact inner_add_right _ _ _
  map_smul' c V := by
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans (integral_const_mul c _)
    exact real_inner_smul_right _ _ _

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {m n : ℕ}

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (A φ : ℝ → Y → ℍ[ℝ])
  {R : ℝ → Y → SpinorPair →L[ℝ] SpinorPair}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
    fun p : ℝ × Y => R p.1 p.2) (β : Fin m → testFields Y) (η : Fin n → testFields Y)
  (X : Matrix (Fin n) (Fin m) ℝ)

/-- The linearised equations with the term `R` of order zero, with unknowns for the fields `β` and
equations for the fields `η`, and with the matrix `X` between them. -/
def borderedMap : testFields Y × (Fin m → ℝ) →ₗ[ℝ] testFields Y × (Fin n → ℝ) :=
  ((hessianMap he A φ hu hu0 hA hφ + termMap hR).coprod (Fintype.linearCombination ℝ β)).prod
    ((LinearMap.pi fun k => pairingMap he (η k)).coprod X.mulVecLin)

theorem borderedMap_fst (x : testFields Y × (Fin m → ℝ)) (t : ℝ) (y : Y) :
    (borderedMap he A φ hu hu0 hA hφ hR β η X x).1.1 t y =
      pathHessian he u 1 A φ x.1.1 t y + R t y (x.1.1 t y) + ∑ i, x.2 i • (β i).1 t y := by
  simp [borderedMap, Fintype.linearCombination_apply, hessianMap, termMap]

theorem borderedMap_snd (x : testFields Y × (Fin m → ℝ)) :
    (borderedMap he A φ hu hu0 hA hφ hR β η X x).2 =
      (fun k => ∫ p : ℝ × Y, ⟪(η k).1 p.1 p.2, x.1.1 p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        X *ᵥ x.2 := rfl

variable {he A φ β η}

/-- The estimate for the exponent four with further terms. -/
private theorem sq_add_le {C t ρ P μ l α b : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t) (hρ : 1 ≤ ρ) (hμ : 0 ≤ μ)
    (hl : 0 ≤ l) (hb : 0 ≤ b) (hα : μ ≤ α) (hlb : l ≤ b + C ^ 2 * α)
    (hP : P ^ 2 ≤ t * (ρ * μ * (μ + l) + l ^ 2)) :
    (P + α) ^ 2 ≤ 10 * C ^ 4 * t * (ρ * α * (α + b) + b ^ 2) := by
  have hα0 : 0 ≤ α := hμ.trans hα
  have h1 : ρ * μ * (μ + l) + l ^ 2 ≤
      ρ * α * (α + (b + C ^ 2 * α)) + (b + C ^ 2 * α) ^ 2 := by gcongr
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hC4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have hC24 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have h2 : ρ * α * (α + (b + C ^ 2 * α)) ≤ 2 * C ^ 4 * (ρ * α * (α + b)) := by
    have h3 : α + (b + C ^ 2 * α) ≤ 2 * C ^ 4 * (α + b) := by nlinarith
    calc ρ * α * (α + (b + C ^ 2 * α)) ≤ ρ * α * (2 * C ^ 4 * (α + b)) := by gcongr
      _ = _ := by ring
  have h4 : α ^ 2 ≤ ρ * α * (α + b) := by
    calc α ^ 2 = 1 * α * (α + 0) := by ring
      _ ≤ ρ * α * (α + b) := by gcongr
  have h3 : (b + C ^ 2 * α) ^ 2 ≤ 2 * b ^ 2 + 2 * C ^ 4 * (ρ * α * (α + b)) := by
    nlinarith [sq_nonneg (b - C ^ 2 * α), mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C ^ 4)]
  have h5 : P ^ 2 ≤ t * (4 * C ^ 4 * (ρ * α * (α + b)) + 2 * b ^ 2) :=
    hP.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have h6 : 0 ≤ ρ * α * (α + b) := by positivity
  have h7 : α ^ 2 ≤ t * (C ^ 4 * (ρ * α * (α + b))) := by
    calc α ^ 2 ≤ 1 * (1 * (ρ * α * (α + b))) := by linarith
      _ ≤ t * (C ^ 4 * (ρ * α * (α + b))) := by gcongr
  have h8 : t * b ^ 2 ≤ t * (C ^ 4 * b ^ 2) := by
    gcongr
    exact le_mul_of_one_le_left (sq_nonneg b) hC4
  calc (P + α) ^ 2 ≤ 2 * P ^ 2 + 2 * α ^ 2 := add_sq_le.trans_eq (mul_add _ _ _)
    _ ≤ 2 * (t * (4 * C ^ 4 * (ρ * α * (α + b)) + 2 * b ^ 2)) +
        2 * (t * (C ^ 4 * (ρ * α * (α + b)))) := by gcongr
    _ = 10 * C ^ 4 * t * (ρ * α * (α + b)) + 4 * (t * b ^ 2) := by ring
    _ ≤ 10 * C ^ 4 * t * (ρ * α * (α + b)) + 10 * (t * (C ^ 4 * b ^ 2)) := by
      have : 0 ≤ t * b ^ 2 := by positivity
      linarith
    _ = _ := by ring

/-- The estimate for fast parts with further terms. -/
private theorem add_le_mul {C t Q μ l α b : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t) (hμ : 0 ≤ μ) (hb : 0 ≤ b)
    (hα : μ ≤ α) (hlb : l ≤ b + C ^ 2 * α) (hQ : Q ≤ t * (μ + l)) :
    Q + α ≤ 10 * C ^ 4 * t * (α + b) := by
  have hα0 : 0 ≤ α := hμ.trans hα
  have h1 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have h2 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have h3 : Q ≤ t * (α + (b + C ^ 2 * α)) :=
    hQ.trans (mul_le_mul_of_nonneg_left (add_le_add hα hlb) (by linarith))
  have h4 : α ≤ t * α := le_mul_of_one_le_left hα0 ht
  have h5 : 2 * α + b + C ^ 2 * α ≤ 10 * C ^ 4 * (α + b) := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ t)
  linarith

/-- The pairing with the values of the formal adjoint. -/
private theorem abs_add_le_mul_max {C t I M l μ ν D g a : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hI : |I| ≤ t * M * l) (hl : l ≤ D + C ^ 2 * (μ + ν))
    (hμ : 0 ≤ μ) (hν : μ + ν ≤ C * (D + g)) {J : ℝ} (hJ : |J| ≤ C * a * ν) :
    |I + J| ≤ 3 * C ^ 3 * t * (M + a) * max D g := by
  have h1 : D + g ≤ 2 * max D g := by linarith [le_max_left D g, le_max_right D g]
  have h2 : 0 ≤ max D g := hD.trans (le_max_left _ _)
  have h3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have h4 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have h5 : l ≤ 3 * C ^ 3 * max D g := by
    calc l ≤ max D g + C ^ 2 * (C * (2 * max D g)) :=
          hl.trans (add_le_add (le_max_left _ _) (by gcongr; exact hν.trans (by gcongr)))
      _ ≤ C ^ 3 * max D g + C ^ 2 * (C * (2 * max D g)) := by
          gcongr
          exact le_mul_of_one_le_left h2 h3
      _ = 3 * C ^ 3 * max D g := by ring
  have h6 : C * a * ν ≤ 3 * C ^ 3 * t * a * max D g := by
    calc C * a * ν ≤ C * a * (C * (2 * max D g)) := by
          gcongr
          exact (le_add_of_nonneg_left hμ).trans (hν.trans (by gcongr))
      _ = 2 * C ^ 2 * 1 * a * max D g := by ring
      _ ≤ 3 * C ^ 3 * t * a * max D g := by
          gcongr
          norm_num
  calc |I + J| ≤ t * M * (3 * C ^ 3 * max D g) + 3 * C ^ 3 * t * a * max D g :=
        (abs_add_le _ _).trans (add_le_add (hI.trans (by gcongr)) (hJ.trans h6))
    _ = _ := by ring

section

variable {C : ℝ} (hC : 1 ≤ C) (hRC : ∀ t y V, ‖R t y V‖ ≤ C * ‖V‖)

include hC

include he in
/-- Sums of few test fields. -/
private theorem pathMean_sum_smul_le {l : ℕ} (hl : l ≤ C) {γ : Fin l → testFields Y}
    (hγ : ∀ k, pathMean e (γ k).1 ≤ C) (r : Fin l → ℝ) :
    IsCompactPath (fun t y => ∑ k, r k • (γ k).1 t y) ∧
      pathMean e (fun t y => ∑ k, r k • (γ k).1 t y) ≤ C ^ 2 * ‖r‖ := by
  have h1 (k : Fin l) : IsCompactPath fun t y => r k • (γ k).1 t y :=
    (isTestField_coe (r k • γ k)).isCompactPath
  refine ⟨.sum Finset.univ fun k _ => h1 k, (IsCompactPath.pathMean_sum_le he Finset.univ
    fun k _ => h1 k).trans ?_⟩
  have h2 (k : Fin l) : pathMean e (fun t y => r k • (γ k).1 t y) ≤ C * ‖r‖ := by
    refine ((isTestField_coe (γ k)).isCompactPath.pathMean_le_mul he (norm_nonneg (r k))
      fun t y => (norm_smul _ _).le).trans ?_
    rw [mul_comm]
    exact mul_le_mul (hγ k) (norm_le_pi_norm r k) (norm_nonneg _) (by linarith)
  refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

include hu hu0 hA hφ hR hRC

/-- The linearised equations are bounded by those with further terms. -/
private theorem pathMean_pathHessian_le [T2Space Y] {l : ℕ} (hl : l ≤ C) {γ : Fin l → testFields Y}
    (hγ : ∀ k, pathMean e (γ k).1 ≤ C) (s : ℝ) {V : ℝ → Y → SpinorPair}
    (hV : IsTestField Set.univ V) (r : Fin l → ℝ) :
    pathMean e (pathHessian he u s A φ V) ≤ pathMean e (fun t y =>
      pathHessian he u s A φ V t y + R t y (V t y) + ∑ k, r k • (γ k).1 t y) +
        C ^ 2 * (pathMean e V + ‖r‖) := by
  have h1 := (hV.pathHessian (he := he) hu hu0 hA hφ s).isCompactPath
  have h2 := (hV.clm_apply hR).isCompactPath
  obtain ⟨h3, h4⟩ := pathMean_sum_smul_le (he := he) hC hl hγ r
  have h5 := ((h1.add h2).add h3).norm_le_add he (h2.add h3) zero_le_one zero_le_one
    (h := pathHessian he u s A φ V) fun t y => by
      rw [one_mul, one_mul]
      exact (norm_sub_le _ _).trans_eq' (by congr 1; abel)
  have h6 := h2.pathMean_add_le he h3
  have h7 := hV.isCompactPath.pathMean_le_mul he (by linarith) fun t y => hRC t y (V t y)
  have h8 : C * pathMean e V ≤ C ^ 2 * pathMean e V :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) (pathMean_nonneg _)
  linarith [h5.1]

end

include hu hu0 hA hφ hR in
private theorem pathMean_pathHessian_le_borderedMap [T2Space Y] {C : ℝ} (hC : 1 ≤ C)
    (hRC : ∀ t y V, ‖R t y V‖ ≤ C * ‖V‖) (hm : m ≤ C) (hβ : ∀ i, pathMean e (β i).1 ≤ C)
    (x : testFields Y × (Fin m → ℝ)) :
    let a := meanSeminorm he (fun _ _ => .id) fun _ hV => hV
    pathMean e (pathHessian he u 1 A φ x.1.1) ≤
      borderSeminorm a n (borderedMap he A φ hu hu0 hA hφ hR β η X x) +
        C ^ 2 * borderSeminorm a m x := by
  intro a
  have h1 := pathMean_pathHessian_le (he := he) hu hu0 hA hφ hR hC hRC hm hβ 1
    (isTestField_coe x.1) x.2
  have h2 : a (borderedMap he A φ hu hu0 hA hφ hR β η X x).1 = pathMean e fun t y =>
      pathHessian he u 1 A φ x.1.1 t y + R t y (x.1.1 t y) + ∑ i, x.2 i • (β i).1 t y := by
    simp only [← borderedMap_fst he A φ hu hu0 hA hφ hR β η X x]
    rfl
  rw [← h2] at h1
  exact h1.trans (add_le_add (le_add_of_nonneg_right (apply_nonneg _ _)) le_rfl)

/-- **The estimates for slow and fast values** with further unknowns and equations. -/
theorem IsUniformlyOnto.isSlowlyOnto_borderedMap [T2Space Y] {v k : ℝ → Y → Fin 3 → ℝ}
    {χ : ℝ → Y → ℝ} {τ ρ : ℝ} (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
    (h : IsUniformlyOnto he u v k τ ρ χ A φ) (hρ : 1 ≤ ρ) (hτ : 0 ≤ τ)
    (hB : ∃ B, ∀ t y, ‖A t y‖ ≤ B ∧ ‖φ t y‖ ≤ B) {C z : ℝ} (hC : 1 ≤ C)
    (hRC : ∀ t y V, ‖R t y V‖ ≤ C * ‖V‖) (hRs : ∀ t y V W, ⟪R t y V, W⟫ = ⟪V, R t y W⟫)
    (hm : m ≤ C) (hn : n ≤ C) (hβ : ∀ i, pathMean e (β i).1 ≤ C) (hη : ∀ k, pathMean e (η k).1 ≤ C)
    (hU : ∀ U, IsTestField Set.univ U → ∀ r, pathMean e U + ‖r‖ ≤ C * (pathMean e (fun t y =>
      pathHessian he u (-1) A φ U t y + R t y (U t y) + ∑ k, r k • (η k).1 t y) +
        ‖(fun i => ∫ p : ℝ × Y, ⟪(β i).1 p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
          r ᵥ* X‖)) (hz : 10 * C ^ 4 * ρ ^ τ ≤ z) :
    let hn := (contMDiff_direction he u hu hu0).continuous
    let a := meanSeminorm he (fun _ _ => .id) fun _ hV => hV
    IsSlowlyOnto (borderSeminorm a m) (borderSeminorm a n)
      (borderSeminorm (meanSeminorm he (slowValueMap he u v k χ) fun _ =>
        continuous_slowValueMap hv h.continuous_plane h.continuous_cutoff hn) n)
      (borderSeminorm (fourSeminorm he (fun _ _ => .id) (fun _ hV => hV) + a) m)
      (borderSeminorm (fourSeminorm he (fastMap he u v k χ) (fun _ => continuous_fastMap hv
        h.continuous_plane h.continuous_cutoff hn) + a) m) z (ρ ^ (1 / 8 : ℝ))
      (borderedMap he A φ hu hu0 hA hφ hR β η X) := by
  intro hn' a
  have hρ0 : 0 < ρ := by linarith
  have ht : 1 ≤ ρ ^ τ := Real.one_le_rpow hρ hτ
  have hw8 : (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  have hw2 : ((ρ ^ (1 / 8 : ℝ)) ^ 2)⁻¹ = ρ ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_neg hρ0.le]
    norm_num
  have hL := pathMean_pathHessian_le_borderedMap (he := he) (η := η) (X := X) hu hu0 hA hφ hR hC hRC
    hm hβ
  have hC4 : 0 ≤ C ^ 4 := by positivity
  refine ⟨fun F ε hε => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨M, hM⟩ : ∃ M, M = pathMean e (fun t y => χ t y • slowValue (v t y) (k t y)
      (direction he u y) (F.1.1 t y)) + ρ ^ (-1 / 4 : ℝ) * pathMean e F.1.1 := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := hM ▸ add_nonneg (pathMean_nonneg _) (mul_nonneg (by positivity)
      (pathMean_nonneg _))
    have h1 (U : ℝ → Y → SpinorPair) (hU' : IsTestField Set.univ U) (r : Fin n → ℝ) :=
      abs_add_le_mul_max hC ht hM0 (norm_nonneg F.2) (pathMean_nonneg _)
        (hM ▸ h.abs_inner_le F.1.1 U (isTestField_coe F.1) hU') (pathMean_pathHessian_le (he := he)
          hu hu0 hA hφ hR hC hRC hn hη (-1) hU' r) (pathMean_nonneg _) (hU U hU' r)
        (J := F.2 ⬝ᵥ r) (by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
            (abs_mul _ _).trans_le (mul_le_mul (norm_le_pi_norm F.2 k) (norm_le_pi_norm r k)
              (abs_nonneg _) (norm_nonneg _))).trans ?_)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right hn (by positivity))
    obtain ⟨V, s, hV, h2, h3, h4, h5⟩ := exists_isTestField_of_forall_le_max (he := he) hu hu0 hA hφ
      hB.choose_spec hR hRC hRs (fun i => isTestField_coe (β i)) (fun k => isTestField_coe (η k)) X
      (isTestField_coe F.1) (mul_nonneg (by positivity) (add_nonneg hM0 (norm_nonneg F.2))) h1
      (half_pos hε)
    refine ⟨(⟨V, hV⟩, s), ?_, ?_⟩
    · rw [div_eq_inv_mul, hw2]
      change pathMean e V + ‖s‖ ≤ z * (pathMean e (fun t y => χ t y • slowValue (v t y) (k t y)
        (direction he u y) (F.1.1 t y)) + ‖F.2‖ + ρ ^ (-1 / 4 : ℝ) * (pathMean e F.1.1 + ‖F.2‖)) + ε
      have h6 : 0 ≤ ρ ^ (-1 / 4 : ℝ) * ‖F.2‖ := by positivity
      have h7 : 6 * C ^ 3 * ρ ^ τ ≤ z := hz.trans' (by
        gcongr <;> norm_num)
      have h8 := mul_le_mul h7 (le_add_of_nonneg_right h6 : M + ‖F.2‖ ≤ _)
        (add_nonneg hM0 (norm_nonneg _)) (h7.trans' (by positivity))
      rw [hM] at h8 h2 h3
      linarith
    · have h6 : a ((borderedMap he A φ hu hu0 hA hφ hR β η X (⟨V, hV⟩, s)).1 - F.1) =
          pathMean e fun t y => pathHessian he u 1 A φ V t y + R t y (V t y) +
            ∑ i, s i • (β i).1 t y - F.1.1 t y := by
        simp only [← borderedMap_fst he A φ hu hu0 hA hφ hR β η X (⟨V, hV⟩, s)]
        rfl
      exact (add_le_add (h6.trans_le h4) h5).trans_eq (add_halves ε)
  · have h1 := sq_add_le hC ht hρ (pathMean_nonneg _) (pathMean_nonneg _) (apply_nonneg _ _)
      (le_add_of_nonneg_right (norm_nonneg x.2)) (hL x)
      (h.pathFour_sq_le x.1.1 (isTestField_coe x.1))
    rw [borderSeminorm_apply, add_apply, add_assoc, hw8]
    refine h1.trans (mul_le_mul_of_nonneg_right hz ?_)
    have h2 : 0 ≤ borderSeminorm a m x := apply_nonneg _ _
    have h3 : 0 ≤ borderSeminorm a n (borderedMap he A φ hu hu0 hA hφ hR β η X x) :=
      apply_nonneg _ _
    positivity
  · have h1 := h.pathFour_fastVariation_le x.1.1 (isTestField_coe x.1)
    have h2 : 0 ≤ borderSeminorm a m x := apply_nonneg _ _
    have h3 : 0 ≤ borderSeminorm a n (borderedMap he A φ hu hu0 hA hφ hR β η X x) :=
      apply_nonneg _ _
    rw [borderSeminorm_apply, add_apply, add_assoc]
    exact (add_le_mul hC ht (pathMean_nonneg _) h3 (le_add_of_nonneg_right (norm_nonneg x.2)) (hL x)
      h1).trans (mul_le_mul_of_nonneg_right hz (add_nonneg h2 h3))

variable {hu hu0 hA hφ hR X}

/-- **The change of the equations** with further unknowns and equations. -/
theorem borderSeminorm_borderedMap_sub_le {A' φ' : ℝ → Y → ℍ[ℝ]}
    {R' : ℝ → Y → SpinorPair →L[ℝ] SpinorPair}
    {hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2}
    {hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2}
    {hR' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : ℝ × Y => R' p.1 p.2} {β' : Fin m → testFields Y} {η' : Fin n → testFields Y}
    {C D : ℝ} (hm : m ≤ C) (hD : 0 ≤ D) :
    let a := meanSeminorm he (fun _ _ => .id) fun _ hV => hV
    (∀ i, a (β' i - β i) ≤ D) → (∀ k, a (η' k - η k) ≤ D) →
    ∀ (S : Seminorm ℝ (testFields Y)) (x : testFields Y × (Fin m → ℝ)), (∀ V, S V ≤ a V) →
      borderSeminorm S n ((borderedMap he A' φ' hu hu0 hA' hφ' hR' β' η' X -
          borderedMap he A φ hu hu0 hA hφ hR β η X) x) ≤
        S ((hessianMap he A' φ' hu hu0 hA' hφ' + termMap hR') x.1 -
          (hessianMap he A φ hu hu0 hA hφ + termMap hR) x.1) + (C * D * ‖x.2‖ + D * a x.1) := by
  intro a hβ hη S x hS
  have h1 : ((borderedMap he A' φ' hu hu0 hA' hφ' hR' β' η' X -
      borderedMap he A φ hu hu0 hA hφ hR β η X) x).1 =
      (hessianMap he A' φ' hu hu0 hA' hφ' + termMap hR') x.1 -
        (hessianMap he A φ hu hu0 hA hφ + termMap hR) x.1 + ∑ i, x.2 i • (β' i - β i) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    exact add_sub_add_comm _ _ _ _
  have h2 : ((borderedMap he A' φ' hu hu0 hA' hφ' hR' β' η' X -
      borderedMap he A φ hu hu0 hA hφ hR β η X) x).2 =
      fun k => pairingMap he (η' k) x.1 - pairingMap he (η k) x.1 :=
    add_sub_add_right_eq_sub _ _ _
  have h3 : S (∑ i, x.2 i • (β' i - β i)) ≤ C * D * ‖x.2‖ := by
    refine (hS _).trans ((Finset.le_sum_of_subadditive a (map_zero a).le (map_add_le_add a) _
      _).trans ((Finset.sum_le_sum fun i _ => (map_smul_eq_mul a _ _).trans_le (mul_le_mul
        (norm_le_pi_norm x.2 i) (hβ i) (apply_nonneg _ _) (norm_nonneg _))).trans ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, mul_comm D]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have h4 : ‖fun k => pairingMap he (η' k) x.1 - pairingMap he (η k) x.1‖ ≤ D * a x.1 := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hD (apply_nonneg _ _))).2 fun k => ?_
    have h5 := (isTestField_coe (η' k)).isCompactPath.integrable_inner he
      (isTestField_coe x.1).isCompactPath
    have h6 := (isTestField_coe (η k)).isCompactPath.integrable_inner he
      (isTestField_coe x.1).isCompactPath
    have h7 := (isTestField_coe (η' k - η k)).isCompactPath.abs_integral_inner_le he
      (isTestField_coe x.1).isCompactPath
    refine Eq.trans_le ?_ (h7.trans (mul_le_mul_of_nonneg_right (hη k) (apply_nonneg a x.1)))
    rw [Real.norm_eq_abs]
    refine congrArg abs ((integral_sub h5 h6).symm.trans (integral_congr_ae (.of_forall
      fun p => ?_)))
    exact (inner_sub_left _ _ _).symm
  rw [borderSeminorm_apply, h1, h2, ← add_assoc]
  exact add_le_add ((map_add_le_add S _ _).trans (add_le_add_right h3 _)) h4

/-- **Solutions** of the equations with further unknowns and equations. -/
theorem exists_isTestField_of_isSlowlyOnto {S : Seminorm ℝ (testFields Y × (Fin n → ℝ))}
    {p q : Seminorm ℝ (testFields Y × (Fin m → ℝ))} {z w : ℝ} :
    let a := meanSeminorm he (fun _ _ => .id) fun _ hV => hV
    IsSlowlyOnto (borderSeminorm a m) (borderSeminorm a n) S p q z w
      (borderedMap he A φ hu hu0 hA hφ hR β η X) → 1 ≤ z → 1 ≤ w →
    (∀ x, S x ≤ borderSeminorm a n x) →
    ∀ (F : ℝ → Y → SpinorPair) (y : Fin n → ℝ) (ε : ℝ), IsTestField Set.univ F → 0 < ε →
      ∃ (W : ℝ → Y → SpinorPair) (s : Fin m → ℝ), IsTestField Set.univ W ∧
        pathMean e W + ‖s‖ ≤ 3 * z * (pathMean e F + ‖y‖) ∧
        pathMean e (fun t y => pathHessian he u 1 A φ W t y + R t y (W t y) +
          ∑ i, s i • (β i).1 t y - F t y) ≤ ε ∧
        ‖(fun k => ∫ p : ℝ × Y, ⟪(η k).1 p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
          X *ᵥ s - y‖ ≤ ε := by
  intro a h hz hw hS F y ε hF hε
  obtain ⟨x, h1, h2⟩ := h.exists_le_mul hz hw hS (⟨F, hF⟩, y) hε
  rw [borderSeminorm_apply] at h2
  refine ⟨x.1.1, x.2, isTestField_coe x.1, h1, ?_,
    (le_add_of_nonneg_left (apply_nonneg _ _)).trans h2⟩
  simp only [← borderedMap_fst he A φ hu hu0 hA hφ hR β η X x]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans h2

end SeibergWitten.VortexSurface
