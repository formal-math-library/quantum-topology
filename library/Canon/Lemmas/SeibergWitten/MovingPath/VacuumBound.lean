/-
A bound for the curvature of vacua by the derivatives of the field.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.LargeField.VacuumSize
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurl

/-!
# A bound for the curvature of vacua

The curvature of the vacua of a field is given by the derivatives of the field up to the second
order. Where the field is not small it has a bound that depends on these derivatives only.

## Main result

* `SeibergWitten.MovingPath.exists_norm_le_of_isVacuumData`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- The derivatives of a moving field at one time. -/
theorem derivSize_const_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (k : ℕ) {f : ℝ → Y → V}
    (hf : IsSmoothFunctionFamily f) (s t : ℝ) (y : Y) :
    derivSize e k (fun _ => f t) s y ≤ derivSize e k f t y := by
  induction k generalizing f with
  | zero => exact le_rfl
  | succ k ih =>
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    cases i with
    | none =>
      have h1 := derivSize_clm_le he (0 : V →L[ℝ] V) k hf s y
      have h2 : pathDeriv e none (fun _ => f t) = fun t y => (0 : V →L[ℝ] V) (f t y) :=
        funext fun s => funext fun y => deriv_const s (f t y)
      rw [h2]
      exact h1.trans (by rw [norm_zero, zero_mul]; exact derivSize_nonneg _ _ _ _)
    | some i => exact ih (hf.pathDeriv he (some i))

/-- **The curvature of vacua** is bounded where the field is not small. -/
theorem exists_norm_le_of_isVacuumData [CompactSpace Y] [T2Space Y]
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∃ C, ∀ v : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily v →
      (∀ t y, FrameHodge.codifferential he (fun k y => v t y k) y = 0) →
      ∀ t A σ, IsVacuumData he u (v t) A σ → ∀ y, derivSize e 2 v t y ≤ D →
        c ≤ v t y ⬝ᵥ v t y → ‖A y‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_derivSize_pathCurl_le he 0
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_pathCurl_pathCurl_sub_le (he := he)
  obtain ⟨B, hB, hB'⟩ := exists_norm_le_of_continuous fun i : Fin 3 × Fin 3 × Fin 3 =>
    (contMDiff_structureFunction he i.1 i.2.1 i.2.2).continuous
  obtain ⟨R, hR, hR'⟩ := exists_norm_le_of_isCompact (isCompact_singleton (x := (0 : ℝ)))
    fun k => isSmoothFunctionFamily_leftCurvature (he := fun _ => he) (isFrameFamily_const he) k
  set L := ‖imQCLM‖
  set Q := L * |D| + 3 * B * (L * |D|) + C₀ * |D|
  refine ⟨C₁ * |D| / √c + 18 * Q ^ 2 / c + 2 * R, fun v hv hdiv t A σ hA y hy hvy => ?_⟩
  have hv0 : v t y ≠ 0 := fun h => by simp [h, hc.not_ge] at hvy
  obtain ⟨a, φ, -, -, h2⟩ := exists_isVacuumAt (W := ℝ) (v := fun _ => v t) (w := 0)
    (isFrameFamily_const he) (LargeField.isSmoothFunctionFamily_const hdir) (fun _ => hn)
    (LargeField.isSmoothFunctionFamily_const (hv.contMDiff t)) (fun _ => hdiv t) hv0
  have h3 := h2.self_of_nhds
  have hw : IsSmoothFunctionFamily fun _ : ℝ => v t :=
    LargeField.isSmoothFunctionFamily_const (hv.contMDiff t)
  have hD (k : ℕ) (hk : k ≤ 2) : derivSize e k (fun _ => v t) 0 y ≤ |D| :=
    (derivSize_const_le he k hv 0 t y).trans ((derivSize_mono hk v t y).trans
      (hy.trans (le_abs_self D)))
  have e1 : pathCurl he (fun _ => v t) = fun _ y k => -frameCurl he (fun i y => v t y i) k y := by
    funext s y k
    simp [pathCurl]
  have hP : ‖fun k => frameCurl he (fun i => frameCurl he (fun i y => v t y i) i) k y‖ ≤
      C₁ * |D| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have e2 := h1 _ hw 0 y k
    have e3 : frameDeriv e k (FrameHodge.codifferential he fun i y => v t y i) y = 0 := by
      rw [show (FrameHodge.codifferential he fun i y => v t y i) = fun _ => 0 from
        funext (hdiv t), FrameHodge.frameDeriv_constant]
    have e4 (i j : Fin 3) : frameDeriv e i (fun y => -frameCurl he (fun i y => v t y i) j y) y =
        -frameDeriv e i (frameCurl he (fun i y => v t y i) j) y :=
      congrArg (· (e i y)) (mfderiv_neg (I := 𝓡 3) (f := frameCurl he (fun i y => v t y i) j)
        (x := y))
    have e5 : pathCurl he (fun _ y k => -frameCurl he (fun i y => v t y i) k y) 0 y k =
        frameCurl he (fun i => frameCurl he (fun i y => v t y i) i) k y := by
      simp only [pathCurl, deriv_const, frameCurl.eq_def he (fun i y => -_), e4, mul_neg,
        Finset.sum_neg_distrib]
      rw [frameCurl]
      ring
    rw [e1, e3, sub_zero, e5] at e2
    exact e2.trans (mul_le_mul_of_nonneg_left (hD 2 le_rfl) hC₁)
  have hQ (j : Fin 3) : ‖vectorJet he (v t) j y‖ ≤ Q := by
    have e2 := (h0 _ hw 0 y).1 j
    simp only [e1] at e2
    have e3 : |frameCurl he (fun i y => v t y i) j y| ≤ C₀ * |D| := by
      rw [← abs_neg]
      exact e2.trans (mul_le_mul_of_nonneg_left (hD 1 one_le_two) hC₀)
    have e4 := norm_unitDeriv_le (he := he) (y := y) (fun i j k => hB' (i, j, k) y) j
      fun y => imQ (v t y)
    have e5 := (derivSize_clm_le he imQCLM 1 hw 0 y).trans
      (mul_le_mul_of_nonneg_left (hD 1 one_le_two) (norm_nonneg _))
    have e6 : ‖frameDeriv e j (fun y => imQ (v t y)) y‖ ≤ L * |D| :=
      (derivSize_pathDeriv_le 0 (fun _ y => imQCLM (v t y)) (some j) 0 y).trans e5
    have e7 : ‖imQ (v t y)‖ ≤ L * |D| :=
      (norm_le_derivSize (e := e) 1 (fun _ y => imQCLM (v t y)) 0 y).trans e5
    rw [vectorJet, norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ((norm_sub_le _ _).trans ?_)
    rw [Quaternion.norm_coe]
    exact add_le_add (e4.trans (add_le_add e6 (by gcongr))) e3
  have h4 k := h3.abs_starCurvature_le hdir hn hv0 hP hQ (fun k => hR' k 0 rfl y) k
  rw [hA.starCurvature_eq hv0 h3] at h4
  have h5 : 0 < v t y ⬝ᵥ v t y := hc.trans_le hvy
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ((le_div_iff₀ h5).2 (h4 k)).trans ?_
  rw [add_div, add_div, mul_div_cancel_right₀ _ h5.ne', mul_div_assoc, Real.sqrt_div_self',
    mul_one_div]
  gcongr

end SeibergWitten.MovingPath
