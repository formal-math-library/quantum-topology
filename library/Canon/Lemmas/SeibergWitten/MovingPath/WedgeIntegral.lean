/-
The integral of the product of two two-forms in holomorphic coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.WedgePairing
import Canon.Lemmas.EmbeddedContact.WeightedCurve.InverseBox
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SliceVolume
import Canon.Lemmas.SeibergWitten.MovingPath.FormValue

/-!
# Products of two-forms in coordinates

The product of two two-forms on the product of the line with a three-manifold is a density. In
coordinates that are holomorphic for left multiplication by a field it is the product of the forms
in these coordinates.

## Main results

* `SeibergWitten.MovingPath.PathForm.apply_ofForm`: the values of a form given by its components.
* `SeibergWitten.MovingPath.PathForm.integral_wedge_eq`: the integral of the product.
-/

open Complex EmbeddedContact Manifold MeasureTheory Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath.PathForm

/-- The columns of the matrix of a complex linear map are positively oriented. -/
private theorem det_nonneg {M : Matrix (Fin 4) (Fin 4) ℝ} {w : Fin 3 → ℝ}
    (h₁ : M 0 1 = -(w ⬝ᵥ fun k => M k.succ 0))
    (h₁' : (fun k => M (Fin.succ k) 1) = M 0 0 • w + w ⨯₃ fun k => M k.succ 0)
    (h₃ : M 0 3 = -(w ⬝ᵥ fun k => M k.succ 2))
    (h₃' : (fun k => M (Fin.succ k) 3) = M 0 2 • w + w ⨯₃ fun k => M k.succ 2) : 0 ≤ M.det := by
  have a0 := congrFun h₁' 0
  have a1 := congrFun h₁' 1
  have a2 := congrFun h₁' 2
  have b0 := congrFun h₃' 0
  have b1 := congrFun h₃' 1
  have b2 := congrFun h₃' 2
  simp [cross_apply, dotProduct, Fin.sum_univ_three] at h₁ h₃ a0 a1 a2 b0 b1 b2
  have hd : M.det = (∑ k, w k ^ 2) * ((∑ i, M i 0 ^ 2) * (∑ i, M i 2 ^ 2) -
      (∑ i, M i 0 * M i 2) ^ 2) - (∑ i, M i 1 * M i 2) ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, h₁, h₃, a0, a1, a2, b0, b1, b2]
    ring
  have h0 : ∑ i, M i 0 * M i 1 = 0 := by
    simp [Fin.sum_univ_succ, h₁, a0, a1, a2]
    ring
  have h1 : ∑ i, M i 1 ^ 2 = (∑ k, w k ^ 2) * ∑ i, M i 0 ^ 2 := by
    simp [Fin.sum_univ_succ, h₁, a0, a1, a2]
    ring
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ k, w k ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, M i 0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i, M i 0 * M i 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, M i 1 * M i 2 := ⟨_, rfl⟩
  rw [← hW, ← hA, ← hP, ← hQ] at hd
  rw [← hW, ← hA] at h1
  have h2 : W * A * M.det = ∑ i, (W * A * M i 2 - W * P * M i 0 - Q * M i 1) ^ 2 := by
    rw [hd]
    simp only [Fin.sum_univ_four] at hA hP hQ h0 h1 ⊢
    linear_combination W ^ 2 * P ^ 2 * hA - Q ^ 2 * h1 - 2 * W ^ 2 * A * P * hP -
      2 * W * A * Q * hQ - 2 * W * P * Q * h0
  have hz {x : Fin 4 → ℝ} (h : ∑ i, x i ^ 2 = 0) (i : Fin 4) : x i = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).1 h i (Finset.mem_univ i))
  have hWA : 0 ≤ W * A := h1 ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hWA.eq_or_lt with h3 | h3
  · have h4 : Q = 0 := by simp [hQ, hz (h1.trans h3.symm)]
    rcases mul_eq_zero.1 h3.symm with h5 | h5
    · rw [hd, h4, h5]
      simp
    · have h6 : P = 0 := by simp [hP, hz (hA.symm.trans h5)]
      rw [hd, h4, h5, h6]
      simp
  · exact nonneg_of_mul_nonneg_right (h2 ▸ Finset.sum_nonneg fun i _ => sq_nonneg _) h3

/-- The value of a two-form on the columns of a matrix. -/
private def value (η ζ : Fin 3 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : ℝ :=
  M 0 i * (η ⬝ᵥ fun k => M k.succ j) - M 0 j * (η ⬝ᵥ fun k => M k.succ i) +
    ζ ⬝ᵥ ((fun k => M k.succ i) ⨯₃ fun k => M k.succ j)

private theorem sum_value_mul_value (η ζ η' ζ' : Fin 3 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    value η ζ M 0 1 * value η' ζ' M 2 3 - value η ζ M 0 2 * value η' ζ' M 1 3 +
      value η ζ M 0 3 * value η' ζ' M 1 2 + value η ζ M 1 2 * value η' ζ' M 0 3 -
        value η ζ M 1 3 * value η' ζ' M 0 2 + value η ζ M 2 3 * value η' ζ' M 0 1 =
      M.det * (η ⬝ᵥ ζ' + ζ ⬝ᵥ η') := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, value, cross_apply, dotProduct, Fin.succAbove]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}

/-- The value of a two-form that is given by its components. -/
theorem apply_ofForm (τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) (p : ℝ × Y)
    (u v : ℝ × EuclideanSpace ℝ (Fin 3)) : (ofForm e τ).apply he p u v = τ p ![u, v] := by
  obtain ⟨B, hB⟩ := exists_pairing (E := ℝ × EuclideanSpace ℝ (Fin 3))
  set c : ℝ × EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun w =>
    (he.toBasisAt (mem_univ p.2)).equivFun w.2
  have h1 (w : ℝ × EuclideanSpace ℝ (Fin 3)) : w = w.1 • (1, 0) +
      ∑ k, c w k • ((0, e k p.2) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
    have h2 := (he.toBasisAt (mem_univ p.2)).sum_equivFun w.2
    simp only [IsLocalFrameOn.toBasisAt_coe] at h2
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    rw [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, zero_add]
    exact h2.symm
  have h2 (u v : ℝ × EuclideanSpace ℝ (Fin 3)) : B (τ p) u v = -B (τ p) v u := by
    rw [hB, hB, form_swap]
  have h3 (w : ℝ × EuclideanSpace ℝ (Fin 3)) : B (τ p) (1, 0)
      (∑ k, c w k • ((0, e k p.2) : ℝ × EuclideanSpace ℝ (Fin 3))) =
        (ofForm e τ).1 p.1 p.2 ⬝ᵥ c w := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, hB, smul_eq_mul, mul_comm]
      rfl
  have h4 : B (τ p) (∑ k, c u k • ((0, e k p.2) : ℝ × EuclideanSpace ℝ (Fin 3)))
      (∑ k, c v k • ((0, e k p.2) : ℝ × EuclideanSpace ℝ (Fin 3))) =
        (ofForm e τ).2 p.1 p.2 ⬝ᵥ (c u ⨯₃ c v) := by
    rw [hB, twoForm_sum_smul]
    rfl
  have h5 : B (τ p) (1, 0) (1, 0) = 0 := by linarith [h2 (1, 0) (1, 0)]
  have h6 : B (τ p) u v = B (τ p) (u.1 • (1, 0) + ∑ k, c u k •
      ((0, e k p.2) : ℝ × EuclideanSpace ℝ (Fin 3))) (v.1 • (1, 0) + ∑ k, c v k •
        ((0, e k p.2) : ℝ × EuclideanSpace ℝ (Fin 3))) := by rw [← h1, ← h1]
  rw [← hB, h6]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h3, h4, h5,
    h2 (∑ k, c u k • _) (1, 0)]
  change u.1 * ((ofForm e τ).1 p.1 p.2 ⬝ᵥ c v) - v.1 * ((ofForm e τ).1 p.1 p.2 ⬝ᵥ c u) +
    (ofForm e τ).2 p.1 p.2 ⬝ᵥ (c u ⨯₃ c v) = _
  ring

/-- The product of two two-forms in coordinates. -/
theorem wedgePairing_apply (θ τ : PathForm Y) :
    wedgePairing (fun u v => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v))
      (fun u v => τ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v)) =
        (boxMatrix he Φ p).det * θ.wedge τ (Φ p).1 (Φ p).2 := by
  have h1 : boxBasis 0 = (1, 0) ∧ boxBasis 1 = (I, 0) ∧ boxBasis 2 = (0, 1) ∧
      boxBasis 3 = (0, I) := by simp [coe_boxBasis]
  rw [wedgePairing, ← h1.1, ← h1.2.1, ← h1.2.2.1, ← h1.2.2.2]
  exact sum_value_mul_value _ _ _ _ (boxMatrix he Φ p)

private theorem det_boxMatrix_nonneg {w : Y → Fin 3 → ℝ}
    (h : ∀ u, boxDeriv Φ p (I • u) = leftMul he w (Φ p).2 (boxDeriv Φ p u)) :
    0 ≤ (boxMatrix he Φ p).det := by
  have h1 (u : ℂ × ℂ) : boxForms he Φ p 0 (I • u) = -(w (Φ p).2 ⬝ᵥ fun k =>
      boxForms he Φ p (Fin.succ k) u) := congrArg Prod.fst (h u)
  have h2 (u : ℂ × ℂ) : (fun k => boxForms he Φ p (Fin.succ k) (I • u)) =
      boxForms he Φ p 0 u • w (Φ p).2 + w (Φ p).2 ⨯₃ fun k => boxForms he Φ p (Fin.succ k) u :=
    (congrArg (fun x : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (he.toBasisAt (mem_univ (Φ p).2)).equivFun x.2) (h u)).trans
        (LinearEquiv.apply_symm_apply _ _)
  have h3 : boxBasis 1 = I • boxBasis 0 ∧ boxBasis 3 = I • boxBasis 2 := by simp [coe_boxBasis]
  refine det_nonneg (w := w (Φ p).2) ?_ ?_ ?_ ?_
  · exact (congrArg (boxForms he Φ p 0) h3.1).trans (h1 _)
  · exact (congrArg (fun u k => boxForms he Φ p (Fin.succ k) u) h3.1).trans (h2 _)
  · exact (congrArg (boxForms he Φ p 0) h3.2).trans (h1 _)
  · exact (congrArg (fun u k => boxForms he Φ p (Fin.succ k) u) h3.2).trans (h2 _)

/-- The values of a smooth two-form in coordinates are continuous. -/
theorem continuousOn_apply {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) {θ : PathForm Y} (hθ : θ.IsTest)
    (u v : ℂ × ℂ) :
    ContinuousOn (fun p => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v)) V := by
  have h1 (i : Fin 4) (u : ℂ × ℂ) : ContinuousOn (fun p => boxForms he Φ p i u) V :=
    Fin.cases ((contDiffOn_boxComponent he hV hΦ none).continuousOn.clm_apply continuousOn_const)
      (fun k => (contDiffOn_boxComponent he hV hΦ (some k)).continuousOn.clm_apply
        continuousOn_const) i
  have h2 (k : Fin 3) : ContinuousOn (fun p => θ.1 (Φ p).1 (Φ p).2 k) V :=
    ((continuous_apply k).comp hθ.smooth_fst.continuous).comp_continuousOn hΦ.continuousOn
  have h3 (k : Fin 3) : ContinuousOn (fun p => θ.2 (Φ p).1 (Φ p).2 k) V :=
    ((continuous_apply k).comp hθ.smooth_snd.continuous).comp_continuousOn hΦ.continuousOn
  have h4 (p : ℂ × ℂ) : θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v) =
      boxForms he Φ p 0 u * (θ.1 (Φ p).1 (Φ p).2 ⬝ᵥ fun k => boxForms he Φ p (Fin.succ k) v) -
        boxForms he Φ p 0 v * (θ.1 (Φ p).1 (Φ p).2 ⬝ᵥ fun k => boxForms he Φ p (Fin.succ k) u) +
          θ.2 (Φ p).1 (Φ p).2 ⬝ᵥ ((fun k => boxForms he Φ p (Fin.succ k) u) ⨯₃
            fun k => boxForms he Φ p (Fin.succ k) v) := rfl
  simp only [h4, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

variable {w : Y → Fin 3 → ℝ} {V : Set (ℂ × ℂ)} {θ : PathForm Y}
  {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}

private theorem abs_det_smul_wedge
    (hΦ : IsBox (leftMul he w) V Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (hp : p ∈ V) :
    |(boxMatrix he Φ p).det| • θ.wedge (.ofForm e τ) (Φ p).1 (Φ p).2 = wedgePairing
      (fun u v => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v))
      fun u v => boxForm Φ τ p ![u, v] := by
  rw [abs_of_nonneg (det_boxMatrix_nonneg he (hΦ.boxDeriv_apply p hp)), smul_eq_mul,
    ← wedgePairing_apply]
  simp only [apply_ofForm, boxForm, comp_apply_pair]

/-- The product of two two-forms is continuous if one of them is continuous in coordinates round
the support of the other. -/
theorem continuous_wedge (hV : IsOpen V)
    (hΦ : IsBox (leftMul he w) V Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (hθ : θ.IsTest)
    (hs : θ.closedSupport ⊆ Φ '' V) (hτ : ContinuousOn (boxForm Φ τ) V) :
    Continuous fun p : ℝ × Y => θ.wedge (.ofForm e τ) p.1 p.2 := by
  have h1 (u v : ℂ × ℂ) : ContinuousOn (fun p => boxForm Φ τ p ![u, v]) V :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v]).continuous.comp_continuousOn hτ
  have h2 := continuousOn_apply he hV hΦ.contMDiffOn hθ
  have h3 (p : ℂ × ℂ) (hp : p ∈ V) : |(boxMatrix he Φ p).det| ≠ 0 :=
    abs_ne_zero.2 (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p hp)).ne_zero
  have h4 : ContinuousOn (fun p => wedgePairing
      (fun u v => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v))
      (fun u v => boxForm Φ τ p ![u, v]) / |(boxMatrix he Φ p).det|) V := by
    refine ContinuousOn.div ?_ (continuousOn_det_boxMatrix he hV hΦ.contMDiffOn).abs h3
    unfold wedgePairing
    fun_prop
  refine ContinuousOn.continuous_of_tsupport_subset ?_ (hΦ.chart hV).open_source
    ((closure_minimal (fun x (hx : θ.wedge _ _ _ ≠ 0) => by_contra fun h => hx (wedge_eq_zero _ h))
      (isClosed_tsupport _)).trans hs)
  refine (h4.comp (hΦ.chart hV).continuousOn fun x hx => (hΦ.chart hV).map_source hx).congr ?_
  rintro _ ⟨p, hp, rfl⟩
  have h5 : hΦ.chart hV (Φ p) = p := (hΦ.chart hV).right_inv hp
  rw [Function.comp_apply, h5, ← abs_det_smul_wedge he hΦ hp, smul_eq_mul,
    mul_div_cancel_left₀ _ (h3 p hp)]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The product of two two-forms is integrable. -/
theorem integrable_wedge (hV : IsOpen V)
    (hΦ : IsBox (leftMul he w) V Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (hθ : θ.IsTest)
    (hs : θ.closedSupport ⊆ Φ '' V) (hτ : ContinuousOn (boxForm Φ τ) V) :
    Integrable (fun p : ℝ × Y => θ.wedge (.ofForm e τ) p.1 p.2) (volume.prod (frameVolume e)) := by
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  exact (continuous_wedge he hV hΦ hθ hs hτ).integrable_of_hasCompactSupport
    (.intro hθ.isCompact_closedSupport fun x hx => wedge_eq_zero _ hx)

/-- **The integral of the product of two two-forms** in holomorphic coordinates. -/
theorem integral_wedge_eq (hV : IsOpen V)
    (hΦ : IsBox (leftMul he w) V Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (hθ : θ.IsTest)
    (hs : θ.closedSupport ⊆ Φ '' V) (hτ : ContinuousOn (boxForm Φ τ) V) :
    ∫ p : ℝ × Y, θ.wedge (.ofForm e τ) p.1 p.2 ∂(volume.prod (frameVolume e)) =
      ∫ p in V, wedgePairing
        (fun u v => θ.apply he (Φ p) (boxDeriv Φ p u) (boxDeriv Φ p v))
        fun u v => boxForm Φ τ p ![u, v] := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      wedge_eq_zero (.ofForm e τ) fun h => hx (hs h),
    setIntegral_image_eq he hV hΦ.contMDiffOn hV.measurableSet subset_rfl hΦ.injOn
      hΦ.injective_boxDeriv (integrable_wedge he hV hΦ hθ hs hτ).aestronglyMeasurable.restrict]
  exact setIntegral_congr_fun hV.measurableSet fun p hp => abs_det_smul_wedge he hΦ hp

end SeibergWitten.MovingPath.PathForm
