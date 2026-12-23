/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CoefficientElement
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameBounds

/-!
# Interpolating data as a path of frames and gradients

The frames of interpolating data form a bounded path, and their gradients, read in the first
frame, are bounded, Lipschitz in time and in the supremum, and orthogonal with the curvature to
the gauge orbits.  So the estimates for solutions of paths of frames and gradients apply to those
of interpolating data, with constants of the data.

## Main results

* `FarTopology.InstantonClosed.exists_isBoundedGradient`: the bounds of the gradients.
* `FarTopology.InstantonClosed.isMovingSolution_of_flow`: solutions solve the moving equation.
* `FarTopology.InstantonClosed.movingVelocity_eq_of_flow`: their velocity in the moving frame.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

variable (H : Homotopy P π P' π')

/-- The frames of interpolating data form a smooth path. -/
theorem isSmoothFramePath_homotopy : IsSmoothFramePath e H.frame where
  smooth a b := H.smooth_frame a b
  smooth_symm a b := contMDiff_transition_from_frame H a b

variable [CompactSpace M]

/-- **The frames of interpolating data are bounded.** -/
theorem exists_isFramePathBounded_homotopy :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ IsFramePathBounded e H.frame C₀ :=
  exists_isFramePathBounded (isSmoothFramePath_homotopy H) (fun t ht => H.frame_left t ht.le)
    fun t ht => H.frame_right t ht.le

omit [CompactSpace M] in
/-- The extra coefficients are Lipschitz in time for the norm. -/
theorem exists_norm_coeff_sub_le :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s t, P.norm (coeffElement H s - coeffElement H t) ≤ N * |s - t| := by
  obtain ⟨N, hN⟩ := H.coeff_bound 1
  simp only [iteratedDeriv_one] at hN
  have hN0 : 0 ≤ N :=
    le_trans (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)) (hN 0).2
  refine ⟨N, hN0, fun s t => Real.tsum_le_of_sum_le
    (fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)) fun F => ?_⟩
  show ∑ i ∈ F, P.weight i * |H.coeff s i - H.coeff t i| ≤ N * |s - t|
  set ε : ℕ → ℝ := fun i => if H.coeff t i ≤ H.coeff s i then 1 else -1
  have hε : ∀ i, |ε i| = 1 := fun i => by by_cases h : H.coeff t i ≤ H.coeff s i <;> simp [ε, h]
  have hd : ∀ i τ, HasDerivAt (fun r => H.coeff r i) (deriv (H.coeff · i) τ) τ := fun i τ =>
    ((H.smooth_coeff i).differentiable (by simp) τ).hasDerivAt
  have hg : ∀ τ, HasDerivWithinAt (fun r => ∑ i ∈ F, P.weight i * (ε i * H.coeff r i))
      (∑ i ∈ F, P.weight i * (ε i * deriv (H.coeff · i) τ)) univ τ := fun τ =>
    (HasDerivAt.fun_sum fun i _ =>
      ((hd i τ).const_mul (ε i)).const_mul (P.weight i)).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := N) (fun τ _ => hg τ)
    (fun τ _ => ?_) convex_univ (mem_univ t) (mem_univ s)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Finset.sum_sub_distrib] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) ((le_abs_self _).trans h)
    by_cases hi : H.coeff t i ≤ H.coeff s i
    · simp only [ε, if_pos hi, abs_of_nonneg (sub_nonneg.2 hi)]
      ring
    · simp only [ε, if_neg hi, abs_of_neg (sub_neg.2 (lt_of_not_ge hi))]
      ring
  · refine (norm_sum_le _ _).trans (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (((hN τ).1.sum_le_tsum F fun i _ =>
        mul_nonneg (P.weight_pos i).le (abs_nonneg _)).trans (hN τ).2))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hε, one_mul, abs_of_pos (P.weight_pos i)]

omit [CompactSpace M] in
/-- The gradient in the first frame, with the second part moved by the cofactors. -/
theorem baseGradient_eq_cofactor (t : ℝ) (B : Form M) :
    H.baseGradient t B = (1 - Real.smoothTransition t) • P.gradient π B +
      Real.smoothTransition t •
        matForm (cofactorField e' e) (P'.gradient π' (matForm (e.transition e') B)) +
      P.gradient (coeffElement H t) B := by
  have hc : cofactorField e' e =
      fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ := funext fun x => by
    have hu : IsUnit (e.transition e' x).det := (det_transition_pos e e' x).ne'.isUnit
    rw [cofactorField, ← congrFun (inv_transition e e') x, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (by rwa [Matrix.det_transpose])]
  rw [hc]
  rfl

variable [T2Space M]

/-- **The gradients of interpolating data are bounded, Lipschitz and orthogonal to the gauge
orbits with the curvature.** -/
theorem exists_isBoundedGradient :
    ∃ L : ℝ, 0 ≤ L ∧ IsBoundedGradient e H.baseGradient L := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_norm_baseGradient_le H
  obtain ⟨K, hK⟩ := P.exists_norm_gradient_le
  obtain ⟨K', hK'⟩ := P'.exists_norm_gradient_le
  obtain ⟨J, hJ0, hJ⟩ := exists_norm_gradient_sub_le_sup P
  obtain ⟨J', hJ'0, hJ'⟩ := exists_norm_gradient_sub_le_sup P'
  obtain ⟨S, hS0, hS⟩ := exists_isFramePathBounded_homotopy H
  obtain ⟨N, hN⟩ := H.coeff_bound 0
  simp only [iteratedDeriv_zero] at hN
  obtain ⟨N₁, hN₁0, hN₁⟩ := exists_norm_coeff_sub_le H
  have hn : ∀ ρ : P.Element, 0 ≤ P.norm ρ := fun ρ =>
    tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hn' : 0 ≤ P'.norm π' :=
    tsum_nonneg fun i => mul_nonneg (P'.weight_pos i).le (abs_nonneg _)
  have hN0 : 0 ≤ N :=
    le_trans (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)) (hN 0).2
  -- the matrices between the two frames
  have hT : ∀ x a b, |e.transition e' x a b| ≤ S ∧ |cofactorField e' e x a b| ≤ S := by
    intro x a b
    have h := hS.entries 1 x a b
    simp only [pathMatrix, H.frame_right 1 le_rfl] at h
    exact ⟨h.1, h.2.2.2.1⟩
  have hmul : ∀ (T : M → Matrix (Fin 3) (Fin 3) ℝ) (V : Form M) (r : ℝ),
      (∀ y a b, |T y a b| ≤ S) → (∀ a y, ‖V a y‖ ≤ r) → ∀ a y, ‖matForm T V a y‖ ≤ 3 * S * r :=
    fun T V r hT hV a y => ((norm_matForm_le (hT y) V a).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => hV b y) hS0)).trans_eq (by simp; ring)
  set c₁ := |K| * P.norm π
  set c₂ := 3 * S * (|K'| * P'.norm π')
  have hnπ := hn π
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  refine ⟨K₀ + (22 * (c₁ + c₂) + |K| * N₁ + J * P.norm π + 3 * S * (3 * S + 1) * (J' * P'.norm π') +
    J * N), by positivity, ⟨fun t B hB a x => (hK₀ t B hB a x).trans ?_, ?_, ?_⟩⟩
  · exact le_add_of_nonneg_right (by positivity)
  · intro s t B b R hB hb hR hbR a x
    rw [baseGradient_eq_cofactor H s, baseGradient_eq_cofactor H t]
    simp only [Pi.add_apply, Pi.smul_apply]
    set T := e.transition e'
    set W := cofactorField e' e
    set ρ := coeffElement H s
    set σ := coeffElement H t
    set p := Real.smoothTransition s
    set q := Real.smoothTransition t
    have hTB := isConnection_matForm e e' hB
    have hTb := isConnection_matForm e e' hb
    -- in the supremum
    have h1 : ‖P.gradient π (B + b) a x - P.gradient π B a x‖ ≤ J * P.norm π * R :=
      hJ π B b R hB hb hR hbR a x
    have h2 : ‖matForm W (P'.gradient π' (matForm T (B + b))) a x -
        matForm W (P'.gradient π' (matForm T B)) a x‖ ≤
        3 * S * (3 * S + 1) * (J' * P'.norm π') * R := by
      have hbnd : ∀ a y, ‖matForm T b a y‖ ≤ (3 * S + 1) * R := fun a y =>
        (hmul T b R (fun y a b => (hT y a b).1) hbR a y).trans (by nlinarith)
      have hz : matForm W (P'.gradient π' (matForm T (B + b))) a x -
          matForm W (P'.gradient π' (matForm T B)) a x = matForm W
            (P'.gradient π' (matForm T B + matForm T b) - P'.gradient π' (matForm T B)) a x := by
        rw [matForm_add]
        simp [matForm, smul_sub, Finset.sum_sub_distrib]
      rw [hz]
      refine (hmul W _ (J' * P'.norm π' * ((3 * S + 1) * R)) (fun y a b => (hT y a b).2)
        (fun a y => hJ' π' _ _ _ hTB hTb (by positivity) hbnd a y) a x).trans_eq ?_
      ring
    have h3 : ‖P.gradient ρ (B + b) a x - P.gradient ρ B a x‖ ≤ J * N * R :=
      (hJ ρ B b R hB hb hR hbR a x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN s).2 hJ0) hR.le)
    -- in time
    have hpq : |p - q| ≤ 22 * |s - t| := by
      simpa [Real.dist_eq] using Real.smoothTransition.lipschitzWith.dist_le_mul s t
    have h4 : ‖(q - p) • P.gradient π B a x +
        (p - q) • matForm W (P'.gradient π' (matForm T B)) a x‖ ≤
        22 * |s - t| * (c₁ + c₂) := by
      refine (norm_add_le_of_le (r₁ := |p - q| * c₁) (r₂ := |p - q| * c₂) ?_ ?_).trans
        (le_of_eq_of_le (mul_add _ _ _).symm
          (mul_le_mul_of_nonneg_right hpq (by positivity)))
      · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left ((hK π B hB a x).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K) (hn π))) (abs_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hmul W _ _ (fun y a b => (hT y a b).2)
          (fun a y => (hK' π' _ hTB a y).trans
            (mul_le_mul_of_nonneg_right (le_abs_self K') hn')) a x) (abs_nonneg _)
    have h5 : ‖P.gradient ρ B a x - P.gradient σ B a x‖ ≤ |K| * (N₁ * |s - t|) := by
      have he : P.gradient ρ B a x - P.gradient σ B a x = P.gradient (ρ - σ) B a x :=
        (((P.summable_gradient ρ hB a x).tsum_sub (P.summable_gradient σ hB a x)).symm.trans
          (tsum_congr fun i => (sub_smul _ _ _).symm))
      rw [he]
      exact (hK _ B hB a x).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (hn _)).trans
        (mul_le_mul_of_nonneg_left (hN₁ s t) (abs_nonneg K)))
    -- the sum
    have hp := Real.smoothTransition.nonneg s
    have hp' := Real.smoothTransition.le_one s
    set g₁ := P.gradient π (B + b) a x
    set g₀ := P.gradient π B a x
    set k₁ := matForm W (P'.gradient π' (matForm T (B + b))) a x
    set k₀ := matForm W (P'.gradient π' (matForm T B)) a x
    rw [show (1 - p) • g₁ + p • k₁ + P.gradient ρ (B + b) a x -
        ((1 - q) • g₀ + q • k₀ + P.gradient σ B a x) =
      ((1 - p) • (g₁ - g₀) + p • (k₁ - k₀) + (P.gradient ρ (B + b) a x - P.gradient ρ B a x)) +
        (((q - p) • g₀ + (p - q) • k₀) + (P.gradient ρ B a x - P.gradient σ B a x)) by module]
    refine (norm_add_le_of_le (norm_add₃_le.trans (add_le_add (add_le_add
      (b := J * P.norm π * R) (d := 3 * S * (3 * S + 1) * (J' * P'.norm π') * R) ?_ ?_) h3))
      (norm_add_le_of_le h4 h5)).trans ?_
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hp')]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h1
    · rw [norm_smul, Real.norm_of_nonneg hp]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp').trans h2
    have hst := abs_nonneg (s - t)
    have hA : 0 ≤ J * P.norm π + 3 * S * (3 * S + 1) * (J' * P'.norm π') + J * N := by
      positivity
    have hB' : 0 ≤ 22 * (c₁ + c₂) + |K| * N₁ := by positivity
    nlinarith [mul_nonneg hA hst, mul_nonneg hB' hR.le, mul_nonneg hK₀0 hst,
      mul_nonneg hK₀0 hR.le]
  · intro t B hB
    rw [baseGradient_eq_cofactor H t]
    have hTB := isConnection_matForm e e' hB
    have h' := (isGaugeOrthogonal_gradient P' π' hTB).matForm_cofactor e' e
    rw [matForm_transition_symm] at h'
    have hc : ∀ ρ : P.Element, ∀ a, Continuous (P.gradient ρ B a) := fun ρ a =>
      (P.isConnection_gradient ρ hB a).1.continuous
    have hc' : ∀ a, Continuous
        (matForm (cofactorField e' e) (P'.gradient π' (matForm (e.transition e') B)) a) :=
      fun a =>
        (isConnection_matForm_cofactor e' e (P'.isConnection_gradient π' hTB) a).1.continuous
    have hΦ : ∀ a, Continuous (starCurvature e B a) := fun a =>
      (isConnection_starCurvature hB a).1.continuous
    have h12 := (isGaugeOrthogonal_starCurvature P hB).add_smul hB
      (isGaugeOrthogonal_gradient P π hB) hΦ (hc π) (1 - Real.smoothTransition t)
    have c12 := fun a => (hΦ a).add ((hc π a).const_smul (1 - Real.smoothTransition t))
    have h123 := h12.add_smul hB h' c12 hc' (Real.smoothTransition t)
    have c123 := fun a => (c12 a).add ((hc' a).const_smul (Real.smoothTransition t))
    have h := h123.add_smul hB (isGaugeOrthogonal_gradient P (coeffElement H t) hB) c123
      (hc _) (1 : ℝ)
    simpa only [one_smul, add_assoc] using h

omit [T2Space M] [CompactSpace M] in
/-- **A solution of interpolating data solves the moving equation** at its times. -/
theorem isMovingSolution_of_flow {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {S : Set ℝ} (hflow : ∀ t ∈ S, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t)) :
    IsMovingSolutionOn e H.frame H.baseGradient A S where
  conn := hA'
  smooth := hA
  flow t ht := matForm_formVelocity_components H hA hA' (hflow t ht)

omit [T2Space M] [CompactSpace M] in
/-- **The velocity of a solution in the moving frame.** -/
theorem movingVelocity_eq_of_flow {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {t : ℝ} (hflow : formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t)) :
    movingVelocity e H.frame A t = formVelocity A t - matForm (H.frameVelocity t) (A t) := by
  have hΦ := starCurvature_matForm_transition e (H.frame t)
    (isConnection_fixedComponents (e := e) (F := H.frame) hA' t)
  rw [fixedComponents_symm] at hΦ
  rw [(isMovingSolution_of_flow H hA hA' (S := {t}) fun _ hs => hs ▸ hflow).flow t rfl, hflow,
    add_assoc, add_sub_cancel_left,
    hΦ, Homotopy.gradient, show (fun x => (H.matrix t x)⁻¹) = (H.frame t).transition e from
      inv_transition e (H.frame t), matForm_add]
  rfl

end FarTopology.InstantonClosed
