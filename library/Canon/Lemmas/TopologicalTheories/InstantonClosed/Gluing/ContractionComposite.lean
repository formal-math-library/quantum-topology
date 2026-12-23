/-
The start of a contraction is the composite of interpolating data and reversed data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionTails
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation

/-!
# The start of a contraction

At the parameter `0` the contraction is the composite: up to the time `0` the first data
translated back by `T`, from then on the reversed data translated forward by `T`.  For `1 ≤ T` the
two meet in the middle choice, so the equation and its linearisation are those of the one and of
the other on the two closed half lines, and a path solves the start exactly when it solves both.

## Main results

* `FarTopology.InstantonClosed.operatorAt_of_one_le`, `..._of_nonpos`: the operators of
  interpolating data at their ends are the Hessians.
* `FarTopology.InstantonClosed.pathOperatorAt_contraction_zero_of_nonpos`, `..._of_nonneg`: the
  operators of the start on the two half lines.
* `FarTopology.InstantonClosed.pathLinearization_contraction_zero_of_nonpos`, `..._of_nonneg`: its
  linearisation, translated.
* `FarTopology.InstantonClosed.isPathSolution_contraction_zero_iff`: its solutions.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

section Ends

variable (H : Homotopy P π P' π')

/-- A smooth function of one variable that is constant on a closed half line has derivative zero
there. -/
theorem deriv_eq_zero_of_eqOn_const {f : ℝ → ℝ} {S : Set ℝ} {t b : ℝ}
    (hS : UniqueDiffWithinAt ℝ S t) (hf : DifferentiableAt ℝ f t) (ht : t ∈ S)
    (h : ∀ s ∈ S, f s = b) : deriv f t = 0 := by
  rw [← hf.derivWithin hS, derivWithin_congr (f := fun _ => b) h (h t ht)]
  simp

/-- The components do not move outside the open interval of interpolation. -/
theorem frameVelocity_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    H.frameVelocity t = fun _ => 0 := by
  funext x
  have hd : ∀ a b, DifferentiableAt ℝ (fun s => H.matrix s x a b) t := fun a b =>
    (((H.smooth_frame a b).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
      (by simp)).differentiableAt
  have h : (Matrix.of fun a b => deriv (fun s => H.matrix s x a b) t) =
      (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b
    rw [Matrix.of_apply, Matrix.zero_apply]
    rcases not_and_or.1 ht with h | h
    · exact deriv_eq_zero_of_eqOn_const (uniqueDiffOn_Iic 0 t (not_lt.1 h)) (hd a b) (not_lt.1 h)
        fun s hs => by rw [Homotopy.matrix, H.frame_left s hs]
    · exact deriv_eq_zero_of_eqOn_const (uniqueDiffOn_Ici 1 t (not_lt.1 h)) (hd a b) (not_lt.1 h)
        fun s hs => by rw [Homotopy.matrix, H.frame_right s hs]
  rw [Homotopy.frameVelocity, h, zero_mul]

/-- The extra coefficients vanish outside the open interval of interpolation. -/
theorem coeff_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : H.coeff t = 0 := by
  funext i
  have hc : Continuous fun s => H.coeff s i := (H.smooth_coeff i).continuous
  have h0 : ∀ S : Set ℝ, Disjoint S (Icc (0 : ℝ) 1) → t ∈ closure S → H.coeff t i = 0 :=
    fun S hS htS => (isClosed_eq hc continuous_const).closure_subset_iff.2
      (fun s hs => congrFun (H.coeff_support s (disjoint_left.1 hS hs)) i) htS
  rcases not_and_or.1 ht with h | h
  · exact h0 (Iio 0) (disjoint_left.2 fun s hs h' => (hs : s < 0).not_ge h'.1)
      (by rw [closure_Iio]; exact not_lt.1 h)
  · exact h0 (Ioi 1) (disjoint_left.2 fun s hs h' => (hs : 1 < s).not_ge h'.2)
      (by rw [closure_Ioi]; exact not_lt.1 h)

/-- From the time `1` on the gradient is that of the second perturbation, in its frame. -/
theorem gradient_of_one_le {t : ℝ} (ht : 1 ≤ t) : H.gradient t = P'.gradient π' := by
  funext A
  have h := flowField_of_one_lt H (one_lt_two (α := ℝ)) A
  rw [frameVelocity_eq_zero_of_notMem_Ioo H fun h => one_lt_two.not_gt h.2, matForm_zero,
    zero_add, H.frame_right 2 one_le_two, vectorField, add_right_inj] at h
  rw [← h]
  simp only [Homotopy.gradient, Homotopy.matrix, Homotopy.baseGradient, H.frame_right t ht,
    H.frame_right 2 one_le_two, Real.smoothTransition.one_of_one_le ht,
    Real.smoothTransition.one_of_one_le (one_le_two (α := ℝ)),
    coeff_eq_zero_of_notMem_Ioo H (t := t) fun h => ht.not_gt h.2,
    coeff_eq_zero_of_notMem_Ioo H (t := 2) fun h => one_lt_two.not_gt h.2]

/-- Up to the time `0` the gradient is that of the first perturbation. -/
theorem gradient_of_nonpos {t : ℝ} (ht : t ≤ 0) : H.gradient t = P.gradient π := by
  funext A a x
  simp [Homotopy.gradient, Homotopy.matrix, Homotopy.baseGradient, H.frame_left t ht,
    transition_self_eq_one, matForm_one, Real.smoothTransition.zero_of_nonpos ht,
    coeff_eq_zero_of_notMem_Ioo H (t := t) fun h => ht.not_gt h.1]

/-- **From the time `1` on the operator is the Hessian of the second perturbation.** -/
theorem operatorAt_of_one_le {t : ℝ} (ht : 1 ≤ t) (A : Form M) (u : Pair M) :
    H.operatorAt t A u = hessian P' π' A u := by
  simp only [Homotopy.operatorAt, hessian, H.frame_right t ht, gradient_of_one_le H ht,
    frameVelocity_eq_zero_of_notMem_Ioo H fun h : t ∈ Ioo (0 : ℝ) 1 => ht.not_gt h.2, matForm_zero,
    Matrix.trace_zero, zero_smul, add_zero]
  rfl

/-- **Up to the time `0` the operator is the Hessian of the first perturbation.** -/
theorem operatorAt_of_nonpos {t : ℝ} (ht : t ≤ 0) (A : Form M) (u : Pair M) :
    H.operatorAt t A u = hessian P π A u := by
  simp only [Homotopy.operatorAt, hessian, H.frame_left t ht, gradient_of_nonpos H ht,
    frameVelocity_eq_zero_of_notMem_Ioo H fun h : t ∈ Ioo (0 : ℝ) 1 => ht.not_gt h.1, matForm_zero,
    Matrix.trace_zero, zero_smul, add_zero]
  rfl

end Ends

variable (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o}

/-- Before the time `0` the operator of the start is that of the first data, translated. -/
theorem pathOperatorAt_contraction_zero_of_neg (hF : ∀ t ≤ 0, F 0 t = H.frame (t + T))
    (hc : c 0 = 0) {t : ℝ} (ht : t < 0) (A : Form M) (u : Pair M) :
    pathOperatorAt e (F 0) (contractionGradient H K T c 0) t A u = H.operatorAt (t + T) A u := by
  simp only [pathOperatorAt, Homotopy.operatorAt, hF t ht.le,
    pathVelocity_translate H ((eventually_lt_nhds ht).mono fun s hs => hF s hs.le),
    pathGradient_contraction_zero_of_nonpos H K hF hc ht.le]

/-- After the time `0` the operator of the start is that of the reversed data, translated. -/
theorem pathOperatorAt_contraction_zero_of_pos (hF : ∀ t, 0 ≤ t → F 0 t = K.frame (t - T))
    (hc : c 0 = 0) {t : ℝ} (ht : 0 < t) (A : Form M) (u : Pair M) :
    pathOperatorAt e (F 0) (contractionGradient H K T c 0) t A u = K.operatorAt (t - T) A u := by
  simp only [pathOperatorAt, Homotopy.operatorAt, hF t ht.le,
    pathVelocity_translate_reversed K ((eventually_gt_nhds ht).mono fun s hs => hF s hs.le),
    pathGradient_contraction_zero_of_pos H K hF hc ht]

variable (hT : 1 ≤ T) (hFl : ∀ t ≤ 0, F 0 t = H.frame (t + T))
  (hFr : ∀ t, 0 ≤ t → F 0 t = K.frame (t - T)) (hc : c 0 = 0)

include hT hFl hFr in
/-- Near a time up to `0` the frames of the start are those of the first data, translated. -/
theorem eventually_frame_eq_translate {t : ℝ} (ht : t ≤ 0) :
    ∀ᶠ s in 𝓝 t, F 0 s = H.frame (s + T) :=
  (eventually_lt_nhds (show t < T by linarith)).mono fun s hs => (le_total s 0).elim (hFl s)
    fun h => by rw [hFr s h, K.frame_left _ (by linarith), H.frame_right _ (by linarith)]

include hT hFl hFr hc in
/-- **Up to the time `0` the operator of the start is that of the first data**, translated. -/
theorem pathOperatorAt_contraction_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) (A : Form M) (u : Pair M) :
    pathOperatorAt e (F 0) (contractionGradient H K T c 0) t A u = H.operatorAt (t + T) A u := by
  simp only [pathOperatorAt, Homotopy.operatorAt, hFl t ht,
    pathVelocity_translate H (eventually_frame_eq_translate H K hT hFl hFr ht),
    pathGradient_contraction_zero_of_nonpos H K hFl hc ht]

include hT hFl hFr hc in
/-- At the time `0` the operator of the start is the Hessian of the middle perturbation, in the
common frame. -/
theorem pathOperatorAt_contraction_zero_at_zero (A : Form M) (u : Pair M) :
    pathOperatorAt e (F 0) (contractionGradient H K T c 0) 0 A u = hessian P' π' A u := by
  rw [pathOperatorAt_contraction_zero_of_nonpos H K hT hFl hFr hc le_rfl, zero_add,
    operatorAt_of_one_le H hT]

include hT hFl hFr hc in
/-- **From the time `0` on the operator of the start is that of the reversed data**, translated. -/
theorem pathOperatorAt_contraction_zero_of_nonneg {t : ℝ} (ht : 0 ≤ t) (A : Form M) (u : Pair M) :
    pathOperatorAt e (F 0) (contractionGradient H K T c 0) t A u = K.operatorAt (t - T) A u := by
  rcases ht.eq_or_lt with rfl | h
  · rw [pathOperatorAt_contraction_zero_at_zero H K hT hFl hFr hc, zero_sub,
      operatorAt_of_nonpos K (by linarith : -T ≤ 0)]
  · exact pathOperatorAt_contraction_zero_of_pos H K hFr hc h A u

include hT hFl hFr hc in
/-- **Up to the time `0` the field of the start is that of the first data**, translated. -/
theorem pathField_contraction_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) (A : Form M) :
    pathField e (F 0) (contractionGradient H K T c 0) t A =
      matForm (H.frameVelocity (t + T)) A + starCurvature (H.frame (t + T)) A +
        H.gradient (t + T) A := by
  rw [pathField, pathVelocity_translate H (eventually_frame_eq_translate H K hT hFl hFr ht),
    pathGradient_contraction_zero_of_nonpos H K hFl hc ht, hFl t ht]

include hT hFl hFr hc in
/-- **From the time `0` on the field of the start is that of the reversed data**, translated. -/
theorem pathField_contraction_zero_of_nonneg {t : ℝ} (ht : 0 ≤ t) (A : Form M) :
    pathField e (F 0) (contractionGradient H K T c 0) t A =
      matForm (K.frameVelocity (t - T)) A + starCurvature (K.frame (t - T)) A +
        K.gradient (t - T) A := by
  rcases ht.eq_or_lt with rfl | h
  · rw [pathField_contraction_zero_of_nonpos H K hT hFl hFr hc le_rfl, zero_add, zero_sub,
      H.frame_right T hT, K.frame_left _ (by linarith : -T ≤ 0), gradient_of_one_le H hT,
      gradient_of_nonpos K (by linarith : -T ≤ 0),
      frameVelocity_eq_zero_of_notMem_Ioo H fun h => hT.not_gt h.2,
      frameVelocity_eq_zero_of_notMem_Ioo K fun h => by linarith [h.1]]
  · exact pathField_contraction_zero_of_pos H K hFr hc h A

include hT hFl hFr hc in
/-- **Up to the time `0` the linearisation at the start is that of the first data** along the
translated path. -/
theorem pathLinearization_contraction_zero_of_nonpos (A : ℝ → Form M) (u : PairPath M) {t : ℝ}
    (ht : t ≤ 0) :
    pathLinearization e (F 0) (contractionGradient H K T c 0) A u t =
      H.linearizedOperator (fun s => A (s - T)) (fun s => u (s - T)) (t + T) := by
  have hd : timeDeriv (fun s => u (s - T)) (t + T) = timeDeriv u t := by
    simpa [sub_eq_add_neg] using congrFun (iterate_timeDeriv_translate (-T) u 1) (t + T)
  rw [pathLinearization, Homotopy.linearizedOperator, hd, add_sub_cancel_right,
    pathOperatorAt_contraction_zero_of_nonpos H K hT hFl hFr hc ht]

include hT hFl hFr hc in
/-- **From the time `0` on the linearisation at the start is that of the reversed data** along the
translated path. -/
theorem pathLinearization_contraction_zero_of_nonneg (A : ℝ → Form M) (u : PairPath M) {t : ℝ}
    (ht : 0 ≤ t) :
    pathLinearization e (F 0) (contractionGradient H K T c 0) A u t =
      K.linearizedOperator (fun s => A (s + T)) (fun s => u (s + T)) (t - T) := by
  have hd : timeDeriv (fun s => u (s + T)) (t - T) = timeDeriv u t := by
    simpa using congrFun (iterate_timeDeriv_translate T u 1) (t - T)
  rw [pathLinearization, Homotopy.linearizedOperator, hd, sub_add_cancel,
    pathOperatorAt_contraction_zero_of_nonneg H K hT hFl hFr hc ht]

include hT hFl hFr hc in
/-- **The solutions at the start are the paths that solve the first data up to the time `0` and
the reversed data from it on**, translated, with the exponential ends. -/
theorem isPathSolution_contraction_zero_iff (α γ : Form M) (A : ℝ → Form M) :
    IsPathSolution e (F 0) (contractionGradient H K T c 0) α γ A ↔
      (∀ t, IsConnection (A t)) ∧
      (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) ∧
      (∀ t ≤ 0, ∀ a x, deriv (fun s => A s a x) t =
        (matForm (H.frameVelocity (t + T)) (A t) + starCurvature (H.frame (t + T)) (A t) +
          H.gradient (t + T) (A t)) a x) ∧
      (∀ t, 0 ≤ t → ∀ a x, deriv (fun s => A s a x) t =
        (matForm (K.frameVelocity (t - T)) (A t) + starCurvature (K.frame (t - T)) (A t) +
          K.gradient (t - T) (A t)) a x) ∧
      IsExpSmall e (Iic 0) (fun t => (0, A t - α)) ∧
      IsExpSmall e (Ici 0) (fun t => (0, A t - γ)) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, fun t ht a x => ?_, fun t ht a x => ?_, h₄, h₅⟩
    · rw [h₃ t a x, pathField_contraction_zero_of_nonpos H K hT hFl hFr hc ht]
    · rw [h₃ t a x, pathField_contraction_zero_of_nonneg H K hT hFl hFr hc ht]
  · rintro ⟨h₁, h₂, hl, hr, h₄, h₅⟩
    refine ⟨h₁, h₂, fun t a x => ?_, h₄, h₅⟩
    rcases le_total t 0 with ht | ht
    · rw [hl t ht a x, pathField_contraction_zero_of_nonpos H K hT hFl hFr hc ht]
    · rw [hr t ht a x, pathField_contraction_zero_of_nonneg H K hT hFl hFr hc ht]

end FarTopology.InstantonClosed

end
