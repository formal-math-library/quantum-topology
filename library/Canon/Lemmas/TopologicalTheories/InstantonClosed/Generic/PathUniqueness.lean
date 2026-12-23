/-
Uniqueness of the solutions of a path of frames and gradients.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.MovingUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingVelocity

/-!
# Uniqueness of the solutions of a path of frames and gradients

In the components of a fixed frame the metric of the time `t` acts on velocities by the matrices
`(det T)⁻¹ Tᵀ T`, `T` the matrix of the moving frame, and a solution sends them to the curvature
plus the gradient.  So if the gradients are Lipschitz in square mean, two solutions that agree at
one time agree at all times.

* `FarTopology.InstantonClosed.isMovingSolution_of_pathField`: solutions of the path field solve
  the moving equation.
* `FarTopology.InstantonClosed.eq_of_movingSolution_of_eq`: the uniqueness.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The cofactors back to the first frame are the transpose over the determinant. -/
theorem cofactorField_symm_eq (e e' : OrientedFrame o) (x : M) :
    cofactorField e' e x = (e.transition e' x).det⁻¹ • (e.transition e' x)ᵀ := by
  rw [cofactorField, ← congrFun (inv_transition e e') x, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _
      (by rw [Matrix.det_transpose]; exact (det_transition_pos e e' x).ne'.isUnit)]

/-- The matrices of the metric of a frame on forms in the components of another are symmetric. -/
theorem cofactorField_mul_transition_symm (e e' : OrientedFrame o) (x : M) (a b : Fin 3) :
    (cofactorField e' e x * e.transition e' x) a b =
      (cofactorField e' e x * e.transition e' x) b a := by
  simp only [cofactorField_symm_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_right_comm _ _ _

variable {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

/-- **A solution of the field of a path of frames and gradients solves the moving equation.** -/
theorem isMovingSolution_of_pathField (hF : IsSmoothFramePath e F) {A : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    (hflow : ∀ t, formVelocity A t = pathField e F G t (A t)) :
    IsMovingSolution e F G A where
  conn := hA'
  smooth := hA
  flow t _ := matForm_formVelocity_of_moving hF.smooth hF.smooth_symm hA hA' (by
    rw [hflow t, pathField, pathGradient, inv_transition]
    rfl)

/-- The metrics of a smooth path of frames vary smoothly. -/
theorem contMDiff_pathMetric (hF : IsSmoothFramePath e F) (i j : Fin 3) :
    IsSmoothFamily fun s x => (cofactorField (F s) e x * e.transition (F s) x) i j := by
  show ContMDiff _ _ _ fun p : ℝ × M =>
    (cofactorField (F p.1) e p.2 * e.transition (F p.1) p.2) i j
  simp only [Matrix.mul_apply]
  exact contMDiff_finsetSum fun k _ => (hF.smooth_cofactor_symm i k).mul (hF.smooth k j)

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
/-- **The metrics of a bounded interval of times are uniformly positive.** -/
theorem exists_l2Inner_le_pathMetric (hF : IsSmoothFramePath e F) (a b : ℝ) :
    ∃ Λ > 0, ∀ s ∈ Icc a b, ∀ p : Form M, (∀ i, Continuous (p i)) → l2Inner e p p ≤ Λ *
      l2Inner e (matForm (fun x => cofactorField (F s) e x * e.transition (F s) x) p) p := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set W : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s x => cofactorField (F s) e x * e.transition (F s) x
  have hK : IsCompact (Icc a b ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  choose S hS using fun i j =>
    hK.exists_bound_of_continuousOn (hF.smooth_symm i j).continuous.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (Continuous.matrix_det (continuous_pi fun i =>
    continuous_pi fun j => (hF.smooth i j).continuous)).continuousOn
  set K := ∑ i, ∑ j, |S i j|
  refine ⟨(9 * K ^ 2 + 1) * (|D| + 1), by positivity, ?_⟩
  intro s hs p hp
  have hGp : ∀ i, Continuous (matForm (W s) p i) := fun i => continuous_finsetSum _ fun j _ =>
    ((contMDiff_pathMetric hF i j).continuous.comp (continuous_const.prodMk continuous_id)).smul
      (hp j)
  rw [l2Inner, l2Inner, ← integral_const_mul]
  refine integral_mono (integrable_inner_forms e hp hp)
    ((integrable_inner_forms e hGp hp).const_mul _) fun x => ?_
  simp only [real_inner_self_eq_norm_sq]
  have hdet : 0 < (e.transition (F s) x).det := det_transition_pos e (F s) x
  set w := fun i => matForm (e.transition (F s)) p i x
  have hw : (e.transition (F s) x).det * ∑ i, ⟪matForm (W s) p i x, p i x⟫ = ∑ i, ‖w i‖ ^ 2 := by
    have h := sum_inner_matForm_cofactor (T := e.transition (F s)) p (matForm (W s) p) x hdet.ne'
    rw [show matForm (fun y => (e.transition (F s) y).det • (e.transition (F s) y)ᵀ⁻¹)
        (matForm (W s) p) = matForm (e.transition (F s)) p by
        rw [← matForm_matForm]
        exact matForm_cofactorField_symm (F s) e _] at h
    simp only [real_inner_self_eq_norm_sq, real_inner_comm (p _ x)] at h ⊢
    exact h.symm
  have hva : ∀ i, ‖p i x‖ ^ 2 ≤ 3 * K ^ 2 * ∑ j, ‖w j‖ ^ 2 := fun i => by
    have hp' : p i x = ∑ j, (F s).transition e x i j • w j := by
      have h := congrFun (congrFun (matForm_transition_symm e (F s) p) i) x
      exact h.symm
    have h1 : ‖p i x‖ ≤ K * ∑ j, ‖w j‖ := by
      rw [hp', Finset.mul_sum]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((hS i j (s, x) ⟨hs, trivial⟩).trans (le_abs_self _)).trans
        ((Finset.single_le_sum (f := fun j => |S i j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |S i j|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow, mul_comm 3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖w 0‖ - ‖w 1‖), sq_nonneg (‖w 0‖ - ‖w 2‖),
      sq_nonneg (‖w 1‖ - ‖w 2‖)]
  set V := ∑ i, ‖w i‖ ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h9 : ∑ i, ‖p i x‖ ^ 2 ≤ (9 * K ^ 2 + 1) * V :=
    (Finset.sum_le_sum fun i _ => hva i).trans (by simp; nlinarith)
  refine h9.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnn : 0 ≤ ∑ i, ⟪matForm (W s) p i x, p i x⟫ :=
    nonneg_of_mul_nonneg_right (hw.symm ▸ hV) hdet
  rw [← hw]
  exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (hD (s, x) ⟨hs, trivial⟩))).trans
      ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))) hnn

omit [T2Space M] in
/-- The curvature plus a gradient that is Lipschitz in square mean differ at two connections from
the rotation of their difference by a term bounded in square mean by it. -/
theorem exists_l2_field_sub_le (hGc : ∀ t B, IsConnection B → ∀ i, Continuous (G t B i))
    {C : ℝ} (hC : ∀ t B B', IsConnection B → IsConnection B' →
      l2Inner e (G t B - G t B') (G t B - G t B') ≤ C * l2Inner e (B - B') (B - B'))
    (R : ℝ) : ∃ C' : ℝ, ∀ t (B B' : Form M),
    IsConnection B → IsConnection B' → (∀ i x, ‖B i x‖ ≤ R) → (∀ i x, ‖B' i x‖ ≤ R) →
      l2Inner e (starCurvature e B + G t B - (starCurvature e B' + G t B') -
          starCovCurl e 0 (B - B'))
        (starCurvature e B + G t B - (starCurvature e B' + G t B') - starCovCurl e 0 (B - B')) ≤
        C' * l2Inner e (B - B') (B - B') := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  refine ⟨512 * R ^ 2 + 2 * C, fun t B B' hB hB' hBR hBR' => ?_⟩
  set u := B - B'
  set Y := G t B - G t B'
  set X := starCurvature e B + G t B - (starCurvature e B' + G t B') - starCovCurl e 0 u
  set br : Form M := fun i x => ⁅B (i + 1) x, B (i + 2) x⁆ - ⁅B' (i + 1) x, B' (i + 2) x⁆
  have huc : IsConnection u := fun i =>
    ⟨(hB i).1.sub (hB' i).1, fun x => by simp [u, (hB i).2 x, (hB' i).2 x]⟩
  have hX : X = (1 : ℝ) • br + (1 : ℝ) • Y := by
    funext i x
    have h := starCurvature_sub e hB hB' i x
    simp only [X, u, Y, br, Pi.add_apply, Pi.sub_apply, one_smul] at h ⊢
    linear_combination (norm := abel) h
  have hbrc : ∀ i, Continuous (br i) := fun i => by
    have h1 : ∀ j, Continuous (B j) := fun j => (hB j).1.continuous
    have h2 : ∀ j, Continuous (B' j) := fun j => (hB' j).1.continuous
    simp only [br, Ring.lie_def]
    fun_prop
  have hYc : ∀ i, Continuous (Y i) := fun i => (hGc t B hB i).sub (hGc t B' hB' i)
  have hbr : l2Inner e br br ≤ 256 * R ^ 2 * l2Inner e u u := by
    rw [l2Inner, l2Inner, ← integral_const_mul]
    refine integral_mono (integrable_inner_forms e hbrc hbrc)
      ((integrable_inner_forms e (fun i => (huc i).1.continuous)
        (fun i => (huc i).1.continuous)).const_mul _) fun x => ?_
    simp only [real_inner_self_eq_norm_sq]
    have h1 : ∀ i, ‖br i x‖ ^ 2 ≤ 64 * R ^ 2 * (‖u (i + 1) x‖ ^ 2 + ‖u (i + 2) x‖ ^ 2) :=
      fun i => by
      have hb : ‖br i x‖ ≤ 4 * (R * (‖u (i + 1) x‖ + ‖u (i + 2) x‖)) := norm_lie_sub_lie_le
        (hBR _ x) (hBR' _ x) (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
      refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
      nlinarith [sq_nonneg (4 * R * (‖u (i + 1) x‖ - ‖u (i + 2) x‖))]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    simp only [Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
    nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg ‖u 0 x‖),
      mul_nonneg (sq_nonneg R) (sq_nonneg ‖u 1 x‖), mul_nonneg (sq_nonneg R) (sq_nonneg ‖u 2 x‖)]
  have hY : l2Inner e Y Y ≤ C * l2Inner e u u := hC t B B' hB hB'
  have h2 := l2Inner_self_nonneg (e := e) ((1 : ℝ) • br + (-1 : ℝ) • Y)
  rw [l2Inner_add_smul_self e hbrc hYc] at h2
  rw [hX, l2Inner_add_smul_self e hbrc hYc]
  linarith

/-- **Solutions that agree at one time are equal**, for gradients Lipschitz in square mean. -/
theorem eq_of_movingSolution_of_eq (hF : IsSmoothFramePath e F)
    (hGc : ∀ t B, IsConnection B → ∀ i, Continuous (G t B i))
    {C : ℝ} (hC : ∀ t B B', IsConnection B → IsConnection B' →
      l2Inner e (G t B - G t B') (G t B - G t B') ≤ C * l2Inner e (B - B') (B - B'))
    {A A' : ℝ → Form M} (hA : IsMovingSolution e F G A) (hA' : IsMovingSolution e F G A')
    {c : ℝ} (hc : A c = A' c) : A = A' := by
  funext t
  set a := min c t
  set b := max c t
  set B := fixedComponents e F A
  set B' := fixedComponents e F A'
  have hB : IsSmoothPath B := isSmoothPath_fixedComponents hF hA.smooth
  have hB' : IsSmoothPath B' := isSmoothPath_fixedComponents hF hA'.smooth
  have hBc : ∀ s, IsConnection (B s) := isConnection_fixedComponents hA.conn
  have hB'c : ∀ s, IsConnection (B' s) := isConnection_fixedComponents hA'.conn
  set W : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s x => cofactorField (F s) e x * e.transition (F s) x
  have hvel : ∀ {Z : ℝ → Form M}, IsMovingSolution e F G Z → ∀ s,
      matForm (W s) (formVelocity (fixedComponents e F Z) s) =
        starCurvature e (fixedComponents e F Z s) + G s (fixedComponents e F Z s) := fun hZ s => by
    rw [hZ.field_eq (mem_univ s), movingVelocity, matForm_matForm]
  obtain ⟨R₁, hR₁⟩ := exists_norm_le_of_isSmoothPath hB a b
  obtain ⟨R₂, hR₂⟩ := exists_norm_le_of_isSmoothPath hB' a b
  obtain ⟨C', hC'⟩ := exists_l2_field_sub_le hGc hC (max R₁ R₂)
  obtain ⟨Λ, hΛ, hpos⟩ := exists_l2Inner_le_pathMetric hF a b
  have hu : IsSmoothPath fun s => B s - B' s := fun i => (hB i).sub (hB' i)
  have huc : ∀ s, IsConnection (B s - B' s) := fun s i =>
    ⟨(hBc s i).1.sub (hB'c s i).1, fun x => by simp [(hBc s i).2 x, (hB'c s i).2 x]⟩
  have hf : ∀ s ∈ Icc a b,
      l2Inner e (matForm (W s) (formVelocity (fun r => B r - B' r) s) -
          (1 : ℝ) • starCovCurl e 0 (B s - B' s))
        (matForm (W s) (formVelocity (fun r => B r - B' r) s) -
          (1 : ℝ) • starCovCurl e 0 (B s - B' s)) ≤
        C' * l2Inner e (B s - B' s) (B s - B' s) := fun s hs => by
    have hus : formVelocity (fun r => B r - B' r) s = formVelocity B s - formVelocity B' s := by
      funext i x
      exact ((hasDerivAt_formVelocity hB s i x).fun_sub (hasDerivAt_formVelocity hB' s i x)).deriv
    have hlin : matForm (W s) (formVelocity B s - formVelocity B' s) =
        matForm (W s) (formVelocity B s) - matForm (W s) (formVelocity B' s) := by
      funext i x
      simp [matForm, smul_sub, Finset.sum_sub_distrib]
    rw [hus, hlin, hvel hA, hvel hA', one_smul]
    exact hC' s _ _ (hBc s) (hB'c s) (fun i x => (hR₁ s hs i x).trans (le_max_left _ _))
      fun i x => (hR₂ s hs i x).trans (le_max_right _ _)
  have hut := eq_zero_of_moving_velocity_sub_le e (G := W) (contMDiff_pathMetric hF)
    (fun s x => cofactorField_mul_transition_symm e (F s) x) hu huc 1 hΛ hpos hf
    (c := c) (t := t) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (by simp [B, B', fixedComponents, hc])
  have h := congrArg (matForm (e.transition (F t))) (sub_eq_zero.1 hut)
  simpa only [B, B', fixedComponents_symm] using h

end FarTopology.InstantonClosed

end
