import Canon.Other.Proofs.Lemmas.LinearAlgebra.CocycleSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Comparison

/-!
# Images of the straight simplices of a cycle

Over a cycle of straight simplices that the equivariance of a map respects, the signed volumes of
the straight simplices on the images of the vertices add up to the integrals of the Jacobian over
the simplices: the difference is a cocycle of less than cubic size on small simplices, so it
vanishes by subdivision.

## Main definitions

* `Canon.UpperHalfSpace3.jacobianVolume`

## Main results

* `Canon.UpperHalfSpace3.sum_straightVolume_coneLift`
-/

noncomputable section

open MeasureTheory Matrix Set Filter Topology Asymptotics
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

open CocycleSubdivision

variable {F : UpperHalfSpace3 → UpperHalfSpace3}

/-- The integral of the Jacobian of a map over a straight simplex, counted with sign. -/
def jacobianVolume (F : UpperHalfSpace3 → UpperHalfSpace3) (y : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∫ p, (coneSign y (lorentzPoint p) : ℝ) * liftJacobian F p ∂hyperbolicMeasure

/-- The count times a bounded Jacobian is integrable. -/
theorem integrable_coneSign_mul (hF : ContDiffOn ℝ 1 (coneLift F) timelike)
    (hJ : ∀ p, |liftJacobian F p| ≤ 1) {y : Fin 4 → Fin 4 → ℝ} (hy : ∀ l, IsConeForm (y l)) :
    Integrable (fun p => (coneSign y (lorentzPoint p) : ℝ) * liftJacobian F p) hyperbolicMeasure :=
  (integrable_coneSign hy).mul_bdd (continuous_liftJacobian hF).aestronglyMeasurable
    (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hJ p)

/-- The integrals of the Jacobian over the faces of five forms cancel. -/
theorem sum_jacobianVolume_succAbove (hF : ContDiffOn ℝ 1 (coneLift F) timelike)
    (hJ : ∀ p, |liftJacobian F p| ≤ 1) {w : Fin 5 → Fin 4 → ℝ} (hw : ∀ l, IsConeForm (w l)) :
    ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * jacobianVolume F (w ∘ i.succAbove) = 0 := by
  simp only [jacobianVolume, ← integral_const_mul]
  rw [← integral_finsetSum _ fun (i : Fin 5) _ =>
    (integrable_coneSign_mul hF hJ (y := w ∘ i.succAbove) fun l => hw _).const_mul _]
  refine integral_eq_zero_of_ae ((ae_all_iff.2 fun i : Fin 5 =>
    ae_isOffSpan (w ∘ i.succAbove)).mono fun p hp => ?_)
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_coneSign_succAbove w formTrace
    (fun l => (hw l).2.2.2) fun i => isOffFaces_of_isOffSpan (hp i))
  simp only [Pi.zero_apply, ← mul_assoc, ← Finset.sum_mul]
  push_cast at h
  rw [h, zero_mul]

/-- Congruences that a map intertwines keep its Jacobian. -/
theorem liftJacobian_smul_eq (hF : ContDiffOn ℝ 1 (coneLift F) timelike) {a b : SL(2, ℂ)}
    (h : ∀ p, F (a • p) = b • F p) (p : UpperHalfSpace3) :
    liftJacobian F (a • p) = liftJacobian F p := by
  have hp := lorentzPoint_timelike p
  have hd : ∀ x ∈ timelike, HasFDerivAt (coneLift F) (fderiv ℝ (coneLift F) x) x := fun x hx =>
    ((hF.differentiableOn one_ne_zero).differentiableAt (isOpen_timelike.mem_nhds hx)).hasFDerivAt
  have key : ∀ x ∈ timelike, coneLift F (congrCLM a x) = congrCLM b (coneLift F x) := fun x hx => by
    rw [coneLift, formInner_congrCLM a hx, rayPoint_congrCLM a hx, h, lorentzPoint_smul,
      congrCLM_apply, coneLift, mulVec_smul]
  have e : (fderiv ℝ (coneLift F) (lorentzPoint (a • p))).comp (congrCLM a) =
      (congrCLM b).comp (fderiv ℝ (coneLift F) (lorentzPoint p)) := by
    refine HasFDerivAt.unique (f := fun x => coneLift F (congrCLM a x)) ?_
      (((congrCLM b).hasFDerivAt.comp _ (hd _ hp)).congr_of_eventuallyEq ?_)
    · refine HasFDerivAt.comp (g := coneLift F) (f := congrCLM a) _ ?_ (congrCLM a).hasFDerivAt
      rw [congrCLM_apply, ← lorentzPoint_smul]
      exact hd _ (lorentzPoint_timelike _)
    · filter_upwards [isOpen_timelike.mem_nhds hp] with x hx
      exact key x hx
  have hdet := congrArg ContinuousLinearMap.det e
  have hc : ∀ g : SL(2, ℂ), LinearMap.det (congrCLM g : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) = 1 :=
    fun g => by
      rw [← LinearMap.det_toMatrix']
      refine Eq.trans (congrArg Matrix.det ?_) (det_congrMatrix g)
      exact LinearMap.toMatrix'_toLin' _
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    hc, mul_one, one_mul] at hdet
  exact hdet

/-- Congruences that a map intertwines keep the integrals of its Jacobian. -/
theorem jacobianVolume_congr (hF : ContDiffOn ℝ 1 (coneLift F) timelike) {a b : SL(2, ℂ)}
    (h : ∀ p, F (a • p) = b • F p) (y : Fin 4 → Fin 4 → ℝ) :
    jacobianVolume F (fun k => congrCLM a (y k)) = jacobianVolume F y := by
  rw [jacobianVolume, jacobianVolume, ← (measurePreserving_smul a).integral_comp
    (toIsometryEquiv a).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun p => ?_)
  show ((coneSign (fun k => congrMatrix a *ᵥ y k) (lorentzPoint (a • p)) : ℤ) : ℝ) *
    liftJacobian F (a • p) = _
  rw [lorentzPoint_smul, coneSign_map (det_congrMatrix_pos a), liftJacobian_smul_eq hF h]

/-- Four vectors through their first and their steps. -/
theorem det_eq_cube_mul (w : Fin 4 → Fin 4 → ℝ) {h : ℝ} (hh : h ≠ 0) :
    (Matrix.of w).det = h ^ 3 * (Matrix.of ![w 0, h⁻¹ • (w 1 - w 0), h⁻¹ • (w 2 - w 1),
      h⁻¹ • (w 3 - w 2)] : Matrix (Fin 4) (Fin 4) ℝ).det := by
  have e : Matrix.of w = (!![1, 0, 0, 0; 1, h, 0, 0; 1, h, h, 0; 1, h, h, h] :
      Matrix (Fin 4) (Fin 4) ℝ) * Matrix.of ![w 0, h⁻¹ • (w 1 - w 0), h⁻¹ • (w 2 - w 1),
        h⁻¹ • (w 3 - w 2)] := by
    ext k l
    fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_four, hh]
  conv_lhs => rw [e, Matrix.det_mul]
  congr 1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The cube of the size bounds the difference on small simplices, however small the factor. -/
theorem tendsto_straightVolume_sub_jacobianVolume (hF : ContDiffOn ℝ 1 (coneLift F) timelike)
    (hJ : ∀ p, |liftJacobian F p| ≤ 1) {a : Fin 4 → ℝ} (ha : a ∈ timelike)
    {y : ℕ → Fin 4 → Fin 4 → ℝ} (hy : ∀ k, Tendsto (fun n => y n k) atTop (𝓝 a))
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) {u : Fin 3 → Fin 4 → ℝ}
    (hu : ∀ j : Fin 3, Tendsto (fun n => (h n)⁻¹ • (y n j.succ - y n j.castSucc)) atTop (𝓝 (u j))) :
    Tendsto (fun n => (straightVolume (fun k => coneLift F (y n k)) - jacobianVolume F (y n)) /
      h n ^ 3) atTop (𝓝 0) := by
  set W := coneLift F
  set L := fderiv ℝ W a
  have hev : ∀ᶠ n in atTop, ∀ k, y n k ∈ timelike :=
    eventually_all.2 fun k => hy k (isOpen_timelike.mem_nhds ha)
  have hstrict : HasStrictFDerivAt W L a :=
    (hF.contDiffAt (isOpen_timelike.mem_nhds ha)).hasStrictFDerivAt one_ne_zero
  have hWy : ∀ k, Tendsto (fun n => W (y n k)) atTop (𝓝 (W a)) := fun k =>
    hstrict.continuousAt.tendsto.comp (hy k)
  have hWu : ∀ j : Fin 3, Tendsto (fun n => (h n)⁻¹ • (W (y n j.succ) - W (y n j.castSucc)))
      atTop (𝓝 (L (u j))) := fun j => by
    have ht : Tendsto (fun n => (y n j.succ, y n j.castSucc)) atTop (𝓝 (a, a)) :=
      (hy _).prodMk_nhds (hy _)
    have hO : (fun n => y n j.succ - y n j.castSucc) =O[atTop] h := by
      have h1 := (hu j).isBigO_one ℝ
      have h2 := (isBigO_refl h atTop).smul h1
      simpa [smul_smul, mul_inv_cancel₀ (hh _).ne'] using h2
    have h0 : Tendsto (fun n => (h n)⁻¹ • (W (y n j.succ) - W (y n j.castSucc) -
        L (y n j.succ - y n j.castSucc))) atTop (𝓝 0) :=
      ((hstrict.isLittleO.comp_tendsto ht).trans_isBigO hO).tendsto_inv_smul_nhds_zero
    have h3 := h0.add ((L.continuous.tendsto _).comp (hu j))
    rw [zero_add] at h3
    refine h3.congr fun n => ?_
    simp [smul_sub, map_sub]
  -- determinants
  set D := (Matrix.of ![a, u 0, u 1, u 2] : Matrix (Fin 4) (Fin 4) ℝ).det
  have hdet : ∀ (z : ℕ → Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ) (v : Fin 3 → Fin 4 → ℝ),
      Tendsto (fun n => z n 0) atTop (𝓝 b) →
      (∀ j : Fin 3, Tendsto (fun n => (h n)⁻¹ • (z n j.succ - z n j.castSucc)) atTop (𝓝 (v j))) →
      Tendsto (fun n => (Matrix.of (z n)).det / h n ^ 3) atTop
        (𝓝 (Matrix.of ![b, v 0, v 1, v 2] : Matrix (Fin 4) (Fin 4) ℝ).det) := by
    intro z b v hz hv
    have hc : Continuous fun M : Fin 4 → Fin 4 → ℝ => (Matrix.of M).det :=
      Continuous.matrix_det continuous_id
    refine ((hc.tendsto _).comp (tendsto_pi_nhds.2 fun k => ?_ :
      Tendsto (fun n => ![z n 0, (h n)⁻¹ • (z n 1 - z n 0), (h n)⁻¹ • (z n 2 - z n 1),
        (h n)⁻¹ • (z n 3 - z n 2)]) atTop (𝓝 ![b, v 0, v 1, v 2]))).congr fun n => ?_
    · fin_cases k
      exacts [hz, hv 0, hv 1, hv 2]
    · simp only [Function.comp_apply]
      rw [det_eq_cube_mul (z n) (hh n).ne',
        mul_div_cancel_left₀ _ (pow_ne_zero 3 (hh n).ne')]
  have hD : Tendsto (fun n => (Matrix.of (y n)).det / h n ^ 3) atTop (𝓝 D) := hdet y a u (hy 0) hu
  have hWD : Tendsto (fun n => (Matrix.of fun k => W (y n k)).det / h n ^ 3) atTop
      (𝓝 (L.det * D)) := by
    have e : (Matrix.of ![W a, L (u 0), L (u 1), L (u 2)] : Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.of ![a, u 0, u 1, u 2] *
          (LinearMap.toMatrix' (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ))ᵀ := by
      have hk : ∀ (z : Fin 4 → ℝ) l,
          ∑ m, z m * LinearMap.toMatrix' (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) l m = L z l :=
        fun z l => by
          rw [← ContinuousLinearMap.coe_coe, ← LinearMap.toMatrix'_mulVec]
          simp [Matrix.mulVec, dotProduct, mul_comm]
      have hLa : L a = W a := fderiv_coneLift_self ha hstrict.hasFDerivAt.differentiableAt
      ext k l
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply, hk]
      fin_cases k <;> simp [hLa]
    have h1 := hdet (fun n k => W (y n k)) (W a) (fun j => L (u j)) (hWy 0) hWu
    rw [e, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix', mul_comm] at h1
    exact h1
  -- the volume of the weights
  set g := gramVolume (formGram fun _ : Fin 4 => a)
  have hg : ∀ (z : ℕ → Fin 4 → Fin 4 → ℝ) (b : Fin 4 → ℝ),
      (∀ k, Tendsto (fun n => z n k) atTop (𝓝 b)) → formInner b b = formInner a a →
      Tendsto (fun n => gramVolume (formGram (z n))) atTop (𝓝 g) := fun z b hz hb => by
    have hpos : ∀ k l : Fin 4, 0 < formGram (fun _ : Fin 4 => a) k l := fun _ _ =>
      formInner_pos ha (isConeForm_of_timelike ha)
    refine (continuousAt_gramVolume hpos).tendsto.comp ?_
    have hc : Continuous formGram := continuous_matrix fun k l => by
      simp [formGram, formInner]; fun_prop
    have := (hc.tendsto (fun _ => b)).comp (tendsto_pi_nhds.2 hz)
    rwa [show formGram (fun _ : Fin 4 => b) = formGram (fun _ : Fin 4 => a) by
      ext k l; simp [formGram, hb]] at this
  have hgy := hg y a hy rfl
  have hgW := hg (fun n k => W (y n k)) (W a) hWy (formInner_coneLift F ha)
  set J := liftJacobian F (rayPoint a)
  have hLJ : L.det = J := det_fderiv_coneLift hF ha
  have hsy : Tendsto (fun n => straightVolume (y n) / h n ^ 3) atTop (𝓝 (2 * D * g)) :=
    ((hD.const_mul 2).mul hgy).congr' (hev.mono fun n hn => by
      simp only [straightVolume_eq_det_mul (w := y n) fun k => isConeForm_of_timelike (hn k)]; ring)
  have hsW : Tendsto (fun n => straightVolume (fun k => W (y n k)) / h n ^ 3) atTop
      (𝓝 (2 * (L.det * D) * g)) :=
    ((hWD.const_mul 2).mul hgW).congr' (hev.mono fun n hn => by
      simp only [straightVolume_eq_det_mul (w := fun k => W (y n k))
        fun k => isConeForm_of_timelike (coneLift_mem F (hn k))]; ring)
  -- the Jacobian is nearly constant on the simplices
  have hclose : Tendsto (fun n => (jacobianVolume F (y n) - J * straightVolume (y n)) / h n ^ 3)
      atTop (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    set η := ε / (|2 * D * g| + 2) with hη
    have hη0 : 0 < η := by positivity
    have hJc : ContinuousAt (fun x => liftJacobian F (rayPoint x)) a :=
      (continuous_liftJacobian hF).continuousAt.comp
        (continuousOn_rayPoint.continuousAt (isOpen_timelike.mem_nhds ha))
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (isOpen_timelike.mem_nhds ha)
      (hJc.preimage_mem_nhds (Metric.ball_mem_nhds J hη0)))
    filter_upwards [eventually_all.2 fun k => hy k (Metric.ball_mem_nhds a hr),
      (NormedAddGroup.tendsto_nhds_zero.1 (tendsto_sub_nhds_zero_iff.2 hsy)) 1 one_pos] with
      n hn hbd
    have hyt : ∀ k, y n k ∈ timelike := fun k => (hr' (hn k)).1
    have hcf := fun k => isConeForm_of_timelike (hyt k)
    have hpt : ∀ p, |(coneSign (y n) (lorentzPoint p) : ℝ) * liftJacobian F p -
        J * coneSign (y n) (lorentzPoint p)| ≤ η * |(coneSign (y n) (lorentzPoint p) : ℝ)| := by
      intro p
      by_cases hc : coneSign (y n) (lorentzPoint p) = 0
      · simp [hc]
      obtain ⟨t, ht, htp⟩ := mem_spanCone_of_coneSign hc
      have hS : 0 < ∑ l, t l := (Finset.sum_nonneg fun l _ => ht l).lt_of_ne' fun h0 => by
        have h1 := (lorentzPoint_mem p).1.2.2.2
        rw [← htp, Finset.sum_congr rfl fun l hl => by
          rw [(Finset.sum_eq_zero_iff_of_nonneg fun l _ => ht l).1 h0 l hl]] at h1
        simp at h1
      have hx := (convex_ball a r).sum_mem (t := Finset.univ) (w := fun l => t l / ∑ m, t m)
        (fun l _ => div_nonneg (ht l) hS.le) (by rw [← Finset.sum_div, div_self hS.ne'])
        (z := y n) fun l _ => hn l
      have hxe : ∑ l, (t l / ∑ m, t m) • y n l = (∑ m, t m)⁻¹ • lorentzPoint p := by
        simp [← htp, Finset.smul_sum, smul_smul, div_eq_inv_mul]
      rw [hxe] at hx
      have hj := (hr' hx).2
      rw [mem_preimage, rayPoint_smul_lorentzPoint (inv_pos.2 hS), Metric.mem_ball,
        Real.dist_eq] at hj
      rw [show (coneSign (y n) (lorentzPoint p) : ℝ) * liftJacobian F p -
        J * coneSign (y n) (lorentzPoint p) =
          (liftJacobian F p - J) * coneSign (y n) (lorentzPoint p) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hj.le (abs_nonneg _)
    have hint := integrable_coneSign hcf
    have habs : ∫ p, |(coneSign (y n) (lorentzPoint p) : ℝ)| ∂hyperbolicMeasure =
        |straightVolume (y n)| := by
      rcases lt_trichotomy (Matrix.of (y n)).det 0 with hd | hd | hd
      · rw [straightVolume, ← abs_neg, ← integral_neg, abs_of_nonneg]
        · refine integral_congr_ae (.of_forall fun p => ?_)
          simp only [coneSign]
          split_ifs <;> simp [sign_neg hd]
        · refine integral_nonneg fun p => ?_
          simp only [Pi.zero_apply, coneSign]
          split_ifs <;> simp [sign_neg hd]
      · simp [straightVolume, coneSign_eq_zero_of_det_eq_zero hd]
      · rw [straightVolume, abs_of_nonneg]
        · refine integral_congr_ae (.of_forall fun p => ?_)
          simp only [coneSign]
          split_ifs <;> simp [sign_pos hd]
        · refine integral_nonneg fun p => ?_
          simp only [Pi.zero_apply, coneSign]
          split_ifs <;> simp [sign_pos hd]
    have hle : |jacobianVolume F (y n) - J * straightVolume (y n)| ≤
        η * |straightVolume (y n)| := by
      rw [← habs, jacobianVolume, straightVolume, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (integrable_coneSign_mul hF hJ hcf) (hint.const_mul _)]
      refine abs_integral_le_integral_abs.trans (integral_mono ?_ (hint.abs.const_mul η) hpt)
      exact ((integrable_coneSign_mul hF hJ hcf).sub (hint.const_mul _)).abs
    rw [Real.norm_eq_abs] at hbd ⊢
    have hbd' : |straightVolume (y n) / h n ^ 3| < |2 * D * g| + 1 := by
      have := abs_sub_abs_le_abs_sub (straightVolume (y n) / h n ^ 3) (2 * D * g)
      linarith
    have hc3 : 0 < h n ^ 3 := pow_pos (hh n) 3
    calc |(jacobianVolume F (y n) - J * straightVolume (y n)) / h n ^ 3|
        ≤ η * |straightVolume (y n) / h n ^ 3| := by
          rw [abs_div, abs_div, abs_of_pos hc3, ← mul_div_assoc]
          gcongr
      _ < ε := by
          have h1 : η * (|2 * D * g| + 2) = ε := by
            rw [hη, div_mul_cancel₀]
            positivity
          nlinarith
  have hfin := (hsW.sub (hsy.const_mul J)).sub hclose
  rw [show 2 * (L.det * D) * g - J * (2 * D * g) - 0 = 0 by rw [hLJ]; ring] at hfin
  refine hfin.congr fun n => ?_
  ring

/-- On small simplices of a compact set the difference is small against the cube of the size. -/
theorem exists_abs_straightVolume_sub_jacobianVolume_le
    (hF : ContDiffOn ℝ 1 (coneLift F) timelike) (hJ : ∀ p, |liftJacobian F p| ≤ 1)
    {K₀ : Set (Fin 4 → ℝ)} (hK : IsCompact K₀) (hKt : K₀ ⊆ timelike) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ y : Fin 4 → Fin 4 → ℝ, (∀ i, y i ∈ K₀) → ∀ h, 0 < h → h ≤ h₀ →
      (∀ i : Fin 3, ‖y i.succ - y i.castSucc‖ ≤ h) →
        |straightVolume (fun k => coneLift F (y k)) - jacobianVolume F y| ≤ ε * h ^ 3 := by
  by_contra hcon
  push Not at hcon
  choose y hyK h hh hh₀ hstep hbig using
    fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨a, ha, φ, hφ, hya⟩ := hK.tendsto_subseq fun n => hyK n 0
  set v : ℕ → Fin 3 → Fin 4 → ℝ := fun n j =>
    (h (φ n))⁻¹ • (y (φ n) j.succ - y (φ n) j.castSucc) with hv
  have hv1 : ∀ n, v n ∈ Metric.closedBall (0 : Fin 3 → Fin 4 → ℝ) 1 := fun n => by
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_)
    rw [hv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hh _),
      inv_mul_le_iff₀ (hh _), mul_one]
    exact hstep _ j
  obtain ⟨u, -, χ, hχ, hvu⟩ := (isCompact_closedBall (0 : Fin 3 → Fin 4 → ℝ) 1).tendsto_subseq hv1
  set ψ := φ ∘ χ
  have h0 : Tendsto (fun n => h (ψ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hh _).le) (fun n => hh₀ _)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hχ).tendsto_atTop)
  have hstepto : ∀ j : Fin 3, Tendsto (fun n => y (ψ n) j.succ - y (ψ n) j.castSucc) atTop (𝓝 0) :=
    fun j => squeeze_zero_norm (fun n => hstep _ j) h0
  have hy0 : Tendsto (fun n => y (ψ n) 0) atTop (𝓝 a) := hya.comp hχ.tendsto_atTop
  have hyk : ∀ k, Tendsto (fun n => y (ψ n) k) atTop (𝓝 a) := by
    intro k
    induction k using Fin.induction with
    | zero => exact hy0
    | succ j ih =>
      have := ih.add (hstepto j)
      rw [add_zero] at this
      exact this.congr fun n => by abel
  have hlim := tendsto_straightVolume_sub_jacobianVolume hF hJ (hKt ha) (y := fun n => y (ψ n))
    hyk (h := fun n => h (ψ n)) (fun n => hh _) (u := u) fun j =>
      (tendsto_pi_nhds.1 hvu) j
  obtain ⟨n, hn⟩ := (hlim.eventually (Metric.ball_mem_nhds 0 hε)).exists
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos (hh _) 3),
    div_lt_iff₀ (pow_pos (hh _) 3)] at hn
  exact (hbig (ψ n)).not_ge hn.le

/-- Over a cycle the signed volumes of the straight simplices on the images of the vertices add up
to the integrals of the Jacobian. -/
theorem sum_straightVolume_coneLift {σ : Type*} {g g' : σ → SL(2, ℂ)}
    (hF : ContDiffOn ℝ 1 (coneLift F) timelike) (hJ : ∀ p, |liftJacobian F p| ≤ 1)
    (heq : ∀ j p, F (g j • p) = g' j • F p) {ι : Type*} {s : Finset ι} {k : ι → ℝ}
    {y : ι → Fin 4 → Fin 4 → ℝ} (hy : ∀ a ∈ s, ∀ i, y a i ∈ timelike)
    (hcycle : ∀ η : (Fin 3 → Fin 4 → ℝ) → ℝ,
      (∀ j (t : Fin 3 → Fin 4 → ℝ), (∀ i, t i ∈ timelike) → η (congrCLM (g j) ∘ t) = η t) →
        ∑ a ∈ s, k a * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * η (y a ∘ i.succAbove) = 0) :
    ∑ a ∈ s, k a * straightVolume (fun i => coneLift F (y a i)) =
      ∑ a ∈ s, k a * jacobianVolume F (y a) := by
  classical
  set T : Finset (Fin 4 → ℝ) := s.biUnion fun a => Finset.univ.image (y a)
  have hT : (T : Set (Fin 4 → ℝ)) ⊆ timelike := fun x hx => by
    simp [T] at hx
    obtain ⟨a, ha, i, rfl⟩ := hx
    exact hy a ha i
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine sum_mul_eq_zero_of_small (fun j => (congrCLM (g j)).toLinearMap) convex_timelike ?_ ?_
    (convex_convexHull ℝ _) (convexHull_min hT convex_timelike)
    (fun ε hε => exists_abs_straightVolume_sub_jacobianVolume_le hF hJ
      (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convexHull_min hT convex_timelike) hε)
    (δ := fun y => straightVolume (fun i => coneLift F (y i)) - jacobianVolume F y)
    (fun a ha i => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))) hcycle
  · intro a b c d e ha hb hc hd he
    have h1 := sum_straightVolume_succAbove (w := fun l => coneLift F (![a, b, c, d, e] l))
      fun l => isConeForm_of_timelike (coneLift_mem F (by fin_cases l <;> assumption))
    have h2 := sum_jacobianVolume_succAbove hF hJ (w := ![a, b, c, d, e])
      fun l => isConeForm_of_timelike (by fin_cases l <;> assumption)
    have w0 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (0 : Fin 5).succAbove = ![b, c, d, e] := by
      funext k; fin_cases k <;> rfl
    have w1 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (1 : Fin 5).succAbove = ![a, c, d, e] := by
      funext k; fin_cases k <;> rfl
    have w2 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (2 : Fin 5).succAbove = ![a, b, d, e] := by
      funext k; fin_cases k <;> rfl
    have w3 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (3 : Fin 5).succAbove = ![a, b, c, e] := by
      funext k; fin_cases k <;> rfl
    have w4 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (4 : Fin 5).succAbove = ![a, b, c, d] := by
      funext k; fin_cases k <;> rfl
    simp only [Function.comp_def] at h1 h2 w0 w1 w2 w3 w4
    simp only [Fin.sum_univ_five, w0, w1, w2, w3, w4] at h2
    simp only [Fin.sum_univ_five] at h1
    rw [funext fun x => congrArg (coneLift F) (congrFun w0 x),
      funext fun x => congrArg (coneLift F) (congrFun w1 x),
      funext fun x => congrArg (coneLift F) (congrFun w2 x),
      funext fun x => congrArg (coneLift F) (congrFun w3 x),
      funext fun x => congrArg (coneLift F) (congrFun w4 x)] at h1
    norm_num at h1 h2 ⊢
    linarith
  · intro j y hyt
    have e := imageVolume_mul_left (f := F) (heq j) (x := y) hyt 1
    simp only [imageVolume, mul_one] at e
    have h1 : ∀ x, congrCLM (1 : SL(2, ℂ)) x = x := fun x => by
      rw [congrCLM_apply, Matrix.SpecialLinearGroup.coe_one, congrMatrix_one, Matrix.one_mulVec]
    simp only [h1] at e
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, e,
      Function.comp_def, jacobianVolume_congr hF (heq j) y]

end Canon.UpperHalfSpace3

end
