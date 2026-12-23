/-
Regularity of the solutions of linear equations with coefficients in the Sobolev spaces.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevMollify
import Canon.Lemmas.TopologicalTheories.Excision.SobolevProducts

/-!
# Parallel functions with coefficients in the Sobolev spaces

A bounded function `q` of four variables which solves a linear equation `dq = p q`, whose
coefficient `p` has `k ≥ 3` derivatives in square mean, has `k + 1` derivatives in square mean.  All
is said by smooth functions: `p` is the limit of smooth functions bounded in `L²_k`, and the
mollifications of `q` are bounded in `L²_{k+1}` and form a Cauchy family in `L²_k`.  So the product
of a Cauchy sequence in `L²_k` with the mollifications of `q` is again a Cauchy sequence.

## Main results

* `FarTopology.Excision.IsSobolevParallel`: the solutions.
* `FarTopology.Excision.exists_normSq_mollify_le`: regularity.
* `FarTopology.Excision.tendsto_normSq_apply_mollify`: products with a solution.
-/

open scoped ContDiff Topology NNReal ENNReal Convolution
open Set Filter Metric MeasureTheory InstantonWeb DiracSystem

noncomputable section

namespace FarTopology.Excision

open CovariantNorm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The function `q` is bounded by one on `U` and solves there the linear equation `dq = p q`, whose
coefficient `p` is the limit of the smooth functions `P m`, which are bounded in `L²_k`. -/
structure IsSobolevParallel (k : ℕ) (K : ℝ≥0) (U : Set (Coord 4)) (q : Coord 4 → F)
    (p : Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F) (P : ℕ → Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F) :
    Prop where
  contDiffOn : ContDiffOn ℝ 1 q U
  norm_le : ∀ y ∈ U, ‖q y‖ ≤ 1
  fderiv_eq : ∀ y ∈ U, fderiv ℝ q y = p y (q y)
  contDiffOn_coeff (m : ℕ) : ContDiffOn ℝ ∞ (P m) U
  normSq_le (m : ℕ) : normSq 0 k U (P m) ≤ K
  tendsto : ∀ y ∈ U, Tendsto (fun m => P m y) atTop (𝓝 (p y))

/-- Smooth functions with compact support have finite norms. -/
theorem normSq_lt_top {v : Coord 4 → F} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (k : ℕ) :
    normSq 0 k univ v < ⊤ := by
  rw [SobolevLimits.normSq_zero]
  refine ENNReal.sum_lt_top.2 fun j _ => ?_
  rw [setLIntegral_univ, lintegral_enorm_sq_eq ((hv.continuous_iteratedFDeriv
    (mod_cast le_top)).memLp_of_hasCompactSupport (hc.iteratedFDeriv j))]
  exact ENNReal.ofReal_lt_top

/-- The norm of a difference. -/
theorem normSq_sub_le {v w : Coord 4 → F} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (k : ℕ) :
    normSq 0 k univ (v - w) ≤ 4 * (normSq 0 k univ v + normSq 0 k univ w) := by
  have h : normSq 0 k univ (-w) = normSq 0 k univ w := by
    rw [SobolevLimits.normSq_zero, SobolevLimits.normSq_zero]
    simp only [iteratedFDeriv_neg_apply, enorm_neg]
  rw [sub_eq_add_neg, ← h]
  exact normSq_add_le isOpen_univ (subset_univ _) .univ 0 k hv.contDiffOn hw.neg.contDiffOn

section Local

variable {k : ℕ} {K : ℝ≥0} {U : Set (Coord 4)} (hU : IsOpen U) {χ : Coord 4 → ℝ}
  (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
include hU hχ

section Solution

variable {q : Coord 4 → F} {p : Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F}
  {P : ℕ → Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F} (h : IsSobolevParallel k K U q p P)
include hs h

/-- A solution which is cut off is continuously differentiable. -/
theorem IsSobolevParallel.contDiff_cutOff : ContDiff ℝ 1 fun y => χ y • q y :=
  contDiff_smul_of_contDiffOn hU (hχ.of_le (by simp)) hs h.contDiffOn

/-- The equation for a solution which is cut off. -/
theorem IsSobolevParallel.fderiv_cutOff (y : Coord 4) : fderiv ℝ (fun y => χ y • q y) y =
    χ y • p y (q y) + (fderiv ℝ χ y).smulRight (q y) := by
  by_cases hy : y ∈ U
  · have h1 := ((hχ.differentiable (by simp) y).hasFDerivAt.smul
      ((h.contDiffOn.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rwa [h.fderiv_eq y hy] at h1
  · have h1 : y ∉ tsupport χ := fun h => hy (hs h)
    rw [fderiv_of_notMem_tsupport ℝ fun h => h1 (tsupport_smul_subset_left χ q h),
      fderiv_of_notMem_tsupport ℝ h1, image_eq_zero_of_notMem_tsupport h1]
    simp

variable [FiniteDimensional ℝ F]

/-- The mollifications of a solution which is cut off are bounded by one. -/
theorem IsSobolevParallel.norm_mollify_le (hb : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε)
    (y : Coord 4) : ‖mollify volume ε (fun y => χ y • q y) y‖ ≤ 1 := by
  rw [← sub_zero (mollify volume ε (fun y => χ y • q y) y)]
  refine norm_mollify_sub_le (h.contDiff_cutOff hU hχ hs).continuous.locallyIntegrable hε
    fun t _ => ?_
  by_cases ht : y - t ∈ U
  · rw [sub_zero, norm_smul, Real.norm_of_nonneg (hb _).1]
    exact mul_le_one₀ (hb _).2 (norm_nonneg _) (h.norm_le _ ht)
  · simp [image_eq_zero_of_notMem_tsupport fun h => ht (hs h)]

/-- The mollifications of a solution which is cut off converge to it. -/
theorem IsSobolevParallel.tendsto_mollify (y : Coord 4) : Tendsto
    (fun m : ℕ => mollify volume (1 / (m + 1)) (fun y => χ y • q y) y) atTop (𝓝 (χ y • q y)) :=
  Excision.tendsto_mollify (h.contDiff_cutOff hU hχ hs).continuous.locallyIntegrable
    (h.contDiff_cutOff hU hχ hs).continuous.continuousAt

end Solution

include hc hs

set_option maxSynthPendingDepth 3 in
/-- The coefficients of the equation for a solution which is cut off. -/
theorem exists_cutOff_coeff (k : ℕ) (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ P : Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F,
    ContDiffOn ℝ ∞ P U → normSq 0 k U P ≤ K → ∃ g : Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ normSq 0 k univ g ≤ C ∧
        ∀ y v, g y v = χ y • P y v + (fderiv ℝ χ y).smulRight v := by
  let S : (Coord 4 →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] Coord 4 →L[ℝ] F :=
    ContinuousLinearMap.smulRightL ℝ (Coord 4) F
  have hd : ContDiff ℝ ∞ fun y => S (fderiv ℝ χ y) :=
    S.contDiff.comp (hχ.fderiv_right (m := ∞) (by simp))
  have hdc : HasCompactSupport fun y => S (fderiv ℝ χ y) := (hc.fderiv ℝ).comp_left (map_zero S)
  obtain ⟨C, hC⟩ := exists_normSq_cutOff_le (F := F →L[ℝ] Coord 4 →L[ℝ] F) hU hχ hc hs k
  refine ⟨4 * (C * K + (normSq 0 k univ fun y => S (fderiv ℝ χ y)).toNNReal), fun P hP hPK =>
    ⟨(fun y => χ y • P y) + fun y => S (fderiv ℝ χ y),
      (contDiff_smul_of_contDiffOn hU hχ hs hP).add hd, hc.smul_right.add hdc, ?_,
        fun y v => rfl⟩⟩
  refine (normSq_add_le isOpen_univ (subset_univ _) .univ 0 k
    (contDiff_smul_of_contDiffOn hU hχ hs hP).contDiffOn hd.contDiffOn).trans ?_
  push_cast
  rw [ENNReal.coe_toNNReal (normSq_lt_top hd hdc k).ne]
  gcongr
  exact (hC P hP).trans (mul_le_mul_right hPK _)

variable [FiniteDimensional ℝ F] (hk : 3 ≤ k)
include hk

set_option maxSynthPendingDepth 3 in
/-- The gain of a derivative: `χ'` is another function for cutting off, which is one on the support
of `χ`. -/
theorem exists_normSq_fderiv_mollify_le (K C : ℝ≥0) {j : ℕ} (hj : j ≤ k) {χ' : Coord 4 → ℝ}
    (hχ' : ContDiff ℝ ∞ χ') (hc' : HasCompactSupport χ') (hs' : tsupport χ' ⊆ U)
    (hb : ∀ y, χ' y ∈ Icc (0 : ℝ) 1) (h1 : ∀ y ∈ tsupport χ, χ' y = 1) :
    ∃ C' : ℝ≥0, ∀ (q : Coord 4 → F) p P, IsSobolevParallel k K U q p P →
      (∀ ε > 0, normSq 0 j univ (mollify volume ε fun y => χ' y • q y) ≤ C) → ∀ ε > 0,
        normSq 0 j univ (fderiv ℝ (mollify volume ε fun y => χ y • q y)) ≤ C' := by
  obtain ⟨C₁, h2⟩ := exists_cutOff_coeff (F := F) hU hχ hc hs k K
  obtain ⟨C₂, h3⟩ := exists_enorm_sq_le_normSq (F := F →L[ℝ] Coord 4 →L[ℝ] F) hk one_pos
  obtain ⟨C₃, h4⟩ := exists_normSq_bilinear_le (r := j) (a := k) (b := j) hj le_rfl (by omega)
    (ContinuousLinearMap.id ℝ (F →L[ℝ] Coord 4 →L[ℝ] F))
  refine ⟨C₃ * (C₁ * C), fun q p P h hC ε hε => ?_⟩
  choose g hg hgc hgC hgP using fun m => h2 (P m) (h.contDiffOn_coeff m) (h.normSq_le m)
  rw [fderiv_mollify (h.contDiff_cutOff hU hχ hs) hc.smul_right]
  set w : ℕ → Coord 4 → F := fun m => mollify volume (1 / (m + 1)) fun y => χ' y • q y
  have hw (m : ℕ) : ContDiff ℝ ∞ (w m) := contDiff_mollify (by positivity)
    (h.contDiff_cutOff hU hχ' hs').continuous.locallyIntegrable
  have hwc (m : ℕ) : HasCompactSupport (w m) :=
    (hasCompactSupport_mollifier (by positivity)).convolution _ hc'.smul_right
  have hs1 (m : ℕ) : ContDiff ℝ ∞ fun y => g m y (w m y) := (hg m).clm_apply (hw m)
  have hs2 (m : ℕ) : HasCompactSupport fun y => g m y (w m y) :=
    (hgc m).mono fun y hy hgy => hy (by simp [hgy])
  have hR (m : ℕ) (y : Coord 4) : ‖g m y (w m y)‖ ≤ √(C₂ * C₁ : ℝ≥0) := by
    have h5 : ‖g m y‖ₑ ^ 2 ≤ (C₂ * C₁ : ℝ≥0) := (h3 (g m) y univ (subset_univ _)
      (hg m).contDiffOn).trans ((mul_le_mul_right (hgC m) _).trans_eq (ENNReal.coe_mul _ _).symm)
    have h6 : ‖g m y‖ ≤ √(C₂ * C₁ : ℝ≥0) := Real.le_sqrt_of_sq_le (by
      rw [enorm_eq_nnnorm] at h5
      exact_mod_cast h5)
    exact ((g m y).le_opNorm _).trans ((mul_le_mul h6 (h.norm_mollify_le hU hχ' hs' hb
      (by positivity) y) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have ht (y : Coord 4) : Tendsto (fun m => g m y (w m y)) atTop
      (𝓝 (fderiv ℝ (fun y => χ y • q y) y)) := by
    simp only [hgP, h.fderiv_cutOff hU hχ hs]
    by_cases hy : y ∈ tsupport χ
    · have h5 : Tendsto (fun m => w m y) atTop (𝓝 (q y)) := by
        simpa only [h1 y hy, one_smul] using h.tendsto_mollify hU hχ' hs' y
      exact (((isBoundedBilinearMap_apply.continuous.tendsto (p y, q y)).comp
        ((h.tendsto y (hs hy)).prodMk_nhds h5)).const_smul _).add
          (((ContinuousLinearMap.smulRightL ℝ (Coord 4) F
            (fderiv ℝ χ y)).continuous.tendsto _).comp h5)
    · simp [image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy]
  refine normSq_convolution_le (fun m => (hs1 m).continuous) hR ht _ (contDiff_mollifier ε)
    (hasCompactSupport_mollifier hε) fun m => (normSq_mollify_le hε j (hs1 m) (hs2 m)).trans
      ((h4 (g m) (w m) (hg m) (hgc m) (hw m) (hwc m)).trans ?_)
  push_cast
  gcongr
  exacts [hgC m, hC _ (by positivity)]

omit [FiniteDimensional ℝ F] hk in
/-- The mollifications are bounded in square mean. -/
theorem exists_normSq_zero_mollify_le (k : ℕ) (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (q : Coord 4 → F) p P,
    IsSobolevParallel k K U q p P → ∀ ε > 0,
      normSq 0 0 univ (mollify volume ε fun y => χ y • q y) ≤ C := by
  refine ⟨(∫ y, ‖χ y‖ ^ 2).toNNReal, fun q p P h ε hε => ?_⟩
  have h2 := (h.contDiff_cutOff hU hχ hs).continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := volume) hc.smul_right
  have h3 := memLp_mollify hε h2
  rw [normSq_zero_zero, setLIntegral_univ, lintegral_enorm_sq_eq h3.1]
  refine ENNReal.ofReal_le_ofReal (h3.2.trans (integral_mono (h2.integrable_norm_pow two_ne_zero)
    ((hχ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc).integrable_norm_pow
      two_ne_zero) fun y => ?_))
  by_cases hy : y ∈ U
  · simp only [norm_smul]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (h.norm_le y hy)
  · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hs h)]

/-- **Regularity**: the mollifications of a solution are bounded up to the order `k + 1`. -/
theorem exists_normSq_mollify_le (K : ℝ≥0) {j : ℕ} (hj : j ≤ k + 1) :
    ∃ C : ℝ≥0, ∀ (q : Coord 4 → F) p P, IsSobolevParallel k K U q p P → ∀ ε > 0,
      normSq 0 j univ (mollify volume ε fun y => χ y • q y) ≤ C := by
  induction j generalizing χ with
  | zero => exact exists_normSq_zero_mollify_le hU hχ hc hs k K
  | succ j ih =>
    obtain ⟨χ', hχ', hc', hs', hb, W, -, hW, hW1⟩ := exists_cutoff hc hU hs
    obtain ⟨C, hC⟩ := ih hχ' hc' hs' (by omega)
    obtain ⟨C₀, h0⟩ := exists_normSq_zero_mollify_le (F := F) hU hχ hc hs k K
    obtain ⟨C₁, h1⟩ := exists_normSq_fderiv_mollify_le (F := F) hU hχ hc hs hk K C (j := j)
      (by omega) hχ' hc' hs' hb fun y hy => hW1 y (hW hy)
    refine ⟨C₁ + C₀, fun q p P h ε hε => ?_⟩
    rw [normSq_succ, ENNReal.coe_add]
    exact add_le_add (h1 q p P h (hC q p P h) ε hε) (h0 q p P h ε hε)

/-- The mollifications of a solution form a Cauchy family. -/
theorem exists_normSq_mollify_sub_mollify_le (K : ℝ≥0) (hb : ∀ y, χ y ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ≥0, ∀ (q : Coord 4 → F) p P, IsSobolevParallel k K U q p P → ∀ ε > 0, ∀ δ > 0,
      normSq 0 k univ ((mollify volume ε fun y => χ y • q y) -
        mollify volume δ fun y => χ y • q y) ≤ C * ENNReal.ofReal (ε ^ 2 + δ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_normSq_mollify_le (F := F) hU hχ hc hs hk K le_rfl
  refine ⟨4 * C, fun q p P h ε hε δ hδ => ?_⟩
  have hq := (h.contDiff_cutOff hU hχ hs).continuous
  have h1 {u : Coord 4 → F} (hu : Continuous u) : mollify volume ε u - mollify volume δ u =
      (fun x => mollifier volume ε x - mollifier volume δ x)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u := by
    have h2 {ε : ℝ} (hε : 0 < ε) : ConvolutionExists (mollifier volume ε) u
        (ContinuousLinearMap.lsmul ℝ ℝ) volume := (hasCompactSupport_mollifier
      hε).convolutionExists_left _ (contDiff_mollifier ε).continuous hu.locallyIntegrable
    refine funext fun y => (integral_sub (h2 hε y) (h2 hδ y)).symm.trans (integral_congr_ae
      (ae_of_all _ fun t => (sub_smul _ _ _).symm))
  have hw (m : ℕ) : ContDiff ℝ ∞ (mollify volume (1 / (m + 1)) fun y => χ y • q y) :=
    contDiff_mollify (by positivity) hq.locallyIntegrable
  have hwc (m : ℕ) : HasCompactSupport (mollify volume (1 / (m + 1)) fun y => χ y • q y) :=
    (hasCompactSupport_mollifier (by positivity)).convolution _ hc.smul_right
  rw [h1 hq]
  refine normSq_convolution_le (R := 1) (fun m => (hw m).continuous)
    (fun m => h.norm_mollify_le hU hχ hs hb (by positivity)) (h.tendsto_mollify hU hχ hs) _
    ((contDiff_mollifier ε).sub (contDiff_mollifier δ))
    ((hasCompactSupport_mollifier hε).sub (hasCompactSupport_mollifier hδ)) fun m => ?_
  have h3 {ε : ℝ} (hε : 0 < ε) := (normSq_mollify_sub_le hε k (hw m) (hwc m)).trans
    (mul_le_mul_right (((normSq_succ k univ _).ge.trans' le_self_add).trans
      (hC q p P h (1 / (m + 1)) (by positivity))) _)
  have h4 (ε : ℝ) (hε : 0 < ε) := (contDiff_mollify (μ := volume) hε
    (hw m).continuous.locallyIntegrable).sub (hw m)
  rw [← h1 (hw m).continuous, ← sub_sub_sub_cancel_right _ _
    (mollify volume (1 / (m + 1)) fun y => χ y • q y)]
  refine (normSq_sub_le (h4 ε hε) (h4 δ hδ) k).trans ((mul_le_mul_right
    (add_le_add (h3 hε) (h3 hδ)) _).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (sq_nonneg ε) (sq_nonneg δ)]
  push_cast
  ring

end Local

variable [FiniteDimensional ℝ F] {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r)
include hk hr

/-- The mollifications of a solution over a ball, with constants which do not depend on its
centre. -/
theorem exists_normSq_mollify_ball_le (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (x : Coord 4) (q : Coord 4 → F) p P,
    IsSobolevParallel k K (ball 0 (3 * r)) (fun y => q (x + y)) p P →
      ∀ ε ∈ Ioo 0 (r / 2), ∀ δ ∈ Ioo 0 (r / 2),
        normSq 0 k (ball x (2 * r)) (mollify volume ε q) ≤ C ∧
          normSq 0 k (ball x (2 * r)) (mollify volume ε q - mollify volume δ q) ≤
            C * ENNReal.ofReal (ε ^ 2 + δ ^ 2) := by
  obtain ⟨χ, hχ, hc, hs, hb, W, -, hW, hW1⟩ := exists_cutoff
    (isCompact_closedBall (0 : Coord 4) (5 / 2 * r)) isOpen_ball
      (closedBall_subset_ball (by linarith : 5 / 2 * r < 3 * r))
  obtain ⟨C₁, h1⟩ := exists_normSq_mollify_le (F := F) isOpen_ball hχ hc hs hk K k.le_succ
  obtain ⟨C₂, h2⟩ := exists_normSq_mollify_sub_mollify_le (F := F) isOpen_ball hχ hc hs hk K hb
  have h3 (x : Coord 4) (q : Coord 4 → F) {ε : ℝ} (hε : ε ∈ Ioo 0 (r / 2)) :
      EqOn (fun y => mollify volume ε q (x + y)) (mollify volume ε fun y => χ y • q (x + y))
        (ball 0 (2 * r)) := fun y hy => by
    beta_reduce
    rw [mollify_apply, mollify_apply]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    rcases lt_or_ge ‖t‖ ε with ht | ht
    · have h4 : y - t ∈ closedBall 0 (5 / 2 * r) := mem_closedBall_zero_iff.2
        ((norm_sub_le y t).trans (by linarith [mem_ball_zero_iff.1 hy, hε.2]))
      simp only [hW1 _ (hW h4), one_smul, add_sub_assoc]
    · simp only [mollifier_eq_zero hε.1 ht, zero_smul]
  refine ⟨C₁ + C₂, fun x q p P h ε hε δ hδ => ⟨?_, ?_⟩⟩
  · rw [normSq_ball, normSq_congr isOpen_ball Subset.rfl measurableSet_ball (h3 x q hε)]
    exact (Finset.sum_le_sum fun j _ => lintegral_mono_set (subset_univ _)).trans
      ((h1 _ p P h ε hε.1).trans (mod_cast le_self_add))
  · have h5 : EqOn (fun y => (mollify volume ε q - mollify volume δ q) (x + y))
        ((mollify volume ε fun y => χ y • q (x + y)) - mollify volume δ fun y => χ y • q (x + y))
          (ball 0 (2 * r)) := fun y hy => congrArg₂ (· - ·) (h3 x q hε hy) (h3 x q hδ hy)
    rw [normSq_ball, normSq_congr isOpen_ball Subset.rfl measurableSet_ball h5]
    refine (Finset.sum_le_sum fun j _ => lintegral_mono_set (subset_univ _)).trans
      ((h2 _ p P h ε hε.1 δ hδ.1).trans ?_)
    gcongr
    exact le_add_self

set_option maxSynthPendingDepth 3 in
/-- **Products with a solution**: the products of a Cauchy sequence with the mollifications of a
function `q` which solves an equation in every ball near `D` form a Cauchy sequence over `D`. -/
theorem tendsto_normSq_apply_mollify {K K' : ℝ≥0} {U D D' : Set (Coord 4)} (hU : IsOpen U)
    (hDU : D' ⊆ U) (hD : MeasurableSet D) (hD' : MeasurableSet D') {q : Coord 4 → F}
    (hq : LocallyIntegrable q) (h : ∀ z ∈ D, ∀ x ∈ ball z r, ball x (2 * r) ⊆ D' ∧
      ∃ p P, IsSobolevParallel k K (ball 0 (3 * r)) (fun y => q (x + y)) p P)
    {v : ℕ → Coord 4 → F →L[ℝ] Coord 4 →L[ℝ] F} (hv : ∀ n, ContDiffOn ℝ ∞ (v n) U)
    (hK : ∀ n, normSq 0 k D' (v n) ≤ K')
    (hc : Tendsto (fun n : ℕ × ℕ => normSq 0 k D' (v n.1 - v n.2)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ => normSq 0 k D
      ((fun z => v n.1 z (mollify volume (1 / (n.1 + 1)) q z)) -
        fun z => v n.2 z (mollify volume (1 / (n.2 + 1)) q z))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_normSq_mollify_ball_le (F := F) hk hr K
  set T := (ContinuousLinearMap.id ℝ (F →L[ℝ] Coord 4 →L[ℝ] F)).flip
  obtain ⟨C', hC'⟩ := exists_normSq_bilinear_le_of_ball hk T hr
  set ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (n : ℕ) : ContDiff ℝ ∞ (mollify volume (ε n) q) := contDiff_mollify (by positivity) hq
  have h1 : ∀ᶠ n in atTop, ε n ∈ Ioo 0 (r / 2) := (hε.eventually_lt_const (half_pos hr)).mono
    fun n hn => ⟨by positivity, hn⟩
  have h2 : ∀ᶠ n : ℕ × ℕ in atTop, ε n.1 ∈ Ioo 0 (r / 2) ∧ ε n.2 ∈ Ioo 0 (r / 2) := by
    rw [← prod_atTop_atTop_eq]
    exact h1.prod_mk h1
  have h3 : Tendsto (fun n : ℕ × ℕ => ENNReal.ofReal (ε n.1 ^ 2 + ε n.2 ^ 2)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq, ← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using ((hε.comp tendsto_fst).pow 2).add ((hε.comp tendsto_snd).pow 2)
  have h4 := (ENNReal.Tendsto.const_mul (a := (4 * (C' * C) : ℝ≥0)) hc
    (.inr ENNReal.coe_ne_top)).add (ENNReal.Tendsto.const_mul (a := (4 * (C' * C) * K' : ℝ≥0)) h3
      (.inr ENNReal.coe_ne_top))
  rw [mul_zero, mul_zero, add_zero] at h4
  have hDD : D ⊆ D' := fun z hz => (h z hz z (mem_ball_self hr)).1 (mem_ball_self (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (.of_forall fun _ => zero_le) (h2.mono fun n hn => ?_)
  have e : ((fun z => v n.1 z (mollify volume (ε n.1) q z)) -
      fun z => v n.2 z (mollify volume (ε n.2) q z)) =
      (fun z => T (mollify volume (ε n.1) q z) ((v n.1 - v n.2) z)) +
        fun z => T ((mollify volume (ε n.1) q - mollify volume (ε n.2) q) z) (v n.2 z) := by
    funext z
    simp [T]
  have s1 : ContDiffOn ℝ ∞ (fun z => T (mollify volume (ε n.1) q z) ((v n.1 - v n.2) z)) U :=
    (T.contDiff.comp_contDiffOn (hs _).contDiffOn).clm_apply ((hv _).sub (hv _))
  have s2 : ContDiffOn ℝ ∞ (fun z =>
      T ((mollify volume (ε n.1) q - mollify volume (ε n.2) q) z) (v n.2 z)) U :=
    (T.contDiff.comp_contDiffOn ((hs _).sub (hs _)).contDiffOn).clm_apply (hv _)
  have h5 := hC' _ _ U D D' C hU hDU hD hD' (hs n.1).contDiffOn ((hv n.1).sub (hv n.2))
    fun z hz x hx => ⟨(h z hz x hx).1, by
      obtain ⟨-, p, P, hp⟩ := h z hz x hx
      exact (hC x q p P hp _ hn.1 _ hn.2).1⟩
  have h6 := hC' _ _ U D D' (C * (ε n.1 ^ 2 + ε n.2 ^ 2).toNNReal) hU hDU hD hD'
    ((hs n.1).sub (hs n.2)).contDiffOn (hv n.2) fun z hz x hx => ⟨(h z hz x hx).1, by
      obtain ⟨-, p, P, hp⟩ := h z hz x hx
      exact (hC x q p P hp _ hn.1 _ hn.2).2.trans_eq (ENNReal.coe_mul _ _).symm⟩
  rw [e]
  refine (normSq_add_le hU (hDD.trans hDU) hD 0 k s1 s2).trans ((mul_le_mul_right (add_le_add h5
    (h6.trans (mul_le_mul_right (mul_le_mul_right (hK n.2) _) _))) _).trans_eq ?_)
  rw [ENNReal.coe_mul C (Real.toNNReal _)]
  change 4 * (C' * (C * normSq 0 k D' (v n.1 - v n.2)) +
    C' * (C * ENNReal.ofReal (ε n.1 ^ 2 + ε n.2 ^ 2) * K')) = _
  push_cast
  ring

end FarTopology.Excision
