/-
Products of functions of four variables with derivatives in square mean.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.TopologicalTheories.Excision.SobolevUniform
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Products in the Sobolev spaces of functions of four variables

In dimension four the product of a function with `a` and a function with `b` derivatives in square
mean has `r` derivatives in square mean, if `r ≤ a`, `r ≤ b` and `r + 3 ≤ a + b`.  So the product
with a function whose norms in `L²_k` over all balls of a fixed radius are bounded, with `k ≥ 3`, is
a bounded operator on `L²_k`, over every set.

## Main results

* `FarTopology.Excision.exists_normSq_bilinear_le`: products of functions with compact support.
* `FarTopology.Excision.exists_normSq_bilinear_le_of_ball`: products over arbitrary sets.
-/

open scoped ContDiff NNReal ENNReal
open Set Metric MeasureTheory InstantonWeb DiracSystem

noncomputable section

namespace FarTopology.Excision

open CovariantNorm

/-- The mean of the fourth power is bounded by that of the square of the derivative. -/
theorem exists_lintegral_pow_four_le (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : ∃ C : ℝ≥0, ∀ f : Coord 4 → V, ContDiff ℝ 1 f → HasCompactSupport f →
      ∫⁻ y, ‖f y‖ₑ ^ 4 ≤ (C * ∫⁻ y, ‖fderiv ℝ f y‖ₑ ^ 2) ^ 2 := by
  set K := SNormLESNormFDerivOfEqConst V (volume : Measure (Coord 4)) 2
  refine ⟨K ^ 2, fun f hf hc => ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (E := Coord 4) (F := V) volume hf hc (p := 2) (p' := 4)
    one_le_two (by simp) (by norm_num)
  have h4 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := f) (p := 4) (by norm_num)
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := fderiv ℝ f) (p := 2) two_ne_zero
  norm_num at h4 h2 h
  rw [← h4, ← h2]
  refine (pow_le_pow_left' h 4).trans_eq ?_
  push_cast
  ring

/-- The mean of the fourth power is bounded by the norm of `L²_a`, for positive `a`. -/
theorem exists_rpow_lintegral_le (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {a : ℕ} (ha : 0 < a) : ∃ C : ℝ≥0,
      ∀ f : Coord 4 → V, ContDiff ℝ ∞ f → HasCompactSupport f →
        (∫⁻ y, (‖f y‖ₑ ^ 2) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ C * normSq 0 a univ f := by
  obtain ⟨C, hC⟩ := exists_lintegral_pow_four_le V
  refine ⟨C, fun f hf hc => ?_⟩
  have h := hC f (hf.of_le (by simp)) hc
  have h1 : ∫⁻ y, ‖fderiv ℝ f y‖ₑ ^ 2 ≤ normSq 0 a univ f := by
    refine le_trans ?_ (normSq_mono (Nat.succ_le_of_lt ha) _ _)
    rw [Nat.succ_eq_add_one, normSq_succ, normSq_zero_zero, setLIntegral_univ]
    exact le_self_add
  simp only [ENNReal.rpow_two, ← pow_mul]
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num
  gcongr

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The square mean of a product, one of whose factors has three derivatives in square mean. -/
theorem exists_lintegral_mul_le_of_three_le {k : ℕ} (hk : 3 ≤ k) : ∃ C : ℝ≥0,
    ∀ (f : Coord 4 → F) (g : Coord 4 → G), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∫⁻ y, ‖f y‖ₑ ^ 2 * ‖g y‖ₑ ^ 2 ≤ C * (normSq 0 0 univ f * normSq 0 k univ g) := by
  obtain ⟨C, hC⟩ := exists_enorm_sq_le_normSq (F := G) hk one_pos
  refine ⟨C, fun f g hf hg => ?_⟩
  calc _ ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 * (C * normSq 0 k univ g) := by
        gcongr with y
        exact hC g y univ (subset_univ _) hg.contDiffOn
    _ = _ := by
        rw [lintegral_mul_const _ (hf.continuous.enorm.measurable.pow_const 2), normSq_zero_zero,
          setLIntegral_univ]
        ring

/-- Products of smooth functions are smooth. -/
theorem contDiff_bilinear (T : F →L[ℝ] G →L[ℝ] H) {f : Coord 4 → F} {g : Coord 4 → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun y => T (f y) (g y) :=
  (T.contDiff.comp hf).clm_apply hg

section FiniteDimensional

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- The square mean of a product. -/
theorem exists_lintegral_mul_le {a b : ℕ} (h : 3 ≤ a + b) : ∃ C : ℝ≥0,
    ∀ (f : Coord 4 → F) (g : Coord 4 → G), ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫⁻ y, ‖f y‖ₑ ^ 2 * ‖g y‖ₑ ^ 2 ≤ C * (normSq 0 a univ f * normSq 0 b univ g) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨C, hC⟩ := exists_lintegral_mul_le_of_three_le (F := F) (G := G) (k := b) (by omega)
    exact ⟨C, fun f g hf _ hg _ => hC f g hf hg⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨C, hC⟩ := exists_lintegral_mul_le_of_three_le (F := G) (G := F) (k := a) (by omega)
    refine ⟨C, fun f g hf _ hg _ => ?_⟩
    rw [mul_comm (normSq 0 a univ f)]
    exact (lintegral_congr fun y => mul_comm _ _).trans_le (hC g f hg hf)
  obtain ⟨C, hC⟩ := exists_rpow_lintegral_le F ha
  obtain ⟨K, hK⟩ := exists_rpow_lintegral_le G hb
  refine ⟨C * K, fun f g hf hfc hg hgc => ?_⟩
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (hf.continuous.enorm.measurable.pow_const 2).aemeasurable
    (hg.continuous.enorm.measurable.pow_const 2).aemeasurable).trans ?_
  rw [ENNReal.coe_mul, mul_mul_mul_comm]
  exact mul_le_mul' (hC f hf hfc) (hK g hg hgc)

/-- The square mean of the values of a bilinear map. -/
theorem exists_normSq_zero_bilinear_le {a b : ℕ} (h : 3 ≤ a + b) (T : F →L[ℝ] G →L[ℝ] H) :
    ∃ C : ℝ≥0, ∀ (f : Coord 4 → F) (g : Coord 4 → G), ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g → normSq 0 0 univ (fun y => T (f y) (g y)) ≤
        C * (normSq 0 a univ f * normSq 0 b univ g) := by
  obtain ⟨C, hC⟩ := exists_lintegral_mul_le (F := F) (G := G) h
  refine ⟨‖T‖₊ ^ 2 * C, fun f g hf hfc hg hgc => ?_⟩
  rw [normSq_zero_zero, setLIntegral_univ, ENNReal.coe_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (hC f g hf hfc hg hgc) _)
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun y => ?_
  rw [ENNReal.coe_pow, ← mul_pow, ← mul_pow, ← mul_assoc]
  refine pow_le_pow_left' ?_ 2
  simp only [enorm_eq_nnnorm]
  exact_mod_cast T.le_opNorm₂ (f y) (g y)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- **Products in the Sobolev spaces** of functions of four variables. -/
theorem exists_normSq_bilinear_le [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {r a b : ℕ}
    (ha : r ≤ a) (hb : r ≤ b) (h : r + 3 ≤ a + b) (T : F →L[ℝ] G →L[ℝ] H) :
    ∃ C : ℝ≥0, ∀ (f : Coord 4 → F) (g : Coord 4 → G), ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
        normSq 0 r univ (fun y => T (f y) (g y)) ≤ C * (normSq 0 a univ f * normSq 0 b univ g) := by
  induction r generalizing a b F G H with
  | zero => exact exists_normSq_zero_bilinear_le h T
  | succ r ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < a)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < b)
    obtain ⟨C₀, h0⟩ := exists_normSq_zero_bilinear_le (a := a + 1) (b := b + 1) (by omega) T
    obtain ⟨C₁, h1⟩ := ih (a := a + 1) (b := b) (by omega) (by omega) (by omega)
      (T.precompR (Coord 4))
    obtain ⟨C₂, h2⟩ := ih (a := a) (b := b + 1) (by omega) (by omega) (by omega)
      (T.precompL (Coord 4))
    refine ⟨4 * (C₁ + C₂) + C₀, fun f g hf hfc hg hgc => ?_⟩
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hA := contDiff_bilinear (T.precompR (Coord 4)) hf hg'
    have hB := contDiff_bilinear (T.precompL (Coord 4)) hf' hg
    have hd : fderiv ℝ (fun y => T (f y) (g y)) =
        (fun y => T.precompR (Coord 4) (f y) (fderiv ℝ g y)) +
          fun y => T.precompL (Coord 4) (fderiv ℝ f y) (g y) := funext fun y =>
      T.fderiv_of_bilinear (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)
    rw [normSq_succ, hd]
    have h3 := normSq_add_le isOpen_univ (subset_univ _) .univ 0 r hA.contDiffOn hB.contDiffOn
    have h4 := (h1 f _ hf hfc hg' (hgc.fderiv ℝ)).trans (mul_le_mul_right
      (mul_le_mul_right ((normSq_succ b univ g).ge.trans' le_self_add) _) _)
    have h5 := (h2 _ g hf' (hfc.fderiv ℝ) hg hgc).trans (mul_le_mul_right
      (mul_le_mul_left ((normSq_succ a univ f).ge.trans' le_self_add) _) _)
    refine (add_le_add (h3.trans (mul_le_mul_right (add_le_add h4 h5) _))
      (h0 f g hf hfc hg hgc)).trans_eq ?_
    push_cast
    ring

end FiniteDimensional

/-- Cutting off is bounded. -/
theorem exists_normSq_cutOff_le {U : Set (Coord 4)} (hU : IsOpen U) {χ : Coord 4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v U →
      normSq 0 k univ (fun y => χ y • v y) ≤ C * normSq 0 k U v := by
  obtain ⟨C, hC⟩ := exists_normSq_smul_le (F := F) hU hs hc hχ.contDiffOn k
  refine ⟨C, fun v hv => ?_⟩
  have h : normSq 0 k univ (fun y => χ y • v y) = normSq 0 k (tsupport χ) fun y => χ y • v y := by
    rw [SobolevLimits.normSq_zero, SobolevLimits.normSq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setLIntegral_univ, ← lintegral_indicator (isClosed_tsupport χ).measurableSet,
      indicator_eq_self.2 fun y hy => ?_]
    refine tsupport_smul_subset_left χ v (support_iteratedFDeriv_subset (𝕜 := ℝ) j fun h => hy ?_)
    simp [h]
  rw [h]
  exact (hC v hv).trans (mul_le_mul_right (Finset.sum_le_sum fun j _ => lintegral_mono_set hs) _)

section Balls

/-- The norms do not change under translations. -/
theorem normSq_comp_add (k : ℕ) (x : Coord 4) (C : Set (Coord 4)) (v : Coord 4 → F) :
    normSq 0 k ((x + ·) ⁻¹' C) (fun y => v (x + y)) = normSq 0 k C v := by
  simp only [SobolevLimits.normSq_zero, iteratedFDeriv_comp_add_left]
  exact Finset.sum_congr rfl fun j _ => (measurePreserving_add_left volume x)
    |>.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft x)
      (fun z => ‖iteratedFDeriv ℝ j v z‖ₑ ^ 2) C

/-- The norm over a ball is that of the translate over a ball about the origin. -/
theorem normSq_ball (k : ℕ) (x : Coord 4) (r : ℝ) (v : Coord 4 → F) :
    normSq 0 k (ball x r) v = normSq 0 k (ball 0 r) fun y => v (x + y) := by
  rw [← normSq_comp_add k x (ball x r), preimage_add_ball, sub_self]

/-- Products over balls. -/
theorem exists_normSq_bilinear_ball_le [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {k : ℕ}
    (hk : 3 ≤ k) (T : F →L[ℝ] G →L[ℝ] H) {r s : ℝ} (hrs : r < s) : ∃ C : ℝ≥0,
      ∀ (x : Coord 4) (f : Coord 4 → F) (g : Coord 4 → G), ContDiffOn ℝ ∞ f (ball x s) →
        ContDiffOn ℝ ∞ g (ball x s) → normSq 0 k (ball x r) (fun y => T (f y) (g y)) ≤
          C * (normSq 0 k (ball x s) f * normSq 0 k (ball x s) g) := by
  obtain ⟨χ, hχ, hc, hs, -, W, -, hW, hW1⟩ := exists_cutoff (isCompact_closedBall (0 : Coord 4) r)
    isOpen_ball (closedBall_subset_ball hrs)
  obtain ⟨C, hC⟩ := exists_normSq_bilinear_le (a := k) (b := k) le_rfl le_rfl (by omega) T
  obtain ⟨C₁, h1⟩ := exists_normSq_cutOff_le (F := F) isOpen_ball hχ hc hs k
  obtain ⟨C₂, h2⟩ := exists_normSq_cutOff_le (F := G) isOpen_ball hχ hc hs k
  refine ⟨C * (C₁ * C₂), fun x f g hf hg => ?_⟩
  have hx : MapsTo (x + ·) (ball 0 s) (ball x s) := fun y hy => by simpa using hy
  have hf' := hf.comp (contDiff_const.add contDiff_id).contDiffOn hx
  have hg' := hg.comp (contDiff_const.add contDiff_id).contDiffOn hx
  have he : EqOn (fun y => T (f (x + y)) (g (x + y)))
      (fun y => T (χ y • f (x + y)) (χ y • g (x + y))) (ball 0 r) := fun y hy => by
    simp only [hW1 y (hW (ball_subset_closedBall hy)), one_smul]
  rw [normSq_ball, normSq_ball k x s, normSq_ball k x s,
    normSq_congr isOpen_ball Subset.rfl measurableSet_ball he]
  calc _ ≤ normSq 0 k univ fun y => T (χ y • f (x + y)) (χ y • g (x + y)) :=
        Finset.sum_le_sum fun j _ => lintegral_mono_set (subset_univ _)
    _ ≤ _ := hC _ _ (contDiff_smul_of_contDiffOn isOpen_ball hχ hs hf') hc.smul_right
        (contDiff_smul_of_contDiffOn isOpen_ball hχ hs hg') hc.smul_right
    _ ≤ C * ((C₁ * normSq 0 k (ball 0 s) fun y => f (x + y)) *
          (C₂ * normSq 0 k (ball 0 s) fun y => g (x + y))) := by
        gcongr
        exacts [h1 _ hf', h2 _ hg']
    _ = _ := by
        push_cast
        ring

/-- An integral is the mean of the integrals over the balls of a fixed radius. -/
theorem lintegral_ball_inter {D : Set (Coord 4)} {Φ : Coord 4 → ℝ≥0∞}
    (hΦ : AEMeasurable Φ (volume.restrict D)) (r : ℝ) :
    ∫⁻ x, ∫⁻ y in ball x r ∩ D, Φ y = volume (ball (0 : Coord 4) r) * ∫⁻ y in D, Φ y := by
  have h1 (x y : Coord 4) : (ball x r).indicator Φ y = (ball y r).indicator 1 x * Φ y := by
    by_cases h : dist y x < r
    · rw [indicator_of_mem (mem_ball.2 h), indicator_of_mem (mem_ball'.2 h), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (mt mem_ball.1 h), indicator_of_notMem (mt mem_ball'.1 h), zero_mul]
  have h2 (x : Coord 4) :
      ∫⁻ y in ball x r ∩ D, Φ y = ∫⁻ y in D, (ball y r).indicator 1 x * Φ y := by
    rw [← Measure.restrict_restrict measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    exact lintegral_congr fun y => h1 x y
  simp only [h2]
  rw [lintegral_lintegral_swap, ← lintegral_const_mul'' _ hΦ]
  · refine lintegral_congr fun y => ?_
    rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_ball),
      lintegral_indicator_one measurableSet_ball, Measure.addHaar_ball_center]
  · have h3 : (fun p : Coord 4 × Coord 4 => (ball p.2 r).indicator (1 : Coord 4 → ℝ≥0∞) p.1) =
        {p | dist p.1 p.2 < r}.indicator 1 := rfl
    refine AEMeasurable.mul (f := fun p : Coord 4 × Coord 4 => (ball p.2 r).indicator 1 p.1)
      (h3 ▸ (measurable_one.indicator (isOpen_lt (continuous_fst.dist continuous_snd)
        continuous_const).measurableSet).aemeasurable) hΦ.comp_snd

/-- A norm is the mean of the norms over the balls of a fixed radius. -/
theorem lintegral_normSq_ball_inter {U D : Set (Coord 4)} (hU : IsOpen U) (hD : MeasurableSet D)
    (hDU : D ⊆ U) {v : Coord 4 → F} (hv : ContDiffOn ℝ ∞ v U) (k : ℕ) (r : ℝ) :
    ∫⁻ x, normSq 0 k (ball x r ∩ D) v = volume (ball (0 : Coord 4) r) * normSq 0 k D v := by
  have h {C : Set (Coord 4)} (hC : MeasurableSet C) (hCU : C ⊆ U) : normSq 0 k C v =
      ∫⁻ z in C, ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j v z‖ₑ ^ 2 := by
    simpa using normSq_eq_lintegral hU hCU hC 0 k hv
  simp only [h (measurableSet_ball.inter hD) (inter_subset_right.trans hDU), h hD hDU]
  refine lintegral_ball_inter (Finset.aemeasurable_fun_sum _ fun j _ => ?_) r
  simpa using aemeasurable_iteratedFDeriv hU hDU hD 0 hv j

/-- **The product with a function whose norms over balls are bounded** is a bounded operator. -/
theorem exists_normSq_bilinear_le_of_ball [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {k : ℕ}
    (hk : 3 ≤ k) (T : F →L[ℝ] G →L[ℝ] H) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0,
      ∀ (f : Coord 4 → F) (g : Coord 4 → G) (U D D' : Set (Coord 4)) (c : ℝ≥0), IsOpen U →
        D' ⊆ U → MeasurableSet D → MeasurableSet D' → ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
          (∀ z ∈ D, ∀ x ∈ ball z r, ball x (2 * r) ⊆ D' ∧ normSq 0 k (ball x (2 * r)) f ≤ c) →
            normSq 0 k D (fun y => T (f y) (g y)) ≤ C * (c * normSq 0 k D' g) := by
  obtain ⟨C, hC⟩ := exists_normSq_bilinear_ball_le hk T (by linarith : r < 2 * r)
  have h0 : volume (ball (0 : Coord 4) r) ≠ 0 := (measure_ball_pos _ _ hr).ne'
  have h1 : volume (ball (0 : Coord 4) r) ≠ ⊤ := measure_ball_lt_top.ne
  have h2 : volume (ball (0 : Coord 4) (2 * r)) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨((volume (ball (0 : Coord 4) r))⁻¹ * volume (ball (0 : Coord 4) (2 * r))).toNNReal * C,
    fun f g U D D' c hU hDU hD hD' hf hg h => ?_⟩
  have hDD : D ⊆ D' := fun z hz => (h z hz z (mem_ball_self hr)).1 (mem_ball_self (by positivity))
  have hT : ContDiffOn ℝ ∞ (fun y => T (f y) (g y)) U :=
    (T.contDiff.comp_contDiffOn hf).clm_apply hg
  have h3 (x : Coord 4) : normSq 0 k (ball x r ∩ D) (fun y => T (f y) (g y)) ≤
      C * (c * normSq 0 k (ball x (2 * r) ∩ D') g) := by
    rcases (ball x r ∩ D).eq_empty_or_nonempty with he | ⟨z, hzx, hz⟩
    · simp [he, normSq]
    · obtain ⟨h4, h5⟩ := h z hz x (mem_ball_comm.1 hzx)
      rw [inter_eq_left.2 h4]
      exact (Finset.sum_le_sum fun j _ => lintegral_mono_set inter_subset_left).trans
        ((hC x f g (hf.mono (h4.trans hDU)) (hg.mono (h4.trans hDU))).trans (by gcongr))
  have h4 := lintegral_mono h3 (μ := volume)
  rw [lintegral_normSq_ball_inter hU hD (hDD.trans hDU) hT,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_normSq_ball_inter hU hD' hDU hg, ENNReal.mul_le_iff_le_inv h0 h1] at h4
  refine h4.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0) h2)]
  ring

end Balls

end FarTopology.Excision
