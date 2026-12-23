/-
Embeddings and interpolation for the jet norms along a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Morrey
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.Manifold.SobolevEmbedding.CompactProduct

/-!
# Embeddings and interpolation

On a closed connected framed three-manifold one derivative in square mean bounds the norms of
`L⁴` and `L⁶`, the derivatives of class `L⁴` bound the supremum, so two derivatives in square mean
do, and each order lies geometrically between its neighbours.

* `FarTopology.InstantonClosed.exists_l4Norm_le`: the embeddings.
* `FarTopology.InstantonClosed.exists_norm_le_four`, `exists_norm_le_jetNorm`: the supremum.
* `FarTopology.InstantonClosed.exists_jetNorm_sq_le`: the interpolation.
* `FarTopology.InstantonClosed.exists_l4Norm_deriv_le`: the derivatives in `L⁴`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Manifold Module

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V]

/-- The norm of `L⁴` for the volume of a frame. -/
def l4Norm (e : ι → (x : M) → TangentSpace I x) (f : M → V) : ℝ :=
  (eLpNorm f 4 (frameVolume e)).toReal

omit [BoundarylessManifold I M] [CompactSpace M] in
/-- The norm of `L⁴` is not negative. -/
theorem l4Norm_nonneg (f : M → V) : 0 ≤ l4Norm e f :=
  ENNReal.toReal_nonneg

omit [BoundarylessManifold I M] in
/-- The fourth power of the norm of `L⁴`. -/
theorem l4Norm_pow (he : IsLocalFrameOn I E ∞ e univ) {f : M → V} (hf : Continuous f) :
    l4Norm e f ^ 4 = ∫ x, ‖f x‖ ^ 4 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hm : MemLp f 4 (frameVolume e) :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ (4 : ℝ) ∂frameVolume e := integral_nonneg fun _ => by positivity
  rw [l4Norm, hm.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_natCast,
    ← Real.rpow_mul hI]
  norm_num

variable [NormedSpace ℝ V]

omit [BoundarylessManifold I M] in
/-- The integral of the fourth powers of the derivatives is below the sum of the norms. -/
theorem integral_derivFour_rpow_le (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    (∫ x, derivFour e f x ∂frameVolume e) ^ (1 / 4 : ℝ) ≤
      ∑ i, l4Norm e (frameDeriv e i f) := by
  have hc : ∀ i, Continuous (frameDeriv e i f) := fun i => (contMDiff_frameDeriv' he i hf).continuous
  have h0 : 0 ≤ ∑ i, l4Norm e (frameDeriv e i f) := Finset.sum_nonneg fun _ _ => l4Norm_nonneg _
  have h1 : ∫ x, derivFour e f x ∂frameVolume e ≤ (∑ i, l4Norm e (frameDeriv e i f)) ^ 4 := by
    have h2 : ∫ x, derivFour e f x ∂frameVolume e = ∑ i, l4Norm e (frameDeriv e i f) ^ 4 := by
      simp only [derivFour, l4Norm_pow he (hc _)]
      exact integral_finsetSum _ fun i _ => integrable_of_continuous he ((hc i).norm.pow 4)
    rw [h2, show (∑ i, l4Norm e (frameDeriv e i f)) ^ 4 =
      ∑ i, l4Norm e (frameDeriv e i f) * (∑ j, l4Norm e (frameDeriv e j f)) ^ 3 by
        rw [← Finset.sum_mul]; ring]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show l4Norm e (frameDeriv e i f) ^ 4 =
      l4Norm e (frameDeriv e i f) * l4Norm e (frameDeriv e i f) ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l4Norm_nonneg _)
      (Finset.single_le_sum (f := fun j => l4Norm e (frameDeriv e j f))
        (fun _ _ => l4Norm_nonneg _) (Finset.mem_univ i)) 3) (l4Norm_nonneg _)
  refine (Real.rpow_le_rpow (integral_nonneg (derivFour_nonneg f)) h1 (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

variable [FiniteDimensional ℝ V]

/-- The supremum of a function and the derivatives of class `L⁴`. -/
theorem exists_norm_le_four [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ∀ x, ‖f x‖ ≤ C * (meanNorm e f + ∑ i, l4Norm e (frameDeriv e i f)) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_le_four (V := V) he hE
  set v := (frameVolume e).real univ with hv
  have hv0 : 0 < v :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 fun h => by
      exact (IsOpen.measure_pos (frameVolume e) isOpen_univ univ_nonempty).ne' (by simp [h]))
      (measure_ne_top _ _)
  refine ⟨2 * C + 2 * Real.sqrt (1 / v), by positivity, fun f hf x => ?_⟩
  set N := ∑ i, l4Norm e (frameDeriv e i f)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => l4Norm_nonneg _
  have hpt : ∀ y, ‖f x‖ ^ 2 ≤ 2 * ‖f y‖ ^ 2 + 2 * (C * N) ^ 2 := fun y => by
    have h1 : ‖f x‖ ≤ ‖f y‖ + C * N := by
      have h2 := (norm_le_norm_add_norm_sub' (f x) (f y))
      have h3 := (hC f (hf.of_le (by simp)) x y).trans
        (mul_le_mul_of_nonneg_left (integral_derivFour_rpow_le he hf) hC0)
      linarith
    nlinarith [norm_nonneg (f x), sq_nonneg (‖f y‖ - C * N)]
  have hint := integral_mono (integrable_const _) (((integrable_of_continuous he
    (hf.continuous.norm.pow 2)).const_mul 2).add (integrable_const _)) hpt
  rw [integral_const, integral_add' ((integrable_of_continuous he
    (hf.continuous.norm.pow 2)).const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, ← hv, smul_eq_mul, smul_eq_mul] at hint
  simp only [Pi.pow_apply, ← meanNorm_sq he hf.continuous] at hint
  set L := meanNorm e f
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have h4 : ‖f x‖ ^ 2 ≤ (2 * (C * N) + 2 * (Real.sqrt (1 / v) * L)) ^ 2 := by
    have h5 : ‖f x‖ ^ 2 ≤ 2 * (1 / v) * L ^ 2 + 2 * (C * N) ^ 2 := by
      rw [show 2 * (1 / v) * L ^ 2 + 2 * (C * N) ^ 2 =
        (2 * L ^ 2 + v * (2 * (C * N) ^ 2)) / v by field_simp, le_div_iff₀ hv0]
      linarith
    have h6 : 2 * (1 / v) * L ^ 2 = 2 * (Real.sqrt (1 / v) * L) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    nlinarith [mul_nonneg (mul_nonneg hC0 hN) (mul_nonneg (Real.sqrt_nonneg (1 / v)) hL)]
  have h7 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4
  nlinarith [mul_nonneg hC0 hL, mul_nonneg (Real.sqrt_nonneg (1 / v)) hN]

variable [T2Space M]

/-- One derivative in square mean bounds the norm of `L⁴`, and, interpolated with the norm in
square mean, with the exponents `1/4` and `3/4`. -/
theorem exists_l4Norm_le (he : IsLocalFrameOn I E ∞ e univ) (hE : finrank ℝ E = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      l4Norm e f ≤ C * jetNorm e 1 f ∧
      l4Norm e f ≤ C * (meanNorm e f ^ (1 / 4 : ℝ) * jetNorm e 1 f ^ (3 / 4 : ℝ)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨C₄, hC₄⟩ := SobolevEmbedding.exists_eLpNorm_le_sobolev (V := V) hE he
    (p := 4) (by norm_num)
  obtain ⟨C₆, hC₆⟩ := SobolevEmbedding.exists_eLpNorm_le_sobolev (V := V) hE he
    (p := 6) le_rfl
  refine ⟨C₄ + (C₆ : ℝ) ^ (3 / 4 : ℝ), by positivity, fun f hf => ?_⟩
  have hw : ∀ i, IsWeakFrameDeriv he i f (frameDeriv e i f) := fun i =>
    isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp))
  have hm := memLp_two_of_continuous he hf.continuous
  have hd := fun i => memLp_two_of_continuous he (contMDiff_frameDeriv' he i hf).continuous
  set A := eLpNorm f 2 (frameVolume e) + ∑ i, eLpNorm (frameDeriv e i f) 2 (frameVolume e)
  have hAt : A ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨hm.eLpNorm_ne_top, (ENNReal.sum_lt_top.2 fun i _ => (hd i).eLpNorm_lt_top).ne⟩
  have hA : A.toReal = jetNorm e 1 f := by
    rw [ENNReal.toReal_add hm.eLpNorm_ne_top (ENNReal.sum_lt_top.2 fun i _ =>
      (hd i).eLpNorm_lt_top).ne, ENNReal.toReal_sum fun i _ => (hd i).eLpNorm_ne_top]
    rfl
  obtain ⟨-, h4⟩ := hC₄ f _ hm hd hw
  obtain ⟨h6m, h6⟩ := hC₆ f _ hm hd hw
  have hH : 0 ≤ jetNorm e 1 f := jetNorm_nonneg 1 f
  have hC6' : 0 ≤ (C₆ : ℝ) ^ (3 / 4 : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hAt) h4
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hA] at h
    rw [add_mul]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hC6' hH))
  · have h := (SobolevEmbedding.eLpNorm_four_le_interpolation hm.1).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h6 (by norm_num)))
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hm.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hAt))) h
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.coe_toReal, hA, Real.mul_rpow C₆.coe_nonneg hH] at h'
    have hP : 0 ≤ meanNorm e f ^ (1 / 4 : ℝ) * jetNorm e 1 f ^ (3 / 4 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (ENNReal.toReal_nonneg) _) (Real.rpow_nonneg hH _)
    rw [add_mul]
    refine (h'.trans_eq ?_).trans (le_add_of_nonneg_left (mul_nonneg C₄.coe_nonneg hP))
    simp only [meanNorm]
    ring

/-- Two derivatives in square mean bound the supremum. -/
theorem exists_norm_le_jetNorm [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ∀ x, ‖f x‖ ≤ C * jetNorm e 2 f := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_four (V := V) he hE
  obtain ⟨D, hD0, hD⟩ := exists_l4Norm_le (V := V) he hE
  refine ⟨C * (1 + D), by positivity, fun f hf x => (hC f hf x).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  calc meanNorm e f + ∑ i, l4Norm e (frameDeriv e i f)
      ≤ meanNorm e f + ∑ i, D * jetNorm e 1 (frameDeriv e i f) :=
        add_le_add le_rfl
          (Finset.sum_le_sum fun i _ => (hD _ (contMDiff_frameDeriv' he i hf)).1)
    _ ≤ (1 + D) * jetNorm e 2 f := by
        rw [← Finset.mul_sum, show jetNorm e 2 f =
          meanNorm e f + ∑ i, jetNorm e 1 (frameDeriv e i f) from rfl]
        have hm : 0 ≤ meanNorm e f := ENNReal.toReal_nonneg
        nlinarith [mul_nonneg hD0 hm,
          Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            jetNorm_nonneg (e := e) 1 (frameDeriv e i f)]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ V] [T2Space M] in
/-- A square of a finite sum of numbers that are not negative. -/
theorem sq_add_sum_le {κ : Type*} [Fintype κ] (a : ℝ) (b : κ → ℝ) :
    (a + ∑ i, b i) ^ 2 ≤ 2 * a ^ 2 + 2 * (Fintype.card κ * ∑ i, b i ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := b)
  simp only [Finset.card_univ] at h
  nlinarith [sq_nonneg (a - ∑ i, b i)]

/-- The derivatives in square mean lie between the function and the second derivatives. -/
theorem exists_jetNorm_one_sq_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (he : IsLocalFrameOn I E ∞ e univ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → W,
      ContMDiff I 𝓘(ℝ, W) ∞ f → jetNorm e 1 f ^ 2 ≤ C * (meanNorm e f * jetNorm e 2 f) := by
  have := isLocallyFiniteMeasure_frameVolume he
  choose R hR using fun i => isCompact_univ.exists_bound_of_continuousOn
    (continuous_frameDivergence he i).continuousOn
  refine ⟨2 + 2 * (Fintype.card ι * ∑ i, (1 + |R i|)), by positivity, fun f hf => ?_⟩
  set L := meanNorm e f
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hb : ∀ i, meanNorm e (frameDeriv e i f) ^ 2 ≤ (1 + |R i|) * (L * jetNorm e 2 f) := by
    intro i
    have hi := contMDiff_frameDeriv' he i hf
    set g := fun x => frameDeriv e i (frameDeriv e i f) x +
      frameDivergence he i x • frameDeriv e i f x
    have hgc : Continuous g := (contMDiff_frameDeriv' he i hi).continuous.add
      ((continuous_frameDivergence he i).smul hi.continuous)
    have hgle : meanNorm e g ≤ (1 + |R i|) * jetNorm e 2 f := by
      refine (meanNorm_add_le he (contMDiff_frameDeriv' he i hi).continuous
        ((continuous_frameDivergence he i).smul hi.continuous)).trans ?_
      rw [add_mul, one_mul]
      refine add_le_add ?_ ?_
      · exact (jetNorm_frameDeriv_le 0 _ i).trans (jetNorm_frameDeriv_le 1 f i)
      · refine (meanNorm_le_mul he hi.continuous (abs_nonneg _) fun x => ?_).trans
          (mul_le_mul_of_nonneg_left ((jetNorm_mono zero_le_one _).trans (jetNorm_frameDeriv_le 1 f i))
            (abs_nonneg _))
        rw [Pi.smul_apply', norm_smul]
        exact mul_le_mul_of_nonneg_right ((hR i x (mem_univ x)).trans (le_abs_self _))
          (norm_nonneg _)
    have h1 : meanNorm e (frameDeriv e i f) ^ 2 = -∫ x, ⟪f x, g x⟫ ∂frameVolume e := by
      rw [meanNorm_sq he hi.continuous]
      simp only [← real_inner_self_eq_norm_sq]
      exact Manifold.FrameDiracType.integral_inner_frameDeriv he i hf hi
        (HasCompactSupport.of_compactSpace _)
    have hm := memLp_two_of_continuous he hf.continuous
    have hm' := memLp_two_of_continuous he hgc
    have h2 : -∫ x, ⟪f x, g x⟫ ∂frameVolume e ≤ L * meanNorm e g := by
      have h3 := (neg_le_abs _).trans (abs_real_inner_le_norm (hm.toLp f) (hm'.toLp g))
      rw [Lp.norm_toLp, Lp.norm_toLp, L2.inner_def] at h3
      refine le_trans (le_of_eq (congrArg Neg.neg (integral_congr_ae ?_))) h3
      filter_upwards [hm.coeFn_toLp, hm'.coeFn_toLp] with x a b
      rw [a, b]
    calc meanNorm e (frameDeriv e i f) ^ 2 ≤ L * meanNorm e g := h1 ▸ h2
      _ ≤ L * ((1 + |R i|) * jetNorm e 2 f) := mul_le_mul_of_nonneg_left hgle hL
      _ = _ := by ring
  have hL2 : L ^ 2 ≤ L * jetNorm e 2 f := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (jetNorm_mono (Nat.zero_le 2) f) hL
  refine (sq_add_sum_le L fun i => meanNorm e (frameDeriv e i f)).trans ?_
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
  rw [← Finset.sum_mul] at hs
  have hs' := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 * Fintype.card ι by positivity)
  nlinarith

/-- **Interpolation.** Each order lies geometrically between its neighbours. -/
theorem exists_jetNorm_sq_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (he : IsLocalFrameOn I E ∞ e univ) : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → W,
      ContMDiff I 𝓘(ℝ, W) ∞ f → jetNorm e (k + 1) f ^ 2 ≤ C * (jetNorm e k f * jetNorm e (k + 2) f)
  | 0 => exists_jetNorm_one_sq_le he
  | k + 1 => by
    obtain ⟨C, hC0, hC⟩ := exists_jetNorm_sq_le (W := W) he k
    refine ⟨2 + 2 * (Fintype.card ι * (Fintype.card ι * C)), by positivity, fun f hf => ?_⟩
    refine (sq_add_sum_le (meanNorm e f) fun i => jetNorm e (k + 1) (frameDeriv e i f)).trans ?_
    set P := jetNorm e (k + 1) f * jetNorm e (k + 3) f
    have h1 : meanNorm e f ^ 2 ≤ P := by
      rw [sq]
      exact mul_le_mul (meanNorm_le_jetNorm _ f) (meanNorm_le_jetNorm _ f) ENNReal.toReal_nonneg
        (jetNorm_nonneg _ _)
    have h2 : ∀ i, jetNorm e (k + 1) (frameDeriv e i f) ^ 2 ≤ C * P := fun i =>
      (hC _ (contMDiff_frameDeriv' he i hf)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (jetNorm_frameDeriv_le k f i) (jetNorm_frameDeriv_le (k + 2) f i)
          (jetNorm_nonneg _ _) (jetNorm_nonneg _ _)) hC0)
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hs' := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 * Fintype.card ι by positivity)
    nlinarith

/-- The derivatives in `L⁴`, between the first and the second order. -/
theorem exists_l4Norm_deriv_le (he : IsLocalFrameOn I E ∞ e univ) (hE : finrank ℝ E = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ i,
      l4Norm e (frameDeriv e i f) ≤ C * (jetNorm e 1 f ^ (1 / 4 : ℝ) * jetNorm e 2 f ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_l4Norm_le (V := V) he hE
  refine ⟨C, hC0, fun f hf i => ((hC _ (contMDiff_frameDeriv' he i hf)).2).trans
    (mul_le_mul_of_nonneg_left ?_ hC0)⟩
  exact mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg (jetNorm_frameDeriv_le 0 f i) (by norm_num))
    (Real.rpow_le_rpow (jetNorm_nonneg _ _) (jetNorm_frameDeriv_le 1 f i) (by norm_num))
    (Real.rpow_nonneg (jetNorm_nonneg _ _) _) (Real.rpow_nonneg (jetNorm_nonneg _ _) _)

end FarTopology.InstantonClosed

end
