/-
The Sobolev embedding on a manifold with torus ends.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.Manifold.JetCutoff
import Canon.Lemmas.Manifold.SobolevEmbedding.CompactProduct
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.EndBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The Sobolev embedding on the manifold of a datum

The manifold of a datum is not compact, but its ends are flat in their coordinates.  A function
supported on the ends, read in the coordinates and cut off to a few cells of the periods, obeys
the inequality of Gagliardo, Nirenberg and Sobolev of the model space, and one cell sees all of
its norm of `L⁶`.  With the embedding in a compact set this bounds the norms of `L⁶` and `L⁴` of
every function of class `L²_1` by its norm in that space.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_eLpNorm_six_le`: functions of class
  `L²_1`.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_eLpNorm_four_le_jet`: jets, in `L⁴` and
  in `L⁶`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Manifold.SobolevEmbedding MeasureTheory Module Filter Function

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

section Product

variable {X V : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The norms in square mean of a product with a bounded function and of its derivative. -/
private theorem eLpNorm_leibniz_le {θ : X → ℝ} {a : Fin 3 → X → ℝ} {B : ℝ≥0}
    (hθ : ∀ x, |θ x| ≤ 1) (ha : ∀ i x, |a i x| ≤ B) (hθm : AEStronglyMeasurable θ ν)
    (ham : ∀ i, AEStronglyMeasurable (a i) ν) {f : X → V} {g : Fin 3 → X → V}
    (hf : AEStronglyMeasurable f ν) (hg : ∀ i, AEStronglyMeasurable (g i) ν) :
    eLpNorm (fun x => θ x • f x) 2 ν + ∑ i, eLpNorm (fun x => θ x • g i x + a i x • f x) 2 ν ≤
      (1 + 3 * B : ℝ≥0) * (eLpNorm f 2 ν + ∑ i, eLpNorm (g i) 2 ν) := by
  have h1 : ∀ q : X → V, eLpNorm (fun x => θ x • q x) 2 ν ≤ eLpNorm q 2 ν := fun q =>
    eLpNorm_mono fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ x)
  have h2 : ∀ i, eLpNorm (fun x => a i x • f x) 2 ν ≤ B * eLpNorm f 2 ν := fun i => by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    rw [nnnorm_smul]
    exact mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.1 (by simpa using ha i x)) zero_le
  calc eLpNorm (fun x => θ x • f x) 2 ν + ∑ i, eLpNorm (fun x => θ x • g i x + a i x • f x) 2 ν
      ≤ eLpNorm f 2 ν + ∑ i, (eLpNorm (g i) 2 ν + B * eLpNorm f 2 ν) :=
        add_le_add (h1 f) (Finset.sum_le_sum fun i _ =>
          (eLpNorm_add_le (hθm.smul (hg i)) ((ham i).smul hf) one_le_two).trans
            (add_le_add (h1 (g i)) (h2 i)))
    _ = eLpNorm f 2 ν + ∑ i, eLpNorm (g i) 2 ν + 3 * B * eLpNorm f 2 ν := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_mul, add_mul, one_mul]
        exact add_le_add le_rfl (mul_le_mul' (by norm_num) le_self_add)

end Product

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- An end in its coordinates is smooth. -/
theorem contMDiff_endMap (i : Fin P.numEnds) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (P.endMap i (d.endCoord i)) :=
  (P.isLocalDiffeomorph_torusEnd i).contMDiff.comp
    (contMDiff_torusCover.comp (d.endCoord i).contDiff.contMDiff)

/-- Before the start of an end the exhaustion is not positive. -/
theorem exhaustion_endMap_nonpos (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : y 2 ≤ 0) :
    d.exhaustion (P.endMap i (d.endCoord i) y) ≤ 0 := by
  by_contra h
  obtain ⟨j, p, hp, hpe⟩ := (d.exhaustion_pos_iff _).1 (not_le.1 h)
  obtain rfl : j = i := by_contra fun hji =>
    disjoint_left.1 (P.disjoint_torusEnd hji) ⟨p, hpe⟩ ⟨_, rfl⟩
  rw [(P.isOpenEmbedding_torusEnd j).injective hpe] at hp
  have h2 := d.endCoord_two j y
  simp only [torusCover] at hp
  linarith

/-- An end in its coordinates fills an open set. -/
theorem isOpen_endImage (i : Fin P.numEnds) :
    IsOpen (P.endMap i (d.endCoord i) '' {y | 0 < y 2}) := by
  have h : P.endMap i (d.endCoord i) '' {y | 0 < y 2} = P.torusEnd i '' {p | 0 < p.2} := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy =>
      ⟨torusCover (d.endCoord i y), ?_, rfl⟩) ?_
    · show 0 < d.endCoord i y 2
      rwa [d.endCoord_two]
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨v, rfl⟩ := surjective_torusCover p
      refine ⟨(d.endCoord i).symm v, ?_, by simp [endMap, endCollar]⟩
      have h2 := d.endCoord_two i ((d.endCoord i).symm v)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h2
      show 0 < (d.endCoord i).symm v 2
      rw [← h2]
      exact hp
  rw [h]
  exact (P.isOpenEmbedding_torusEnd i).isOpenMap _ (isOpen_lt continuous_const continuous_snd)

/-- An end in its coordinates is injective on a cell of the periods. -/
theorem injOn_endMap (i : Fin P.numEnds) (p q : ℝ) :
    InjOn (P.endMap i (d.endCoord i))
      {y | d.endCoord i y 0 ∈ Ico p (p + 1) ∧ d.endCoord i y 1 ∈ Ico q (q + 1)} := by
  intro y hy z hz h
  have h' := (P.isOpenEmbedding_torusEnd i).injective h
  simp only [torusCover, Prod.mk.injEq] at h'
  obtain ⟨⟨h0, h1⟩, h2⟩ := h'
  have key : ∀ {s t c : ℝ}, s ∈ Ico c (c + 1) → t ∈ Ico c (c + 1) →
      Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) → s = t :=
    fun {s t c} hs ht he => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
      have hk' : s = t + k := mul_left_cancel₀
        (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (by linarith [hk])
      have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      simpa [hk0] using hk'
  refine (d.endCoord i).injective (funext fun j => ?_)
  fin_cases j
  exacts [key hy.1 hz.1 h0, key hy.2 hz.2 h1, h2]

/-- The coordinate fields of the ends differ from the frame by matrices of determinant `±1`. -/
private theorem exists_endMatrix :
    ∃ A : P.carrier → Matrix (Fin 3) (Fin 3) ℝ, (∀ x, |(A x).det| = 1) ∧
      ∀ (i : Fin P.numEnds) (y : Fin 3 → ℝ), 0 < y 2 → ∀ k,
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (d.endCoord i)) y (Pi.single k 1) =
          ∑ l, A (P.endMap i (d.endCoord i) y) k l •
            d.frame l (P.endMap i (d.endCoord i) y) := by
  classical
  refine ⟨fun x => if 0 < d.exhaustion x then axisTurn (direction d.isFrame d.endField x) else 1,
    fun x => ?_, fun i y hy k => ?_⟩
  · dsimp only
    split_ifs with hx
    · simp [(axisTurn_orthogonal (d.direction_two x hx)
        (d.isRotatedFlatRegion.sum_direction_sq x hx)).2]
    · simp
  · refine (d.mfderiv_endMap i y hy k).trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [← d.exhaustion_endMap i hy] at hy
    simp only [if_pos hy]

/-- The volume along an end: coordinates on which it is injective carry Lebesgue measure. -/
private theorem map_restrict_endMap (i : Fin P.numEnds) {D : Set (Fin 3 → ℝ)}
    (hD : MeasurableSet D) (hpos : D ⊆ {y | 0 < y 2})
    (hinj : InjOn (P.endMap i (d.endCoord i)) D) :
    (frameVolume d.frame).restrict (P.endMap i (d.endCoord i) '' D) =
      (volume.restrict D).map (P.endMap i (d.endCoord i)) := by
  set Φ := P.endMap i (d.endCoord i)
  have hm : Measurable Φ := (d.contMDiff_endMap i).continuous.measurable
  obtain ⟨A, hA, hd⟩ := d.exists_endMatrix
  ext t ht
  rw [Measure.restrict_apply ht, Measure.map_apply hm ht, Measure.restrict_apply (hm ht),
    inter_comm t, ← image_inter_preimage, inter_comm (Φ ⁻¹' t)]
  exact frameVolume_image_of_coordinateMap d.isFrame
    (isOpen_lt continuous_const (continuous_apply 2)) (fun y hy => d.mdifferentiableAt_endMap i hy)
    hA (hd i) (hD.inter (hm ht)) (inter_subset_left.trans hpos) (hinj.mono inter_subset_left)

/-- Lebesgue measure on nine cells of an end is at most nine times the volume. -/
private theorem map_restrict_cells_le (i : Fin P.numEnds) :
    (volume.restrict {y : Fin 3 → ℝ | 0 < y 2 ∧ d.endCoord i y 0 ∈ Ico (-1 : ℝ) 2 ∧
        d.endCoord i y 1 ∈ Ico (-1 : ℝ) 2}).map (P.endMap i (d.endCoord i)) ≤
      (9 : ℝ≥0∞) • frameVolume d.frame := by
  have hc : ∀ k, Measurable fun y => d.endCoord i y k := fun k =>
    ((continuous_apply k).comp (d.endCoord i).continuous).measurable
  have hB : MeasurableSet {y : Fin 3 → ℝ | 0 < y 2 ∧ d.endCoord i y 0 ∈ Ico (-1 : ℝ) 2 ∧
      d.endCoord i y 1 ∈ Ico (-1 : ℝ) 2} :=
    (measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
      ((hc 0 measurableSet_Ico).inter (hc 1 measurableSet_Ico))
  have hcov : ∀ {s : ℝ}, s ∈ Ico (-1 : ℝ) 2 →
      ∃ j : Fin 3, s ∈ Ico ((j : ℝ) - 1) ((j : ℝ) - 1 + 1) := fun {s} hs => by
    rcases lt_or_ge s 0 with h | h
    · exact ⟨0, by simp [hs.1, h]⟩
    rcases lt_or_ge s 1 with h' | h'
    · exact ⟨1, by simp [h, h']⟩
    · exact ⟨2, by norm_num [h', hs.2]⟩
  obtain ⟨A, hA, hd⟩ := d.exists_endMatrix
  refine (map_restrict_le_nsmul_frameVolume d.isFrame
    (isOpen_lt continuous_const (continuous_apply 2)) (fun y hy => d.mdifferentiableAt_endMap i hy)
    hA (hd i) (mapsTo_univ _ _) hB (fun y hy => hy.1)
    (P := fun j : Fin 3 × Fin 3 =>
      {y | d.endCoord i y 0 ∈ Ico ((j.1 : ℝ) - 1) ((j.1 : ℝ) - 1 + 1) ∧
        d.endCoord i y 1 ∈ Ico ((j.2 : ℝ) - 1) ((j.2 : ℝ) - 1 + 1)})
    (fun j => (hc 0 measurableSet_Ico).inter (hc 1 measurableSet_Ico)) (fun y hy => ?_)
    fun j => (d.injOn_endMap i _ _).mono inter_subset_right).2.trans (le_of_eq ?_)
  · obtain ⟨j, hj⟩ := hcov hy.2.1
    obtain ⟨k, hk⟩ := hcov hy.2.2
    exact mem_iUnion.2 ⟨(j, k), hj, hk⟩
  · rw [Measure.restrict_univ, ENNReal.smul_def]
    norm_num

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The inequality on one end** for functions supported where the exhaustion is at least one. -/
private theorem exists_eLpNorm_six_le_end [FiniteDimensional ℝ V] (i : Fin P.numEnds) :
    ∃ C : ℝ≥0, ∀ w : P.carrier → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ w → HasCompactSupport w →
      (∀ x, d.exhaustion x < 1 → w x = 0) →
      eLpNorm ((P.endMap i (d.endCoord i) '' {y | 0 < y 2}).indicator w) 6
          (frameVolume d.frame) ≤
        C * (eLpNorm w 2 (frameVolume d.frame) +
          ∑ l, eLpNorm (frameDeriv d.frame l w) 2 (frameVolume d.frame)) := by
  classical
  set Φ := P.endMap i (d.endCoord i) with hΦdef
  have hΦ := d.contMDiff_endMap i
  set A := d.endCoord i
  -- the cut off of the cells
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1, 4 / 3, one_pos, by norm_num⟩
  obtain ⟨Cβ, hCβ⟩ := (β.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (β.contDiff.continuous_fderiv one_ne_zero)
  set L : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k =>
    (ContinuousLinearMap.proj k).comp (A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
  set χ : (Fin 3 → ℝ) → ℝ := fun y => β (L 0 y) * β (L 1 y)
  have hχs : ContDiff ℝ ∞ χ :=
    (β.contDiff.comp (L 0).contDiff).mul (β.contDiff.comp (L 1).contDiff)
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (mul_nonneg β.nonneg β.nonneg)]
    exact mul_le_one₀ β.le_one β.nonneg β.le_one
  set Cχ : ℝ := |Cβ| * ‖L 0‖ + |Cβ| * ‖L 1‖
  have hdχ : ∀ y, ‖fderiv ℝ χ y‖ ≤ Cχ := fun y => by
    have hk : ∀ k, HasFDerivAt (fun y => β (L k y)) ((fderiv ℝ β (L k y)).comp (L k)) y := fun k =>
      ((β.contDiff (n := 1)).differentiable one_ne_zero (L k y)).hasFDerivAt.comp y
        (L k).hasFDerivAt
    have hb : ∀ k, ‖(fderiv ℝ β (L k y)).comp (L k)‖ ≤ |Cβ| * ‖L k‖ := fun k =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hCβ _).trans (le_abs_self _)) (norm_nonneg _))
    rw [((hk 0).fun_mul (hk 1)).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg β.nonneg,
      abs_of_nonneg β.nonneg, add_comm]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans (hb 0))
      ((mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans (hb 1))
  -- the constants
  set K : ℝ≥0 := (3 + Cχ).toNNReal
  set c : ℝ≥0∞ := (9 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hc_top : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by norm_num)
  set S₀ := SNormLESNormFDerivOfEqConst V (volume : Measure (Fin 3 → ℝ)) (2 : ℝ≥0)
  refine ⟨S₀ * K * c.toNNReal, fun w hw hwc hw0 => ?_⟩
  set ν := frameVolume d.frame
  set G : (Fin 3 → ℝ) → V := fun y => χ y • w (Φ y)
  have hwΦ : ContDiff ℝ ∞ (w ∘ Φ) := contMDiff_iff_contDiff.1 (hw.comp hΦ)
  have hGs : ContDiff ℝ 1 G := (hχs.smul hwΦ).of_le (by simp)
  -- where the reading lives
  set B := {y : Fin 3 → ℝ | 0 < y 2 ∧ A y 0 ∈ Ico (-1 : ℝ) 2 ∧ A y 1 ∈ Ico (-1 : ℝ) 2}
  have hβ : tsupport (β : ℝ → ℝ) ⊆ Ioo (-1) 2 := by
    rw [β.tsupport_eq, Real.closedBall_eq_Icc]
    exact fun s hs => ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩
  have hB0 : ∀ y ∉ B, G =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    by_cases h2 : 0 < y 2
    · have hk : ∀ k, A y k ∉ Ico (-1 : ℝ) 2 → ∀ᶠ z in 𝓝 y, β (L k z) = 0 := fun k hk =>
        (L k).continuous.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1
          fun h => hk ⟨(hβ h).1.le, (hβ h).2⟩)
      rcases not_and_or.1 (fun h => hy ⟨h2, h⟩) with h | h <;>
        filter_upwards [hk _ h] with z hz <;> simp only [G, χ, hz, zero_mul, mul_zero, zero_smul]
    · filter_upwards [(d.contMDiff_exhaustion.continuous.comp hΦ.continuous).continuousAt.eventually
        (isOpen_Iio.mem_nhds ((d.exhaustion_endMap_nonpos i (not_lt.1 h2)).trans_lt one_pos))]
        with z hz
      show χ z • w (Φ z) = 0
      rw [hw0 (Φ z) hz, smul_zero]
  obtain ⟨R, hR⟩ := (hwc.isCompact.image d.contMDiff_exhaustion.continuous).bddAbove
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.intro
      (isCompact_Icc (a := (![-1, -1, 0] : Fin 3 → ℝ)) (b := ![2, 2, R]) |>.image A.symm.continuous)
      fun y hy => by_contra fun h => hy ⟨A y, ?_, A.symm_apply_apply y⟩
    obtain ⟨h2, h0, h1⟩ : y ∈ B := of_not_not fun h' => h (hB0 y h').eq_of_nhds
    have hs : Φ y ∈ tsupport w := subset_tsupport w fun h' => h (by simp [G, h'])
    have hyR : y 2 ≤ R := by
      rw [← d.exhaustion_endMap i h2]
      exact hR ⟨_, hs, rfl⟩
    have h3 : A y 2 = y 2 := d.endCoord_two i y
    constructor <;> intro k <;> fin_cases k <;> simp <;>
      linarith [h0.1, h0.2, h1.1, h1.2]
  -- its derivative
  set h : P.carrier → ℝ := fun x => ‖w x‖ + ∑ l, ‖frameDeriv d.frame l w x‖
  have hh0 : ∀ x, 0 ≤ h x := fun x => by positivity
  have hdG : ∀ y, ‖fderiv ℝ G y‖ ≤ ‖B.indicator (fun z => (K : ℝ) * h (Φ z)) y‖ := fun y => by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg K) (hh0 (Φ y)))]
      have hd : ∀ k, ‖fderiv ℝ (w ∘ Φ) y (Pi.single k 1)‖ ≤
          ∑ l, ‖frameDeriv d.frame l w (Φ y)‖ := fun k => by
        refine (le_of_eq (congrArg norm (d.fderiv_comp_endMap i hy.1
          (hw.mdifferentiableAt (by simp)) k))).trans ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun l _ => ?_))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (d.abs_axisTurn_le _ k l)
      have hD : ‖fderiv ℝ (w ∘ Φ) y‖ ≤ 3 * ∑ l, ‖frameDeriv d.frame l w (Φ y)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        conv_lhs => rw [pi_eq_sum_univ' v]
        simp only [map_sum, map_smul]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
          (le_of_eq (?_ : ∑ _k : Fin 3, ‖v‖ * ∑ l, ‖frameDeriv d.frame l w (Φ y)‖ = _)))
        · rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm v k) (hd k) (norm_nonneg _) (norm_nonneg _)
        · rw [Fin.sum_univ_three]
          ring
      rw [show fderiv ℝ G y = _ from fderiv_fun_smul ((hχs.differentiable (by simp)) y)
        ((hwΦ.differentiable (by simp)) y)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
      have h1 := mul_le_mul (hdχ y) (le_refl ‖(w ∘ Φ) y‖) (norm_nonneg _)
        ((norm_nonneg _).trans (hdχ y))
      have h2 := (mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)).trans hD
      have hK : (K : ℝ) = 3 + Cχ := Real.coe_toNNReal _ (by positivity)
      have hC0 : 0 ≤ Cχ := by positivity
      show _ ≤ (K : ℝ) * (‖w (Φ y)‖ + ∑ l, ‖frameDeriv d.frame l w (Φ y)‖)
      rw [hK]
      simp only [Function.comp_def] at h1 h2 ⊢
      nlinarith [norm_nonneg (w (Φ y)), Finset.sum_nonneg
        (fun l (_ : l ∈ Finset.univ) => norm_nonneg (frameDeriv d.frame l w (Φ y))), h1, h2]
    · rw [indicator_of_notMem hy, norm_zero, norm_le_zero_iff]
      rw [(hB0 y hy).fderiv_eq, fderiv_fun_const]
      rfl
  -- one cell sees the whole end
  set D := {y : Fin 3 → ℝ | 0 < y 2 ∧ A y 0 ∈ Ico (0 : ℝ) (0 + 1) ∧ A y 1 ∈ Ico (0 : ℝ) (0 + 1)}
  have hc : ∀ k, Measurable fun y => A y k := fun k =>
    ((continuous_apply k).comp A.continuous).measurable
  have hD : MeasurableSet D := (measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
    ((hc 0 measurableSet_Ico).inter (hc 1 measurableSet_Ico))
  have himg : Φ '' {y | 0 < y 2} = Φ '' D := by
    refine (image_subset_iff.2 fun y hy => ?_).antisymm (image_mono fun y hy => hy.1)
    set k : ℤ × ℤ := (-⌊A y 0⌋, -⌊A y 1⌋)
    set y' := y + A.symm ![(k.1 : ℝ), k.2, 0]
    have hA' : A y' = A y + ![(k.1 : ℝ), k.2, 0] := by simp [y']
    have h2 : y' 2 = y 2 := by
      have h : A y' 2 = A y 2 := by simp [hA']
      rwa [d.endCoord_two, d.endCoord_two] at h
    exact ⟨y', ⟨by rw [h2]; exact hy,
      ⟨by simp [hA', k, Int.floor_le], by simp [hA', k]; linarith [Int.lt_floor_add_one (A y 0)]⟩,
      ⟨by simp [hA', k, Int.floor_le],
        by simp [hA', k]; linarith [Int.lt_floor_add_one (A y 1)]⟩⟩, d.endMap_add_period i k y⟩
  have hS : MeasurableSet (Φ '' {y | 0 < y 2}) := (d.isOpen_endImage i).measurableSet
  have hm : Measurable Φ := hΦ.continuous.measurable
  have hdc : ∀ l, Continuous (frameDeriv d.frame l w) := fun l => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame l).continuous hw (by simp)
  have hwn : AEStronglyMeasurable (fun x => ‖w x‖) ν := hw.continuous.norm.aestronglyMeasurable
  have hln : ∀ l, AEStronglyMeasurable (fun x => ‖frameDeriv d.frame l w x‖) ν :=
    fun l => (hdc l).norm.aestronglyMeasurable
  have hhc : Continuous h :=
    hw.continuous.norm.add (continuous_finsetSum _ fun l _ => (hdc l).norm)
  have hh : eLpNorm h 2 ν ≤ eLpNorm w 2 ν + ∑ l, eLpNorm (frameDeriv d.frame l w) 2 ν := by
    refine (eLpNorm_add_le hwn ((continuous_finsetSum _ fun l _ => (hdc l).norm)
      |>.aestronglyMeasurable) one_le_two).trans (add_le_add (eLpNorm_norm w).le ?_)
    rw [show (fun x => ∑ l, ‖frameDeriv d.frame l w x‖) =
      ∑ l, fun x => ‖frameDeriv d.frame l w x‖ from (funext fun x => by simp)]
    exact (eLpNorm_sum_le (fun l _ => hln l) one_le_two).trans
      (Finset.sum_le_sum fun l _ => (eLpNorm_norm _).le)
  have hGNS : eLpNorm G 6 volume ≤ S₀ * eLpNorm (fderiv ℝ G) 2 volume := by
    simpa [S₀] using eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure (Fin 3 → ℝ))) hGs hGc
      (p := 2) (p' := 6) one_le_two (by simp) (by simp; norm_num)
  have hBm : MeasurableSet B := (measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
    ((hc 0 measurableSet_Ico).inter (hc 1 measurableSet_Ico))
  have hfd : eLpNorm (fderiv ℝ G) 2 volume ≤ K * (c * eLpNorm h 2 ν) := by
    refine (eLpNorm_mono hdG).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hBm]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := h ∘ Φ) (c := K)
      (ae_of_all _ fun z => (nnnorm_mul _ _).trans_le ?_) 2).trans ?_
    · simp
    refine mul_le_mul_right ?_ _
    rw [← eLpNorm_map_measure hhc.aestronglyMeasurable hm.aemeasurable]
    refine (eLpNorm_mono_measure _ (d.map_restrict_cells_le i)).trans (le_of_eq ?_)
    rw [eLpNorm_smul_measure_of_ne_zero (by norm_num), smul_eq_mul]
  calc eLpNorm ((Φ '' {y | 0 < y 2}).indicator w) 6 ν
      = eLpNorm (w ∘ Φ) 6 (volume.restrict D) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hS, himg,
          d.map_restrict_endMap i hD (fun y hy => hy.1)
            ((d.injOn_endMap i 0 0).mono fun y hy => hy.2),
          eLpNorm_map_measure hw.continuous.aestronglyMeasurable hm.aemeasurable]
    _ = eLpNorm G 6 (volume.restrict D) := eLpNorm_congr_ae <| (ae_restrict_iff' hD).2 <|
        ae_of_all _ fun y hy => by
          have h1 : ∀ k, A y k ∈ Ico (0 : ℝ) (0 + 1) → β (L k y) = 1 := fun k hk =>
            β.one_of_mem_closedBall <| by
              rw [Real.closedBall_eq_Icc]
              show A y k ∈ Icc _ _
              constructor <;> norm_num <;> linarith [hk.1, hk.2]
          show w (Φ y) = χ y • w (Φ y)
          rw [show χ y = 1 by simp only [χ, h1 0 hy.2.1, h1 1 hy.2.2, one_mul], one_smul]
    _ ≤ S₀ * (K * (c * eLpNorm h 2 ν)) :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (hGNS.trans (mul_le_mul_right hfd _))
    _ ≤ _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal hc_top, mul_assoc, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hh _) _) _


/-- The derivatives of a function of the exhaustion. -/
private theorem exists_abs_frameDeriv_comp_le :
    ∃ B : ℝ≥0, ∀ (a : ℝ) (i : Fin 3) (x : P.carrier),
      |frameDeriv d.frame i (fun y => Real.smoothTransition (a - d.exhaustion y)) x| ≤ B ∧
        |frameDeriv d.frame i (fun y => 1 - Real.smoothTransition (a - d.exhaustion y)) x| ≤ B := by
  have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hst.continuous_deriv le_rfl).continuousOn
  have hst' : ∀ t, |deriv Real.smoothTransition t| ≤ |C| := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hC t ht).trans (le_abs_self _)
    rcases not_and_or.1 ht with h | h
    · rw [(show Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) by
        filter_upwards [isOpen_Iio.mem_nhds (not_le.1 h)] with s hs using
          Real.smoothTransition.zero_of_nonpos hs.le).deriv_eq]
      simp
    · rw [(show Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) by
        filter_upwards [isOpen_Ioi.mem_nhds (not_le.1 h)] with s hs using
          Real.smoothTransition.one_of_one_le hs.le).deriv_eq]
      simp
  obtain ⟨M, hM⟩ := ((d.isCompact_le 1).image (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i).continuous
      d.contMDiff_exhaustion (by simp)).abs)).bddAbove
  have hτ : ∀ x i, |frameDeriv d.frame i d.exhaustion x| ≤ max M 1 := fun x i => by
    by_cases hx : d.exhaustion x ≤ 1
    · exact (Finset.single_le_sum (f := fun i => |frameDeriv d.frame i d.exhaustion x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
          ((hM ⟨x, hx, rfl⟩).trans (le_max_left _ _))
    · rw [d.abs_frameDeriv_eq x (by linarith [not_le.1 hx])]
      exact le_max_of_le_right (by split_ifs <;> norm_num)
  have hcomp : ∀ {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → (∀ t, |deriv φ t| ≤ |C|) → ∀ i x,
      |frameDeriv d.frame i (fun y => φ (d.exhaustion y)) x| ≤ |C| * max M 1 :=
    fun {φ} hφ hφ' i x => by
      have hd : DifferentiableAt ℝ φ (d.exhaustion x) := hφ.differentiable one_ne_zero _
      have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).comp x
        (d.contMDiff_exhaustion.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
      have h2 : frameDeriv d.frame i (fun y => φ (d.exhaustion y)) x =
          fderiv ℝ φ (d.exhaustion x) (frameDeriv d.frame i d.exhaustion x) :=
        congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (d.frame i x)) h1
      rw [h2, fderiv_eq_smul_deriv, smul_eq_mul, abs_mul, mul_comm]
      exact mul_le_mul (hφ' _) (hτ x i) (abs_nonneg _) (abs_nonneg _)
  refine ⟨(|C| * max M 1).toNNReal, fun a i x => ?_⟩
  rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (le_max_of_le_right zero_le_one))]
  refine ⟨hcomp (hst.comp (contDiff_const.sub contDiff_id)) (fun t => ?_) i x,
    hcomp (contDiff_const.sub (hst.comp (contDiff_const.sub contDiff_id))) (fun t => ?_) i x⟩
  · simpa [comp_def, deriv_comp_const_sub] using hst' (a - t)
  · simpa [comp_def, deriv_comp_const_sub] using hst' (a - t)

/-- **The inequality for smooth functions with compact support.** -/
private theorem exists_eLpNorm_six_le_smooth [FiniteDimensional ℝ V] :
    ∃ C : ℝ≥0, ∀ w : P.carrier → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ w → HasCompactSupport w →
      eLpNorm w 6 (frameVolume d.frame) ≤ C * (eLpNorm w 2 (frameVolume d.frame) +
        ∑ l, eLpNorm (frameDeriv d.frame l w) 2 (frameVolume d.frame)) := by
  obtain ⟨B, hB⟩ := d.exists_abs_frameDeriv_comp_le
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_six_le_of_compact (V := V) finrank_euclideanSpace_fin
    d.isFrame (d.isCompact_le 2)
  choose Ce hCe using d.exists_eLpNorm_six_le_end (V := V)
  refine ⟨(C₀ + ∑ i, Ce i) * (1 + 3 * B), fun w hw hwc => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  set ν := frameVolume d.frame
  set θ : P.carrier → ℝ := fun x => Real.smoothTransition (2 - d.exhaustion x)
  set θ' : P.carrier → ℝ := fun x => 1 - θ x
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).comp_contMDiff
      d.contMDiff_exhaustion
  have hθ' : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' := contMDiff_const.sub hθ
  have hei := fun l => (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame l).continuous
  have hdw : ∀ l, Continuous (frameDeriv d.frame l w) := fun l =>
    continuous_frameDeriv (hei l) hw (by simp)
  have hdθ : ∀ l, Continuous (frameDeriv d.frame l θ) := fun l =>
    continuous_frameDeriv (hei l) hθ (by simp)
  set N := eLpNorm w 2 ν + ∑ l, eLpNorm (frameDeriv d.frame l w) 2 ν
  -- a piece of the function
  have hpiece : ∀ {a : P.carrier → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ a → (∀ x, |a x| ≤ 1) →
      (∀ l x, |frameDeriv d.frame l a x| ≤ B) →
      eLpNorm (fun x => a x • w x) 2 ν +
        ∑ l, eLpNorm (frameDeriv d.frame l fun x => a x • w x) 2 ν ≤
        (1 + 3 * B : ℝ≥0) * N := fun {a} ha ha1 hda => by
    have hd : ∀ l, frameDeriv d.frame l (fun x => a x • w x) = fun x =>
        a x • frameDeriv d.frame l w x + frameDeriv d.frame l a x • w x := fun l => funext fun x =>
      frameDeriv_fun_smul d.frame l (ha.mdifferentiableAt (by simp))
        (hw.mdifferentiableAt (by simp))
    simp only [hd]
    exact eLpNorm_leibniz_le ha1 hda ha.continuous.aestronglyMeasurable
      (fun l => (continuous_frameDeriv (hei l) ha (by simp)).aestronglyMeasurable)
      hw.continuous.aestronglyMeasurable fun l => (hdw l).aestronglyMeasurable
  have hst : ∀ t, |Real.smoothTransition t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg t], Real.smoothTransition.le_one t⟩
  have hs1 := hpiece hθ (fun x => hst _) fun l x => (hB 2 l x).1
  have hs2 := hpiece hθ' (fun x => abs_le.2
    ⟨by linarith [Real.smoothTransition.le_one (2 - d.exhaustion x)],
      by linarith [Real.smoothTransition.nonneg (2 - d.exhaustion x)]⟩) fun l x => (hB 2 l x).2
  set u : P.carrier → V := fun x => θ x • w x
  set v : P.carrier → V := fun x => θ' x • w x
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u := hθ.smul hw
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ v := hθ'.smul hw
  have h1 : eLpNorm u 6 ν ≤ C₀ * ((1 + 3 * B : ℝ≥0) * N) :=
    (hC₀ u (fun l => frameDeriv d.frame l u)
      (hu.continuous.memLp_of_hasCompactSupport hwc.smul_left)
      (fun l => (continuous_frameDeriv (hei l) hu (by simp)).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hwc.smul_left fun x hx =>
          frameDeriv_eq_zero_of_notMem_tsupport d.frame l hx))
      (fun l => isWeakFrameDeriv_frameDeriv d.isFrame l (hu.of_le (by simp)))
      fun x hx => by
        simp [u, θ, Real.smoothTransition.zero_of_nonpos
          (show 2 - d.exhaustion x ≤ 0 by linarith [not_le.1 (show ¬d.exhaustion x ≤ 2 from hx)])]
        ).trans (mul_le_mul_right hs1 _)
  have hv0 : ∀ x, d.exhaustion x < 1 → v x = 0 := fun x hx => by
    simp [v, θ', θ, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2 - d.exhaustion x by linarith)]
  set S := fun i => P.endMap i (d.endCoord i) '' {y | 0 < y 2}
  have h2 : eLpNorm v 6 ν ≤ (∑ i, Ce i : ℝ≥0) * ((1 + 3 * B : ℝ≥0) * N) := by
    refine (eLpNorm_mono (g := ∑ i, fun x => ‖(S i).indicator v x‖) fun x => ?_).trans ?_
    · rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      by_cases hx : 0 < d.exhaustion x
      · obtain ⟨i, y, hy, rfl⟩ := d.exists_endMap_eq hx
        refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun i _ => norm_nonneg _)
          (Finset.mem_univ i))
        rw [indicator_of_mem (show P.endMap i (d.endCoord i) y ∈ S i from ⟨y, hy, rfl⟩)]
      · rw [hv0 x (by linarith [not_lt.1 hx]), norm_zero]
        exact Finset.sum_nonneg fun i _ => norm_nonneg _
    refine (eLpNorm_sum_le (fun i _ => ((hv.continuous.aestronglyMeasurable.indicator
      (d.isOpen_endImage i).measurableSet)).norm) (by norm_num)).trans ?_
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [eLpNorm_norm]
    exact (hCe i v hv (hwc.smul_left) hv0).trans (mul_le_mul_right hs2 _)
  calc eLpNorm w 6 ν = eLpNorm (u + v) 6 ν := by
        refine congrArg (eLpNorm · 6 ν) (funext fun x => ?_)
        simp [u, v, θ', sub_smul]
    _ ≤ eLpNorm u 6 ν + eLpNorm v 6 ν :=
        eLpNorm_add_le hu.continuous.aestronglyMeasurable hv.continuous.aestronglyMeasurable
          (by norm_num)
    _ ≤ _ := (add_le_add h1 h2).trans (le_of_eq (by push_cast; ring))

/-- **The Sobolev embedding in `L⁶`** for functions of class `L²_1`. -/
theorem exists_eLpNorm_six_le [FiniteDimensional ℝ V] :
    ∃ C : ℝ≥0, ∀ (f : P.carrier → V) (g : Fin 3 → P.carrier → V),
      MemLp f 2 (frameVolume d.frame) → (∀ l, MemLp (g l) 2 (frameVolume d.frame)) →
      (∀ l, IsWeakFrameDeriv d.isFrame l f (g l)) →
      eLpNorm f 6 (frameVolume d.frame) ≤ C * (eLpNorm f 2 (frameVolume d.frame) +
        ∑ l, eLpNorm (g l) 2 (frameVolume d.frame)) := by
  obtain ⟨B, hB⟩ := d.exists_abs_frameDeriv_comp_le
  obtain ⟨C, hC⟩ := d.exists_eLpNorm_six_le_smooth (V := V)
  refine ⟨C * (1 + 3 * B), fun f g hf hg hfg => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  set ν := frameVolume d.frame
  set θ : ℕ → P.carrier → ℝ := fun m x => Real.smoothTransition ((m : ℝ) - d.exhaustion x)
  have hθ : ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (θ m) := fun m =>
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).comp_contMDiff
      d.contMDiff_exhaustion
  have hθ1 : ∀ m x, |θ m x| ≤ 1 := fun m x =>
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg ((m : ℝ) - d.exhaustion x)],
      Real.smoothTransition.le_one _⟩
  have hdθ : ∀ m l, Continuous (frameDeriv d.frame l (θ m)) := fun m l => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame l).continuous (hθ m) (by simp)
  -- the inequality for each cut off
  have hm : ∀ m, eLpNorm (fun x => θ m x • f x) 6 ν ≤
      (C * (1 + 3 * B) : ℝ≥0) * (eLpNorm f 2 ν + ∑ l, eLpNorm (g l) 2 ν) := fun m => by
    set F : P.carrier → V := fun x => θ m x • f x
    set F' : Fin 3 → P.carrier → V := fun l x =>
      θ m x • g l x + frameDeriv d.frame l (θ m) x • f x
    have hθf : ∀ q : P.carrier → V, MemLp q 2 ν → MemLp (fun x => θ m x • q x) 2 ν := fun q hq =>
      hq.of_le ((hθ m).continuous.aestronglyMeasurable.smul hq.aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 m x))
    have hF' : ∀ l, MemLp (F' l) 2 ν := fun l => (hθf _ (hg l)).add <|
      hf.of_le_mul (c := B) ((hdθ m l).aestronglyMeasurable.smul hf.aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hB m l x).1 (norm_nonneg _))
    have hK : ∀ x ∉ {x | d.exhaustion x ≤ m}, θ m x = 0 ∧ ∀ l, frameDeriv d.frame l (θ m) x = 0 :=
      fun x hx => ⟨Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 (show
          ¬d.exhaustion x ≤ m from hx)]),
        fun l => frameDeriv_eq_zero_of_notMem_tsupport d.frame l fun h => hx <|
          closure_minimal (fun z (hz : θ m z ≠ 0) => show d.exhaustion z ≤ m from
            le_of_not_gt fun hlt => hz (Real.smoothTransition.zero_of_nonpos (by linarith)))
            (isClosed_le d.contMDiff_exhaustion.continuous continuous_const) h⟩
    obtain ⟨w, hw, hwc, hwF, hwF'⟩ := exists_seq_contMDiff_tendsto_of_compact d.isFrame
      (d.isCompact_le m) (hθf f hf) hF'
      (fun l => (hfg l).smul_left (hθ m) (hdθ m l) (hf.locallyIntegrable one_le_two))
      (fun x hx => by simp [(hK x hx).1]) (fun l x hx => by simp [F', (hK x hx).1, (hK x hx).2 l])
    have hwm : ∀ k, AEStronglyMeasurable (w k) ν := fun k => (hw k).continuous.aestronglyMeasurable
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hwm
      (hθf f hf).aestronglyMeasurable hwF).exists_seq_tendsto_ae
    set ε : ℕ → ℝ≥0∞ := fun k =>
      eLpNorm (w k - F) 2 ν + ∑ l, eLpNorm (frameDeriv d.frame l (w k) - F' l) 2 ν
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa using hwF.add (tendsto_finsetSum _ fun l _ => hwF' l)
    have hb : ∀ j, eLpNorm (w (ns j)) 6 ν ≤
        C * (eLpNorm F 2 ν + ∑ l, eLpNorm (F' l) 2 ν + ε (ns j)) := fun j => by
      refine (hC _ (hw _) (hwc _)).trans (mul_le_mul_right ?_ _)
      have htri : ∀ {p q : P.carrier → V}, AEStronglyMeasurable p ν → AEStronglyMeasurable q ν →
          eLpNorm p 2 ν ≤ eLpNorm q 2 ν + eLpNorm (p - q) 2 ν := fun {p q} hp hq => by
        simpa using eLpNorm_add_le hq (hp.sub hq) one_le_two
      refine (add_le_add (htri (hwm _) (hθf f hf).aestronglyMeasurable)
        (Finset.sum_le_sum fun l _ => htri
          (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame l).continuous
            (hw _) (by simp)).aestronglyMeasurable (hF' l).aestronglyMeasurable)).trans
              (le_of_eq ?_)
      simp only [ε, F, Finset.sum_add_distrib]
      ring
    have ht : Tendsto (fun j => (C : ℝ≥0∞) * (eLpNorm F 2 ν + ∑ l, eLpNorm (F' l) 2 ν + ε (ns j)))
        atTop (𝓝 ((C : ℝ≥0∞) * (eLpNorm F 2 ν + ∑ l, eLpNorm (F' l) 2 ν))) := by
      simpa using ENNReal.Tendsto.const_mul
        (tendsto_const_nhds.add (hε.comp hns.tendsto_atTop)) (Or.inr ENNReal.coe_ne_top)
    refine ((Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => hwm (ns j)) F hae).trans
      ((liminf_le_liminf (Eventually.of_forall hb)).trans ht.liminf_eq.le)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (eLpNorm_leibniz_le (hθ1 m) (fun l x => (hB m l x).1)
      (hθ m).continuous.aestronglyMeasurable (fun l => (hdθ m l).aestronglyMeasurable)
      hf.aestronglyMeasurable fun l => (hg l).aestronglyMeasurable) _
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun m => (hθ m).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) f
    (ae_of_all _ fun x => ?_)).trans
      ((liminf_le_liminf (Eventually.of_forall hm)).trans tendsto_const_nhds.liminf_eq.le)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈d.exhaustion x + 1⌉₊] with m hm'
  have : d.exhaustion x + 1 ≤ m := Nat.ceil_le.1 hm'
  simp [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ (m : ℝ) - d.exhaustion x by linarith)]

/-- **The Sobolev embeddings in `L⁴` and `L⁶`** for jets of class `L²_1`. -/
theorem exists_eLpNorm_four_le_jet [FiniteDimensional ℝ V] :
    ∃ S : ℝ≥0, ∀ J : ↥(frameSobolevJets V d.isFrame),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume d.frame) ≤ S * ENNReal.ofReal ‖J‖ ∧
        eLpNorm (fun x => (J.1 x).1) 6 (frameVolume d.frame) ≤ S * ENNReal.ofReal ‖J‖ := by
  obtain ⟨C, hC⟩ := d.exists_eLpNorm_six_le (V := V)
  refine ⟨max 1 (4 * C), fun J => ?_⟩
  set ν := frameVolume d.frame
  have hJ : ENNReal.ofReal ‖J‖ = eLpNorm (J.1 : P.carrier → V × (Fin 3 → V)) 2 ν := by
    rw [show ‖J‖ = ‖J.1‖ from rfl, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hf := (ContinuousLinearMap.fst ℝ V (Fin 3 → V)).comp_memLp' (Lp.memLp J.1)
  have hg : ∀ l, MemLp (fun x => (J.1 x).2 l) 2 ν := fun l =>
    ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ V (Fin 3 → V))).comp_memLp'
      (Lp.memLp J.1)
  have hf2 : eLpNorm (fun x => (J.1 x).1) 2 ν ≤ ENNReal.ofReal ‖J‖ :=
    hJ ▸ eLpNorm_mono fun x => norm_fst_le _
  have hg2 : ∀ l, eLpNorm (fun x => (J.1 x).2 l) 2 ν ≤ ENNReal.ofReal ‖J‖ := fun l =>
    hJ ▸ eLpNorm_mono fun x => (norm_le_pi_norm _ l).trans (norm_snd_le _)
  have h6 : eLpNorm (fun x => (J.1 x).1) 6 ν ≤ (max 1 (4 * C) : ℝ≥0) * ENNReal.ofReal ‖J‖ := by
    refine (hC _ _ hf hg J.2).trans ((mul_le_mul_right (add_le_add hf2
      (Finset.sum_le_sum fun l _ => hg2 l)) _).trans ?_)
    refine le_of_eq_of_le ?_ (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right 1 (4 * C))) _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨?_, h6⟩
  set S : ℝ≥0∞ := ((max 1 (4 * C) : ℝ≥0) : ℝ≥0∞)
  calc eLpNorm (fun x => (J.1 x).1) 4 ν
      ≤ eLpNorm (fun x => (J.1 x).1) 2 ν ^ (1 / 4 : ℝ) *
          eLpNorm (fun x => (J.1 x).1) 6 ν ^ (3 / 4 : ℝ) :=
        eLpNorm_four_le_interpolation hf.aestronglyMeasurable
    _ ≤ (S * ENNReal.ofReal ‖J‖) ^ (1 / 4 : ℝ) * (S * ENNReal.ofReal ‖J‖) ^ (3 / 4 : ℝ) := by
        refine mul_le_mul' (ENNReal.rpow_le_rpow (hf2.trans (le_mul_of_one_le_left' ?_))
          (by norm_num)) (ENNReal.rpow_le_rpow h6 (by norm_num))
        exact ENNReal.one_le_coe_iff.2 (le_max_left _ _)
    _ = S * ENNReal.ofReal ‖J‖ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
