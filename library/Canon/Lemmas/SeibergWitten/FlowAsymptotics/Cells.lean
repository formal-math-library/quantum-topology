/-
A ball of a finite-dimensional space is covered by few small convex cells.
-/
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Few small cells

A ball of a normed space of dimension `d` is covered by at most `C nᵈ` disjoint convex cells of
diameter at most `C / n` and of volume at least `1 / (C nᵈ)`, the boxes of a fine unit partition in
the coordinates of a basis.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_cells`: the cells.
-/

open scoped Topology ENNReal NNReal
open Set Module BoxIntegral MeasureTheory

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- The Haar measure of a basis is the volume in the coordinates. -/
theorem addHaar_preimage_equivFunL {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) : b.addHaar (b.equivFunL ⁻¹' S) = volume S := by
  classical
  have h : b.map b.equivFunL.toLinearEquiv = Pi.basisFun ℝ ι :=
    Basis.eq_of_apply_eq fun i => by simp [Basis.equivFunL, Finsupp.single_eq_pi_single]
  rw [← Measure.map_apply b.equivFunL.continuous.measurable hS, Basis.map_addHaar, h,
    ← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, Basis.addHaar]

/-- **Few small cells** cover a ball: at most `C nᵈ` disjoint convex sets of diameter at most
`C / n` and of volume at least `1 / (C nᵈ)`, in dimension `d`. -/
theorem exists_cells (p : E) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ n : ℕ, n ≠ 0 → ∃ s : Finset (Set E),
      (s.card : ℝ) ≤ C * n ^ finrank ℝ E ∧ (s : Set (Set E)).PairwiseDisjoint id ∧
      Metric.ball p r ⊆ ⋃ B ∈ s, B ∧ ∀ B ∈ s, Convex ℝ B ∧ (interior B).Nonempty ∧
        MeasurableSet B ∧ B ⊆ Metric.closedBall p (2 * r) ∧
          (∀ a ∈ B, ∀ x ∈ B, ‖x - a‖ ≤ (C / n : ℝ≥0)) ∧
            1 ≤ C * n ^ finrank ℝ E * (finBasis ℝ E).addHaar B := by
  classical
  set Φ := (finBasis ℝ E).equivFunL
  set K : ℝ≥0 := ‖(Φ.symm : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E)‖₊
  obtain ⟨k, hk⟩ := exists_nat_gt (K / r)
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hk
    exact absurd hk (not_lt.2 (by positivity))
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ y ∈ Metric.ball p r, ‖Φ y‖ ≤ a := by
    obtain ⟨a, ha⟩ := exists_nat_ge (‖(Φ : E →L[ℝ] Fin (finrank ℝ E) → ℝ)‖ * (‖p‖ + r))
    refine ⟨a, fun y hy => ((Φ : E →L[ℝ] Fin (finrank ℝ E) → ℝ).le_opNorm y).trans
      ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans ha)⟩
    exact (norm_lt_of_mem_ball hy).le
  refine ⟨max ((3 * k * (a + 1)) ^ finrank ℝ E) K, fun n hn => ?_⟩
  have hN : NeZero (n * k) := ⟨mul_ne_zero hn hk0⟩
  set N := n * k
  set cell : (Fin (finrank ℝ E) → ℤ) → Set E := fun ν => Φ ⁻¹' (unitPartition.box N ν : Set _)
  have hcell {ν y} : y ∈ cell ν ↔ unitPartition.index N (Φ y) = ν := unitPartition.mem_box_iff_index
  set T := (Fintype.piFinset fun _ : Fin (finrank ℝ E) =>
    Finset.Icc (-(N * (a + 1) : ℤ)) (N * (a + 1))).filter
      fun ν => (cell ν ∩ Metric.ball p r).Nonempty
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN.pos
  refine ⟨T.image cell, ?_, ?_, fun y hy => ?_, fun B hB => ?_⟩
  · have h1 : (T.image cell).card ≤ (3 * N * (a + 1)) ^ finrank ℝ E := by
      refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
      rw [Fintype.card_piFinset_const, Int.card_Icc]
      refine Nat.pow_le_pow_left ?_ _
      have h2 : 1 ≤ N * (a + 1) := Nat.mul_pos hN.pos a.succ_pos
      have h3 : ((N * (a + 1) + 1 - -(N * (a + 1)) : ℤ)).toNat = 2 * (N * (a + 1)) + 1 := by
        zify
        rw [sub_neg_eq_add, Int.toNat_of_nonneg (by positivity)]
        ring
      calc _ = 2 * (N * (a + 1)) + 1 := h3
        _ ≤ 3 * (N * (a + 1)) := by omega
        _ = _ := (mul_assoc _ _ _).symm
    refine (Nat.cast_le.2 h1).trans ?_
    have h2 : ((3 * N * (a + 1) : ℕ) : ℝ) = 3 * k * (a + 1) * n := by
      simp only [N]
      push_cast
      ring
    rw [Nat.cast_pow, h2, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast le_max_left ((3 * (k : ℝ≥0) * (a + 1)) ^ finrank ℝ E) K
  · intro B hB B' hB' hne
    obtain ⟨ν, -, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨ν', -, rfl⟩ := Finset.mem_image.1 hB'
    exact disjoint_left.2 fun y hy hy' =>
      hne (congrArg cell ((hcell.1 hy).symm.trans (hcell.1 hy')))
  · refine mem_iUnion₂.2 ⟨cell (unitPartition.index N (Φ y)), Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, y, hcell.2 rfl, hy⟩), hcell.2 rfl⟩
    have h1 : |Φ y i| ≤ a := (norm_le_pi_norm (Φ y) i).trans (ha y hy)
    rw [unitPartition.index_apply, Finset.mem_Icc]
    have h2 : |(N : ℝ) * Φ y i| ≤ N * a := by
      rw [abs_mul, abs_of_pos hN0]
      exact mul_le_mul_of_nonneg_left h1 hN0.le
    have h3 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN.pos
    constructor
    · refine le_sub_iff_add_le.2 ((Int.cast_le (R := ℝ)).1 (le_trans ?_ (Int.le_ceil _)))
      push_cast
      linarith [(abs_le.1 h2).1]
    · refine sub_le_iff_le_add.2 (Int.ceil_le.2 ?_)
      push_cast
      linarith [(abs_le.1 h2).2]
  · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨y, hy, hyr⟩ := (Finset.mem_filter.1 hν).2
    have hpi : (unitPartition.box N ν : Set (Fin (finrank ℝ E) → ℝ)) =
        univ.pi fun i => Ioc ((ν i : ℝ) / N) ((ν i + 1) / N) := Box.coe_eq_pi _
    have h1 : ∀ a ∈ cell ν, ∀ x ∈ cell ν, ‖x - a‖ ≤ K / N := by
      intro a ha x hx
      have h2 : ‖Φ x - Φ a‖ ≤ 1 / N := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have h3 := unitPartition.mem_box_iff.1 ha i
        have h4 := unitPartition.mem_box_iff.1 hx i
        rw [add_div] at h3 h4
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      have h3 := (Φ.symm : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E).le_opNorm (Φ x - Φ a)
      rw [ContinuousLinearEquiv.coe_coe, map_sub, Φ.symm_apply_apply, Φ.symm_apply_apply] at h3
      refine h3.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq ?_)
      rw [mul_one_div]
      rfl
    have hkN : (k : ℝ) ≤ N := Nat.cast_le.2 (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hn))
    have hnN : (n : ℝ) ≤ N := Nat.cast_le.2 (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hk0))
    refine ⟨?_, ?_, Φ.continuous.measurable (unitPartition.box N ν).measurableSet_coe,
      fun x hx => ?_, fun a ha x hx => (h1 a ha x hx).trans ?_, ?_⟩
    · refine Convex.linear_preimage (𝕜 := ℝ) ?_ (Φ : E →ₗ[ℝ] Fin (finrank ℝ E) → ℝ)
      rw [hpi]
      exact convex_pi fun i _ => convex_Ioc _ _
    · obtain ⟨z, hz⟩ :
          (interior (unitPartition.box N ν : Set (Fin (finrank ℝ E) → ℝ))).Nonempty := by
        rw [hpi, interior_pi_set finite_univ]
        refine univ_pi_nonempty_iff.2 fun i => ?_
        rw [interior_Ioc]
        exact nonempty_Ioo.2 (div_lt_div_of_pos_right (lt_add_one _) hN0)
      exact ⟨Φ.symm z, preimage_interior_subset_interior_preimage Φ.continuous
        (by rwa [mem_preimage, Φ.apply_symm_apply])⟩
    · have h2 : (K : ℝ) / N ≤ r := (div_le_comm₀ hN0 hr).2 (hk.le.trans hkN)
      rw [mem_closedBall_iff_norm]
      have h3 := norm_sub_le_norm_sub_add_norm_sub x y p
      have h4 := h1 y hy x hx
      have h5 := mem_ball_iff_norm.1 hyr
      linarith
    · rw [NNReal.coe_div, NNReal.coe_natCast]
      exact div_le_div₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (le_max_right _ _))
        (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) hnN
    · rw [addHaar_preimage_equivFunL _ (unitPartition.box N ν).measurableSet_coe,
        unitPartition.volume_box, Fintype.card_fin, mul_one_div, ENNReal.le_div_iff_mul_le
          (.inl (by simp [hN.ne])) (.inl (by simp)), one_mul]
      have h2 : (k : ℝ≥0) ≤ 3 * k * (a + 1) := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_left zero_le (by norm_cast; omega)
      have h3 : (N : ℝ≥0) ^ finrank ℝ E ≤
          max ((3 * (k : ℝ≥0) * (a + 1)) ^ finrank ℝ E) K * n ^ finrank ℝ E := by
        rw [Nat.cast_mul, mul_pow, mul_comm]
        exact mul_le_mul_left ((pow_le_pow_left' h2 _).trans (le_max_left _ _)) _
      exact_mod_cast h3

end SeibergWitten.FlowAsymptotics
