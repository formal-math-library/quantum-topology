/-
Operators with walls that are given in two parts.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator

/-!
# Operators with walls in two parts

An operator with walls may be given by different formulas on the two sides of a line. We show that
it is one operator with walls if the formulas agree near this line.

## Main results

* `SeibergWitten.DiscSurface.IsWallOperator.mono`: smaller sets and weaker bounds.
* `SeibergWitten.DiscSurface.IsWallOperator.union`: **two parts** of an operator.
-/

open Complex MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

variable {K K' κ ℓ ℓ' r τ x x' y : ℝ} {p q : ℂ} {V V' : Set ℂ} {B B' : Set ℝ} {m m' c c' : ℂ → ℝ}
  {A A' C D D' E : ℂ → ℂ →L[ℝ] ℂ}

/-- Smaller sets and weaker bounds. -/
theorem IsWallOperator.mono (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C) (hV : V' ⊆ V)
    (hK : K ≤ K') (hr : 0 < r) (hℓ : ℓ' ≤ ℓ) (hV' : ∀ z ∈ V', z.re ≤ ℓ' ∧ 0 ≤ κ) :
    IsWallOperator K' κ ℓ' r τ p q V' B m c A A' C := by
  obtain ⟨M, N, S, hM, hN, hS, hw, h1⟩ := h.exists_factors
  have hKr : K / r ≤ K' / r := div_le_div_of_nonneg_right hK hr.le
  have hℓ' (z : ℂ) (hz : z ∈ V') (h : z.re ∈ Icc 0 ℓ) : z.re ∈ Icc 0 ℓ' := ⟨h.1, (hV' z hz).1⟩
  have hI : Icc 0 ℓ' ⊆ Icc 0 ℓ := Icc_subset_Icc_right hℓ
  refine ⟨h.abs_sign, M, N, S, hM.mono hV, hN.mono hV, hS.mono hV, ⟨hw.norm_left, hw.norm_right,
    hw.measurableSet, hw.volume_le.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hK hr.le)), hw.contDiffOn_mass.mono hV,
    hw.contDiffOn_shear.mono hV, hw.continuousOn.mono hV, fun z hz h => hw.page z (hV hz) (hI h),
    fun z hz h => ?_, fun z hz h h' => hw.mass z (hV hz) h fun h2 => h' (hℓ' z hz h2),
    fun z hz h a => (hw.left z (hV hz) h a).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg a)),
    fun z hz h => absurd (hV' z hz).1 h.not_ge⟩, fun z hz => ?_⟩
  · obtain ⟨h2, h3, h4, h5⟩ := hw.layer z (hV hz) h
    have h6 := (hV' z hz).2
    refine ⟨(neg_le_neg hKr).trans h2, h3.trans hKr, h4.trans (by gcongr), h5.trans ?_⟩
    gcongr
  · obtain ⟨h2, h3, h4, h5, h6⟩ := h1 z (hV hz)
    exact ⟨h2, h3, h4.trans hK, fun h => h5 (hI h), h6⟩

/-- Functions that are given in two parts. -/
private theorem contDiffOn_ite {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℂ → F}
    (hxy : x < y) (hyx : y < x') (hf : ContDiffOn ℝ ∞ f {z ∈ V | x < z.re})
    (hg : ContDiffOn ℝ ∞ g {z ∈ V | z.re < x'}) (h : ∀ z ∈ V, z.re ∈ Ioo x x' → f z = g z) :
    ContDiffOn ℝ ∞ (fun z => if z.re ≤ y then g z else f z) V := by
  have ho : IsOpen {z : ℂ | z.re < x'} := isOpen_Iio.preimage continuous_re
  have ho' : IsOpen {z : ℂ | x < z.re} := isOpen_Ioi.preimage continuous_re
  intro z hz
  by_cases hzy : z.re ≤ y
  · have h1 : {z ∈ V | z.re < x'} ∈ 𝓝[V] z := Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hzy.trans_lt hyx)))
    refine ((hg z ⟨hz, hzy.trans_lt hyx⟩).mono_of_mem_nhdsWithin h1).congr_of_eventuallyEq ?_
      (if_pos hzy)
    filter_upwards [h1] with w hw
    split_ifs with hwy
    · rfl
    · exact h w hw.1 ⟨hxy.trans (not_le.1 hwy), hw.2⟩
  · have hzy := not_le.1 hzy
    have h1 : {z ∈ V | x < z.re} ∈ 𝓝[V] z := Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ho'.mem_nhds (hxy.trans hzy)))
    refine ((hf z ⟨hz, hxy.trans hzy⟩).mono_of_mem_nhdsWithin h1).congr_of_eventuallyEq ?_
      (if_neg hzy.not_ge)
    filter_upwards [h1] with w hw
    split_ifs with hwy
    · exact (h w hw.1 ⟨hw.2, hwy.trans_lt hyx⟩).symm
    · rfl

/-- The derivatives of functions that are given in two parts. -/
private theorem fderiv_ite {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℂ → F}
    (hxy : x < y) (hyx : y < x') {z : ℂ} (hz : V ∈ 𝓝 z)
    (h : ∀ z ∈ V, z.re ∈ Ioo x x' → f z = g z) :
    fderiv ℝ (fun z => if z.re ≤ y then g z else f z) z =
      if z.re ≤ y then fderiv ℝ g z else fderiv ℝ f z := by
  split_ifs with hzy
  · refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hz, (isOpen_Iio.preimage continuous_re).mem_nhds
      (hzy.trans_lt hyx)] with w hV hw
    split_ifs with hwy
    · rfl
    · exact h w hV ⟨hxy.trans (not_le.1 hwy), hw⟩
  · refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hz, (isOpen_Ioi.preimage continuous_re).mem_nhds
      (hxy.trans (not_le.1 hzy))] with w hV hw
    split_ifs with hwy
    · exact (h w hV ⟨hw, hwy.trans_lt hyx⟩).symm
    · rfl

/-- **Two parts** of an operator with walls: one formula on the left, one on the right. -/
theorem IsWallOperator.union (h₁ : IsWallOperator K κ ℓ r τ p q {z ∈ V | x < z.re} B m c A A' C)
    (h₂ : IsWallOperator K κ ℓ r τ p q {z ∈ V | z.re < x'} B' m' c' D D' E) (hxy : x < y)
    (hyx : y < x') (hV : IsOpen V) (hK : 0 ≤ K) (hr : 0 < r) (hκ : ∀ z ∈ V, 0 ≤ κ)
    (h : ∀ z ∈ V, z.re ∈ Ioo x x' →
      m z = m' z ∧ c z = c' z ∧ A z = D z ∧ A' z = D' z ∧ C z = E z) :
    IsWallOperator (2 * K) κ ℓ r τ p q V ({t ∈ B' | t ≤ y} ∪ {t ∈ B | y < t})
      (fun z => if z.re ≤ y then m' z else m z) (fun z => if z.re ≤ y then c' z else c z)
      (fun z => if z.re ≤ y then D z else A z) (fun z => if z.re ≤ y then D' z else A' z)
      fun z => if z.re ≤ y then E z else C z := by
  obtain ⟨M, N, S, hM, hN, hS, hw, h1⟩ := h₁.exists_factors
  obtain ⟨M', N', S', hM', hN', hS', hw', h1'⟩ := h₂.exists_factors
  have hne (z w : ℂ) (h : ‖z - 1‖ ≤ 1 / 8) : z ≠ 0 := fun h2 => by norm_num [h2] at h
  -- the factors agree where both formulas hold
  have h2 (z) (hz : z ∈ V) (hzx : z.re ∈ Ioo x x') : M z = M' z ∧ N z = N' z ∧ S z = S' z := by
    obtain ⟨h3, -, -, -, h4⟩ := h1 z ⟨hz, hzx.1⟩
    obtain ⟨-, -, -, -, h5⟩ := h1' z ⟨hz, hzx.2⟩
    obtain ⟨-, -, hA, hA', hC⟩ := h z hz hzx
    have h6 : M z = M' z := by
      refine mul_right_cancel₀ I_ne_zero ?_
      have h7 := ((h4 1).1.symm.trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hA)).trans (h5 1).1
      simpa using h7
    have h7 (b : ℂ) : N z * b = N' z * b := mul_left_cancel₀ (hne _ 1 h3)
      (((h4 b).2.1.symm.trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L b) hA')).trans
        ((h5 b).2.1.trans (by rw [h6])))
    exact ⟨h6, by simpa using h7 1, ContinuousLinearMap.ext fun b => mul_left_cancel₀ (hne _ 1 h3)
      (((h4 b).2.2.symm.trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L b) hC)).trans
        ((h5 b).2.2.trans (by rw [h6])))⟩
  have hS₁ := contDiffOn_ite hxy hyx hS hS' fun z hz hzx => (h2 z hz hzx).2.2
  have hm (z) (hz : z ∈ V) := fderiv_ite hxy hyx (hV.mem_nhds hz) fun z hz hzx => (h z hz hzx).1
  have hc (z) (hz : z ∈ V) := fderiv_ite hxy hyx (hV.mem_nhds hz) fun z hz hzx => (h z hz hzx).2.1
  have hN₁ (z) (hz : z ∈ V) := fderiv_ite hxy hyx (hV.mem_nhds hz) fun z hz h => (h2 z hz h).2.1
  refine ⟨h₁.abs_sign, _, _, _, contDiffOn_ite hxy hyx hM hM' fun z hz hzx => (h2 z hz hzx).1,
    contDiffOn_ite hxy hyx hN hN' fun z hz hzx => (h2 z hz hzx).2.1, hS₁, ⟨hw.norm_left,
      hw.norm_right, ?_, ?_, contDiffOn_ite hxy hyx hw.contDiffOn_mass hw'.contDiffOn_mass
        fun z hz hzx => (h z hz hzx).1, contDiffOn_ite hxy hyx hw.contDiffOn_shear
          hw'.contDiffOn_shear fun z hz hzx => (h z hz hzx).2.1, hS₁.continuousOn,
      fun z hz hzr => ?_, fun z hz hzr => ?_, fun z hz hzr hzr' => ?_, fun z hz hzr a => ?_,
      fun z hz hzr a => ?_⟩, fun z hz => ?_⟩
  · exact (hw'.measurableSet.inter measurableSet_Iic).union
      (hw.measurableSet.inter measurableSet_Ioi)
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_mono fun t ht => ht.1).trans
      hw'.volume_le) ((measure_mono fun t ht => ht.1).trans hw.volume_le)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hK hr.le) (mul_nonneg hK hr.le)]
    ring_nf
  · split_ifs with hzy
    · exact hw'.page z ⟨hz, hzy.trans_lt hyx⟩ hzr
    · exact hw.page z ⟨hz, hxy.trans (not_le.1 hzy)⟩ hzr
  · have h3 := hκ z hz
    have h4 {m c : ℂ → ℝ} (h4 : -(K / r) ≤ m z ∧ |c z| ≤ K / r ∧
        |fderiv ℝ m z I| ≤ κ * (K / r + |m z|) ∧ |fderiv ℝ c z I| ≤ κ * K / r) :
        -(2 * K / r) ≤ m z ∧ |c z| ≤ 2 * K / r ∧
          |fderiv ℝ m z I| ≤ κ * (2 * K / r + |m z|) ∧ |fderiv ℝ c z I| ≤ κ * (2 * K) / r :=
      ⟨(neg_le_neg (by gcongr; linarith)).trans h4.1, h4.2.1.trans (by gcongr; linarith),
        h4.2.2.1.trans (by gcongr; linarith), h4.2.2.2.trans (by gcongr; linarith)⟩
    rw [hm z hz, hc z hz]
    split_ifs with hzy
    · exact h4 (hw'.layer z ⟨hz, hzy.trans_lt hyx⟩ (hzr.resolve_right fun h5 => h5.2.not_ge hzy).1)
    · exact h4 (hw.layer z ⟨hz, hxy.trans (not_le.1 hzy)⟩ (hzr.resolve_left fun h5 => hzy h5.2).1)
  · rw [hm z hz, hc z hz]
    split_ifs with hzy
    · exact hw'.mass z ⟨hz, hzy.trans_lt hyx⟩ (fun h5 => hzr (.inl ⟨h5, hzy⟩)) hzr'
    · exact hw.mass z ⟨hz, hxy.trans (not_le.1 hzy)⟩ (fun h5 => hzr (.inr ⟨h5, not_le.1 hzy⟩)) hzr'
  · split_ifs with hzy
    · exact (hw'.left z ⟨hz, hzy.trans_lt hyx⟩ hzr a).trans (by gcongr; linarith)
    · exact (hw.left z ⟨hz, hxy.trans (not_le.1 hzy)⟩ hzr a).trans (by gcongr; linarith)
  · split_ifs with hzy
    · exact (hw'.right z ⟨hz, hzy.trans_lt hyx⟩ hzr a).trans (by gcongr; linarith)
    · exact (hw.right z ⟨hz, hxy.trans (not_le.1 hzy)⟩ hzr a).trans (by gcongr; linarith)
  · rw [hN₁ z hz]
    split_ifs with hzy
    · obtain ⟨h3, h4, h5, h6⟩ := h1' z ⟨hz, hzy.trans_lt hyx⟩
      exact ⟨h3, h4, h5.trans (by linarith), h6⟩
    · obtain ⟨h3, h4, h5, h6⟩ := h1 z ⟨hz, hxy.trans (not_le.1 hzy)⟩
      exact ⟨h3, h4, h5.trans (by linarith), h6⟩

end SeibergWitten.DiscSurface
