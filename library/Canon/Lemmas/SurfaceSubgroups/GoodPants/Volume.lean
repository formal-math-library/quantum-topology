import Canon.Lemmas.Hyperbolic.FrameFlow.Haar
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Frame

/-!
# Volumes of two-sided neighbourhoods in `SL(2, ℂ)`

The matrices with all entries of size at most `C e^(R / 2)` and lower right entry at least
`e^(R / 2) / C` form a set whose Haar measure is comparable, uniformly in `R`, with that of a
two-sided neighbourhood of any one of them: unimodularity makes the translates equally large and
compactness bounds their number.

## Main results

* `Hyperbolic.GoodPants.isInvInvariant_of_isHaarMeasure`: Haar measure is inversion invariant.
* `Hyperbolic.GoodPants.exists_eq_mul_axisShift_mul`: the two-sided normal form.
* `Hyperbolic.GoodPants.exists_measure_le`: the comparison of volumes.
-/

open Complex Matrix MatrixGroups MeasureTheory Set Topology
open scoped Pointwise ENNReal

noncomputable section

namespace Hyperbolic.GoodPants

/-- The matrices with all entries of norm at most `C`. -/
def boundedMatrices (C : ℝ) : Set SL(2, ℂ) := {g | ∀ i j, ‖g.1 i j‖ ≤ C}

/-- The matrices within `η` of the identity, entry by entry. -/
def nearOne (η : ℝ) : Set SL(2, ℂ) := {g | ∀ i j, ‖g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ η}

/-- The matrices of size `e^(R / 2)` with lower right entry of that size. -/
def balanced (R C : ℝ) : Set SL(2, ℂ) :=
  {X | (∀ i j, ‖X.1 i j‖ ≤ C * Real.exp (R / 2)) ∧ Real.exp (R / 2) / C ≤ ‖X.1 1 1‖}

/-- The entries are continuous functions. -/
theorem continuous_entry (i j : Fin 2) : Continuous fun g : SL(2, ℂ) => g.1 i j :=
  continuous_subtype_val.matrix_elem i j

/-- A bounded set of matrices given by closed conditions on the entries is compact. -/
theorem isCompact_boundedMatrices (C : ℝ) : IsCompact (boundedMatrices C) := by
  have hK : IsCompact
      ((univ.pi fun _ : Fin 2 => univ.pi fun _ : Fin 2 => Metric.closedBall (0 : ℂ) C) :
        Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 C
  refine ((SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isCompact_preimage
    hK).of_isClosed_subset ?_ fun g hg => ?_
  · simp only [boundedMatrices, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_entry i j).norm continuous_const
  · exact Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j =>
      mem_closedBall_zero_iff.2 (hg i j)

/-- The entries of an inverse. -/
theorem coe_inv_entries (g : SL(2, ℂ)) :
    (g⁻¹).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]

/-- The bounded sets are closed under inversion. -/
theorem inv_mem_boundedMatrices {C : ℝ} {g : SL(2, ℂ)} (hg : g ∈ boundedMatrices C) :
    g⁻¹ ∈ boundedMatrices C := by
  intro i j
  rw [coe_inv_entries]
  fin_cases i <;> fin_cases j <;> simp <;> apply hg

/-- The neighbourhoods of one are closed under inversion. -/
theorem inv_mem_nearOne {η : ℝ} {g : SL(2, ℂ)} (hg : g ∈ nearOne η) : g⁻¹ ∈ nearOne η := by
  intro i j
  rw [coe_inv_entries]
  have h00 := hg 0 0
  have h11 := hg 1 1
  have h01 := hg 0 1
  have h10 := hg 1 0
  simp at h00 h11 h01 h10
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]

/-- The neighbourhoods of one are neighbourhoods. -/
theorem nearOne_mem_nhds {η : ℝ} (hη : 0 < η) : nearOne η ∈ 𝓝 (1 : SL(2, ℂ)) := by
  simp only [nearOne, Set.ofPred_forall]
  refine Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 fun j => ?_
  filter_upwards [(((continuous_entry i j).sub continuous_const).norm).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (show ‖(1 : SL(2, ℂ)).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ < η by
      simpa using hη))] with g hg using le_of_lt hg

/-- The product of two bounded matrices is bounded. -/
theorem mul_mem_boundedMatrices {C D : ℝ} {g h : SL(2, ℂ)} (hg : g ∈ boundedMatrices C)
    (hh : h ∈ boundedMatrices D) : g * h ∈ boundedMatrices (2 * C * D) := by
  intro i j
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg i 0)
  nlinarith [mul_le_mul (hg i 0) (hh 0 j) (norm_nonneg _) hC,
    mul_le_mul (hg i 1) (hh 1 j) (norm_nonneg _) hC]

/-- A balanced matrix is a bounded translate of `axisShift (-R)` on both sides. -/
theorem exists_eq_mul_axisShift_mul {R C : ℝ} {X : SL(2, ℂ)} (hC : 1 ≤ C)
    (hX : X ∈ balanced R C) :
    ∃ u ∈ boundedMatrices (C ^ 2), ∃ v ∈ boundedMatrices (C ^ 2),
      X = u * axisShift (-R : ℝ) * v := by
  obtain ⟨hle, hge⟩ := hX
  have hN := Real.exp_pos (R / 2)
  set N := Real.exp (R / 2) with hNdef
  have hd : 0 < ‖X.1 1 1‖ := lt_of_lt_of_le (by positivity) hge
  have hd0 : X.1 1 1 ≠ 0 := norm_pos_iff.1 hd
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have hdet : X.1 0 0 * X.1 1 1 - X.1 0 1 * X.1 1 0 = 1 := by rw [← det_fin_two, X.2]
  have hA : (axisShift (-R : ℝ)).1 = !![(N : ℂ)⁻¹, 0; 0, (N : ℂ)] := by
    rw [coe_axisShift, hNdef, ofReal_exp]
    push_cast
    rw [show -(R : ℂ) / 2 = -((R : ℂ) / 2) by ring, Complex.exp_neg, neg_neg]
  let u : SL(2, ℂ) := ⟨!![(N : ℂ) / X.1 1 1, X.1 0 1 / N; 0, X.1 1 1 / N], by
    rw [det_fin_two_of]; field_simp; ring⟩
  let v : SL(2, ℂ) := ⟨!![1, 0; X.1 1 0 / X.1 1 1, 1], by simp [det_fin_two_of]⟩
  have hu : u.1 = !![(N : ℂ) / X.1 1 1, X.1 0 1 / N; 0, X.1 1 1 / N] := rfl
  have hv : v.1 = !![1, 0; X.1 1 0 / X.1 1 1, 1] := rfl
  have hC2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
  have hC' : C ≤ C ^ 2 := by nlinarith
  refine ⟨u, fun i j => ?_, v, fun i j => ?_, SpecialLinearGroup.ext _ _ fun i j => ?_⟩
  · rw [hu]
    fin_cases i <;> fin_cases j <;> simp [abs_of_pos hN]
    · refine le_trans ?_ hC'
      rw [div_le_iff₀ hd]
      calc N = C * (N / C) := by field_simp
        _ ≤ C * ‖X.1 1 1‖ := by gcongr
    · refine le_trans ?_ hC'
      rw [div_le_iff₀ hN]; exact hle 0 1
    · positivity
    · refine le_trans ?_ hC'
      rw [div_le_iff₀ hN]; exact hle 1 1
  · rw [hv]
    fin_cases i <;> fin_cases j <;> simp
    · rw [← norm_one (α := ℂ)] at hC2; simpa using hC2
    · positivity
    · rw [div_le_iff₀ hd]
      calc ‖X.1 1 0‖ ≤ C * N := hle 1 0
        _ = C ^ 2 * (N / C) := by field_simp
        _ ≤ C ^ 2 * ‖X.1 1 1‖ := by gcongr
    · exact le_trans hC (le_abs_self C)
  · rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hA, hu, hv]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp
    linear_combination hdet

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] (μ : Measure SL(2, ℂ))
  [μ.IsHaarMeasure]

/-- Haar measure of `SL(2, ℂ)` is invariant under inversion. -/
theorem isInvInvariant_of_isHaarMeasure : μ.IsInvInvariant := by
  have := FrameFlow.locallyCompactSpace_G
  have := FrameFlow.secondCountableTopology_G
  have := FrameFlow.isMulRightInvariant_of_isHaarMeasure μ
  have : μ.inv.IsHaarMeasure :=
    { lt_top_of_isCompact := fun K hK => by
        rw [Measure.inv_apply]; exact hK.inv.measure_lt_top
      open_pos := fun U hU hne => by
        rw [Measure.inv_apply]; exact hU.inv.measure_ne_zero μ hne.inv }
  set k := Measure.haarScalarFactor μ.inv μ
  have h : μ.inv = k • μ := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have h2 : μ = (k * k) • μ := by
    conv_lhs => rw [← Measure.inv_inv μ, h]
    rw [Measure.inv_def, Measure.map_smul, ← Measure.inv_def, h, smul_smul]
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : SL(2, ℂ))
  have h3 := congrArg (fun m : Measure SL(2, ℂ) => m K) h2
  have hk : (k * k : NNReal) = 1 := by
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h3
    have hpos : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hK1).ne'
    exact_mod_cast ((ENNReal.mul_eq_right hpos hK.measure_lt_top.ne).1 h3.symm)
  have hk1 : k = 1 := by
    have h4 : (k : ℝ) * k = 1 := by exact_mod_cast hk
    rcases mul_self_eq_one_iff.1 h4 with e | e
    · exact NNReal.coe_injective e
    · linarith [NNReal.coe_nonneg k]
  exact ⟨by rw [h, hk1, one_smul]⟩

/-- Balanced matrices occupy at most a bounded multiple of a two-sided neighbourhood of any one
of them. -/
theorem exists_measure_le {C η : ℝ} (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ M : ℕ, ∀ R : ℝ, ∀ X₀ ∈ balanced R C,
      μ (balanced R C) ≤ M * μ (nearOne η * {X₀} * nearOne η) := by
  have := FrameFlow.isMulRightInvariant_of_isHaarMeasure μ
  set B := boundedMatrices (2 * C ^ 2 * C ^ 2)
  obtain ⟨t, -, ht⟩ := (isCompact_boundedMatrices (2 * C ^ 2 * C ^ 2)).elim_nhds_subcover
    (fun g => (fun x => g⁻¹ * x) ⁻¹' nearOne η) fun g _ =>
      (continuous_const_mul g⁻¹).continuousAt.preimage_mem_nhds
        (by simpa using nearOne_mem_nhds hη)
  refine ⟨t.card * t.card, fun R X₀ hX₀ => ?_⟩
  obtain ⟨u₀, hu₀, v₀, hv₀, e₀⟩ := exists_eq_mul_axisShift_mul hC hX₀
  have hsub : balanced R C ⊆ ⋃ p ∈ t ×ˢ t,
      (fun x => p.1⁻¹ * x) ⁻¹' ((fun x => x * p.2) ⁻¹' (nearOne η * {X₀} * nearOne η)) := by
    intro X hX
    obtain ⟨u, hu, v, hv, e⟩ := exists_eq_mul_axisShift_mul hC hX
    obtain ⟨g, hg, hgu⟩ := mem_iUnion₂.1 (ht (mul_mem_boundedMatrices hu
      (inv_mem_boundedMatrices hu₀)))
    obtain ⟨k, hk, hkv⟩ := mem_iUnion₂.1 (ht (inv_mem_boundedMatrices
      (mul_mem_boundedMatrices (inv_mem_boundedMatrices hv₀) hv)))
    refine mem_biUnion (x := (g, k)) (Finset.mem_product.2 ⟨hg, hk⟩) ?_
    refine ⟨g⁻¹ * (u * u₀⁻¹) * X₀, ⟨_, hgu, X₀, rfl, rfl⟩, _, inv_mem_nearOne hkv, ?_⟩
    rw [e, e₀]
    group
  calc μ (balanced R C) ≤ μ (⋃ p ∈ t ×ˢ t,
        (fun x => p.1⁻¹ * x) ⁻¹' ((fun x => x * p.2) ⁻¹' (nearOne η * {X₀} * nearOne η))) :=
        measure_mono hsub
    _ ≤ ∑ p ∈ t ×ˢ t, μ ((fun x => p.1⁻¹ * x) ⁻¹'
        ((fun x => x * p.2) ⁻¹' (nearOne η * {X₀} * nearOne η))) :=
        measure_biUnion_finset_le _ _
    _ = (t.card * t.card : ℕ) * μ (nearOne η * {X₀} * nearOne η) := by
        simp only [measure_preimage_mul, measure_preimage_mul_right, Finset.sum_const,
          Finset.card_product, nsmul_eq_mul]

end Hyperbolic.GoodPants
