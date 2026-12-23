/-
Spectral flows between two close operators.
-/
import Canon.Lemmas.Checks.SpectralFlow.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.MonotoneFlow

/-!
# Spectral flows between close operators

Let `T` be self-adjoint with compact resolvent, and let `K` and `K'` be bounded symmetric operators
with `‖K' - K‖ ≤ m`.  Then `K'` lies between `K - m` and `K + m`, and the flow from `K` to a shift
`K + m` counts the eigenvalues of `T + K` that pass zero.  So the flow from `K` to `K'` is at most
the number of eigenvalues of `T + K` in `[-m, m]`.

## Main results

* `SeibergWitten.FlowAsymptotics.isSpectralFlow_add_smul`,
  `SeibergWitten.FlowAsymptotics.boundedFlow_add_smul`: the flow of a shift.
* `SeibergWitten.FlowAsymptotics.abs_boundedFlow_le`: the flow between close operators.
-/

open Set AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SeibergWitten.FlowAsymptotics

open SpectralFlow SpectralFlow.CompactResolvent FarTopology.InstantonClosed Checks.CrossingSum

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {K K' : 𝓗 →L[ℝ] 𝓗} {m : ℝ}

/-- The number of eigenvalues of a shifted operator. -/
theorem eigenCount_add_smul (hj : Function.Injective j) (δ : ℝ) (s : Set ℝ) :
    eigenCount (toPMap j (T + δ • j)) s = eigenCount (toPMap j T) ((· + δ) ⁻¹' s) := by
  have h : spectralSubspace (toPMap j (T + δ • j)) s =
      spectralSubspace (toPMap j T) ((· + δ) ⁻¹' s) :=
    (Equiv.subRight δ).surjective.iSup_congr _ fun μ => by
      simp [eigenspace_add_smul hj]
  rw [eigenCount, h, eigenCount]

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- The eigenvalues in an interval are those in its two parts. -/
theorem eigenCount_Ico_union (h : CompactResolvent j T) {x y : ℝ} {s : Set ℝ} (hs : s ⊆ Ici y)
    (hb : BddAbove s) : eigenCount (toPMap j T) (Ico x y ∪ s) =
      eigenCount (toPMap j T) (Ico x y) + eigenCount (toPMap j T) s := by
  obtain ⟨z, hz⟩ := hb
  have := h.finiteDimensional_spectralSubspace x y
  have := h.finiteDimensional_spectralSubspace y z
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T)
    (show Ico x y ⊆ Icc x y from Ico_subset_Icc_self))
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T)
    (show s ⊆ Icc y z from fun μ hμ => ⟨hs hμ, hz hμ⟩))
  exact eigenCount_union _ (disjoint_left.2 fun μ hμ hμ' => hμ.2.not_ge (hs hμ'))

/-- **The flow of a shift**: the eigenvalues that pass zero. -/
theorem isSpectralFlow_add_smul (h : CompactResolvent j T) (hm : 0 ≤ m) :
    IsSpectralFlow (fun t => toPMap j (T + (t * m) • j)) 0 1
      (eigenCount (toPMap j T) (Ico (-m) 0)) := by
  have hc : Continuous fun t : ℝ => T + (t * m) • j := by fun_prop
  obtain ⟨k, t, a, h0, h1, ht, hstep⟩ :=
    exists_partition zero_le_one hc.continuousOn fun t _ => add_smul h (t * m)
  refine ⟨k, t, a, h0, h1, fun i _ => ⟨(hstep i).1, isGapLevel (hstep i).2.1 hc.continuousOn
    (fun s _ => add_smul h (s * m)) (hstep i).2.2⟩, ?_⟩
  have htm (i : ℕ) : t i * m ≤ t (i + 1) * m := mul_le_mul_of_nonneg_right (hstep i).1 hm
  have hN (i : ℕ) : eigenCount (toPMap j (T + (t (i + 1) * m) • j)) (Icc 0 (a i)) =
      eigenCount (toPMap j T) (Ico (-(t (i + 1) * m)) (-(t i * m))) +
        eigenCount (toPMap j (T + (t i * m) • j)) (Icc 0 (a i)) := by
    rw [eigenCount_add_smul h.injective, eigenCount_add_smul h.injective, preimage_add_const_Icc,
      preimage_add_const_Icc, zero_sub, zero_sub, ← eigenCount_Ico_union h
        (fun μ hμ => hμ.1) bddAbove_Icc]
    refine congrArg (fun V : Submodule ℝ 𝓗 => Module.finrank ℝ V)
      (spectralSubspace_eq_of_subset (toPMap j T) (fun μ hμ => ?_) fun μ hμ hμ' => ?_).symm
    · exact (lt_or_ge μ (-(t i * m))).imp (fun h2 => ⟨hμ.1, h2⟩)
        fun h2 => ⟨h2, hμ.2.trans (sub_le_sub_left (htm i) _)⟩
    · have h2 : -(t (i + 1) * m) ≤ μ ∧ μ ≤ a i - t i * m := by
        rcases hμ with h2 | h2
        · exact ⟨h2.1, by linarith [h2.2, (hstep i).2.1]⟩
        · exact ⟨(neg_le_neg (htm i)).trans h2.1, h2.2⟩
      have h3 : a i - t (i + 1) * m < μ := not_le.1 fun h3 => hμ' ⟨h2.1, h3⟩
      have hm0 : 0 < m := hm.lt_of_ne fun h4 => by
        rw [← h4] at h2 h3
        linarith
      have h4 := ((hstep i).2.2 ((a i - μ) / m) ⟨(le_div_iff₀ hm0).2 (by linarith),
        (div_le_iff₀ hm0).2 (by linarith)⟩).1
      rw [div_mul_cancel₀ _ hm0.ne', sub_smul, add_sub_right_comm, sub_add_sub_cancel] at h4
      exact (eigenspace_toPMap_eq_bot_iff h.injective).2 h4
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n,
      (eigenCount (toPMap j T) (Ico (-(t (i + 1) * m)) (-(t i * m))) : ℤ) =
        eigenCount (toPMap j T) (Ico (-(t n * m)) (-(t 0 * m))) := by
    induction n with
    | zero =>
      rw [Ico_self, Finset.sum_range_zero, eigenCount, spectralSubspace,
        iSup₂_eq_bot.2 fun _ h2 => h2.elim, _root_.finrank_bot, Nat.cast_zero]
    | succ n ih =>
      have h2 : t 0 * m ≤ t n * m := (monotone_nat_of_le_succ htm) n.zero_le
      rw [Finset.sum_range_succ, ih, add_comm, ← Nat.cast_add, ← eigenCount_Ico_union h
        (fun μ hμ => hμ.1) bddAbove_Ico, Ico_union_Ico_eq_Ico (neg_le_neg (htm n)) (neg_le_neg h2)]
  simp only [hN, Nat.cast_add, add_sub_cancel_right, hsum, h0, h1, zero_mul, one_mul, neg_zero]

/-- The flow to a shifted operator. -/
theorem boundedFlow_add_smul (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗) (hm : 0 ≤ m) :
    boundedFlow j T K (K + m • ContinuousLinearMap.id ℝ 𝓗) =
      eigenCount (toPMap j (perturbed j T K)) (Ico (-m) 0) := by
  refine segmentFlow_eq (IsSpectralFlow.congr_family (fun t _ => congrArg (toPMap j) ?_)
    (isSpectralFlow_add_smul (compactResolvent_perturbed hT hK) hm))
  ext v
  simp only [perturbed_apply, lineMap_apply_module', add_sub_cancel_left, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  abel

/-- **A flow between close operators** is at most the number of small eigenvalues. -/
theorem abs_boundedFlow_le (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗)
    (hK' : K' ∈ symmOps 𝓗) {m : ℝ} (hm : 0 < m) (h : ∀ v, ‖K' v - K v‖ ≤ m * ‖v‖) :
    |boundedFlow j T K K'| ≤ eigenCount (toPMap j (perturbed j T K)) (Icc (-m) m) := by
  have hI : ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 := fun _ _ => rfl
  have hs (c : ℝ) := add_mem_symmOps hK (smul_mem_symmOps hI c)
  have hin (v : 𝓗) : |⟪K' v, v⟫ - ⟪K v, v⟫| ≤ m * ‖v‖ ^ 2 := by
    rw [← inner_sub_left, pow_two, ← mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h v) (norm_nonneg v))
  have hin' (c : ℝ) (v : 𝓗) : ⟪(K + c • ContinuousLinearMap.id ℝ 𝓗) v, v⟫ =
      ⟪K v, v⟫ + c * ‖v‖ ^ 2 := by
    simp [inner_add_left, real_inner_smul_left]
  have hle {s : Set ℝ} (h1 : s ⊆ Icc (-m) m) : eigenCount (toPMap j (perturbed j T K)) s ≤
      eigenCount (toPMap j (perturbed j T K)) (Icc (-m) m) := by
    have := (compactResolvent_perturbed hT hK).finiteDimensional_spectralSubspace (-m) m
    exact Submodule.finrank_mono (spectralSubspace_mono _ h1)
  have h1 := boundedFlow_nonneg hT hK' (hs m) fun v => by
    rw [hin']
    linarith [(abs_le.1 (hin v)).2]
  have h2 := boundedFlow_nonneg hT (hs (-m)) hK' fun v => by
    rw [hin']
    linarith [(abs_le.1 (hin v)).1]
  have h3 := boundedFlow_add hT hK hK' (hs m)
  have h4 := boundedFlow_add hT (hs (-m)) hK hK'
  have h5 := boundedFlow_add_smul hT (hs (-m)) hm.le
  have h6 : perturbed j T (K + (-m) • ContinuousLinearMap.id ℝ 𝓗) =
      perturbed j T K + (-m) • j := by
    ext v
    simp [perturbed_apply, add_assoc]
  rw [neg_smul, neg_add_cancel_right, ← neg_smul, h6, eigenCount_add_smul hT.injective,
    preimage_add_const_Ico] at h5
  rw [boundedFlow_add_smul hT hK hm.le] at h3
  have h7 := hle (s := Ico (-m) 0) fun μ hμ => ⟨hμ.1, hμ.2.le.trans hm.le⟩
  have h8 := hle (s := Ico (-m - -m) (0 - -m)) fun μ hμ => ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  rw [abs_le]
  constructor <;> omega

end SeibergWitten.FlowAsymptotics
