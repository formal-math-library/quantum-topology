/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Charts
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Generic

/-!
# Isotopies of knots across cores

A function of knots invariant under isotopy off the cores of open tubes and under turns round
them is invariant under every isotopy: knots close to a given one are joined by finitely many
changes inside windows, and general position keeps the intermediate knots off the cores.

## Main results

* `SkeinStructure.NullType.IsTurnInvariant.exists_pos_eq_of_isClose`: knots close to a given one.
* `SkeinStructure.NullType.IsTurnInvariant.eq_of_family_apply`: isotopies.
-/

open Set Metric Real Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

variable {ι E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {μ : ι → ℝ × ℂ → E} {F : Knot.Link 𝓘(ℝ, E) E 1 → α}

/-- A periodic partition of unity whose members are supported in windows. -/
theorem IsTurnInvariant.exists_partition (hF : IsTurnInvariant μ F) (hμ : IsOpenTubes μ)
    (hE : finrank ℝ E = 3) (k : Knot.Link 𝓘(ℝ, E) E 1) :
    ∃ (n : ℕ) (ρ : Fin n → ℝ → ℝ) (ε : ℝ), 0 < ε ∧ (∀ j, ContDiff ℝ ∞ (ρ j)) ∧
      (∀ j, Periodic (ρ j) (2 * π)) ∧ (∀ j t, 0 ≤ ρ j t) ∧ (∀ t, ∑ j, ρ j t = 1) ∧
      ∀ j (T T' : Knot.Link 𝓘(ℝ, E) E 1), (∀ t, T 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
        (∀ t, T' 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
        IsClose ε (k 0) (T 0) → IsClose ε (k 0) (T' 0) →
        (∀ t, ρ j t = 0 → T' 0 t = T 0 t) → F T = F T' := by
  choose η ε hη hηπ hε hwin using hF.exists_window_eq hμ hE k
  obtain ⟨S, -, hScov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).elim_nhds_subcover
    (fun t₀ => ball t₀ (η t₀ / 2)) fun t₀ _ => ball_mem_nhds _ (half_pos (hη t₀))
  choose β hβc hβper hβ0 hβpos hβzero using fun t₀ => exists_periodic_bump t₀
    (half_pos (hη t₀)) (by linarith [hηπ t₀, hη t₀] : η t₀ / 2 < π)
  obtain ⟨n, e⟩ : ∃ n, Nonempty (Fin n ≃ S) := ⟨S.card, ⟨S.equivFin.symm⟩⟩
  obtain ⟨e⟩ := e
  set σ : ℝ → ℝ := fun t => ∑ j, β (e j) t with hσdef
  have hσper : Periodic σ (2 * π) := fun t => by simp only [hσdef, fun j => hβper (e j) t]
  have hσpos : ∀ t, 0 < σ t := by
    intro t
    have hs := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [← hσper.sub_zsmul_eq (toIcoDiv Real.two_pi_pos 0 t), self_sub_toIcoDiv_zsmul]
    obtain ⟨t₀, ht₀⟩ := mem_iUnion.1 (hScov ⟨hs.1, by linarith [hs.2]⟩)
    obtain ⟨ht₀S, hball⟩ := mem_iUnion.1 ht₀
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => hβ0 _ _)
      (Finset.mem_univ (e.symm ⟨t₀, ht₀S⟩)))
    rw [e.apply_symm_apply]
    exact hβpos t₀ _ (by rwa [mem_ball, Real.dist_eq] at hball)
  obtain ⟨m, hm, hmle⟩ := Knot.Perturbation.exists_pos_le_of_finite (fun j => ε (e j))
    fun j => hε _
  refine ⟨n, fun j t => β (e j) t / σ t, m, hm, fun j => (hβc _).div
    (ContDiff.sum fun i _ => hβc _) fun t => (hσpos t).ne', fun j t => by
      simp only [hβper (e j) t, hσper t], fun j t => div_nonneg (hβ0 _ _) (hσpos t).le,
    fun t => by rw [← Finset.sum_div, div_self (hσpos t).ne'],
    fun j T T' hT hT' hc hc' heq => hwin (e j) T T' hT hT' (fun t => ?_) (fun t => ?_)
      fun t ht => heq t ?_⟩
  · exact ⟨(hc t).1.trans (hmle j), (hc t).2.trans (hmle j)⟩
  · exact ⟨(hc' t).1.trans (hmle j), (hc' t).2.trans (hmle j)⟩
  · simp [hβzero _ _ ht]

/-- **Knots close to a given one.** Any two knots off the cores that are close enough to a given
knot have the same value. -/
theorem IsTurnInvariant.exists_pos_eq_of_isClose (hF : IsTurnInvariant μ F) (hμ : IsOpenTubes μ)
    (hE : finrank ℝ E = 3) (k : Knot.Link 𝓘(ℝ, E) E 1) :
    ∃ ε > 0, ∀ T T' : Knot.Link 𝓘(ℝ, E) E 1, (∀ t, T 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
      (∀ t, T' 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
      IsClose ε (k 0) (T 0) → IsClose ε (k 0) (T' 0) → F T = F T' := by
  obtain ⟨n, ρ, ε₁, hε₁, hρc, hρper, hρ0, hρsum, hwin⟩ := hF.exists_partition hμ hE k
  obtain ⟨ε₂, hε₂, hlink⟩ := exists_link_of_isClose k
  have hρd : ∀ j, ∃ M, ∀ t, |deriv (ρ j) t| ≤ M := by
    intro j
    have hc : Continuous (deriv (ρ j)) := (hρc j).continuous_deriv (by simp)
    obtain ⟨M, hM⟩ := ((Knot.Perturbation.periodic_deriv (hρper j)).compact_of_continuous
      Real.two_pi_pos.ne' hc).isBounded.exists_norm_le
    exact ⟨M, fun t => hM _ (mem_range_self t)⟩
  choose M hM using hρd
  set N := ∑ j, |M j|
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => abs_nonneg _
  set ε₀ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  set ε := ε₀ / (4 + 3 * N)
  have hε : 0 < ε := by positivity
  have hεε : ε * (4 + 3 * N) = ε₀ := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε, hε, fun T T' hT hT' hc hc' => ?_⟩
  obtain ⟨m, hm, hmsub⟩ := ((T'.periodic 0).compact_of_continuous Real.two_pi_pos.ne'
    (T'.contDiff 0).continuous).exists_thickening_subset_open hμ.isClosed_tubeCores.isOpen_compl
    (by rintro _ ⟨t, rfl⟩; exact hT' t)
  set δ := min ε (m / 2)
  have hδ : 0 < δ := lt_min hε (by linarith)
  set D : ℝ → E := fun t => T' 0 t - T 0 t with hDdef
  have hDc : ContDiff ℝ ∞ D := (T'.contDiff 0).sub (T.contDiff 0)
  have hD : ∀ t, ‖D t‖ ≤ 2 * ε ∧ ‖deriv D t‖ ≤ 2 * ε := fun t => by
    constructor
    · linarith [norm_sub_le_norm_sub_add_norm_sub (T' 0 t) (k 0 t) (T 0 t),
        norm_sub_rev (k 0 t) (T 0 t), (hc t).1, (hc' t).1]
    · rw [show deriv D t = deriv (T' 0) t - deriv (T 0) t from deriv_fun_sub
        ((T'.contDiff 0).differentiable (by simp) t) ((T.contDiff 0).differentiable (by simp) t)]
      linarith [norm_sub_le_norm_sub_add_norm_sub (deriv (T' 0) t) (deriv (k 0) t)
        (deriv (T 0) t), norm_sub_rev (deriv (k 0) t) (deriv (T 0) t), (hc t).2, (hc' t).2]
  -- curves made from `T` by the windows of a set stay close to the knot
  have hclose : ∀ (S : Finset (Fin n)) (c : Fin n → E), (∀ j, ‖c j‖ ≤ δ) →
      IsClose ε₀ (k 0) fun t => T 0 t + ∑ j ∈ S, ρ j t • (D t + c j) := by
    intro S c hcδ t
    have hv : ∀ j, ‖D t + c j‖ ≤ 3 * ε := fun j => by
      linarith [norm_add_le (D t) (c j), (hD t).1, hcδ j, min_le_left ε (m / 2)]
    have hS1 : ∑ j ∈ S, ρ j t ≤ 1 := (hρsum t).symm ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hρ0 j t
    constructor
    · have h1 : ‖∑ j ∈ S, ρ j t • (D t + c j)‖ ≤ 3 * ε := by
        refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum (g := fun j => ρ j t * (3 * ε))
          fun j _ => ?_) ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 j t)]
          exact mul_le_mul_of_nonneg_left (hv j) (hρ0 j t)
        · rw [← Finset.sum_mul]
          nlinarith
      rw [show T 0 t + ∑ j ∈ S, ρ j t • (D t + c j) - k 0 t =
        (T 0 t - k 0 t) + ∑ j ∈ S, ρ j t • (D t + c j) by abel]
      nlinarith [norm_add_le (T 0 t - k 0 t) (∑ j ∈ S, ρ j t • (D t + c j)), (hc t).1]
    · have hd : deriv (fun t => T 0 t + ∑ j ∈ S, ρ j t • (D t + c j)) t =
          deriv (T 0) t + ∑ j ∈ S, (ρ j t • deriv D t + deriv (ρ j) t • (D t + c j)) :=
        (((T.contDiff 0).differentiable (by simp) t).hasDerivAt.fun_add
          (HasDerivAt.fun_sum fun j _ => ((hρc j).differentiable (by simp) t).hasDerivAt.fun_smul
            ((hDc.differentiable (by simp) t).hasDerivAt.add_const (c j)))).deriv
      have h1 : ‖∑ j ∈ S, (ρ j t • deriv D t + deriv (ρ j) t • (D t + c j))‖ ≤
          2 * ε + N * (3 * ε) := by
        refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
          (g := fun j => ρ j t * (2 * ε) + |M j| * (3 * ε)) fun j _ => ?_) ?_)
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 j t)]
            exact mul_le_mul_of_nonneg_left (hD t).2 (hρ0 j t)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((hM j t).trans (le_abs_self _)) (hv j) (norm_nonneg _) (abs_nonneg _)
        · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          have : ∑ j ∈ S, |M j| ≤ N :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => abs_nonneg _
          nlinarith
      rw [hd, show deriv (T 0) t + ∑ j ∈ S, (ρ j t • deriv D t + deriv (ρ j) t • (D t + c j)) -
        deriv (k 0) t = (deriv (T 0) t - deriv (k 0) t) +
          ∑ j ∈ S, (ρ j t • deriv D t + deriv (ρ j) t • (D t + c j)) by abel]
      nlinarith [norm_add_le (deriv (T 0) t - deriv (k 0) t)
        (∑ j ∈ S, (ρ j t • deriv D t + deriv (ρ j) t • (D t + c j))), (hc t).2]
  have hsmooth : ∀ (S : Finset (Fin n)) (c : Fin n → E),
      ContDiff ℝ ∞ fun t => T 0 t + ∑ j ∈ S, ρ j t • (D t + c j) := fun S c =>
    (T.contDiff 0).add (ContDiff.sum fun j _ => (hρc j).smul (hDc.add contDiff_const))
  have hperS : ∀ (S : Finset (Fin n)) (c : Fin n → E),
      Periodic (fun t => T 0 t + ∑ j ∈ S, ρ j t • (D t + c j)) (2 * π) := fun S c t => by
    simp only [hDdef, T.periodic 0 t, T'.periodic 0 t, fun j => hρper j t]
  have hsteps : ∀ S : Finset (Fin n), ∃ (c : Fin n → E) (H : Knot.Link 𝓘(ℝ, E) E 1),
      (∀ j, ‖c j‖ ≤ δ) ∧ (∀ t, H 0 t = T 0 t + ∑ j ∈ S, ρ j t • (D t + c j)) ∧
      (∀ t, H 0 t ∉ Clasper.GraphClasper.tubeCores μ) ∧ F T = F H := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, T, fun j => by simp [hδ.le], fun t => by simp, hT, rfl⟩
    | @insert i S hi ih =>
      obtain ⟨c, H, hcδ, hH, hoff, hFH⟩ := ih
      obtain ⟨v, hv, hvoff⟩ := exists_vector_off_cores hμ hE
        ((H.contDiff 0).add ((hρc i).smul hDc)) (hρc i) hδ
      obtain ⟨c', hc', hc'S, hc'i⟩ : ∃ c' : Fin n → E, (∀ j, ‖c' j‖ ≤ δ) ∧
          (∀ j ∈ S, c' j = c j) ∧ c' i = v := by
        classical
        refine ⟨Function.update c i v, fun j => ?_, fun j hj => ?_, update_self ..⟩
        · rcases eq_or_ne j i with rfl | h
          · rw [update_self]
            exact hv.le
          · rw [update_of_ne h]
            exact hcδ j
        · exact update_of_ne (fun h : j = i => hi (h ▸ hj)) ..
      obtain ⟨H', hH'⟩ := hlink _ (hsmooth (insert i S) c') (hperS _ c') fun t =>
        ⟨((hclose _ c' hc' t).1).trans (min_le_right _ _),
          ((hclose _ c' hc' t).2).trans (min_le_right _ _)⟩
      have hval : ∀ t, H' 0 t = H 0 t + ρ i t • D t + ρ i t • v := fun t => by
        rw [hH', hH, Finset.sum_insert hi, hc'i,
          Finset.sum_congr rfl fun j hj => by rw [hc'S j hj]]
        module
      have hoff' : ∀ t, H' 0 t ∉ Clasper.GraphClasper.tubeCores μ := fun t => by
        rw [hval]
        by_cases h0 : ρ i t = 0
        · simpa [h0] using hoff t
        · exact hvoff t h0
      have hcl : ∀ (S : Finset (Fin n)) (c : Fin n → E) (L : Knot.Link 𝓘(ℝ, E) E 1),
          (∀ j, ‖c j‖ ≤ δ) → (∀ t, L 0 t = T 0 t + ∑ j ∈ S, ρ j t • (D t + c j)) →
          IsClose ε₁ (k 0) (L 0) := fun S c L hcδ hL t => by
        rw [funext hL]
        exact ⟨((hclose S c hcδ t).1).trans (min_le_left _ _),
          ((hclose S c hcδ t).2).trans (min_le_left _ _)⟩
      exact ⟨c', H', hc', hH', hoff', hFH.trans (hwin i H H' hoff hoff' (hcl S c H hcδ hH)
        (hcl _ c' H' hc' hH') fun t h0 => by simp [hval, h0])⟩
  obtain ⟨c, H, hcδ, hH, hoff, hFH⟩ := hsteps Finset.univ
  -- the last knot differs from `T'` by a small vector field
  have hHT' : ∀ t, H 0 t = T' 0 t + ∑ j, ρ j t • c j := fun t => by
    rw [hH]
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hρsum, one_smul, hDdef]
    abel
  have hs : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hfam : ∀ u : ℝ, ∃ G : Knot.Link 𝓘(ℝ, E) E 1,
      ∀ t, G 0 t = T' 0 t + smoothTransition u • ∑ j, ρ j t • c j := by
    intro u
    obtain ⟨G, hG⟩ := hlink (fun t => T 0 t + ∑ j, ρ j t • (D t + smoothTransition u • c j))
      (hsmooth _ _) (hperS _ _) fun t => by
        have := hclose Finset.univ (fun j => smoothTransition u • c j) (fun j => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs u).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hs u).2).trans (hcδ j)) t
        exact ⟨this.1.trans (min_le_right _ _), this.2.trans (min_le_right _ _)⟩
    refine ⟨G, fun t => ?_⟩
    rw [hG]
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hρsum, one_smul, hDdef,
      Finset.smul_sum, smul_comm (smoothTransition u)]
    abel
  choose G hG using hfam
  have hG0 : G 0 = T' := eq_of_eqOn_Ico (a := 0) fun t _ => by simp [hG, smoothTransition.zero]
  have hG1 : G 1 = H := eq_of_eqOn_Ico (a := 0) fun t _ => by
    simp [hG, hHT', smoothTransition.one]
  rw [hFH, ← hG0, ← hG1]
  refine (hF.isotopy G ?_ fun u t => ?_).symm
  · simp only [hG]
    exact ((T'.contDiff 0).comp contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul
      (ContDiff.sum fun j _ => ((hρc j).comp contDiff_snd).smul contDiff_const))
  · rw [hG]
    refine hmsub (mem_thickening_iff.2 ⟨T' 0 t, mem_range_self t, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs u).1]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hs u).2) ?_
    have h1 : ‖∑ j, ρ j t • c j‖ ≤ δ := by
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum (g := fun j => ρ j t * δ)
        fun j _ => ?_) ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 j t)]
        exact mul_le_mul_of_nonneg_left (hcδ j) (hρ0 j t)
      · rw [← Finset.sum_mul, hρsum, one_mul]
    linarith [min_le_right ε (m / 2)]

omit [FiniteDimensional ℝ E] in
/-- Along a smooth family the knots are close to each of them near its parameter. -/
theorem eventually_isClose {G : ℝ → Knot.Link 𝓘(ℝ, E) E 1}
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 0 p.2) (u₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 u₀, IsClose ε (G u₀ 0) (G u 0) := by
  set g : ℝ × ℝ → E := fun p => G p.1 0 p.2 with hg
  have hd : ∀ u t, deriv (G u 0) t = fderiv ℝ g (u, t) (0, 1) := fun u t =>
    ((hG.differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t u) (hasDerivAt_id t))).deriv
  have hdc : Continuous fun p : ℝ × ℝ => fderiv ℝ g p (0, 1) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).eventually_forall_of_forall_eventually
    (x₀ := u₀) (P := fun u t => ‖G u 0 t - G u₀ 0 t‖ < ε ∧
      ‖deriv (G u 0) t - deriv (G u₀ 0) t‖ < ε) fun t _ => ?_
  · filter_upwards [h] with u hu t
    have hmod : toIcoMod Real.two_pi_pos 0 t =
        t - (toIcoDiv Real.two_pi_pos 0 t : ℝ) * (2 * π) := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    have hs := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    have := hu _ ⟨hs.1, by linarith [hs.2]⟩
    rw [hmod, ((G u).periodic 0).sub_int_mul_eq, ((G u₀).periodic 0).sub_int_mul_eq,
      (Knot.Perturbation.periodic_deriv ((G u).periodic 0)).sub_int_mul_eq,
      (Knot.Perturbation.periodic_deriv ((G u₀).periodic 0)).sub_int_mul_eq] at this
    exact ⟨this.1.le, this.2.le⟩
  · have hc1 : Continuous fun p : ℝ × ℝ => ‖g p - g (u₀, p.2)‖ :=
      (hG.continuous.sub (hG.continuous.comp (continuous_const.prodMk continuous_snd))).norm
    have hc2 : Continuous fun p : ℝ × ℝ => ‖fderiv ℝ g p (0, 1) - fderiv ℝ g (u₀, p.2) (0, 1)‖ :=
      (hdc.sub (hdc.comp (continuous_const.prodMk continuous_snd))).norm
    filter_upwards [hc1.continuousAt.eventually_lt continuousAt_const (show _ < ε by simpa),
      hc2.continuousAt.eventually_lt continuousAt_const (show _ < ε by simpa)] with p hp1 hp2
    exact ⟨hp1, by rw [hd, hd]; exact hp2⟩

/-- **Isotopies.** A function invariant under isotopy off the cores and under turns has the same
value at the two ends of every smooth family of knots, if these are off the cores. -/
theorem IsTurnInvariant.eq_of_family_apply (hF : IsTurnInvariant μ F) (hμ : IsOpenTubes μ)
    (hE : finrank ℝ E = 3) {G : ℝ → Knot.Link 𝓘(ℝ, E) E 1}
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 0 p.2)
    (h0 : ∀ t, G 0 0 t ∉ Clasper.GraphClasper.tubeCores μ)
    (h1 : ∀ t, G 1 0 t ∉ Clasper.GraphClasper.tubeCores μ) : F (G 0) = F (G 1) := by
  choose ε hε heq using fun u => hF.exists_pos_eq_of_isClose hμ hE (G u)
  -- knots off the cores, arbitrarily close to each member
  have hnear : ∀ u r, 0 < r → ∃ T : Knot.Link 𝓘(ℝ, E) E 1,
      (∀ t, T 0 t ∉ Clasper.GraphClasper.tubeCores μ) ∧ IsClose r (G u 0) (T 0) := by
    intro u r hr
    obtain ⟨c₀, hc₀, hlink⟩ := exists_link_of_isClose (G u)
    obtain ⟨c, hc, hoff⟩ := exists_vector_off_cores hμ hE ((G u).contDiff 0)
      (contDiff_const (c := (1 : ℝ))) (lt_min hr hc₀)
    obtain ⟨T, hT⟩ := hlink (fun t => G u 0 t + c) (((G u).contDiff 0).add contDiff_const)
      (fun t => by simp only [(G u).periodic 0 t]) fun t => by
        simp only [deriv_add_const, sub_self, add_sub_cancel_left, norm_zero]
        exact ⟨hc.le.trans (min_le_right _ _), hc₀.le⟩
    refine ⟨T, fun t => by simpa [hT] using hoff t one_ne_zero, fun t => ?_⟩
    rw [funext hT]
    simp only [deriv_add_const, sub_self, add_sub_cancel_left, norm_zero]
    exact ⟨hc.le.trans (min_le_left _ _), hr.le⟩
  choose T hToff hT using fun u => hnear u (ε u) (hε u)
  have hloc : IsLocallyConstant fun u => F (T u) := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun u₀ => ?_
    filter_upwards [eventually_isClose hG u₀ (half_pos (hε u₀))] with u hu
    obtain ⟨S, hSoff, hS⟩ := hnear u (min (ε u) (ε u₀ / 2)) (lt_min (hε u) (half_pos (hε u₀)))
    have hS₀ : IsClose (ε u₀) (G u₀ 0) (S 0) := fun t => by
      constructor
      · linarith [norm_sub_le_norm_sub_add_norm_sub (S 0 t) (G u 0 t) (G u₀ 0 t), (hu t).1,
          (hS t).1.trans (min_le_right _ _)]
      · linarith [norm_sub_le_norm_sub_add_norm_sub (deriv (S 0) t) (deriv (G u 0) t)
          (deriv (G u₀ 0) t), (hu t).2, (hS t).2.trans (min_le_right _ _)]
    rw [heq u (T u) S (hToff u) hSoff (hT u) fun t => ⟨(hS t).1.trans (min_le_left _ _),
      (hS t).2.trans (min_le_left _ _)⟩, heq u₀ S (T u₀) hSoff (hToff u₀) hS₀ (hT u₀)]
  have hself : ∀ u, IsClose (ε u) (G u 0) (G u 0) := fun u t => by simp [(hε u).le]
  rw [heq 0 (G 0) (T 0) h0 (hToff 0) (hself 0) (hT 0),
    heq 1 (G 1) (T 1) h1 (hToff 1) (hself 1) (hT 1)]
  exact hloc.apply_eq_of_preconnectedSpace 0 1

end SkeinStructure.NullType

end
