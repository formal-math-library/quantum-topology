import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.EndsLimit
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ArcPath

/-!
# The term of the model read off from the band

Above and below the band the cut transports tend to the collapsed solutions of the nested cups
and caps on the two factors that the read-off value does not see. So the term of the integral of
the model is the value of the band between these solutions, read off.

## Main results

* `Canon.Kontsevich.ClosedBraid.IsSmall.term_eq_readOff`
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType FiniteType.CupTree

variable {n m : ℕ} {w : BraidWord n} {ε : ℝ}

set_option maxSynthPendingDepth 3 in
/-- The term of the model is the read-off value of the band between the collapsed solutions of
the cups and of the caps. -/
theorem IsSmall.term_eq_readOff (h : IsSmall w ε)
    {x : ChordSpace ℂ (Skeleton.circles (numCircles w)) m} (hx : HasTerm (modelCurves w ε) m x)
    {T : Fin (n + n) → Fin (n + n) →
      ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator}
    (hTdef : T = (modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m
      (strandArc w) (2 * Real.pi * Complex.I : ℂ)⁻¹)
    {W V : ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator}
    {H₀ H₁ : (Fin (n + n) → ℝ) →
      ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator}
    (hW : IsPathTransport T Finset.univ (modelConfig w ε) (-(3 / 4)) (3 / 4) W)
    (hH₀ : IsCollapseChain (permFamily Fin.revPerm T) H₀ (cupTreeChain n))
    (hH₁ : IsCollapseChain (permFamily (BraidGroup.toPerm (BraidGroup.ofWord w) * Fin.revPerm) T)
      H₁ (cupTreeChain n))
    (hV : W * cupSolution H₀ (levelConfig n ε (-(3 / 4))) =
      cupSolution H₁ (levelConfig n ε (3 / 4)) * V) :
    x = ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).readOff V := by
  classical
  subst hTdef
  set c : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹
  set S : Finset ℝ := Finset.univ.image (radius ε (n := n)) ∪
    Finset.univ.image fun i : Fin n => -radius ε i with hSdef
  have hc := h.isCriticalMesh
  have hS : ∀ v, (modelMesh w).value (modelCurves w ε) v ∈ S := fun v => by
    obtain ⟨i, hi | hi⟩ := value_modelCurves (ε := ε) v <;> simp [S, hi]
  obtain ⟨J, hle, hJ⟩ := exists_isNilpotentSpace ((modelMesh w).pairMap
      ((modelMesh w).GoesUp (modelCurves w ε)) m).letters_pow_eq_bot
  have hT : IsInfinitesimalBraidFamily ((modelMesh w).scaledFamily
      ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c) :=
    Mesh.isInfinitesimalBraidFamily_scaledFamily
  have hTJ : ∀ a b, (modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m
      (strandArc w) c a b ∈ J := fun a b =>
    hle (Mesh.scaledFamily_mem a b)
  set ω : ℝ → ℝ → ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator := fun
      δ t => c • (modelMesh w).cutForm ((modelMesh w).GoesUp (modelCurves w ε)) m (modelCurves w ε)
          S δ t with hω
  have hint : ∀ δ > 0, ∀ p q, IntervalIntegrable (ω δ) volume p q := fun δ hδ p q =>
    ((hc.integrable_cutForm hS hδ ((modelMesh w).GoesUp (modelCurves w ε)) m).smul
        c).intervalIntegrable
  have hmem : ∀ δ t, ω δ t ∈ J := fun δ t =>
    hle (Submodule.smul_mem _ c ((modelMesh w).cutForm_mem _ m S δ t))
  have hcut : ∀ δ t, (∀ v ∈ S, δ ≤ |t - v|) →
      ω δ t = ∑ r, (c * (modelMesh w).pairRate (modelCurves w ε) r t) •
          ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).op r :=
    fun δ t hv => Mesh.smul_cutForm_eq ((modelMesh w).GoesUp (modelCurves w ε)) c hv
  have hwin : ∀ δ t, ∀ v ∈ S, |t - v| < δ → ω δ t = 0 := fun δ t v hv ht => by
    simp only [hω, Mesh.cutForm_eq_zero ((modelMesh w).GoesUp (modelCurves w ε)) hv ht, smul_zero]
  have hlt : ∀ i : Fin n, radius ε i < 1 := fun i =>
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos h.pos (by positivity)))
  have hmemS : ∀ {v}, v ∈ S → ∃ i : Fin n, v = radius ε i ∨ v = -radius ε i := fun hv => by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨i, .inl rfl⟩, ⟨i, .inr rfl⟩]
  obtain ⟨C, hC⟩ := exists_norm_picardSum_cutForm_le hc.isC2Family isCompact_univ (fun _ _ => hc)
    (fun _ _ => hS) ((modelMesh w).GoesUp (modelCurves w ε)) m c (-1) 1
  have hbound : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-1 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1, p ≤ q →
      ‖picardSum (m + 1) (ω δ) p q‖ ≤ C * δ ^ (-(1 / 5 : ℝ)) := hC () (mem_univ _)
  obtain ⟨E₀, hE₀, hR₀⟩ := ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε))
      m).exists_rightProjection
  obtain ⟨E₁, hE₁, hR₁⟩ := ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε))
      m).exists_leftProjection
  have hbot := tendsto_picardSum_bottom h.pos h.lt_radius hJ hT hTJ hint hmem (E := E₀)
    (fun δ hδ t k hk ht hin hout => by
      rw [hcut δ t fun v hv => ?_]
      · exact h.sum_pairRate_stage_bottom hk c ht (fun i hi => by linarith [hin i hi])
          fun i hi => by linarith [hout i hi]
      obtain ⟨i, rfl | rfl⟩ := hmemS hv
      · rw [abs_sub_comm, abs_of_pos (by linarith [h.lt_radius i])]
        rcases lt_or_ge (i : ℕ) k with hi | hi
        · linarith [hin i hi, h.lt_radius i]
        · linarith [hout i hi, h.lt_radius i]
      · rcases lt_or_ge (i : ℕ) k with hi | hi
        · exact le_abs.2 (.inl (by linarith [hin i hi]))
        · exact le_abs.2 (.inr (by linarith [hout i hi])))
    (fun δ i t ht => hwin δ t (-radius ε i) (by simp [S])
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    hbound
    (fun k hk u hu => ⟨by
      rw [hR₀ _ fun Y => ?_]
      rw [← mul_assoc]
      exact (bottom_kill hk c hu Y).1, fun a => by
      rw [hR₀ _ fun Y => ?_]
      rw [← mul_assoc]
      exact (bottom_kill hk c hu Y).2 a⟩) hH₀
  have htop := tendsto_picardSum_top h.pos h.lt_radius hJ
    (isInfinitesimalBraidFamily_permFamily hT (BraidGroup.toPerm (BraidGroup.ofWord w)))
        (fun a b => hTJ _ _) hint hmem (E := E₁)
    (fun δ hδ t k hk ht hin hout => by
      rw [hcut δ t fun v hv => ?_]
      · exact h.sum_pairRate_stage_top hk c ht (fun i hi => by linarith [hin i hi])
          fun i hi => by linarith [hout i hi]
      obtain ⟨i, rfl | rfl⟩ := hmemS hv
      · rcases lt_or_ge (i : ℕ) k with hi | hi
        · exact le_abs.2 (.inr (by linarith [hin i hi]))
        · exact le_abs.2 (.inl (by linarith [hout i hi]))
      · rw [sub_neg_eq_add, abs_of_pos (by linarith [h.lt_radius i])]
        rcases lt_or_ge (i : ℕ) k with hi | hi
        · linarith [hin i hi, h.lt_radius i]
        · linarith [hout i hi, h.lt_radius i])
    (fun δ i t ht => hwin δ t (radius ε i) (by simp [S])
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    hbound
    (fun k hk u hu => ⟨by
      rw [mul_assoc, hR₁ _ fun Y => ?_]
      exact (top_kill hk c hu Y).1, fun a => by
      rw [mul_assoc, hR₁ _ fun Y => ?_]
      exact (top_kill hk c hu Y).2 a⟩) (by rwa [permFamily_mul])
  have hu : IsUnit (cupSolution H₁ (levelConfig n ε (3 / 4))) :=
    hH₁.isUnit hJ (isInfinitesimalBraidFamily_permFamily hT _) (fun a b => hTJ _ _)
      (levelConfig_mem_cupChamber h.pos fun i => by
        rw [abs_of_pos (by norm_num)]
        exact h.lt_radius i)
  have hlim : Tendsto (fun δ => E₁ * picardSum (m + 1) (ω δ) (-1) 1 * E₀) (𝓝[>] 0)
      (𝓝 (E₁ * V * E₀)) := by
    have hmul := (htop.mul_const W).mul hbot
    rw [show E₁ * Ring.inverse (cupSolution H₁ (levelConfig n ε (3 / 4))) * W *
        (cupSolution H₀ (levelConfig n ε (-(3 / 4))) * E₀) = E₁ * V * E₀ by
      rw [← mul_assoc, mul_assoc (E₁ * Ring.inverse _) W, hV, mul_assoc E₁,
        ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hu, one_mul]] at hmul
    refine hmul.congr' ((eventually_windows h.pos h.lt_radius).mono fun δ ⟨h0, _, h2, _⟩ => ?_)
    have hmid := hc.picardSum_cutForm_arcTransport (c := c) (δ := δ) (a := -(3 / 4)) hS h0 le_rfl
      (by norm_num) (fun t ht v hv => ?_) (fun t ht b => h.mem_arc_levels ht b) hW
    · rw [picardSum_self, mul_one] at hmid
      beta_reduce
      rw [picardSum_mul hJ.pow_eq_bot (hint δ h0 (-1) 1) (hmem δ) (b := 3 / 4) (by norm_num)
          (by norm_num), picardSum_mul hJ.pow_eq_bot (hint δ h0 (-1) (3 / 4)) (hmem δ)
          (b := -(3 / 4)) (by norm_num) (by norm_num),
        show picardSum (m + 1) (ω δ) (-(3 / 4)) (3 / 4) = W from hmid]
      simp only [mul_assoc]
    · obtain ⟨i, rfl | rfl⟩ := hmemS hv
      · exact le_abs.2 (.inr (by linarith [(h2 i).1, ht.2]))
      · exact le_abs.2 (.inl (by linarith [(h2 i).1, ht.1]))
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  have hval := hc.tendsto_readOff_picardSum_smul hS (a := -1) (b := 1)
    (fun v hv => by
      obtain ⟨i, rfl | rfl⟩ := hmemS hv <;> linarith [hlt i, h.lt_radius i])
    (fun v hv => by
      obtain ⟨i, rfl | rfl⟩ := hmemS hv <;> linarith [hlt i, h.lt_radius i]) hx φ
  have hφ := ((LinearMap.toContinuousLinearMap (φ ∘ₗ ((modelMesh w).pairMap
      ((modelMesh w).GoesUp (modelCurves w ε)) m).readOff)).continuous.tendsto _).comp hlim
  have key : ∀ X, ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).readOff
      (E₁ * X * E₀) = ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).readOff X
          := fun X => by rw [hE₀, hE₁]
  simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    key] at hφ
  exact tendsto_nhds_unique hval hφ

end Canon.Kontsevich.ClosedBraid
