import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Short steps of a family by supported diffeomorphisms

A smooth family of displacements that vanishes at time `t₀` near a compact set is, at times close
to `t₀`, the displacement near that set of a diffeomorphism fixed outside a given neighbourhood of
it. If the displacements are tangent to the kernel of a linear form there, the diffeomorphism maps
that kernel onto itself.

## Main results

* `Canon.exists_diffeomorph_step`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff NNReal Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact set in an open set has a smooth bump: one near it and supported in a compact subset
of the open set. -/
theorem exists_contDiff_bump {L O : Set E} (hL : IsCompact L) (hO : IsOpen O) (hLO : L ⊆ O) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ y in 𝓝ˢ L, χ y = 1) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O := by
  obtain ⟨K, hK, hLK, hKO⟩ := exists_compact_between hL hO hLO
  obtain ⟨χ, h1, h0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hL.isClosed
      (t := K) hLK
  have hsub : tsupport (χ : E → ℝ) ⊆ K :=
    closure_minimal (fun y hy => by_contra fun h => hy (h0 y h)) hK.isClosed
  exact ⟨χ, contMDiff_iff_contDiff.1 χ.contMDiff, h1, hK.of_isClosed_subset isClosed_closure hsub,
    hsub.trans hKO⟩

/-- Near a time at which a family of displacements vanishes, its members are, near a compact set,
the displacements of diffeomorphisms fixed outside a given neighbourhood. A linear form whose kernel
the displacements are tangent to keeps its kernel. -/
theorem exists_diffeomorph_step {f : ℝ × E → E} {W : Set (ℝ × E)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W) {L O : Set E} {t₀ : ℝ} (hL : IsCompact L) (hO : IsOpen O)
    (hLO : L ⊆ O) (hOW : ∀ y ∈ O, (t₀, y) ∈ W) (h0 : ∀ y ∈ O, f (t₀, y) = 0) (ℓ : E →L[ℝ] ℝ) :
    ∀ᶠ t in 𝓝 t₀, (∀ y, (t, y) ∈ W → ℓ y = 0 → ℓ (f (t, y)) = 0) →
      ∃ H : E ≃ₘ[ℝ] E, (∀ᶠ y in 𝓝ˢ L, H y = y + f (t, y)) ∧ (∀ y, y ∉ O → H y = y) ∧
        ∀ y, ℓ (H y) = 0 ↔ ℓ y = 0 := by
  obtain ⟨χ, hχ, hχ1, hsupp, hsub⟩ := exists_contDiff_bump hL hO hLO
  obtain ⟨U, V, hUo, -, hUt, hVK, hUV⟩ := generalized_tube_lemma isCompact_singleton hsupp hW
    fun q hq => by rw [show q = (t₀, q.2) from Prod.ext hq.1 rfl]; exact hOW _ (hsub hq.2)
  obtain ⟨φ, hφ, hφ1, hφs, hφU⟩ := exists_contDiff_bump (E := ℝ) isCompact_singleton hUo hUt
  set g : ℝ × E → E := fun q => (φ q.1 * χ q.2) • f q with hg
  have hK : IsCompact (tsupport φ ×ˢ tsupport χ) := hφs.prod hsupp
  have hKW : tsupport φ ×ˢ tsupport χ ⊆ W := fun q hq => hUV ⟨hφU hq.1, hVK hq.2⟩
  have hgz : ∀ q, q ∉ tsupport φ ×ˢ tsupport χ → g q = 0 := fun q hq => by
    rcases not_and_or.1 hq with h | h <;> simp [hg, image_eq_zero_of_notMem_tsupport h]
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ tsupport φ ×ˢ tsupport χ
    · exact ((hφ.comp contDiff_fst).mul (hχ.comp contDiff_snd)).contDiffAt.smul
        (hf.contDiffAt (hW.mem_nhds (hKW hq)))
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hq) hgz)
  have hd : UniformContinuous (fderiv ℝ g) :=
    ((HasCompactSupport.intro hK hgz).fderiv ℝ).uniformContinuous_of_continuous
      (hgs.continuous_fderiv (by simp))
  have hslice : ∀ t y, HasFDerivAt (fun y => g (t, y))
      ((fderiv ℝ g (t, y)).comp (.inr ℝ ℝ E)) y := fun t y =>
    (hgs.differentiable (by simp) (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  have hg0 : ∀ y, g (t₀, y) = 0 := fun y => by
    by_cases hy : y ∈ tsupport χ
    · simp [hg, h0 y (hsub hy)]
    · simp [hg, image_eq_zero_of_notMem_tsupport hy]
  have hd0 : ∀ y, (fderiv ℝ g (t₀, y)).comp (.inr ℝ ℝ E) = 0 := fun y =>
    (hslice t₀ y).unique ((hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq (.of_eq (funext hg0)))
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 hd (1 / 2) (by norm_num)
  filter_upwards [hφ1.filter_mono (nhds_le_nhdsSet (mem_singleton t₀)), ball_mem_nhds t₀ hδ]
    with t ht htδ htan
  have hlip : ∀ y, ‖fderiv ℝ (fun y => g (t, y)) y‖₊ ≤ 1 / 2 := fun y => by
    rw [(hslice t y).fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
    have hdist : dist ((t, y) : ℝ × E) (t₀, y) < δ := by
      rw [Prod.dist_eq]; simpa [hδ] using htδ
    have h1 : ‖fderiv ℝ g (t, y) - fderiv ℝ g (t₀, y)‖ ≤ 1 / 2 := by
      rw [← dist_eq_norm]; exact (hclose hdist).le
    rw [← sub_zero ((fderiv ℝ g (t, y)).comp _), ← hd0 y, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ 1 / 2 * 1 := mul_le_mul h1
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def])
          (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hX : ContDiff ℝ ∞ fun y => g (t, y) := hgs.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨T, U', hT, hU, hUT, hTU, -, h1, -⟩ := exists_isotopy_of_small hX hlip
  let H : E ≃ₘ[ℝ] E := ⟨⟨T 1, U' 1, hUT 1, hTU 1⟩,
    (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  have hH : ∀ y, H y = y + g (t, y) := h1
  have htang : ∀ y, ℓ y = 0 → ℓ (g (t, y)) = 0 := fun y hy => by
    by_cases hm : (t, y) ∈ W
    · simp [hg, htan y hm hy]
    · simp [hgz _ fun h => hm (hKW h)]
  refine ⟨H, ?_, fun y hy => ?_, fun y => ⟨fun h => ?_, fun h => by simp [hH, h, htang y h]⟩⟩
  · filter_upwards [hχ1] with y hy
    rw [hH]
    simp [hg, ht, hy]
  · rw [hH]
    simp [hg, image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)]
  · rw [hH, map_add] at h
    have hc : ContractingWith (1 / 2) fun x => y + g (t, y) - g (t, x) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_sub_left]
      exact (lipschitzWith_of_nnnorm_fderiv_le (hX.differentiable (by simp)) hlip).dist_le_mul a b
    have hy : y = hc.fixedPoint _ := hc.fixedPoint_unique (add_sub_cancel_right y _)
    have hmem : ∀ n, (fun x => y + g (t, y) - g (t, x))^[n] 0 ∈ {x | ℓ x = 0} := fun n => by
      induction n with
      | zero => exact map_zero ℓ
      | succ n ih =>
        rw [iterate_succ_apply']
        simp only [mem_ofPred_eq, map_sub, map_add, htang _ ih, sub_zero]
        exact h
    rw [hy]
    exact (isClosed_eq ℓ.continuous continuous_const).mem_of_tendsto
      (hc.tendsto_iterate_fixedPoint 0) (Eventually.of_forall hmem)

end Canon

end
