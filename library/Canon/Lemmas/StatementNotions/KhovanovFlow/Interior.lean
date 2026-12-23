/-
The interior of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Slack
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The interior of a permutohedron
-/

open Finset Filter
open scoped Topology

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} {p q δ : ι → ℝ} {B S T : Finset ι}

/-- The coordinates of `p` in `S` are those of a point in the interior of the permutohedron on
`S`. -/
structure IsInterior (p : ι → ℝ) (S : Finset ι) : Prop extends IsPermutohedral p S where
  slack_pos : ∀ T ⊂ S, T.Nonempty → 0 < slack p T

theorem slack_lineMap (p q : ι → ℝ) (t : ℝ) (T : Finset ι) :
    slack (AffineMap.lineMap p q t) T = AffineMap.lineMap (slack p T) (slack q T) t := by
  simp only [slack, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  ring

/-- The barycentre. -/
theorem isInterior_barycentre (S : Finset ι) : IsInterior (fun _ => (S.card + 1) / 2) S where
  slack_self := by
    rw [slack, sum_const, nsmul_eq_mul]
    ring
  slack_nonneg T hT := by
    have h : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hT
    rw [slack, sum_const, nsmul_eq_mul]
    nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  slack_pos T hT hne := by
    have h : (T.card : ℝ) < S.card := by exact_mod_cast card_lt_card hT
    have h' : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
    rw [slack, sum_const, nsmul_eq_mul]
    nlinarith

theorem IsPermutohedral.isInterior_lineMap (hp : IsPermutohedral p S) (hq : IsInterior q S) {t : ℝ}
    (h₀ : 0 < t) (h₁ : t ≤ 1) : IsInterior (AffineMap.lineMap p q t) S where
  slack_self := by rw [slack_lineMap, hp.slack_self, hq.slack_self, AffineMap.lineMap_same_apply]
  slack_nonneg T hT := by
    have h := hp.slack_nonneg T hT
    have h' := hq.slack_nonneg T hT
    rw [slack_lineMap, AffineMap.lineMap_apply_ring]
    nlinarith
  slack_pos T hT hne := by
    have h := hp.slack_nonneg T hT.subset
    have h' := hq.slack_pos T hT hne
    rw [slack_lineMap, AffineMap.lineMap_apply_ring]
    nlinarith

/-- Two continuous functions that agree in the interior agree on the permutohedron. -/
theorem IsPermutohedral.eq_of_isInterior {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : (ι → ℝ) → E} (hp : IsPermutohedral p S) (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : ∀ q, IsInterior q S → f q = g q) : f p = g p := by
  have hc : Tendsto (AffineMap.lineMap p fun _ => ((S.card : ℝ) + 1) / 2) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have h₁ := (AffineMap.lineMap_continuous (R := ℝ) (p := p)
      (q := fun _ => ((S.card : ℝ) + 1) / 2)).tendsto 0
    rw [AffineMap.lineMap_apply_zero] at h₁
    exact h₁.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hc) (hg.tendsto.comp hc) ?_
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
  exact h _ (hp.isInterior_lineMap (isInterior_barycentre S) ht.1 ht.2)

theorem slack_add_smul (p δ : ι → ℝ) (t : ℝ) (T : Finset ι) :
    slack (p + t • δ) T = slack p T + t * ∑ i ∈ T, δ i := by
  simp only [slack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
  ring

variable [Fintype ι]

/-- The interior is open in the directions along the permutohedron. -/
theorem IsInterior.eventually_add_smul (hp : IsInterior p S) (hδ : ∑ i ∈ S, δ i = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, IsInterior (p + t • δ) S := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ T : Finset ι, T ⊂ S → T.Nonempty → 0 < slack (p + t • δ) T := by
    refine eventually_all.mpr fun T => ?_
    by_cases hT : T ⊂ S ∧ T.Nonempty
    · have hc : ContinuousAt (fun t : ℝ => slack p T + t * ∑ i ∈ T, δ i) 0 := by fun_prop
      have h₀ : 0 < slack p T + 0 * ∑ i ∈ T, δ i := by simpa using hp.slack_pos T hT.1 hT.2
      filter_upwards [hc.eventually (lt_mem_nhds h₀)] with t ht _ _
      rwa [slack_add_smul]
    · exact Eventually.of_forall fun t h₁ h₂ => absurd ⟨h₁, h₂⟩ hT
  filter_upwards [h] with t ht
  have hS : slack (p + t • δ) S = 0 := by
    rw [slack_add_smul, hp.slack_self, hδ, mul_zero, add_zero]
  refine ⟨⟨hS, fun T hT => ?_⟩, ht⟩
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact (slack_empty _).ge
  · rcases eq_or_ne T S with rfl | hTS
    · exact hS.ge
    · exact (ht T (ssubset_of_subset_of_ne hT hTS) hne).le

/-- All points near a point of a face are near the face. -/
theorem IsPermutohedral.eventually_isNearFace [DecidableEq ι] (hp : IsPermutohedral p S) (hB : B ⊆
    S)
    (h : slack p B = 0) : ∀ᶠ q in 𝓝 p, IsNearFace q S B := by
  have h₁ : ∀ᶠ q in 𝓝 p, ∀ c t : ι, c ∈ S → c ∉ B → t ∈ B → 1 / 2 ≤ q c - q t := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun t => ?_
    by_cases hct : c ∈ S ∧ c ∉ B ∧ t ∈ B
    · have hc : ContinuousAt (fun q : ι → ℝ => q c - q t) p := by fun_prop
      have h' := hp.add_one_le hB h hct.1 hct.2.1 hct.2.2
      filter_upwards [hc.eventually (lt_mem_nhds (a := 1 / 2) (by linarith))] with q hq _ _ _
      exact hq.le
    · exact Eventually.of_forall fun q h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hct
  have h₂ : ∀ᶠ q in 𝓝 p, ∀ T : Finset ι, T ⊆ S → ¬ T ⊆ B → ¬ B ⊆ T → 1 / 2 ≤ slack q T := by
    refine eventually_all.mpr fun T => ?_
    by_cases hT : T ⊆ S ∧ ¬ T ⊆ B ∧ ¬ B ⊆ T
    · have hc : ContinuousAt (fun q : ι → ℝ => slack q T) p := by
        unfold slack
        fun_prop
      have h' := hp.one_le_slack hB h hT.1 hT.2.1 hT.2.2
      filter_upwards [hc.eventually (lt_mem_nhds (a := 1 / 2) (by linarith))] with q hq _ _ _
      exact hq.le
    · exact Eventually.of_forall fun q h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hT
  filter_upwards [h₁, h₂] with q h₁ h₂
  exact ⟨fun c hc hcB t ht => h₁ c t hc hcB ht, h₂⟩

/-- A differentiable function that is zero on the permutohedron has the derivative zero in the
directions along it. -/
theorem IsPermutohedral.fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → ℝ) → E} (hp : IsPermutohedral p S) (hf : DifferentiableAt ℝ f p)
    (h : ∀ q, IsPermutohedral q S → f q = 0) (hδ : ∑ i ∈ S, δ i = 0) : fderiv ℝ f p δ = 0 := by
  have key {q : ι → ℝ} (hq : IsInterior q S) : fderiv ℝ f p (q - p) = 0 := by
    have h₁ : HasDerivAt (AffineMap.lineMap p q : ℝ → ι → ℝ) (q - p) 0 :=
      AffineMap.hasDerivAt_lineMap
    have h₂ : HasDerivWithinAt (f ∘ (AffineMap.lineMap p q : ℝ → ι → ℝ)) (fderiv ℝ f p (q - p))
        (Set.Icc 0 1) 0 :=
      (HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf.hasFDerivAt) h₁).hasDerivWithinAt
    have h₃ : HasDerivWithinAt (f ∘ (AffineMap.lineMap p q : ℝ → ι → ℝ)) 0 (Set.Icc 0 1) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) _ (0 : E)).congr_of_mem (fun t ht => ?_)
        (Set.left_mem_Icc.mpr zero_le_one)
      rcases ht.1.eq_or_lt with rfl | ht'
      · simpa using h p hp
      · exact h _ (hp.isInterior_lineMap hq ht' ht.2).toIsPermutohedral
    exact (uniqueDiffOn_Icc one_pos 0 (Set.left_mem_Icc.mpr zero_le_one)).eq_deriv _ h₂ h₃
  have hb := isInterior_barycentre S
  obtain ⟨t, ht, ht₀⟩ : ∃ t : ℝ, IsInterior ((fun _ => ((S.card : ℝ) + 1) / 2) + t • δ) S ∧ t ≠ 0 :=
    (((hb.eventually_add_smul hδ).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] 0)).exists
  have h₁ := key ht
  rw [add_sub_right_comm, map_add, key hb, zero_add, map_smul] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left ht₀

end StatementNotions.KhovanovFlow
