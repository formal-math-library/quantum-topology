import Canon.Other.Proofs.Lemmas.Manifold.Link.Move
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# One smooth family for an isotopy of proper links

Isotopies of links with arcs are reversed and, after slowing them down at their ends, joined, so
isotopic links are joined by one smooth family.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {L L' L'' : ProperLink J M c a}

/-- The constant family. -/
theorem IsotopyStep.refl (L : ProperLink J M c a) : L.IsotopyStep L := by
  obtain ⟨hcs, -, -, -, has, -, -, -⟩ := L.isProperLinkFamily.toIsProperImmersionFamily
  exact ⟨fun i q => L.circle i q.2, fun i q => L.arc i q.2,
    fun i => (hcs i).comp contDiff_snd.contMDiff,
    fun i => (has i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2,
    fun _ => L.isProperLinkFamily, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- A family run backwards. -/
theorem IsotopyStep.symm (h : L.IsotopyStep L') : L'.IsotopyStep L := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hfam, hend, h01, k01⟩ := h
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1, q.2) := by fun_prop
  refine ⟨fun i q => Φ i (1 - q.1, q.2), fun i q => Ψ i (1 - q.1, q.2),
    fun i => (hΦ i).comp hr.contMDiff,
    fun i => (hΨ i).comp hr.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩,
    fun u => hfam (1 - u), fun i u => ⟨?_, ?_⟩,
    fun i t => ⟨by simpa using (h01 i t).2, by simpa using (h01 i t).1⟩,
    fun i t ht => ⟨by simpa using (k01 i t ht).2, by simpa using (k01 i t ht).1⟩⟩
  · exact (hend i _).1.trans ((hend i 1).1.symm.trans (k01 i 0 (by simp)).2)
  · exact (hend i _).2.trans ((hend i 1).2.symm.trans (k01 i 1 (by simp)).2)

/-- Two families one after the other. -/
theorem IsotopyStep.trans (h : L.IsotopyStep L') (h' : L'.IsotopyStep L'') :
    L.IsotopyStep L'' := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hfam, hend, h01, k01⟩ := h
  obtain ⟨Φ', Ψ', hΦ', hΨ', hfam', hend', h01', k01'⟩ := h'
  let α : ℝ → ℝ := fun s => Real.smoothTransition (3 * s)
  let β : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 2)
  have hα : ContDiff ℝ ∞ α := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hfst : ContDiff ℝ ∞ fun q : ℝ × ℝ => (α q.1, q.2) :=
    (hα.comp contDiff_fst).prodMk contDiff_snd
  have hsnd : ContDiff ℝ ∞ fun q : ℝ × ℝ => (β q.1, q.2) :=
    (hβ.comp contDiff_fst).prodMk contDiff_snd
  have hα1 : ∀ u, 1 / 3 < u → α u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hβ0 : ∀ u, u < 2 / 3 → β u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have glue : ∀ (F G : ℝ × ℝ → M) (S : Set ℝ),
      (∀ t ∈ S, F (1, t) = G (0, t)) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ F (univ ×ˢ S) → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ G (univ ×ˢ S) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞
        (fun q : ℝ × ℝ => if q.1 ≤ 1 / 2 then F (α q.1, q.2) else G (β q.1, q.2)) (univ ×ˢ S) := by
    intro F G S hFG hF hG q hq
    rcases lt_or_ge q.1 (2 / 3) with hq' | hq'
    · refine ((hF.comp hfst.contMDiff.contMDiffOn fun r hr => ⟨mem_univ _, hr.2⟩) q
        hq).congr_of_eventuallyEq_of_mem ?_ hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hq'), self_mem_nhdsWithin]
        with r hr hrS
      simp only [comp_apply]
      split_ifs with h2
      · rfl
      · rw [hα1 _ (by linarith), hβ0 _ hr]
        exact (hFG _ hrS.2).symm
    · refine ((hG.comp hsnd.contMDiff.contMDiffOn fun r hr => ⟨mem_univ _, hr.2⟩) q
        hq).congr_of_eventuallyEq_of_mem ?_ hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_fst).mem_nhds
          (show (1 / 3 : ℝ) < q.1 by linarith)), self_mem_nhdsWithin] with r hr hrS
      simp only [comp_apply]
      split_ifs with h2
      · rw [hα1 _ hr, hβ0 _ (by linarith)]
        exact hFG _ hrS.2
      · rfl
  refine ⟨fun i q => if q.1 ≤ 1 / 2 then Φ i (α q.1, q.2) else Φ' i (β q.1, q.2),
    fun i q => if q.1 ≤ 1 / 2 then Ψ i (α q.1, q.2) else Ψ' i (β q.1, q.2),
    fun i => ?_, fun i => glue _ _ _ (fun t ht => (k01 i t ht).2.trans (k01' i t ht).1.symm)
      (hΨ i) (hΨ' i),
    fun u => ?_, fun i u => ?_, fun i t => ⟨?_, ?_⟩, fun i t ht => ⟨?_, ?_⟩⟩
  · rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact glue _ _ _ (fun t _ => (h01 i t).2.trans (h01' i t).1.symm) (hΦ i).contMDiffOn
      (hΦ' i).contMDiffOn
  · by_cases hu : u ≤ 1 / 2
    · simpa only [if_pos hu] using hfam (α u)
    · simpa only [if_neg hu] using hfam' (β u)
  · have e₀ : L'.arc i 0 = L.arc i 0 :=
      (k01 i 0 (by simp)).2.symm.trans (hend i 1).1
    have e₁ : L'.arc i 1 = L.arc i 1 :=
      (k01 i 1 (by simp)).2.symm.trans (hend i 1).2
    by_cases hu : u ≤ 1 / 2
    · simp only [if_pos hu]
      exact hend i (α u)
    · simp only [if_neg hu]
      exact ⟨(hend' i (β u)).1.trans e₀, (hend' i (β u)).2.trans e₁⟩
  · simp only [α, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, Real.smoothTransition.zero]
    exact (h01 i t).1
  · simp only [β, if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    exact (h01' i t).2
  · simp only [α, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, Real.smoothTransition.zero]
    exact (k01 i t ht).1
  · simp only [β, if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    exact (k01' i t ht).2

/-- Isotopic links are joined by one smooth family. -/
theorem isIsotopic_iff_isotopyStep : L.IsIsotopic L' ↔ L.IsotopyStep L' :=
  (⟨IsotopyStep.refl, IsotopyStep.symm, IsotopyStep.trans⟩ :
    Equivalence (IsotopyStep (J := J) (M := M) (c := c) (a := a))).eqvGen_iff

end Canon.ProperLink
