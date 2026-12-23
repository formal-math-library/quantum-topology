/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# The wall points of a family of germs of tangles at nearby times

The points of the cores of a family of germs of tangles which lie over a closed set `W` depend
upper semicontinuously on the time: an open set which contains them at one time contains them at
the nearby times (`Skein.KRel.IsTangleGermFamily.exists_pos_forall_wallPoint_mem`).  The proof is
the compactness of the square of the times and parameters in `[0, 1]`; the parameters of the
closed cores are brought to `[0, 1]` by the period.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {W X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **Wall points stay near.**  If an open set contains the points over the closed set `W` of
the cores of a family of germs of tangles at the time `u₀`, it contains the points over `W` of
the cores at the times of `[0, 1]` near `u₀`. -/
theorem IsTangleGermFamily.exists_pos_forall_wallPoint_mem (hW : IsClosed W)
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    {V : Set (S × ℝ)} (hV : IsOpen V)
    (hsub : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (C u₀) (A u₀) k s).1 ∈ W →
      core (C u₀) (A u₀) k s ∈ V) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u) (A u) k s).1 ∈ W → core (C u) (A u) k s ∈ V := by
  -- the times at which a wall point with parameter in `[0, 1]` lies off `V` form a closed set
  have hk : ∀ k : Fin n ⊕ Fin m, ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ →
      ∀ s ∈ Icc (0 : ℝ) 1, (core (C u) (A u) k s).1 ∈ W → core (C u) (A u) k s ∈ V := by
    intro k
    have hc : ContinuousOn (fun q : ℝ × ℝ => core (C q.1) (A q.1) k q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (hG.continuousOn_core k).mono fun q hq => ⟨mem_univ _, Icc_subset_coreDom k hq.2⟩
    have hclosed : IsClosed (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
        (fun q : ℝ × ℝ => core (C q.1) (A q.1) k q.2) ⁻¹' (Prod.fst ⁻¹' W ∩ Vᶜ)) :=
      hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
        ((hW.preimage continuous_fst).inter hV.isClosed_compl)
    have hcompact : IsCompact (Prod.fst '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
        (fun q : ℝ × ℝ => core (C q.1) (A q.1) k q.2) ⁻¹' (Prod.fst ⁻¹' W ∩ Vᶜ))) :=
      ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed inter_subset_left).image
        continuous_fst
    have hu₀' : u₀ ∉ Prod.fst '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
        (fun q : ℝ × ℝ => core (C q.1) (A q.1) k q.2) ⁻¹' (Prod.fst ⁻¹' W ∩ Vᶜ)) := by
      rintro ⟨⟨u, s⟩, ⟨hq, hqW, hqV⟩, rfl⟩
      exact hqV (hsub k s (Icc_subset_coreDom k hq.2) hqW)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcompact.isClosed.isOpen_compl u₀ hu₀'
    refine ⟨δ / 2, half_pos hδ, fun u hu hd s hs hsW => ?_⟩
    by_contra hsV
    have hmem : u ∈ Metric.ball u₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith
    exact hball hmem ⟨(u, s), ⟨⟨hu, hs⟩, hsW, hsV⟩, rfl⟩
  choose δ hδ hδk using hk
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ k, ε ≤ δ k := by
    rcases isEmpty_or_nonempty (Fin n ⊕ Fin m) with hι | hι
    · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min δ
      exact ⟨δ k₀, hδ k₀, hk₀⟩
  refine ⟨ε, hε, fun u hu hd k s hs hsW => ?_⟩
  obtain ⟨s₁, hs₁, hsame⟩ := exists_mem_Icc_sameParam k hs
  have heq : core (C u) (A u) k s = core (C u) (A u) k s₁ :=
    SameParam.core_eq (hG.isTangleGerm hu) hsame
  rw [heq] at hsW ⊢
  exact hδk k u hu (hd.trans (hεδ k)) s₁ hs₁ hsW

end Skein.KRel
