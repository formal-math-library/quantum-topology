/-
Disjoint slabs in a ball over disjoint bands of its sphere.
-/
import Canon.Lemmas.SkeinStructure.Guts.BallSplit
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Slabs over disjoint bands

Finitely many disjoint bands on the sphere of a ball are the rims of disjoint open slabs in the
ball, each height of a slab on one height of its band: the slab over one band leaves two balls, and each of the other bands is on the sphere of one
of them.

## Main results

* `SkeinStructure.Guts.exists_disjoint_slabs`.
-/

open Set Metric Topology BallCut

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Disjoint bands on the sphere of a ball are the rims of disjoint open slabs in the ball. -/
theorem exists_disjoint_slabs {ι : Type*} {B T : Set X} (hB : IsBallPair (ℂ × ℝ) B T)
    (β : ι → ℂ × ℝ → X) (s : Finset ι)
    (hβ : ∀ i ∈ s, ContinuousOn (β i) (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))
    (hβi : ∀ i ∈ s, InjOn (β i) (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)))
    (hβm : ∀ i ∈ s, MapsTo (β i) (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) (B ∩ T))
    (hd : (s : Set ι).PairwiseDisjoint fun i => β i '' (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    ∃ c : ι → closedBall (0 : ℂ) 1 × ℝ → X,
      (∀ i ∈ s, IsEmbedding (c i) ∧ range (c i) ⊆ B ∧ IsClosed (B \ range (c i)) ∧
        (∀ p, c i p ∈ T ↔ ‖(p.1 : ℂ)‖ = 1) ∧
        (∀ p, ‖(p.1 : ℂ)‖ = 1 → c i p ∈ β i '' (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) ∧
        ∀ p, ‖(p.1 : ℂ)‖ = 1 → c i p = β i (p.1, (orderIsoIooNegOneOne ℝ p.2 : ℝ) / 4)) ∧
      (s : Set ι).PairwiseDisjoint fun i => range (c i) := by
  classical
  set R := sphere (0 : ℂ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  have hRc : IsPreconnected R :=
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).prod isPreconnected_Icc
  induction s using Finset.strongInduction generalizing B T with
  | H s IH =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact ⟨fun i p => β i (p.1, 0), by simp, by simp⟩
    obtain ⟨σ, A₁, A₂, hσ, hσB, -, hσT, hσβ, -, hcut, hA, hA₁, hA₂, htop, hbot⟩ :=
      exists_slab hB (hβ i₀ hi₀) (hβi i₀ hi₀) (hβm i₀ hi₀)
    let g : ℝ → ℝ := fun t => (orderIsoIooNegOneOne ℝ t : ℝ)
    have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding
    have hgr : range g = Ioo (-1 : ℝ) 1 := by
      rw [show g = Subtype.val ∘ (orderIsoIooNegOneOne ℝ) from rfl,
        (orderIsoIooNegOneOne ℝ).surjective.range_comp, Subtype.range_coe]
    let c₀ : closedBall (0 : ℂ) 1 × ℝ → X := fun p => σ (p.1, g p.2)
    have hc₀ : IsEmbedding c₀ := hσ.comp (IsEmbedding.id.prodMap hg)
    have hc₀r : range c₀ = σ '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, hgr ▸ mem_range_self p.2, rfl⟩
      · rintro ⟨⟨z, t⟩, ht, rfl⟩
        obtain ⟨t', rfl⟩ := hgr.symm ▸ (ht : t ∈ Ioo (-1 : ℝ) 1)
        exact ⟨(z, t'), rfl⟩
    have hgβ : ∀ p : closedBall (0 : ℂ) 1 × ℝ, ‖(p.1 : ℂ)‖ = 1 → σ p ∈ β i₀ '' R := fun p hp =>
      ⟨_, ⟨mem_sphere_zero_iff_norm.2 hp, by
        have := abs_le.1 (abs_squeeze_lt (show (1 : ℝ) < 2 by norm_num) p.2).le
        exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩, (hσβ p hp).symm⟩
    have hcl : ∀ {A S : Set X}, IsBallPair (ℂ × ℝ) A S → IsClosed A := fun ⟨a, _⟩ => by
      have : CompactSpace _ := a.symm.compactSpace
      exact (isCompact_iff_compactSpace.2 this).isClosed
    have hB₁₂ : A₁ ∪ A₂ ⊆ B := hcut ▸ sdiff_subset
    have hB₀ : IsClosed (B \ range c₀) := by
      rw [hc₀r, hcut]
      exact (hcl hA₁).union (hcl hA₂)
    -- a further band lies on one of the two balls
    have hother : ∀ j ∈ s.erase i₀, ∀ x ∈ β j '' R,
        x ∈ A₁ ∪ A₂ ∧ x ∈ T ∧ ∀ p, σ p ≠ x := by
      rintro j hj _ ⟨r, hr, rfl⟩
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
      have hne : ∀ p, σ p ≠ β j r := fun p hp => disjoint_left.1 (hd hjs hi₀ hji)
        (mem_image_of_mem _ hr) (hp ▸ hgβ p ((hσT p).1 (hp ▸ (hβm j hjs hr).2)))
      exact ⟨hcut ▸ ⟨(hβm j hjs hr).1, fun ⟨p, _, hp⟩ => hne p hp⟩, (hβm j hjs hr).2, hne⟩
    have hone : ∀ j ∈ s.erase i₀, β j '' R ⊆ A₁ ∨ β j '' R ⊆ A₂ := fun j hj => by
      have hc := hRc.image _ (hβ j (Finset.mem_of_mem_erase hj))
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hc) A₁ A₂ (hcl hA₁) (hcl hA₂)
        (fun x hx => (hother j hj x hx).1) ?_
      rw [hA.inter_eq, inter_empty]
    set s₁ := (s.erase i₀).filter fun j => β j '' R ⊆ A₁
    set s₂ := (s.erase i₀).filter fun j => ¬ β j '' R ⊆ A₁
    -- the slabs of the bands on one of the balls
    have side : ∀ (A A' : Set X) (h : ℝ) (t : Finset ι), A ∪ A' = A₁ ∪ A₂ → Disjoint A A' →
        IsBallPair (ℂ × ℝ) A (T ∪ σ '' {p | p.2 = h}) → IsClosed A' → (h = 1 ∨ h = -1) →
        σ '' {p | p.2 = h} ⊆ A → σ '' {p | p.2 = -h} ⊆ A' → t ⊆ s.erase i₀ →
        (∀ j ∈ t, β j '' R ⊆ A) →
        ∃ c : ι → closedBall (0 : ℂ) 1 × ℝ → X,
          (∀ j ∈ t, IsEmbedding (c j) ∧ range (c j) ⊆ B ∧ IsClosed (B \ range (c j)) ∧
            (∀ p, c j p ∈ T ↔ ‖(p.1 : ℂ)‖ = 1) ∧
            (∀ p, ‖(p.1 : ℂ)‖ = 1 → c j p ∈ β j '' R) ∧
            (∀ p, ‖(p.1 : ℂ)‖ = 1 →
              c j p = β j (p.1, (orderIsoIooNegOneOne ℝ p.2 : ℝ) / 4)) ∧
            range (c j) ⊆ A) ∧
          (t : Set ι).PairwiseDisjoint fun j => range (c j) := by
      intro A A' h t hAA hdis hAb hA'c hh hAh hA'h ht htA
      have hts : ∀ {j}, j ∈ t → j ∈ s := fun hj => Finset.mem_of_mem_erase (ht hj)
      obtain ⟨c, hc, hcd⟩ := IH t
        (Finset.ssubset_of_subset_of_ssubset ht (Finset.erase_ssubset hi₀)) hAb
        (fun j hj => hβ j (hts hj)) (fun j hj => hβi j (hts hj))
        (fun j hj r hr => ⟨htA j hj (mem_image_of_mem _ hr), Or.inl (hβm j (hts hj) hr).2⟩)
        (hd.subset fun j hj => hts hj)
      refine ⟨c, fun j hj => ?_, hcd⟩
      obtain ⟨hce, hcA, hcc, hcT, hcβ, hcz⟩ := hc j hj
      have hAB : A ⊆ B := subset_union_left.trans (hAA ▸ hB₁₂)
      -- the slab misses the closed slab over the first band
      have hmiss : ∀ p q, |q.2| ≤ 1 → c j p ≠ σ q := by
        intro p q hq hpq
        have hin : c j p ∈ A₁ ∪ A₂ := hAA ▸ Or.inl (hcA (mem_range_self p))
        rw [← hcut] at hin
        have habs : |q.2| = 1 := hq.eq_of_not_lt fun hlt => hin.2 ⟨q, abs_lt.1 hlt, hpq.symm⟩
        have hqh : q.2 = h := by
          by_contra hne
          have : q.2 = -h := by
            rcases hh with rfl | rfl <;> rcases eq_or_eq_neg_of_abs_eq habs with e | e <;>
              first | exact absurd e hne | linarith
          exact disjoint_left.1 hdis (hcA (mem_range_self p))
            (hA'h ⟨q, this, hpq.symm⟩)
        have hrim := (hcT p).1 (Or.inr ⟨q, hqh, hpq.symm⟩)
        exact (hother j (ht hj) _ (hcβ p hrim)).2.2 q hpq.symm
      refine ⟨hce, hcA.trans hAB, ?_, fun p => ?_, hcβ, hcz, hcA⟩
      · have hslab : σ '' {q | |q.2| ≤ 1} ⊆ B := (image_subset_range _ _).trans hσB
        have : B \ range (c j) = (A \ range (c j)) ∪ (A' ∪ σ '' {q | |q.2| ≤ 1}) := by
          refine Subset.antisymm (fun x hx => ?_) (union_subset (sdiff_subset_sdiff_left hAB) ?_)
          · by_cases hs : x ∈ σ '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}
            · obtain ⟨q, hq, rfl⟩ := hs
              exact Or.inr (Or.inr ⟨q, (abs_lt.2 hq).le, rfl⟩)
            · have : x ∈ A ∪ A' := hAA ▸ hcut ▸ ⟨hx.1, hs⟩
              rcases this with h' | h'
              exacts [Or.inl ⟨h', hx.2⟩, Or.inr (Or.inl h')]
          · rintro x (hx | ⟨q, hq, rfl⟩)
            · exact ⟨(hB₁₂ (hAA ▸ Or.inr hx)), fun h' => disjoint_left.1 hdis (hcA h') hx⟩
            · exact ⟨hσB (mem_range_self q), fun ⟨p, hp⟩ => hmiss p q hq hp⟩
        rw [this]
        refine hcc.union (hA'c.union ?_)
        have hK : IsCompact {q : closedBall (0 : ℂ) 1 × ℝ | |q.2| ≤ 1} := by
          convert (isCompact_univ (X := closedBall (0 : ℂ) 1)).prod
            (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) using 1
          ext q
          simp [abs_le]
        exact (hK.image σ.continuous).isClosed
      · refine ⟨fun hp => (hcT p).1 (Or.inl hp), fun hp => ?_⟩
        exact (hother j (ht hj) _ (hcβ p hp)).2.1
    obtain ⟨c₁, hc₁, hd₁⟩ := side A₁ A₂ 1 s₁ rfl hA hA₁ (hcl hA₂) (Or.inl rfl) htop hbot
      (Finset.filter_subset _ _) fun j hj => (Finset.mem_filter.1 hj).2
    obtain ⟨c₂, hc₂, hd₂⟩ := side A₂ A₁ (-1) s₂ (union_comm _ _) hA.symm hA₂ (hcl hA₁)
      (Or.inr rfl) hbot (by rwa [neg_neg]) (Finset.filter_subset _ _) fun j hj =>
      (hone j (Finset.mem_filter.1 hj).1).resolve_left (Finset.mem_filter.1 hj).2
    refine ⟨fun j => if j = i₀ then c₀ else if j ∈ s₁ then c₁ j else c₂ j, fun j hj => ?_, ?_⟩
    · rcases eq_or_ne j i₀ with rfl | hji
      · simp only [if_pos]
        refine ⟨hc₀, ?_, hB₀, fun p => hσT _, fun p hp => hgβ _ hp, fun p hp => ?_⟩
        · exact range_subset_iff.2 fun p => hσB (mem_range_self _)
        · show σ (p.1, g p.2) = _
          rw [hσβ (p.1, g p.2) hp, squeeze_of_abs_le]
          exact (abs_lt.2 (hgr ▸ mem_range_self p.2 : g p.2 ∈ Ioo (-1 : ℝ) 1)).le
      · simp only [if_neg hji]
        split_ifs with h1
        · obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hc₁ j h1
          exact ⟨a1, a2, a3, a4, a5, a6⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hc₂ j (Finset.mem_filter.2
            ⟨Finset.mem_erase.2 ⟨hji, hj⟩, fun h => h1 (Finset.mem_filter.2
              ⟨Finset.mem_erase.2 ⟨hji, hj⟩, h⟩)⟩)
          exact ⟨a1, a2, a3, a4, a5, a6⟩
    · have hcase : ∀ j ∈ s, j = i₀ ∧ range (if j = i₀ then c₀ else if j ∈ s₁ then c₁ j else c₂ j)
            = range c₀ ∨
          j ∈ s₁ ∧ range (if j = i₀ then c₀ else if j ∈ s₁ then c₁ j else c₂ j) = range (c₁ j) ∨
          j ∈ s₂ ∧ range (if j = i₀ then c₀ else if j ∈ s₁ then c₁ j else c₂ j) = range (c₂ j) := by
        intro j hj
        by_cases hji : j = i₀
        · exact Or.inl ⟨hji, by rw [if_pos hji]⟩
        · by_cases h1 : j ∈ s₁
          · exact Or.inr (Or.inl ⟨h1, by rw [if_neg hji, if_pos h1]⟩)
          · exact Or.inr (Or.inr ⟨Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hji, hj⟩, fun h => h1
              (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hji, hj⟩, h⟩)⟩,
              by rw [if_neg hji, if_neg h1]⟩)
      have h0 : Disjoint (range c₀) (A₁ ∪ A₂) := by
        rw [← hcut, ← hc₀r]
        exact disjoint_sdiff_right
      intro j hj j' hj' hne
      simp only [Function.onFun]
      rcases hcase j hj with ⟨e, r⟩ | ⟨e, r⟩ | ⟨e, r⟩ <;>
        rcases hcase j' hj' with ⟨e', r'⟩ | ⟨e', r'⟩ | ⟨e', r'⟩ <;> rw [r, r']
      · exact absurd (e.trans e'.symm) hne
      · exact h0.mono_right ((hc₁ j' e').2.2.2.2.2.2.trans subset_union_left)
      · exact h0.mono_right ((hc₂ j' e').2.2.2.2.2.2.trans subset_union_right)
      · exact (h0.mono_right ((hc₁ j e).2.2.2.2.2.2.trans subset_union_left)).symm
      · exact hd₁ e e' hne
      · exact hA.mono (hc₁ j e).2.2.2.2.2.2 (hc₂ j' e').2.2.2.2.2.2
      · exact (h0.mono_right ((hc₂ j e).2.2.2.2.2.2.trans subset_union_right)).symm
      · exact (hA.mono (hc₁ j' e').2.2.2.2.2.2 (hc₂ j e).2.2.2.2.2.2).symm
      · exact hd₂ e e' hne

end SkeinStructure.Guts

end
