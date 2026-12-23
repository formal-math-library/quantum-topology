/-
Flips of the diagonals of convex cones are flips of their triangulations.
-/
import Canon.Lemmas.SpineCalculus.Filling.CellSets
import Canon.Lemmas.SpineCalculus.Filling.Flip
import Canon.Lemmas.SpineCalculus.PolygonFlips.Basic

/-!
# Flips of triangle sets in a convex cone

In a triangulation of a pointed cone with all vectors in convex position two triangles `a b c`,
`a c d` make a convex quadrilateral: `d = α a - β b + γ c` with positive coefficients. Exchanging
its diagonal gives a triangulation again, so every sequence of flips of triangle sets that starts
at a triangulation of the cone is a sequence of flips of triangulations.

## Main results

* `SpineCalculus.Filling.IsFlip.isConeTriangulation`: a flip gives a triangulation.
* `SpineCalculus.Filling.IsConeTriangulation.exists_isFlip`: a flip of triangle sets is one of
  triangulations.
* `SpineCalculus.Filling.exists_flips_of_isChain`, `IsTwoCell.exists_flips`: sequences of flips.
* `SpineCalculus.Filling.not_inCone_erase_site`, `IsTwoCell.exists_pos`: null sites are in convex
  position and a two-dimensional cell spans a pointed cone.
-/

noncomputable section

open Finsupp Set

namespace SpineCalculus.Filling

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V] {w : ι → V} {F : Finset ι}
  {T T' : Finset (Finset ι)}

omit [DecidableEq ι] in
/-- A form that is one at a vector of a simplex and zero at others of its vectors. -/
theorem IsConeTriangulation.exists_form (hT : IsConeTriangulation w F T) {s t : Finset ι}
    (hs : s ∈ T) (hts : t ⊆ s) {b : ι} (hb : b ∈ s) (hbt : b ∉ t) :
    ∃ φ : V →ₗ[ℝ] ℝ, φ (w b) = 1 ∧ ∀ i ∈ t, φ (w i) = 0 := by
  have hi : LinearIndepOn ℝ w (insert b (t : Set ι)) :=
    (hT.indep s hs).mono (Set.insert_subset hb (Finset.coe_subset.2 hts))
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    ((linearIndepOn_insert (fun h => hbt (Finset.mem_coe.1 h))).1 hi).2 inferInstance
  refine ⟨(f (w b))⁻¹ • f, inv_mul_cancel₀ hf, fun i hit => ?_⟩
  have h0 : f (w i) = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hmap]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_image_of_mem w hit))
  simp [h0]

/-- **In convex position the fourth vertex of two adjacent triangles is `α a - β b + γ c`.** -/
theorem IsConeTriangulation.exists_ratio (hT : IsConeTriangulation w F T)
    (hconv : ∀ i ∈ F, ¬ InCone w (F.erase i) (w i))
    (hpt : ∃ φ : V →ₗ[ℝ] ℝ, ∀ i ∈ F, 0 < φ (w i))
    {a b c d : ι} (hn : [a, b, c, d].Nodup) (h1 : {a, b, c} ∈ T) (h2 : {a, c, d} ∈ T) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ w d = α • w a - β • w b + γ • w c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hn
  have haF : a ∈ F := hT.subset _ h1 (by simp)
  have hbF : b ∈ F := hT.subset _ h1 (by simp)
  have hcF : c ∈ F := hT.subset _ h1 (by simp)
  have hdF : d ∈ F := hT.subset _ h2 (by simp)
  have hmem : w d ∈ Submodule.span ℝ {w a, w b, w c} := by
    have := hT.span_eq _ h1
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton] at this
    rw [this]
    exact Submodule.subset_span ⟨d, hdF, rfl⟩
  obtain ⟨x, y, z, e⟩ := Submodule.mem_span_triple.1 hmem
  have hb' : insert b {a, c} ∈ T := by rwa [Finset.insert_comm]
  have hd' : insert d {a, c} ∈ T := by
    rwa [Finset.insert_comm, Finset.pair_comm d c]
  obtain ⟨φ, hφb, hφ⟩ := hT.exists_form h1 (t := {a, c}) (b := b)
    (by simp [Finset.insert_subset_iff]) (by simp) (by simp [Ne.symm hab, hbc])
  have hφd : φ (w d) = y := by
    rw [← e]
    simp [hφb, hφ a (by simp), hφ c (by simp)]
  have hy : y < 0 := by
    rcases lt_trichotomy y 0 with h | h | h
    · exact h
    · obtain ⟨ψ, hψd, hψ⟩ := hT.exists_form h2 (t := {a, c}) (b := d)
        (by simp [Finset.insert_subset_iff]) (by simp) (by simp [Ne.symm had, Ne.symm hcd])
      rw [← e, h] at hψd
      simp [hψ a (by simp), hψ c (by simp)] at hψd
    · exact absurd (hT.eq_of_same_side (by simp [Ne.symm hab, hbc])
        (by simp [Ne.symm had, Ne.symm hcd])
        hb' hd' hφ (hφb.symm ▸ one_pos) (hφd.symm ▸ h)) hbd
  obtain ⟨ψ, hψ⟩ := hpt
  have key : ∀ {p r : ι} {u v : ℝ}, p ∈ F → r ∈ F → p ≠ r → b ≠ r → d ≠ r →
      w d = u • w p + y • w b + v • w r → 0 < u := by
    intro p r u v hp hr hpr hbr hdr he
    by_contra! hu
    have hv : 0 < v := by
      have := congrArg ψ he
      simp only [map_add, map_smul, smul_eq_mul] at this
      have h1 := mul_nonpos_of_nonpos_of_nonneg hu (hψ p hp).le
      have h2 := mul_neg_of_neg_of_pos hy (hψ b hbF)
      exact pos_of_mul_pos_left (show 0 < v * ψ (w r) by linarith [hψ d hdF]) (hψ r hr).le
    refine hconv r hr ?_
    rw [show w r = v⁻¹ • (w d + (-u) • w p + (-y) • w b) by
      rw [he, eq_inv_smul_iff₀ hv.ne']; module]
    refine InCone.smul (InCone.add (InCone.add ?_ (InCone.smul ?_ (neg_nonneg.2 hu)))
      (InCone.smul ?_ (neg_nonneg.2 hy.le))) (inv_nonneg.2 hv.le) <;>
        exact InCone.vertex (Finset.mem_erase.2 ⟨by assumption, by assumption⟩)
  refine ⟨x, -y, z, key haF hcF hac hbc (Ne.symm hcd) e.symm, neg_pos.2 hy,
    key hcF haF (Ne.symm hac) (Ne.symm hab) (Ne.symm had) (e.symm.trans (by abel)), ?_⟩
  rw [← e, neg_smul, sub_neg_eq_add]

/-- **A flip of a triangulation gives a triangulation.** -/
theorem IsFlip.isConeTriangulation {q : Fin 4 → ι} (h : IsFlip w T T' q)
    (hT : IsConeTriangulation w F T) : IsConeTriangulation w F T' := by
  obtain ⟨hinj, hold, rfl, α, β, γ, hα, hβ, hγ, e⟩ := h
  have h012 : {q 0, q 1, q 2} ∈ T := hold (by simp [oldPair])
  have h023 : {q 0, q 2, q 3} ∈ T := hold (by simp [oldPair])
  have hqF : ∀ i, q i ∈ F := fun i => by
    have h₁ := hT.subset _ h012
    have h₂ := hT.subset _ h023
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h₁ h₂
    fin_cases i <;> simp_all
  set k : ι →₀ ℝ := single (q 0) α - single (q 1) β + single (q 2) γ - single (q 3) 1 with hk
  have hk0 : linearCombination ℝ w k = 0 := by
    simp only [hk, map_add, map_sub, linearCombination_single, e, one_smul]
    abel
  have hkv : k (q 0) = α ∧ k (q 1) = -β ∧ k (q 2) = γ ∧ k (q 3) = -1 := by
    simp [hk, hinj.eq_iff]
  have hkn : ∀ i, i ≠ q 0 → i ≠ q 1 → i ≠ q 2 → i ≠ q 3 → k i = 0 := fun i h₀ h₁ h₂ h₃ => by
    simp [hk, h₀, h₁, h₂, h₃]
  obtain ⟨k0, k1, k2, k3⟩ := hkv
  have hne : ∀ i j, i ≠ j → q i ≠ q j := fun _ _ => hinj.ne
  -- weights on a new triangle slide back to an old one
  have back : ∀ t ∈ newPair q, ∀ c, IsWeights t c →
      ∃ r : ℝ, 0 ≤ r ∧ (∃ s ∈ T, IsWeights s (c + r • k)) ∧ (c (q 0) = 0 ∨ c (q 2) = 0) ∧
        (0 < r → 0 < (c + r • k) (q 0) ∧ 0 < (c + r • k) (q 2)) := by
    intro t ht c hc
    simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
    have h02 : c (q 0) = 0 ∨ c (q 2) = 0 := by
      rcases ht with rfl | rfl
      · exact Or.inr (hc.eq_zero (by simp [hinj.eq_iff]))
      · exact Or.inl (hc.eq_zero (by simp [hinj.eq_iff]))
    have hoff : ∀ i, i ≠ q 0 → i ≠ q 1 → i ≠ q 2 → i ≠ q 3 → c i = 0 := fun i h₀ h₁ h₂ h₃ =>
      hc.eq_zero (by rcases ht with rfl | rfl <;> simp [h₀, h₁, h₂, h₃])
    set r := min (c (q 3)) (c (q 1) / β) with hr
    have hr0 : 0 ≤ r := le_min (hc.nonneg _) (div_nonneg (hc.nonneg _) hβ.le)
    have hr1 : r * β ≤ c (q 1) := (le_div_iff₀ hβ).1 (min_le_right _ _)
    have hr3 : r ≤ c (q 3) := min_le_left _ _
    have hval : ∀ i, (c + r • k) i = c i + r * k i := fun i => by simp
    have hnn : ∀ i, 0 ≤ (c + r • k) i := fun i => by
      rw [hval]
      by_cases h₀ : i = q 0
      · subst h₀; rw [k0]; exact add_nonneg (hc.nonneg _) (mul_nonneg hr0 hα.le)
      by_cases h₁ : i = q 1
      · subst h₁; rw [k1]; linarith
      by_cases h₂ : i = q 2
      · subst h₂; rw [k2]; exact add_nonneg (hc.nonneg _) (mul_nonneg hr0 hγ.le)
      by_cases h₃ : i = q 3
      · subst h₃; rw [k3]; linarith
      rw [hoff i h₀ h₁ h₂ h₃, hkn i h₀ h₁ h₂ h₃, mul_zero, add_zero]
    refine ⟨r, hr0, ?_, h02, fun hpos => ?_⟩
    · rcases min_choice (c (q 3)) (c (q 1) / β) with h' | h'
      · refine ⟨_, h012, hnn, fun i hi => ?_⟩
        contrapose! hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [Finsupp.notMem_support_iff, hval]
        by_cases h₃ : i = q 3
        · subst h₃; rw [k3, hr, h']; ring
        rw [hoff i hi.1 hi.2.1 hi.2.2 h₃, hkn i hi.1 hi.2.1 hi.2.2 h₃, mul_zero, add_zero]
      · refine ⟨_, h023, hnn, fun i hi => ?_⟩
        contrapose! hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [Finsupp.notMem_support_iff, hval]
        by_cases h₁ : i = q 1
        · subst h₁; rw [k1, hr, h', mul_neg, div_mul_cancel₀ _ hβ.ne', add_neg_cancel]
        rw [hoff i hi.1 h₁ hi.2.1 hi.2.2, hkn i hi.1 h₁ hi.2.1 hi.2.2, mul_zero, add_zero]
    · rw [hval, hval, k0, k2]
      exact ⟨add_pos_of_nonneg_of_pos (hc.nonneg _) (mul_pos hpos hα),
        add_pos_of_nonneg_of_pos (hc.nonneg _) (mul_pos hpos hγ)⟩
  have hsame : ∀ {c : ι →₀ ℝ} (r : ℝ),
      linearCombination ℝ w (c + r • k) = linearCombination ℝ w c := fun r => by
    rw [map_add, map_smul, hk0, smul_zero, add_zero]
  -- a kept triangle has not both ends of the old diagonal
  have hkeep : ∀ s ∈ T, s ∉ oldPair q → q 0 ∈ s → q 2 ∈ s → False := by
    intro s hs hso h0 h2
    have hsub : ({q 0, q 2} : Finset ι) ⊆ s := by simp [Finset.insert_subset_iff, h0, h2]
    have hcard : s.card = 3 := by
      rw [hT.card_eq hs, ← hT.card_eq h012]
      exact Finset.card_eq_three.2 ⟨_, _, _, hne 0 1 (by decide), hne 0 2 (by decide),
        hne 1 2 (by decide), rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, s \ {q 0, q 2} = {u} := Finset.card_eq_one.1 (by
      rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair (hne 0 2 (by decide))])
    have hu' : u ∈ s \ {q 0, q 2} := hu ▸ Finset.mem_singleton_self u
    obtain ⟨hus, hut⟩ := Finset.mem_sdiff.1 hu'
    have hins : insert u {q 0, q 2} = s := by
      rw [Finset.insert_eq, ← hu, Finset.sdiff_union_of_subset hsub]
    obtain ⟨φ, hφ1, hφ⟩ := hT.exists_form h012 (t := {q 0, q 2}) (b := q 1)
      (by simp [Finset.insert_subset_iff]) (by simp) (by simp [hinj.eq_iff])
    obtain ⟨ψ, hψu, hψ⟩ := hT.exists_form hs (t := {q 0, q 2}) (b := u) hsub hus hut
    have hz : φ (w u) ≠ 0 := fun h => by
      have hmem := hT.span_eq _ h012 ▸ Submodule.subset_span
        (Set.mem_image_of_mem w (Finset.mem_coe.2 (hT.subset s hs hus)))
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton] at hmem
      obtain ⟨x, y, z, he⟩ := Submodule.mem_span_triple.1 hmem
      have h' := congrArg φ he
      have h'' := congrArg ψ he
      simp [h, hφ1, hφ (q 0) (by simp), hφ (q 2) (by simp)] at h'
      simp [h', hψu, hψ (q 0) (by simp), hψ (q 2) (by simp)] at h''
    rcases hz.lt_or_gt with h' | h'
    · have hφ3 : φ (w (q 3)) < 0 := by
        rw [e]
        simp [hφ1, hφ (q 0) (by simp), hφ (q 2) (by simp), hβ]
      refine hso (Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_))
      rw [← hins, hT.eq_of_same_side (φ := -φ) (b := q 3) hut (by simp [hinj.eq_iff])
        (hins.symm ▸ hs)
        (by rwa [Finset.insert_comm, Finset.pair_comm (q 3)]) (fun i hi => by simp [hφ i hi])
        (by simpa using h') (by simpa using hφ3), Finset.insert_comm, Finset.pair_comm (q 3)]
    · refine hso (Finset.mem_insert.2 (Or.inl ?_))
      rw [← hins, hT.eq_of_same_side (b := q 1) hut (by simp [hinj.eq_iff]) (hins.symm ▸ hs)
        (by rwa [Finset.insert_comm]) hφ h' (hφ1.symm ▸ one_pos), Finset.insert_comm]
  have hnew : ∀ t ∈ newPair q, t ⊆ F ∧ t.card = 3 ∧
      Submodule.span ℝ (w '' t) = Submodule.span ℝ (w '' F) := by
    intro t ht
    have htF : t ⊆ F := by
      simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;>
        simp [Finset.insert_subset_iff, hqF]
    refine ⟨htF, ?_, le_antisymm (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 htF)))
      ?_⟩
    · simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.card_eq_three.2 ⟨_, _, _, hne 0 1 (by decide), hne 0 3 (by decide),
          hne 1 3 (by decide), rfl⟩
      · exact Finset.card_eq_three.2 ⟨_, _, _, hne 1 2 (by decide), hne 1 3 (by decide),
          hne 2 3 (by decide), rfl⟩
    rw [← hT.span_eq _ h012, Submodule.span_le]
    simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
        Submodule.mem_span_triple]
    · exact ⟨⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨-(α / γ), β / γ, γ⁻¹, by
        rw [e]; match_scalars <;> field_simp <;> ring⟩⟩
    · exact ⟨⟨β / α, -(γ / α), α⁻¹, by rw [e]; match_scalars <;> field_simp <;> ring⟩,
        ⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun z hz => ?_, ?_⟩
  · exact (Finset.mem_union.1 hs).elim (fun h => hT.subset s (Finset.mem_sdiff.1 h).1)
      fun h => (hnew s h).1
  · rcases Finset.mem_union.1 hs with h | h
    · exact hT.indep s (Finset.mem_sdiff.1 h).1
    · rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, ← Set.image_eq_range]
      rw [Set.finrank, (hnew s h).2.2, ← hT.card_eq h012]
      simp [(hnew s h).2.1, hinj.eq_iff]
  · exact (Finset.mem_union.1 hs).elim (fun h => hT.span_eq s (Finset.mem_sdiff.1 h).1)
      fun h => (hnew s h).2.2
  · obtain ⟨s, hs, c, hc, ez⟩ := hT.cover z hz
    by_cases hso : s ∈ oldPair q
    · simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at hso
      have hoff : ∀ i, i ≠ q 0 → i ≠ q 1 → i ≠ q 2 → i ≠ q 3 → c i = 0 := fun i h₀ h₁ h₂ h₃ =>
        hc.eq_zero (by rcases hso with rfl | rfl <;> simp [h₀, h₁, h₂, h₃])
      set r := min (c (q 0) / α) (c (q 2) / γ) with hr
      have hr0 : 0 ≤ r := le_min (div_nonneg (hc.nonneg _) hα.le) (div_nonneg (hc.nonneg _) hγ.le)
      have hrα : r * α ≤ c (q 0) := (le_div_iff₀ hα).1 (min_le_left _ _)
      have hrγ : r * γ ≤ c (q 2) := (le_div_iff₀ hγ).1 (min_le_right _ _)
      have hval : ∀ i, (c + (-r) • k) i = c i - r * k i := fun i => by simp; ring
      have hnn : ∀ i, 0 ≤ (c + (-r) • k) i := fun i => by
        rw [hval]
        by_cases h₀ : i = q 0
        · subst h₀; rw [k0]; linarith
        by_cases h₁ : i = q 1
        · subst h₁; rw [k1]; linarith [hc.nonneg (q 1), mul_nonneg hr0 hβ.le]
        by_cases h₂ : i = q 2
        · subst h₂; rw [k2]; linarith
        by_cases h₃ : i = q 3
        · subst h₃; rw [k3]; linarith [hc.nonneg (q 3)]
        rw [hoff i h₀ h₁ h₂ h₃, hkn i h₀ h₁ h₂ h₃, mul_zero, sub_zero]
      rcases min_choice (c (q 0) / α) (c (q 2) / γ) with h' | h'
      · refine ⟨{q 1, q 2, q 3}, Finset.mem_union_right _ (by simp [newPair]),
          _, ⟨hnn, fun i hi => ?_⟩, (hsame (-r)).trans ez⟩
        contrapose! hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [Finsupp.notMem_support_iff, hval]
        by_cases h₀ : i = q 0
        · subst h₀; rw [k0, hr, h', div_mul_cancel₀ _ hα.ne', sub_self]
        rw [hoff i h₀ hi.1 hi.2.1 hi.2.2, hkn i h₀ hi.1 hi.2.1 hi.2.2, mul_zero, sub_zero]
      · refine ⟨{q 0, q 1, q 3}, Finset.mem_union_right _ (by simp [newPair]),
          _, ⟨hnn, fun i hi => ?_⟩, (hsame (-r)).trans ez⟩
        contrapose! hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [Finsupp.notMem_support_iff, hval]
        by_cases h₂ : i = q 2
        · subst h₂; rw [k2, hr, h', div_mul_cancel₀ _ hγ.ne', sub_self]
        rw [hoff i hi.1 hi.2.1 h₂ hi.2.2, hkn i hi.1 hi.2.1 h₂ hi.2.2, mul_zero, sub_zero]
    · exact ⟨s, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hs, hso⟩), c, hc, ez⟩
  have hmixed : ∀ s ∈ T, s ∉ oldPair q → ∀ t ∈ newPair q, ∀ c c', IsWeights s c →
      IsWeights t c' → linearCombination ℝ w c = linearCombination ℝ w c' → c = c' := by
    intro s hs hso t ht c c' hc hc' he
    obtain ⟨r, hr, ⟨s', hs', hw⟩, -, hpos⟩ := back t ht c' hc'
    have heq : c = c' + r • k := hT.unique s hs s' hs' _ _ hc hw (he.trans (hsame r).symm)
    rcases hr.eq_or_lt with rfl | hr
    · simpa using heq
    · obtain ⟨p0, p2⟩ := hpos hr
      rw [← heq] at p0 p2
      exact (hkeep s hs hso (hc.support_subset (Finsupp.mem_support_iff.2 p0.ne'))
        (hc.support_subset (Finsupp.mem_support_iff.2 p2.ne'))).elim
  intro s hs s' hs' c c' hc hc' he
  rcases Finset.mem_union.1 hs with h₁ | h₁ <;> rcases Finset.mem_union.1 hs' with h₂ | h₂
  · exact hT.unique s (Finset.mem_sdiff.1 h₁).1 s' (Finset.mem_sdiff.1 h₂).1 c c' hc hc' he
  · exact hmixed s (Finset.mem_sdiff.1 h₁).1 (Finset.mem_sdiff.1 h₁).2 s' h₂ c c' hc hc' he
  · exact (hmixed s' (Finset.mem_sdiff.1 h₂).1 (Finset.mem_sdiff.1 h₂).2 s h₁ c' c hc' hc
      he.symm).symm
  · obtain ⟨r, -, ⟨u, hu, hw⟩, hz, -⟩ := back s h₁ c hc
    obtain ⟨r', -, ⟨u', hu', hw'⟩, hz', -⟩ := back s' h₂ c' hc'
    have heq := hT.unique u hu u' hu' _ _ hw hw' ((hsame r).trans (he.trans (hsame r').symm))
    have e0 := congrArg (fun f : ι →₀ ℝ => f (q 0)) heq
    have e2 := congrArg (fun f : ι →₀ ℝ => f (q 2)) heq
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, k0, k2] at e0 e2
    have n0 := hc.nonneg (q 0)
    have n2 := hc.nonneg (q 2)
    have n0' := hc'.nonneg (q 0)
    have n2' := hc'.nonneg (q 2)
    have hrr : r = r' := by
      rcases lt_trichotomy r r' with h | h | h
      · have := mul_lt_mul_of_pos_right h hα
        have := mul_lt_mul_of_pos_right h hγ
        rcases hz with h0 | h0 <;> linarith
      · exact h
      · have := mul_lt_mul_of_pos_right h hα
        have := mul_lt_mul_of_pos_right h hγ
        rcases hz' with h0 | h0 <;> linarith
    exact add_right_cancel (hrr ▸ heq)

/-- **A flip of triangle sets of a convex pointed cone is a flip of triangulations.** -/
theorem IsConeTriangulation.exists_isFlip (hT : IsConeTriangulation w F T)
    (hconv : ∀ i ∈ F, ¬ InCone w (F.erase i) (w i))
    (hpt : ∃ φ : V →ₗ[ℝ] ℝ, ∀ i ∈ F, 0 < φ (w i)) (h : PolygonFlips.IsFlip T T') :
    ∃ q, IsFlip w T T' q ∧ IsConeTriangulation w F T' := by
  obtain ⟨a, b, c, d, X, hn, hX, hA, hB⟩ := h
  obtain ⟨α, β, γ, hα, hβ, hγ, e⟩ := hT.exists_ratio hconv hpt hn (by simp [hA]) (by simp [hA])
  have hinj : Function.Injective ![a, b, c, d] := by
    rw [← List.nodup_ofFn]
    simpa [List.ofFn_succ] using hn
  have hflip : IsFlip w T T' ![a, b, c, d] := by
    refine ⟨hinj, by simp [oldPair, hA, Finset.insert_subset_iff], ?_,
      α, β, γ, hα, hβ, hγ, e⟩
    have hX' : Disjoint X ({{a, b, c}, {a, c, d}} : Finset (Finset ι)) :=
      hX.mono_right fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
    rw [hA, hB]
    simp only [oldPair, newPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hX', Finset.union_comm]
  exact ⟨_, hflip, hflip.isConeTriangulation hT⟩

/-- **A sequence of flips of triangle sets from a triangulation is one of triangulations.** -/
theorem exists_flips_of_isChain (hne : F.Nonempty)
    (hconv : ∀ i ∈ F, ¬ InCone w (F.erase i) (w i))
    (hpt : ∃ φ : V →ₗ[ℝ] ℝ, ∀ i ∈ F, 0 < φ (w i)) (hT : IsConeTriangulation w F T)
    {l : List (Finset (Finset ι))} (hl : List.IsChain PolygonFlips.IsFlip (T :: l)) :
    ∃ q : ℕ → Fin 4 → ι, (∀ j ≤ l.length, IsConeTriangulation w F ((T :: l).getD j T)) ∧
      ∀ j < l.length, IsFlip w ((T :: l).getD j T) ((T :: l).getD (j + 1) T) (q j) := by
  have hstep : ∀ j < l.length,
      PolygonFlips.IsFlip ((T :: l).getD j T) ((T :: l).getD (j + 1) T) := fun j hj => by
    have h0 : j < (T :: l).length := by simpa using hj.trans l.length.lt_succ_self
    have h1 : j + 1 < (T :: l).length := by simpa using hj
    rw [List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1]
    exact List.isChain_iff_getElem.1 hl j h1
  have hcone : ∀ j ≤ l.length, IsConeTriangulation w F ((T :: l).getD j T) := by
    intro j hj
    induction j with
    | zero => simpa using hT
    | succ j ih =>
      exact ((ih (Nat.le_of_succ_le hj)).exists_isFlip hconv hpt (hstep j hj)).choose_spec.2
  refine ⟨fun j => if hj : j < l.length then
    ((hcone j hj.le).exists_isFlip hconv hpt (hstep j hj)).choose else fun _ => hne.choose,
    hcone, fun j hj => ?_⟩
  simp only [dif_pos hj]
  exact ((hcone j hj.le).exists_isFlip hconv hpt (hstep j hj)).choose_spec.1

section Sites

open Hyperbolic Hyperbolic.SiteCells

variable {S : Sites ι} (hnull : ∀ a, quad (S.site a) = 0)

include hnull in
/-- Null sites are in convex position. -/
theorem not_inCone_erase_site (A : Finset ι) (i : ι) :
    ¬ InCone S.site (A.erase i) (S.site i) := by
  rintro ⟨c, hc, e⟩
  have h := map_linearCombination_eq_sum (w := S.site) (polar (S.site i)) hc.support_subset
  rw [e, polar_self, hnull, mul_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
    mul_nonneg (hc.nonneg j) (polar_site_pos hnull (Finset.ne_of_mem_erase hj).symm).le] at h
  refine S.site_ne i (e.symm.trans ?_)
  rw [linearCombination_apply,
    Finsupp.sum_of_support_subset c hc.support_subset (fun j r => r • S.site j)
      fun j _ => zero_smul ℝ (S.site j)]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [(mul_eq_zero.1 (h j hj)).resolve_right
    (polar_site_pos hnull (Finset.ne_of_mem_erase hj).symm).ne', zero_smul]

/-- A two-dimensional cell spans a pointed cone. -/
theorem IsTwoCell.exists_pos (hF : IsTwoCell S F) :
    F.Nonempty ∧ ∃ φ : Space →ₗ[ℝ] ℝ, ∀ i ∈ F, 0 < φ (S.site i) := by
  obtain ⟨A, B, hA, -, -, rfl, h3⟩ := hF
  refine ⟨Finset.card_pos.1 (by omega), polar (centre S A), fun i hi => ?_⟩
  rw [polar_comm, show polar (S.site i) (centre S A) = 1 from
    hA.value_centre (Finset.mem_inter.1 hi).1]
  exact one_pos

include hnull in
/-- **A sequence of flips of triangle sets on a two-dimensional cell is one of triangulations.** -/
theorem IsTwoCell.exists_flips (hF : IsTwoCell S F) (hT : IsConeTriangulation S.site F T)
    {l : List (Finset (Finset ι))} (hl : List.IsChain PolygonFlips.IsFlip (T :: l)) :
    ∃ q : ℕ → Fin 4 → ι,
      (∀ j ≤ l.length, IsConeTriangulation S.site F ((T :: l).getD j T)) ∧
      ∀ j < l.length, IsFlip S.site ((T :: l).getD j T) ((T :: l).getD (j + 1) T) (q j) :=
  exists_flips_of_isChain hF.exists_pos.1 (fun i _ => not_inCone_erase_site hnull F i)
    hF.exists_pos.2 hT hl

end Sites

end SpineCalculus.Filling
