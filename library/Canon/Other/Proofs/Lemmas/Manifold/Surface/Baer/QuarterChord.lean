import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Necklace
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CrosscutPush
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Chords of a quarter do not interleave

A crosscut of the closed disc cuts the circle into two arcs, and a second crosscut disjoint from
it has both ends on one of them. Through the model of a quarter the same holds for disjoint arcs
across an open quarter of a necklace.

## Main results

* `Canon.IsCrosscut.mem_of_disjoint`: the plane statement.
* `Canon.Necklace.mem_of_disjoint_chords`: the statement for a quarter.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- A crosscut disjoint from another one, starting inside an arc of the circle between the ends
of that one, also ends in the arc. -/
theorem IsCrosscut.mem_of_disjoint {e w : ℝ → ℂ} (he : IsCrosscut e) (hw : IsCrosscut w)
    (hd : Disjoint (w '' Ioo 0 1) (e '' Ioo 0 1)) {A : Set ℂ} (hA : A ⊆ sphere 0 1)
    (hAc : IsPreconnected A) (h0 : e 0 ∈ A) (h1 : e 1 ∈ A)
    (hAc' : IsPreconnected (A \ {e 0, e 1})) (hw0 : w 0 ∈ A \ {e 0, e 1})
    (hw1 : w 1 ∉ ({e 0, e 1} : Set ℂ)) : w 1 ∈ A \ {e 0, e 1} := by
  obtain ⟨G, hGc, hGi, hGim, hGfix, hGline⟩ := he.exists_straighten
  set u := e 0
  set v := e 1
  have hu : ‖u‖ = 1 := he.norm_zero
  have hv : ‖v‖ = 1 := he.norm_one
  have hfr : ∀ z, ‖z‖ = 1 → z ∉ ({u, v} : Set ℂ) → sideLine u v z ≠ 0 := fun z hz hne h => by
    obtain ⟨-, hseg⟩ := mem_segment_of_sideLine_eq_zero hu hv he.ne h hz.le
    rw [segment_eq_image] at hseg
    obtain ⟨t, ht, rfl⟩ := hseg
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [u] at hne
    rcases ht.2.eq_or_lt with rfl | ht1
    · simp [v] at hne
    exact (norm_combo_lt_one hu hv he.ne ⟨ht0, ht1⟩).ne hz
  set H := invFunOn G (closedBall 0 1)
  have hH : ContinuousOn H (closedBall 0 1) := by
    have h := continuousOn_invFunOn_of_isCompact (isCompact_closedBall (0 : ℂ) 1) hGc hGi
    rwa [hGim] at h
  have hHfix : ∀ z, ‖z‖ = 1 → H z = z := fun z hz => by
    have h := hGi.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz.le)
    rwa [hGfix z hz] at h
  have hwb : MapsTo w (Icc 0 1) (closedBall 0 1) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [hw.norm_zero]
    rcases ht.2.eq_or_lt with rfl | ht1
    · simp [hw.norm_one]
    exact mem_closedBall_zero_iff.2 (hw.norm_lt t ⟨ht0, ht1⟩).le
  -- along the straightened crosscut the line is not met
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, sideLine u v (H (w t)) ≠ 0 := by
    intro t ht h
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact hfr _ hw.norm_zero hw0.2 (by rwa [hHfix _ hw.norm_zero] at h)
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact hfr _ hw.norm_one hw1 (by rwa [hHfix _ hw.norm_one] at h)
    have hin : H (w t) ∈ closedBall (0 : ℂ) 1 := invFunOn_mem (hGim.symm.subset (hwb ht))
    have hGH : G (H (w t)) = w t := invFunOn_eq (hGim.symm.subset (hwb ht))
    obtain ⟨-, hseg⟩ := mem_segment_of_sideLine_eq_zero hu hv he.ne h
      (mem_closedBall_zero_iff.1 hin)
    rw [segment_eq_image] at hseg
    obtain ⟨s, hs, hs'⟩ := hseg
    have hes : e s = w t := by rw [← hGline s hs, ← hGH, ← hs']
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact (hw.norm_lt t ⟨ht0, ht1⟩).ne (hes ▸ he.norm_zero)
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact (hw.norm_lt t ⟨ht0, ht1⟩).ne (hes ▸ he.norm_one)
    exact disjoint_left.1 hd (mem_image_of_mem w ⟨ht0, ht1⟩) ⟨s, ⟨hs0, hs1⟩, hes⟩
  have hline : ∀ {s : Set ℂ}, IsPreconnected s → (∀ z ∈ s, sideLine u v z ≠ 0) → ∀ {a b : ℂ},
      a ∈ s → b ∈ s → 0 < sideLine u v a → 0 < sideLine u v b := by
    intro s hs h0 a b ha hb hpos
    by_contra hn
    obtain ⟨z, hz, hz'⟩ := hs.intermediate_value hb ha (continuous_sideLine u v).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hn, hpos.le⟩)
    exact h0 z hz hz'
  have hA0 : ∀ z ∈ A \ {u, v}, sideLine u v z ≠ 0 := fun z hz =>
    hfr z (mem_sphere_zero_iff_norm.1 (hA hz.1)) hz.2
  have hpath : ∀ z ∈ (fun t => H (w t)) '' Icc 0 1, sideLine u v z ≠ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hne t ht
  have hpc : IsPreconnected ((fun t => H (w t)) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hH.comp hw.continuousOn hwb)
  have m0 : w 0 ∈ (fun t => H (w t)) '' Icc 0 1 := ⟨0, by simp, hHfix _ hw.norm_zero⟩
  have m1 : w 1 ∈ (fun t => H (w t)) '' Icc 0 1 := ⟨1, by simp, hHfix _ hw.norm_one⟩
  have hmem : w 1 ∈ A := by
    rcases lt_or_gt_of_ne (hA0 _ hw0) with hneg | hpos
    · have hpos' : ∀ z ∈ A, 0 ≤ sideLine v u z := fun z hz => by
        by_cases hz' : z ∈ ({u, v} : Set ℂ)
        · refine (sideLine_eq_zero_of_mem_segment ?_).ge
          rcases hz' with rfl | rfl
          exacts [right_mem_segment ℝ v u, left_mem_segment ℝ v u]
        rw [sideLine_swap u v, neg_nonneg]
        exact not_lt.1 fun h => hneg.not_gt (hline hAc' hA0 ⟨hz, hz'⟩ hw0 h)
      rw [Skein.eq_sphere_inter_of_isConnected hv hu he.ne.symm hA hAc h1 h0 hpos']
      refine ⟨mem_sphere_zero_iff_norm.2 hw.norm_one, ?_⟩
      show 0 ≤ sideLine v u (w 1)
      rw [sideLine_swap u v, neg_nonneg]
      exact not_lt.1 fun h => hneg.not_gt (hline hpc hpath m1 m0 h)
    · have hpos' : ∀ z ∈ A, 0 ≤ sideLine u v z := fun z hz => by
        by_cases hz' : z ∈ ({u, v} : Set ℂ)
        · refine (sideLine_eq_zero_of_mem_segment ?_).ge
          rcases hz' with rfl | rfl
          exacts [left_mem_segment ℝ u v, right_mem_segment ℝ u v]
        exact (hline hAc' hA0 hw0 ⟨hz, hz'⟩ hpos).le
      rw [Skein.eq_sphere_inter_of_isConnected hu hv he.ne hA hAc h0 h1 hpos']
      exact ⟨mem_sphere_zero_iff_norm.2 hw.norm_one, (hline hpc hpath m0 m1 hpos).le⟩
  exact ⟨hmem, hw1⟩

namespace Necklace

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} (N : Necklace F n)

/-- An arc across a quarter pulls back to a crosscut of the disc. -/
theorem isCrosscut_model_inv {q : Bool × Bool} {u : ℝ → F} (hu : ContinuousOn u (Icc 0 1))
    (hinj : InjOn u (Icc 0 1)) (hm : MapsTo u (Ioo 0 1) (N.quarter q))
    (h0 : u 0 ∈ N.closedQuarter q \ N.quarter q) (h1 : u 1 ∈ N.closedQuarter q \ N.quarter q) :
    IsCrosscut (invFunOn (N.model q) (closedBall 0 1) ∘ u) := by
  have hM := N.isDiscModel q
  set L := invFunOn (N.model q) (closedBall 0 1)
  have hL : ∀ x ∈ N.closedQuarter q, L x ∈ closedBall 0 1 ∧ N.model q (L x) = x := fun x hx => by
    have hx' : x ∈ N.model q '' closedBall 0 1 := hM.image_closedBall.symm ▸ hx
    exact ⟨invFunOn_mem hx', invFunOn_eq hx'⟩
  have hball : ∀ x ∈ N.closedQuarter q, (x ∈ N.quarter q ↔ ‖L x‖ < 1) := fun x hx => by
    show x ∈ _ ↔ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hM.image_ball.symm.subset h
      rw [hM.injOn (hL _ hx).1 (ball_subset_closedBall hz) (hL _ hx).2]
      exact mem_ball_zero_iff.1 hz
    · rw [← (hL x hx).2]
      exact hM.image_ball.subset (mem_image_of_mem _ (mem_ball_zero_iff.2 h))
  have hmaps : MapsTo u (Icc 0 1) (N.closedQuarter q) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact h0.1
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact h1.1
    exact ⟨(hm ⟨ht0, ht1⟩).1.le, (hm ⟨ht0, ht1⟩).2.le⟩
  have hend : ∀ x ∈ N.closedQuarter q \ N.quarter q, ‖L x‖ = 1 := fun x hx =>
    le_antisymm (mem_closedBall_zero_iff.1 (hL x hx.1).1)
      (not_lt.1 fun h => hx.2 ((hball x hx.1).2 h))
  refine ⟨?_, fun s hs t ht e => hinj hs ht ?_, hend _ h0, hend _ h1,
    fun t ht => (hball _ (hmaps (Ioo_subset_Icc_self ht))).1 (hm ht)⟩
  · have h := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hM.continuousOn hM.injOn
    rw [hM.image_closedBall] at h
    exact h.comp hu hmaps
  · rw [← (hL _ (hmaps hs)).2, ← (hL _ (hmaps ht)).2]
    exact congrArg _ e

/-- **Chords of a quarter do not interleave.** An arc across a quarter disjoint from another one,
starting inside an arc of the frontier between the ends of that one, also ends there. -/
theorem mem_of_disjoint_chords {q : Bool × Bool} {u w : ℝ → F} (hu : ContinuousOn u (Icc 0 1))
    (hui : InjOn u (Icc 0 1)) (hum : MapsTo u (Ioo 0 1) (N.quarter q))
    (hw : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwm : MapsTo w (Ioo 0 1) (N.quarter q)) (hd : Disjoint (w '' Ioo 0 1) (u '' Ioo 0 1))
    {A : Set F} (hA : A ⊆ N.closedQuarter q \ N.quarter q) (hAc : IsPreconnected A)
    (h0 : u 0 ∈ A) (h1 : u 1 ∈ A) (hAc' : IsPreconnected (A \ {u 0, u 1}))
    (hw0 : w 0 ∈ A \ {u 0, u 1}) (hw1 : w 1 ∈ N.closedQuarter q \ N.quarter q)
    (hne : w 1 ∉ ({u 0, u 1} : Set F)) : w 1 ∈ A \ {u 0, u 1} := by
  have hM := N.isDiscModel q
  set L := invFunOn (N.model q) (closedBall 0 1)
  have hsub : N.closedQuarter q = N.model q '' closedBall 0 1 := hM.image_closedBall.symm
  have hinv : ∀ {x}, x ∈ N.closedQuarter q → N.model q (L x) = x := fun hx =>
    invFunOn_eq (hsub.subset hx)
  have hLc : ContinuousOn L (N.closedQuarter q) := by
    rw [hsub]
    exact continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hM.continuousOn hM.injOn
  have he := N.isCrosscut_model_inv hu hui hum (hA h0) (hA h1)
  have hf := N.isCrosscut_model_inv hw hwi hwm (hA hw0.1) hw1
  have hsph : L '' A ⊆ sphere 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_sphere_zero_iff_norm.2 (le_antisymm
      (mem_closedBall_zero_iff.1 (invFunOn_mem (hsub.subset (hA hx).1))) (not_lt.1 fun h => ?_))
    exact (hA hx).2 (hM.image_ball.subset ⟨L x, mem_ball_zero_iff.2 h, hinv (hA hx).1⟩)
  have hdiff : ∀ {x}, x ∈ N.closedQuarter q →
      (L x ∈ ({L (u 0), L (u 1)} : Set ℂ) ↔ x ∈ ({u 0, u 1} : Set F)) := fun {x} hx => by
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · exact .inl (by rw [← hinv hx, h, hinv (hA h0).1])
      · exact .inr (by rw [← hinv hx, h, hinv (hA h1).1]; rfl)
    · rintro (rfl | rfl)
      exacts [.inl rfl, .inr rfl]
  have himg : L '' A \ {L (u 0), L (u 1)} = L '' (A \ {u 0, u 1}) := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, fun h => hz ((hdiff (hA hx).1).2 h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h => hx' ((hdiff (hA hx).1).1 h)⟩
  have hdis : Disjoint ((L ∘ w) '' Ioo 0 1) ((L ∘ u) '' Ioo 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    refine disjoint_left.1 hd ⟨s, hs, rfl⟩ ⟨t, ht, ?_⟩
    rw [← hinv ⟨(hum ht).1.le, (hum ht).2.le⟩, ← hinv ⟨(hwm hs).1.le, (hwm hs).2.le⟩]
    exact congrArg _ h
  obtain ⟨⟨x, hx, hxe⟩, -⟩ := he.mem_of_disjoint hf hdis hsph
    (hAc.image _ (hLc.mono fun x hx => (hA hx).1)) ⟨_, h0, rfl⟩ ⟨_, h1, rfl⟩
    (himg ▸ hAc'.image _ (hLc.mono fun x hx => (hA hx.1).1))
    (himg ▸ ⟨w 0, hw0, rfl⟩) (fun h => hne ((hdiff hw1.1).1 h))
  refine ⟨?_, hne⟩
  rwa [← hinv hw1.1, show L (w 1) = L x from hxe.symm, hinv (hA hx).1]

end Necklace

end Canon

end
