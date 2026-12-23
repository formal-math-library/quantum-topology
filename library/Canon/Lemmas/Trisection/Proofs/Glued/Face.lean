/-
The faces of a diagram with thickened faces.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Trisection.Proofs.Glued.Plane

/-!
# The faces of a spread

The face of a colour is the middle level of its thickened part and the ray of the triangle over the
surface, hence a handlebody.

## Main results

* `HandleCalculus.IsSpread.exists_faceMap`.
-/

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Trisection (polar sector halfDisc model)
open Manifold3 (smoothHandlebody)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {h : Fin 3 → E3 × ℝ → X.carrier}
  {κ : Fin 3 → T.surface.carrier × ℝ → E3} {piece : Fin 3 → Set X.carrier}

private theorem fin_three_cases : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide

private theorem fin_three_add : ∀ c : Fin 3, c + 1 + 1 = c + 2 ∧ c + 2 + 1 = c := by decide

theorem continuous_stripPoint (c : Fin 3) : Continuous fun p : ℝ × ℝ => stripPoint c p.1 p.2 := by
  have : ∀ α : ℝ, Continuous fun r => polar r α := fun α => by
    simp only [polar]
    fun_prop
  exact ((this _).comp (continuous_const.add continuous_fst)).add
    ((this _).comp (continuous_const.mul continuous_snd))

theorem stripPoint_neg_one (c : Fin 3) : stripPoint c (-1) 0 = 0 := by
  ext i
  fin_cases i <;> simp [stripPoint, polar]

namespace IsSpread

/-- The collar of the surface in the handlebody is open. -/
theorem isOpenEmbedding_collar {ρ : ℝ} (hs : IsSpread T X Φ h κ piece ρ) (c : Fin 3) :
    IsOpenEmbedding (κ c) :=
  .of_continuous_injective_isOpenMap (hs.isLocalDiffeomorph_collar c).isLocalHomeomorph.continuous
    (hs.injective_collar c) (hs.isLocalDiffeomorph_collar c).isLocalHomeomorph.isOpenMap

/-- **The face of a colour is a handlebody** bounded by the surface. -/
theorem exists_faceMap {ρ : ℝ} (hs : IsSpread T X Φ h κ piece ρ) [CompactSpace T.surface.carrier]
    (c : Fin 3) :
    ∃ u : E3 → X.carrier, ContinuousOn u (smoothHandlebody T.genus) ∧
      InjOn u (smoothHandlebody T.genus) ∧
      u '' smoothHandlebody T.genus = piece (c + 2) ∩ piece c ∧
      (∀ x, u (κ c (x, 0)) = Φ (x, 0)) ∧
      ∀ q ∈ smoothHandlebody T.genus,
        u q ∈ piece (c + 1) ↔ q ∈ frontier (smoothHandlebody T.genus) := by
  classical
  set H := smoothHandlebody T.genus
  have hκ := hs.isOpenEmbedding_collar c
  -- the level of the strip over a level of the collar
  let l : ℝ → ℝ := fun s => min (3 * s - 1) s
  have hl : Continuous l := by fun_prop
  let v : T.surface.carrier × ℝ → X.carrier := fun p => Φ (p.1, stripPoint c (l p.2) 0)
  have hv : Continuous v := hs.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
    ((continuous_stripPoint c).comp ((hl.comp continuous_snd).prodMk continuous_const)))
  let u : E3 → X.carrier := fun q =>
    if hq : q ∈ κ c '' (univ ×ˢ Iio 1) then v hq.choose else h c (q, 0)
  have hu : ∀ x s, s < 1 → u (κ c (x, s)) = v (x, s) := fun x s hs1 => by
    have hq : κ c (x, s) ∈ κ c '' (univ ×ˢ Iio 1) := ⟨(x, s), ⟨mem_univ _, hs1⟩, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos hq]
    exact congrArg v (hκ.injective hq.choose_spec.2)
  have hlhalf : ∀ s, 1 / 2 ≤ s → l s = s := fun s h2 => min_eq_right (by linarith)
  have hllow : ∀ s, s ≤ 1 / 2 → l s = 3 * s - 1 := fun s h2 => min_eq_left (by linarith)
  -- beyond the lower half of the collar it is the middle level
  have hfar : ∀ q ∈ H, q ∉ κ c '' (univ ×ˢ Icc 0 (1 / 2)) → u q = h c (q, 0) := by
    intro q hq hqK
    by_cases hq1 : q ∈ κ c '' (univ ×ˢ Iio 1)
    · obtain ⟨⟨x, s⟩, ⟨-, hs1 : s < 1⟩, rfl⟩ := hq1
      have hs0 := (hs.collar_mem_iff c x s).1 hq
      have hs2 : 1 / 2 < s := by
        by_contra! hle
        exact hqK ⟨_, ⟨mem_univ _, hs0, hle⟩, rfl⟩
      rw [hu x s hs1]
      show Φ (x, stripPoint c (l s) 0) = _
      rw [hlhalf s hs2.le, hs.attach c x s 0 hs0 hs1 (by simp)]
    · exact dif_neg hq1
  have hKcl : IsClosed (κ c '' (univ ×ˢ Icc 0 (1 / 2))) :=
    ((isCompact_univ.prod isCompact_Icc).image hκ.continuous).isClosed
  have hcases : ∀ q ∈ H, (∃ x s, s ∈ Icc (0 : ℝ) (1 / 2) ∧ κ c (x, s) = q) ∨
      q ∉ κ c '' (univ ×ˢ Icc 0 (1 / 2)) := by
    intro q hq
    by_cases hqK : q ∈ κ c '' (univ ×ˢ Icc 0 (1 / 2))
    · obtain ⟨⟨x, s⟩, ⟨-, hs'⟩, rfl⟩ := hqK
      exact .inl ⟨x, s, hs', rfl⟩
    · exact .inr hqK
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  -- the points over the ray
  have hray : ∀ r ∈ Icc (-1 : ℝ) 0, stripPoint c r 0 ∈ triangle := by
    rintro r ⟨hr1, hr0⟩
    rw [mem_triangle_iff_above]
    have a0 := above_stripPoint c r 0
    have b0 := along_stripPoint c r 0
    set w := stripPoint c r 0
    have a1 := above_add_one c w
    have a2 := above_succ_add_one c w
    have a3 := above_add_two_add_one c w
    intro d
    rcases fin_three_cases c d with rfl | rfl | rfl <;> linarith
  have hsec : ∀ r, -1 ≤ r → stripPoint c r 0 ∈ sector (c + 2) ∧ stripPoint c r 0 ∈ sector c ∧
      (stripPoint c r 0 ∈ sector (c + 1) ↔ r = -1) := by
    intro r hr1
    have a0 := above_stripPoint c r 0
    have b0 := along_stripPoint c r 0
    set w := stripPoint c r 0
    have a1 := above_add_one c w
    have a4 := along_sum c w
    simp only [mem_sector_iff_along, (fin_three_add c).1, (fin_three_add c).2]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_⟩
    · linarith [h.1]
    · constructor <;> linarith
  -- the points of the lower half of the collar
  have hlow : ∀ x s, s ∈ Icc (0 : ℝ) (1 / 2) →
      u (κ c (x, s)) = Φ (x, stripPoint c (3 * s - 1) 0) := fun x s hs' => by
    rw [hu x s (by linarith [hs'.2])]
    show Φ (x, stripPoint c (l s) 0) = _
    rw [hllow s hs'.2]
  refine ⟨u, fun q hq => ?_, ?_, ?_, fun x => ?_, fun q hq => ?_⟩
  · by_cases hq1 : q ∈ κ c '' (univ ×ˢ Iio 1)
    · obtain ⟨⟨x, s⟩, ⟨-, hs1⟩, rfl⟩ := hq1
      refine (hκ.continuousAt_iff.1 (hv.continuousAt.congr ?_)).continuousWithinAt
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
        (show (x, s) ∈ univ ×ˢ Iio (1 : ℝ) from ⟨mem_univ _, hs1⟩)] with p hp
      exact (hu p.1 p.2 hp.2).symm
    · have hqK : q ∉ κ c '' (univ ×ˢ Icc 0 (1 / 2)) := fun hK => hq1 (image_mono
        (prod_mono_right fun s hs' => mem_Iio.2 (by linarith [hs'.2])) hK)
      have hc : ContinuousOn (fun q => h c (q, 0)) H :=
        (hs.isLocalDiffeomorphOn_handle c).contMDiffOn.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun q hq => ⟨hq, h0⟩
      refine (hc q hq).congr_of_eventuallyEq ?_ (hfar q hq hqK)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hKcl.isOpen_compl.mem_nhds hqK)] with q' hq' hK'
      exact hfar q' hq' hK'
  · -- a point over the ray is not on the far part of the middle level
    have hne : ∀ x s q, s ∈ Icc (0 : ℝ) (1 / 2) → q ∈ H → q ∉ κ c '' (univ ×ˢ Icc 0 (1 / 2)) →
        u (κ c (x, s)) ≠ u q := by
      intro x s q hs' hq hqK he
      rw [hlow x s hs', hfar q hq hqK] at he
      rcases le_total 0 (3 * s - 1) with h1 | h1
      · rw [← hs.attach c x _ 0 h1 (by linarith [hs'.2]) (by simp)] at he
        obtain ⟨hq', -⟩ := Prod.mk.inj (hs.injOn_handle c
          ⟨(hs.collar_mem_iff c x _).2 h1, h0⟩ ⟨hq, h0⟩ he)
        exact hqK ⟨_, ⟨mem_univ _, h1, by linarith [hs'.2]⟩, hq'⟩
      · have hmem := (hs.mem_handle_iff c x _ (.inl (hray _ ⟨by linarith [hs'.1], h1⟩))).1
          ⟨_, ⟨hq, h0⟩, he.symm⟩
        rw [mem_halfStrip_iff_above, above_stripPoint] at hmem
        rw [show 3 * s - 1 = 0 by linarith [hmem.1]] at he
        rw [← hs.attach c x 0 0 le_rfl one_pos (by simp)] at he
        obtain ⟨hq', -⟩ := Prod.mk.inj (hs.injOn_handle c
          ⟨(hs.collar_mem_iff c x _).2 le_rfl, h0⟩ ⟨hq, h0⟩ he)
        exact hqK ⟨_, ⟨mem_univ _, le_rfl, by norm_num⟩, hq'⟩
    intro q hq q' hq' he
    rcases hcases q hq with ⟨x, s, hs', rfl⟩ | hK <;>
      rcases hcases q' hq' with ⟨x', s', hs'', rfl⟩ | hK'
    · rw [hlow x s hs', hlow x' s' hs''] at he
      have he' := hs.isOpenEmbedding.injective he
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, he'⟩ := he'
      have := congrArg (above c) he'
      rw [above_stripPoint, above_stripPoint] at this
      rw [show s = s' by linarith]
    · exact absurd he (hne x s q' hs' hq' hK')
    · exact absurd he.symm (hne x' s' q hs'' hq hK)
    · rw [hfar q hq hK, hfar q' hq' hK'] at he
      exact (Prod.mk.inj (hs.injOn_handle c ⟨hq, h0⟩ ⟨hq', h0⟩ he)).1
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      rcases hcases q hq with ⟨x, s, hs', rfl⟩ | hK
      · rw [hlow x s hs']
        rcases le_total 0 (3 * s - 1) with h1 | h1
        · rw [← hs.attach c x _ 0 h1 (by linarith [hs'.2]) (by simp)]
          have := hs.handle_mem_piece c _ ((hs.collar_mem_iff c x _).2 h1) 0 h0
          exact ⟨this.2.1.2 le_rfl, this.1.2 le_rfl⟩
        · have hn : stripPoint c (3 * s - 1) 0 ∈ nearTriangle ρ :=
            .inl (hray _ ⟨by linarith [hs'.1], h1⟩)
          obtain ⟨h2, h3, -⟩ := hsec (3 * s - 1) (by linarith [hs'.1])
          exact ⟨(hs.mem_piece_iff _ x _ hn).2 h2, (hs.mem_piece_iff _ x _ hn).2 h3⟩
      · rw [hfar q hq hK]
        have := hs.handle_mem_piece c q hq 0 h0
        exact ⟨this.2.1.2 le_rfl, this.1.2 le_rfl⟩
    · rintro p hp
      have hlift : ∀ x r, r ∈ Icc (-1 : ℝ) (1 / 2) → Φ (x, stripPoint c r 0) ∈ u '' H := by
        rintro x r ⟨hr1, hr2⟩
        refine ⟨κ c (x, (r + 1) / 3), (hs.collar_mem_iff c x _).2 (by linarith), ?_⟩
        rw [hlow x _ ⟨by linarith, by linarith⟩]
        ring_nf
      rcases hs.inter_piece c hp with ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩
      · have := hs.handle_mem_piece c y hy t ht
        obtain rfl : t = 0 := le_antisymm (this.2.1.1 hp.1) (this.1.1 hp.2)
        rcases hcases y hy with ⟨x, s, hs', rfl⟩ | hK
        · rw [hs.attach c x s 0 hs'.1 (by linarith [hs'.2]) (by simp)]
          exact hlift x s ⟨by linarith [hs'.1], hs'.2⟩
        · exact ⟨y, hy, hfar y hy hK⟩
      · have h2 := (hs.mem_piece_iff _ x w (.inl hw)).1 hp.1
        have h3 := (hs.mem_piece_iff _ x w (.inl hw)).1 hp.2
        rw [mem_sector_iff_along] at h2 h3
        rw [(fin_three_add c).2] at h2
        have h4 : along c w = 0 := le_antisymm h2.2 h3.1
        have a1 := above_add_one c w
        have h5 := (mem_triangle_iff_above w).1 hw c
        rw [← stripPoint_above_along c w, h4]
        exact hlift x _ ⟨by linarith [h3.2], by linarith⟩
  · rw [hlow x 0 ⟨le_rfl, by norm_num⟩, mul_zero, zero_sub, stripPoint_neg_one]
  · rw [← hs.range_collar c]
    rcases hcases q hq with ⟨x, s, hs', rfl⟩ | hK
    · have hr : κ c (x, s) ∈ range (fun x => κ c (x, 0)) ↔ s = 0 := by
        refine ⟨fun ⟨x', he⟩ => ?_, fun h => ⟨x, by rw [h]⟩⟩
        exact (congrArg Prod.snd (hκ.injective he)).symm
      rw [hr, hlow x s hs']
      rcases le_total 0 (3 * s - 1) with h1 | h1
      · rw [← hs.attach c x _ 0 h1 (by linarith [hs'.2]) (by simp)]
        exact iff_of_false (hs.handle_mem_piece c _ ((hs.collar_mem_iff c x _).2 h1) 0 h0).2.2
          (by linarith)
      · rw [hs.mem_piece_iff _ x _ (.inl (hray _ ⟨by linarith [hs'.1], h1⟩)),
          (hsec (3 * s - 1) (by linarith [hs'.1])).2.2]
        constructor <;> intro h <;> linarith
    · rw [hfar q hq hK]
      refine iff_of_false (hs.handle_mem_piece c q hq 0 h0).2.2 ?_
      rintro ⟨x, rfl⟩
      exact hK ⟨_, ⟨mem_univ _, le_rfl, by norm_num⟩, rfl⟩

end IsSpread

end HandleCalculus

end
