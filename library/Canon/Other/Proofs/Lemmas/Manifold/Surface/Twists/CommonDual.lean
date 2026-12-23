import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides

/-!
# A common dual of two curves which separate together

Let two disjoint curves separate a set together, the second alone not. A curve which crosses the
first once must cross the second; surgery along arcs of the second between consecutive crossings,
keeping the crossing with the first, brings the crossings down to one.

## Main results

* `Canon.exists_meetsOnce_both`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Let disjoint curves of an open subset separate an open set together, the second alone not. If
the first has a dual in the subset, both have a common one there. -/
theorem exists_meetsOnce_both (o : ManifoldOrientation (𝓡 2) F) {U V : Set F} (hU : IsOpen U)
    (hV : IsOpen V) (hVU : V ⊆ U) {a e : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ V)
    (he : e.range ⊆ V) (hea : e.IsTransverse a) (hea1 : (e.range ∩ a.range).ncard = 1) :
    ∀ b : SimpleClosedCurve (𝓡 2) F, b.range ⊆ V → Disjoint a.range b.range →
      IsPreconnected (U \ b.range) → ¬ IsPreconnected ((U \ b.range) \ a.range) →
      ∃ c : SimpleClosedCurve (𝓡 2) F, c.range ⊆ V ∧ c.IsTransverse a ∧
        (c.range ∩ a.range).ncard = 1 ∧ c.IsTransverse b ∧ (c.range ∩ b.range).ncard = 1 := by
  intro b hb hab hUb hsep
  -- a dual transverse to the second curve
  obtain ⟨g, hg, hge, hgV⟩ := exists_annularBand_subset o hV he
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (hg.eventually_ncard_eq o (g := a) (hge.symm ▸ hea))
  obtain ⟨s, hsI, -, hsb⟩ := hg.exists_isTransverse_parallel (fun _ : Unit => b) hδ finite_empty
  obtain ⟨hsa, hcard⟩ := hev (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hsI.1]; exact hsI.2)
  rw [hge, hea1] at hcard
  suffices key : ∀ (k : ℕ) (d b : SimpleClosedCurve (𝓡 2) F), d.range ⊆ V → b.range ⊆ V →
      Disjoint a.range b.range → IsPreconnected (U \ b.range) →
      ¬ IsPreconnected ((U \ b.range) \ a.range) → d.IsTransverse a →
      (d.range ∩ a.range).ncard = 1 → d.IsTransverse b → (d.range ∩ b.range).ncard = k →
      ∃ c : SimpleClosedCurve (𝓡 2) F, c.range ⊆ V ∧ c.IsTransverse a ∧
        (c.range ∩ a.range).ncard = 1 ∧ c.IsTransverse b ∧ (c.range ∩ b.range).ncard = 1 from
    key _ (hg.parallel s) b
      ((range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : (hg.parallel s).range ⊆ range g).trans hgV)
      hb hab hUb hsep hsa hcard (hsb ()) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d b hd hb hab hUb hsep hda hda1 hdb hk
    have hfin := finite_inter_range o hdb
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k
      · have hd' : Disjoint d.range b.range :=
          disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero hfin).1 hk)
        refine absurd (isPreconnected_diff_of_odd o (hU.sdiff b.isCompact_range.isClosed) hUb
          (subset_sdiff.2 ⟨ha.trans hVU, hab⟩) (subset_sdiff.2 ⟨hd.trans hVU, hd'⟩) hda.symm ?_)
          hsep
        rw [inter_comm, hda1]
        exact odd_one
      · exact ⟨d, hd, hda, hda1, hdb, hk⟩
    -- two crossings consecutive along the second curve
    obtain ⟨φ, hφI, hφ⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
      (finite_crossings o hdb 0 1)
    obtain ⟨φ₀, φ₁, h₀, h₁, hφlt, hp, hq, hfree⟩ := exists_consecutive o hdb (hk ▸ h2)
      (φ := φ) fun h => hφ ⟨Ioo_subset_Icc_self hφI, h⟩
    have hlt : φ₀ < φ₁ := h₀.trans h₁
    have hpq : b φ₀ ≠ b φ₁ := fun h => hlt.ne
      (b.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hφlt⟩ h)
    obtain ⟨w, hw⟩ := ncard_eq_one.1 hda1
    have hwa : w ∈ d.range ∩ a.range := hw ▸ mem_singleton w
    have hbna : ∀ t, b t ∉ a.range := fun t h => disjoint_left.1 hab h ⟨t, rfl⟩
    obtain ⟨x₀, x, x₁, hx₀, hx₁, hx', hxw, hends⟩ := d.exists_arc hp hq hwa.1 hpq
      (fun h => hbna φ₀ (h ▸ hwa.2)) (fun h => hbna φ₁ (h ▸ hwa.2))
    have hx : x₀ < x₁ := hx₀.trans hx₁
    have hxb : d x₀ ∈ b.range ∧ d x₁ ∈ b.range := by
      rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨_, e₀.symm⟩, ⟨_, e₁.symm⟩⟩
    -- a parallel of the second curve crossed less
    have hW : IsOpen (V \ a.range) := hV.sdiff a.isCompact_range.isClosed
    obtain ⟨f, hf, hfb, hfW⟩ := exists_annularBand_subset o hW (subset_sdiff.2 ⟨hb, hab.symm⟩)
    obtain ⟨r, hr, -, hrd, hrcard⟩ := hf.exists_parallel_arc o (g := d) (hfb.symm ▸ hdb.symm) hx
      hx' (hfb.symm ▸ hxb.1) one_pos
    set b' := hf.parallel r
    have hb'W : b'.range ⊆ V \ a.range :=
      (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : b'.range ⊆ range f).trans hfW
    have hbd : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr)
    have hend : d x₀ ∉ a.range ∪ b'.range ∧ d x₁ ∉ a.range ∪ b'.range := by
      refine ⟨?_, ?_⟩ <;> rintro (h | h)
      exacts [disjoint_left.1 hab h hxb.1, disjoint_left.1 hbd hxb.1 h,
        disjoint_left.1 hab h hxb.2, disjoint_left.1 hbd hxb.2 h]
    obtain ⟨γ, hγV, hγK, hγt⟩ := exists_surgery_inter o hV hd hb hdb hx hx' hlt hφlt
      (hends.imp id id) hfree (a.isCompact_range.isClosed.union b'.isCompact_range.isClosed)
      hend.1 hend.2
    have hres : ∀ S ⊆ a.range ∪ b'.range, γ.range ∩ S =
        (d.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S := fun S hS => by
      have hk := congrArg (· ∩ S) hγK
      simpa only [inter_assoc, inter_eq_right.2 hS] using hk
    have hγa1 : (γ.range ∩ a.range).ncard = 1 := by
      rw [hres _ subset_union_left, ncard_eq_one]
      refine ⟨w, subset_antisymm ?_ (singleton_subset_iff.2
        ⟨.inl ⟨x, ⟨hx₀, hx₁⟩, hxw⟩, hwa.2⟩)⟩
      rintro z ⟨⟨t, -, rfl⟩ | ⟨t, -, rfl⟩, hz⟩
      · rw [← hw]; exact ⟨⟨t, rfl⟩, hz⟩
      · exact absurd hz (hbna t)
    have hγb' : (γ.range ∩ b'.range).ncard < k := by
      rw [hres _ subset_union_right, union_inter_distrib_right,
        (hbd.mono_left (image_subset_range b.toFun _)).inter_eq, union_empty, inter_comm, ← hk]
      refine hrcard.trans_lt ?_
      rw [hfb]
      refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩ hfin
      obtain ⟨t, htI, hta⟩ := (h ⟨⟨x₀, rfl⟩, hxb.1⟩).2
      obtain ⟨m, hm⟩ := d.injective_mod x₀ t hta.symm
      rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [htI.1], by linarith [htI.2]⟩),
        Int.cast_zero, add_zero] at hm
      linarith [htI.1]
    -- the parallel separates with the first curve, and is moved back
    obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o hW hf hfW r 0
    have hT : IsTwistGenerated (𝓡 2) h := .of_isotopy hh.isCompactlyIsotopicToId
    have hha : ∀ z ∈ a.range, h z = z := fun z hz => hh.apply_of_notMem fun hz' => hz'.2 hz
    have hhV : ∀ S : Set F, V ⊆ S → h '' S = S := fun S hS =>
      image_eq_of_eqOn_compl hT.bijective fun z hz => hh.apply_of_notMem fun hz' => hz (hS hz'.1)
    have him : h '' b'.range = b.range := by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp,
        show h ∘ b'.toFun = (hf.parallel 0).toFun from funext hmove, hfb]
    have hima : h '' a.range = a.range := (image_congr hha).trans (image_id' _)
    have hpre : h '' (U \ b'.range) = U \ b.range := by
      rw [image_sdiff hT.bijective.1, hhV U hVU, him]
    obtain ⟨h', hh', hl, -⟩ := hh.exists_inverse
    obtain ⟨c, hcV, hca, hca1, hcb, hcb1⟩ := ih _ hγb' γ b' hγV (hb'W.trans sdiff_subset)
      (subset_sdiff.1 hb'W).2.symm
      (by rw [← hl.image_image (U \ b'.range), hpre]
          exact hUb.image h'
            (IsTwistGenerated.of_isotopy
              hh'.isCompactlyIsotopicToId).contMDiff.continuous.continuousOn)
      (fun hc => hsep (by
        rw [← hpre, ← hima, ← image_sdiff hT.bijective.1]
        exact hc.image h hT.contMDiff.continuous.continuousOn))
      (hγt a subset_union_left hda (SimpleClosedCurve.isTransverse_of_disjoint hab.symm))
      hγa1 (hγt b' subset_union_right hrd.symm (SimpleClosedCurve.isTransverse_of_disjoint hbd))
      rfl
    obtain ⟨c', hc', -⟩ := c.exists_map hT
    have hc'r : c'.range = h '' c.range := by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hc', range_comp]
    refine ⟨c', hc'r ▸ hhV V subset_rfl ▸ image_mono hcV,
      hca.map hT hc' (funext fun t => (hha _ ⟨t, rfl⟩).symm), ?_,
      hcb.map hT hc' ?_, ?_⟩
    · rw [hc'r, ← hima, ← image_inter hT.bijective.1, ncard_image_of_injective _ hT.bijective.1,
        hca1]
    · exact (congrArg SimpleClosedCurve.toFun hfb.symm).trans (funext fun t => (hmove t).symm)
    · rw [hc'r, ← him, ← image_inter hT.bijective.1, ncard_image_of_injective _ hT.bijective.1,
        hcb1]

end Canon
