import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.DisjointPair

/-!
# A curve missing a chain of three curves

Let `b` cross each of two disjoint curves once, and let these together not separate an open set.
A parallel of the one, slid along `b` over the other, misses all three and does not separate the
set.

## Main results

* `Canon.exists_disjoint_of_chain`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A dual of `c` missing `a` is slid off the arc of `b` from `a` to `c`. -/
private lemma exists_dual_off_arc (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b c : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U) (h0 : a 0 = b 0)
    (hab : a.IsTransverse b) (h1 : ∀ s t, a s = b t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m)
    (hac : Disjoint a.range c.range) {tq : ℝ} (htq : tq ∈ Ioo (0 : ℝ) 1) (hbq : b tq ∈ c.range)
    (hbc : ∀ t ∈ Ico 0 tq, b t ∉ c.range) :
    ∀ (k : ℕ) (d : SimpleClosedCurve (𝓡 2) F), d.range ⊆ U → Disjoint a.range d.range →
      d.IsTransverse b → d.IsTransverse c → (d.range ∩ c.range).ncard = 1 →
      Disjoint (d.range ∩ c.range) b.range → (d.range ∩ b.range).ncard = k →
      ∃ d' : SimpleClosedCurve (𝓡 2) F, d'.range ⊆ U ∧ Disjoint a.range d'.range ∧
        d'.IsTransverse c ∧ (d'.range ∩ c.range).ncard = 1 ∧
        ∀ t ∈ Icc 0 tq, b t ∉ d'.range := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d hd had hdb hdc hd1 hoff hk
    by_cases hfree : ∀ t ∈ Icc 0 tq, b t ∉ d.range
    · exact ⟨d, hd, had, hdc, hd1, hfree⟩
    push Not at hfree
    obtain ⟨t₀, ht₀, ht₀d⟩ := hfree
    obtain ⟨t₁, ⟨ht₁I, ht₁⟩, hmin⟩ := (isCompact_Icc.inter_right
      (d.isCompact_range.isClosed.preimage b.contMDiff_toFun.continuous)).exists_isLeast
      ⟨t₀, ht₀, ht₀d⟩
    have ht₁0 : 0 < t₁ := lt_of_le_of_ne ht₁I.1 fun h =>
      disjoint_left.1 had ⟨0, h0⟩ (h ▸ ht₁ : b 0 ∈ d.range)
    have ht₁q : t₁ < tq := lt_of_le_of_ne ht₁I.2 fun h =>
      disjoint_left.1 hoff ⟨h ▸ ht₁, hbq⟩ ⟨tq, rfl⟩
    obtain ⟨γ, hγU, haγ, hγb, hlt, hγ⟩ := exists_slide o hU (g := fun _ : Unit => c) ha hb hd h0
      hab h1 had (fun _ => SimpleClosedCurve.isTransverse_of_disjoint hac) hdb (fun _ => hdc)
      ⟨ht₁0, ht₁q.trans htq.2⟩ ht₁
      (fun t ht h => ht.2.not_ge (hmin ⟨⟨ht.1.le, (ht.2.trans ht₁q).le⟩, h⟩))
      fun _ t ht => hbc t ⟨ht.1, lt_of_le_of_lt ht.2 ht₁q⟩
    obtain ⟨hγc, -, hγ1⟩ := hγ ()
    exact ih _ (hk ▸ hlt) γ hγU haγ hγb hγc (hγ1 hac ▸ hd1) (hγ1 hac ▸ hoff) rfl

/-- If a curve crosses each of two disjoint curves once and these together do not separate an open
set, some curve missing all three does not separate the set. -/
theorem exists_disjoint_of_chain (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b c : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U) (hc : c.range ⊆ U)
    (hab : a.IsTransverse b) (hab1 : (a.range ∩ b.range).ncard = 1) (hcb : c.IsTransverse b)
    (hcb1 : (c.range ∩ b.range).ncard = 1) (hac : Disjoint a.range c.range)
    (hnac : IsPreconnected ((U \ a.range) \ c.range)) :
    ∃ z : SimpleClosedCurve (𝓡 2) F, z.range ⊆ U ∧ Disjoint a.range z.range ∧
      Disjoint b.range z.range ∧ Disjoint c.range z.range ∧ IsPreconnected (U \ z.range) := by
  -- the first two curves shifted to meet at parameter zero
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hab1
  obtain ⟨⟨s₀, hs₀⟩, r₀, hr₀⟩ : p ∈ a.range ∩ b.range := by rw [hp]; exact mem_singleton p
  obtain ⟨a', ha', hra, hva⟩ := a.exists_shift s₀
  obtain ⟨b', hb', hrb, hvb⟩ := b.exists_shift r₀
  have h0 : a' 0 = b' 0 := by rw [ha', hb', zero_add, zero_add, hs₀, hr₀]
  have hab' : a'.IsTransverse b' := fun s t h => by
    rw [hva, hvb]
    exact hab _ _ (by rw [← ha', ← hb']; exact h)
  have hone : ∀ s t, a' s = b' t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m := fun s t h => by
    have hmem : a' s ∈ a.range ∩ b.range := ⟨hra ▸ ⟨s, rfl⟩, hrb ▸ ⟨t, h.symm⟩⟩
    rw [hp, mem_singleton_iff] at hmem
    obtain ⟨m, hm⟩ := a.injective_mod s₀ (s + s₀) (by rw [hs₀, ← ha', hmem])
    obtain ⟨n, hn⟩ := b.injective_mod r₀ (t + r₀) (by rw [hr₀, ← hb', ← h, hmem])
    exact ⟨⟨m, by linarith⟩, n, by linarith⟩
  have hcb' : c.IsTransverse b' := fun s t h => by
    rw [hvb]
    exact hcb _ _ (by rw [← hb']; exact h)
  rw [← hra] at ha hac hnac ⊢
  rw [← hrb] at hb hcb1 ⊢
  -- the crossing of the third curve
  obtain ⟨q, hq⟩ := ncard_eq_one.1 hcb1
  obtain ⟨hqc, r, hr⟩ : q ∈ c.range ∩ b'.range := hq ▸ mem_singleton q
  obtain ⟨tq, htq, hrtq⟩ := b'.periodic.exists_mem_Ico₀ one_pos r
  have hbq : b' tq = q := hrtq.symm.trans hr
  have htq0 : 0 < tq := lt_of_le_of_ne htq.1 fun h =>
    disjoint_left.1 hac ⟨0, h0⟩ (show b' 0 ∈ c.range by rw [h, hbq]; exact hqc)
  have honly : ∀ t, b' t ∈ c.range → ∃ m : ℤ, t = tq + m := fun t ht =>
    b'.injective_mod tq t (hbq.trans (hq.subset ⟨ht, t, rfl⟩ : b' t = q).symm)
  have hbc : ∀ t ∈ Ico 0 tq, b' t ∉ c.range := fun t ht h => by
    obtain ⟨m, hm⟩ := honly t h
    have hm0 : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2
      ⟨by linarith [ht.1, htq.2], by linarith [ht.2]⟩)
    rw [hm0, Int.cast_zero, add_zero] at hm
    linarith [ht.2]
  -- a dual of the third curve off the arc
  set V := U \ a'.range
  have hV : IsOpen V := hU.sdiff a'.isCompact_range.isClosed
  have hcV : c.range ⊆ V := subset_sdiff.2 ⟨hc, hac.symm⟩
  obtain ⟨d₀, hd₀V, htd, hd₀1⟩ := exists_dual o hV hcV hnac
  obtain ⟨g, hg, hgd, hgV⟩ := exists_annularBand_subset o hV hd₀V
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (hg.eventually_ncard_eq o (g := c) (hgd.symm ▸ htd.symm))
  obtain ⟨s, hsI, hsS, hsb⟩ := hg.exists_isTransverse_parallel (fun _ : Unit => b') hδ
    (finite_singleton (bandHeight g q))
  obtain ⟨hsc, hcard⟩ := hev (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hsI.1]; exact hsI.2)
  rw [hgd, inter_comm d₀.range, hd₀1] at hcard
  have hsV : (hg.parallel s).range ⊆ V :=
    (range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : (hg.parallel s).range ⊆ range g).trans hgV
  obtain ⟨d, hdU, had, hdc, hd1, hdfree⟩ := exists_dual_off_arc o hU ha hb h0 hab' hone hac
    ⟨htq0, htq.2⟩ (hbq.symm ▸ hqc) hbc _ (hg.parallel s) (hsV.trans sdiff_subset)
    (subset_sdiff.1 hsV).2.symm (hsb ()) hsc hcard
    (disjoint_left.2 fun x hx hxb => hsS (by
      rw [mem_singleton_iff, show q = x from (hq.subset ⟨hx.2, hxb⟩).symm]
      exact (hg.mem_range_parallel_iff.1 hx.1).2.symm)) rfl
  -- the near parallel of the third curve
  obtain ⟨f, hf, hfc, hfV⟩ := exists_annularBand_subset o hV hcV
  have hfb : (hf.parallel 0).IsTransverse b' := hfc.symm ▸ hcb'
  obtain ⟨δ', hδ', hcont⟩ := hf.exists_continuation hfb (lt_min htq0 (sub_pos.2 htq.2))
  obtain ⟨δ'', hδ'', hev'⟩ := Metric.eventually_nhds_iff.1
    (hf.eventually_ncard_eq o (g := d) (hfc.symm ▸ hdc.symm))
  set D := deriv (fun u => bandHeight f (b' u)) tq
  have hbtq : b' tq ∈ (hf.parallel 0).range := hfc.symm ▸ hbq.symm ▸ hqc
  have hD : D ≠ 0 := (hf.isTransverse_parallel_iff b' 0).1 hfb tq
    (hf.mem_range_parallel_iff.1 hbtq).1 (hf.mem_range_parallel_iff.1 hbtq).2
  obtain ⟨w, hw, hwD, hwδ, hwδ'⟩ : ∃ w, w ≠ 0 ∧ w * D < 0 ∧ |w| < δ' ∧ |w| < δ'' := by
    have hm : 0 < min δ' δ'' / 2 := half_pos (lt_min hδ' hδ'')
    have hle : min δ' δ'' / 2 < δ' ∧ min δ' δ'' / 2 < δ'' := by
      constructor <;> linarith [min_le_left δ' δ'', min_le_right δ' δ'']
    rcases hD.lt_or_gt with h | h
    · exact ⟨_, hm.ne', mul_neg_of_pos_of_neg hm h, by rw [abs_of_pos hm]; exact hle.1,
        by rw [abs_of_pos hm]; exact hle.2⟩
    · exact ⟨-(min δ' δ'' / 2), neg_ne_zero.2 hm.ne', mul_neg_of_neg_of_pos (neg_lt_zero.2 hm) h,
        by rw [abs_neg, abs_of_pos hm]; exact hle.1, by rw [abs_neg, abs_of_pos hm]; exact hle.2⟩
  obtain ⟨hwb, τ, hτ, hsurj⟩ := hcont w hwδ
  obtain ⟨hwd, hwcard⟩ := hev' (show dist w 0 < δ'' by rw [Real.dist_eq, sub_zero]; exact hwδ')
  set c' := hf.parallel w
  obtain ⟨hcross, hτsmall, hτsign, -⟩ := hτ tq hbtq
  have hτneg : τ tq < 0 := neg_of_mul_pos_right (hτsign hw) hwD.le
  set t₁ := tq + τ tq
  have hτ₁ := abs_lt.1 hτsmall
  have ht₁ : t₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left tq (1 - tq)], by linarith [htq.2]⟩
  have honlyc' : ∀ t, b' t ∈ c'.range → b' t = b' t₁ := fun t ht => by
    have hshift : ∀ k : ℤ, b' (t₁ + k) = b' t₁ := fun k => by
      simpa using b'.periodic.int_mul k t₁
    obtain ⟨t', ht', rfl⟩ := hsurj t ht
    obtain ⟨m, rfl⟩ := honly t' (hfc ▸ ht')
    obtain ⟨t'', ht'', hte⟩ := hsurj (t₁ + m) (by rw [hshift]; exact hcross)
    obtain ⟨m', rfl⟩ := honly t'' (hfc ▸ ht'')
    obtain ⟨hτ'₁, hτ'₂⟩ := abs_lt.1 (hτ (tq + m') ht'').2.1
    have hmm : m' - m = 0 := int_eq_zero_of_abs_lt (by
      push_cast
      rw [abs_lt]
      constructor <;> linarith [min_le_left tq (1 - tq), min_le_right tq (1 - tq)])
    obtain rfl : m' = m := sub_eq_zero.1 hmm
    rw [show tq + m' + τ (tq + m') = t₁ + m' by linarith, hshift]
  have hc'free : ∀ t ∈ Ioo 0 t₁, b' t ∉ c'.range := fun t ht h => by
    obtain ⟨m, hm⟩ := b'.injective_mod t t₁ (honlyc' t h)
    have hm0 : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2
      ⟨by linarith [ht.2, ht₁.2, ht.1], by linarith [ht.1, ht₁.2]⟩)
    rw [hm0, Int.cast_zero, add_zero] at hm
    linarith [ht.2]
  have hc'V : c'.range ⊆ V :=
    (range_subset_iff.2 fun t => ⟨(t, w), rfl⟩ : c'.range ⊆ range f).trans hfV
  have hcc' : Disjoint c.range c'.range := hfc ▸ hf.disjoint_parallel hw.symm
  have hc'b : (c'.range ∩ b'.range).ncard ≤ 1 := by
    refine (ncard_le_ncard (t := {b' t₁}) ?_ (finite_singleton _)).trans (ncard_singleton _).le
    rintro z ⟨hz, t, rfl⟩
    exact honlyc' t hz
  -- the slide
  obtain ⟨γ, hγU, haγ, hγb, hlt, hγ⟩ := exists_slide o hU
    (g := fun i : Bool => if i then c else d) ha hb (hc'V.trans sdiff_subset) h0 hab' hone
    (subset_sdiff.1 hc'V).2.symm
    (fun i => by
      cases i
      · exact SimpleClosedCurve.isTransverse_of_disjoint had
      · exact SimpleClosedCurve.isTransverse_of_disjoint hac)
    hwb (fun i => by
      cases i
      · exact hwd
      · exact SimpleClosedCurve.isTransverse_of_disjoint hcc'.symm)
    ht₁ hcross hc'free
    (fun i t ht => by
      cases i
      · exact hdfree t ⟨ht.1, by linarith [ht.2]⟩
      · exact hbc t ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨hγd, hγd1, -⟩ := hγ false
  obtain ⟨hγc, -, hγc0⟩ := hγ true
  simp only [Bool.false_eq_true, ↓reduceIte] at hγd hγd1 hγc hγc0
  rw [had.inter_eq, ncard_empty, hwcard, hfc, inter_comm c.range, hd1] at hγd1
  refine ⟨γ, hγU, haγ, ?_, ?_, ?_⟩
  · have h0' : (γ.range ∩ b'.range).ncard = 0 := by omega
    rw [disjoint_iff_inter_eq_empty, inter_comm]
    exact (ncard_eq_zero (finite_inter_range o hγb)).1 h0'
  · rw [disjoint_iff_inter_eq_empty, inter_comm, hγc0 hac, hcc'.symm.inter_eq]
  · have hna : IsPreconnected V := by
      simpa using isPreconnected_diff_of_subset_curves hV (fun _ : Unit => c)
        (by rw [iUnion_const]; exact hnac) (empty_subset _)
    have hVγ := isPreconnected_diff_of_odd o hV hna (subset_sdiff.2 ⟨hγU, haγ.symm⟩)
      (subset_sdiff.2 ⟨hdU, had.symm⟩) hγd (by rw [hγd1]; exact odd_one)
    refine isPreconnected_diff_of_subset_curves hU (fun i : Bool => if i then a' else γ) ?_
      (subset_iUnion (fun i : Bool => (if i then a' else γ).range) false)
    rw [show (⋃ i : Bool, (if i then a' else γ).range) = a'.range ∪ γ.range by
      ext x; simp [or_comm]]
    rw [← Set.sdiff_sdiff]
    exact hVγ

end Canon
