import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Slide

/-!
# Curves missing two curves which cross once

If, in an open set, curves together with a curve `a` do not separate it, and `c` crosses `a` once,
then equally many curves missing both `a` and `c` do not separate it together with `a`. A single
one is found by sliding the crossings with `c` over `a`, the others in its complement by twists.

## Main results

* `Canon.exists_disjoint_of_meetsOnce`: one curve missing both;
* `Canon.exists_disjoint_system_of_meetsOnce`: as many as there are.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- What some curves leave of an open connected set stays connected when fewer are removed. -/
theorem isPreconnected_diff_of_subset_curves {ι : Type*} [Countable ι] {U : Set F}
    (hU : IsOpen U) (x : ι → SimpleClosedCurve (𝓡 2) F)
    (h : IsPreconnected (U \ ⋃ i, (x i).range)) {T : Set F} (hT : T ⊆ ⋃ i, (x i).range) :
    IsPreconnected (U \ T) := by
  refine h.subset_closure (sdiff_subset_sdiff_right hT) ?_
  have hd : closure (⋃ i, (x i).range)ᶜ = univ := by
    rw [closure_compl, compl_univ_iff]
    exact interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun i => (x i).toFun)
      (s := fun _ => univ) (by simp) (fun i t _ => ((x i).contMDiff_toFun t).of_le (by simp))
      (by simp [SimpleClosedCurve.range])
  refine sdiff_subset.trans ?_
  rw [sdiff_eq]
  exact (subset_inter subset_rfl (hd.symm ▸ subset_univ U)).trans hU.inter_closure

/-- A curve and its dual, which miss `a`, cross `c` outside their common point. They are slid
until one misses `c`. -/
private lemma exists_disjoint_of_dual (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a c : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hc : c.range ⊆ U) (h0 : a 0 = c 0)
    (hac : a.IsTransverse c) (h1 : ∀ s t, a s = c t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m)
    (hna : IsPreconnected (U \ a.range)) : ∀ (k : ℕ) (x g : SimpleClosedCurve (𝓡 2) F),
      x.range ⊆ U → g.range ⊆ U → Disjoint a.range x.range → Disjoint a.range g.range →
      x.IsTransverse c → g.IsTransverse c → x.IsTransverse g →
      (x.range ∩ g.range).ncard = 1 → Disjoint (x.range ∩ g.range) c.range →
      (x.range ∩ c.range).ncard + (g.range ∩ c.range).ncard = k →
      ∃ e : SimpleClosedCurve (𝓡 2) F, e.range ⊆ U ∧ Disjoint a.range e.range ∧
        Disjoint c.range e.range ∧ IsPreconnected ((U \ a.range) \ e.range) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x g hx hg hax hag hxc hgc hxg hxg1 hoff hk
    have hV : IsOpen (U \ a.range) := hU.sdiff a.isCompact_range.isClosed
    have hdone : ∀ x g : SimpleClosedCurve (𝓡 2) F, x.range ⊆ U → g.range ⊆ U →
        Disjoint a.range x.range → Disjoint a.range g.range → x.IsTransverse g →
        (x.range ∩ g.range).ncard = 1 → IsPreconnected ((U \ a.range) \ x.range) :=
      fun x g hx hg hax hag hxg hxg1 => isPreconnected_diff_of_odd o hV hna
        (subset_sdiff.2 ⟨hx, hax.symm⟩) (subset_sdiff.2 ⟨hg, hag.symm⟩) hxg
        (by rw [hxg1]; exact odd_one)
    by_cases hxe : x.range ∩ c.range = ∅
    · exact ⟨x, hx, hax, (disjoint_iff_inter_eq_empty.2 hxe).symm,
        hdone x g hx hg hax hag hxg hxg1⟩
    by_cases hge : g.range ∩ c.range = ∅
    · exact ⟨g, hg, hag, (disjoint_iff_inter_eq_empty.2 hge).symm,
        hdone g x hg hx hag hax hxg.symm (by rw [inter_comm]; exact hxg1)⟩
    -- the first crossing after the crossing with `a`
    set S := Icc (0 : ℝ) 1 ∩ c.toFun ⁻¹' (x.range ∪ g.range) with hS
    have hSc : IsCompact S := isCompact_Icc.inter_right
      ((x.isCompact_range.isClosed.union g.isCompact_range.isClosed).preimage
        c.contMDiff_toFun.continuous)
    obtain ⟨t₁, ⟨ht₁I, ht₁⟩, hmin⟩ := hSc.exists_isLeast (by
      obtain ⟨z, hzx, t, ht⟩ := nonempty_iff_ne_empty.2 hxe
      obtain ⟨t', ht', htt⟩ := c.periodic.exists_mem_Ico₀ one_pos t
      exact ⟨t', Ico_subset_Icc_self ht', .inl (by rw [← htt, ht]; exact hzx)⟩)
    have hc0 : c 0 ∉ x.range ∪ g.range := fun h =>
      h.elim (disjoint_left.1 hax ⟨0, h0⟩) (disjoint_left.1 hag ⟨0, h0⟩)
    have ht₁' : t₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht₁I.1 fun h => hc0 (h ▸ ht₁), lt_of_le_of_ne ht₁I.2 fun h => hc0 (by
        rw [show c 0 = c 1 from (by simpa using (c.periodic 0).symm)]
        exact h ▸ ht₁)⟩
    have hfree : ∀ t ∈ Ioo 0 t₁, c t ∉ x.range ∪ g.range := fun t ht h =>
      ht.2.not_ge (hmin ⟨⟨ht.1.le, by linarith [ht.2, ht₁'.2]⟩, h⟩)
    have hclosed : ∀ {y z : SimpleClosedCurve (𝓡 2) F}, Disjoint a.range z.range →
        (∀ t ∈ Ioo 0 t₁, c t ∉ y.range ∪ z.range) → c t₁ ∉ z.range →
        ∀ _ : Unit, ∀ t ∈ Icc 0 t₁, c t ∉ z.range := fun haz hf h₁ _ t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | h
      · exact disjoint_left.1 haz ⟨0, h0⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h'
      · exact h₁
      · exact fun hm => hf t ⟨h, h'⟩ (.inr hm)
    rcases ht₁ with hq | hq
    · obtain ⟨γ, hγU, haγ, hγc, hlt, hγ⟩ := exists_slide o hU (g := fun _ : Unit => g) ha hc hx h0
        hac h1 hax (fun _ => SimpleClosedCurve.isTransverse_of_disjoint hag) hxc (fun _ => hxg)
        ht₁' hq (fun t ht h => hfree t ht (.inl h))
        (hclosed hag hfree fun h => disjoint_left.1 hoff ⟨hq, h⟩ ⟨t₁, rfl⟩)
      obtain ⟨hγg, -, hγ1⟩ := hγ ()
      replace hγ1 := hγ1 hag
      exact ih _ (by omega) γ g hγU hg haγ hag hγc hgc hγg (hγ1.symm ▸ hxg1) (hγ1.symm ▸ hoff) rfl
    · obtain ⟨γ, hγU, haγ, hγc, hlt, hγ⟩ := exists_slide o hU (g := fun _ : Unit => x) ha hc hg h0
        hac h1 hag (fun _ => SimpleClosedCurve.isTransverse_of_disjoint hax) hgc
        (fun _ => hxg.symm) ht₁' hq (fun t ht h => hfree t ht (.inr h))
        (hclosed (y := g) hax (fun t ht => by rw [union_comm]; exact hfree t ht)
          fun h => disjoint_left.1 hoff ⟨h, hq⟩ ⟨t₁, rfl⟩)
      obtain ⟨hγx, -, hγ1⟩ := hγ ()
      replace hγ1 := hγ1 hax
      rw [inter_comm g.range] at hγ1
      exact ih _ (by omega) γ x hγU hx haγ hax hγc hxc hγx (hγ1.symm ▸ hxg1) (hγ1.symm ▸ hoff) rfl

/-- If a curve and `a` together do not separate an open set and `c` crosses `a` once there, a
curve missing both does not separate the set together with `a`. -/
theorem exists_disjoint_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a c x : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hc : c.range ⊆ U) (hx : x.range ⊆ U)
    (hac : a.IsTransverse c) (h1 : (a.range ∩ c.range).ncard = 1)
    (hax : Disjoint a.range x.range) (hna : IsPreconnected (U \ a.range))
    (hnx : IsPreconnected ((U \ a.range) \ x.range)) :
    ∃ e : SimpleClosedCurve (𝓡 2) F, e.range ⊆ U ∧ Disjoint a.range e.range ∧
      Disjoint c.range e.range ∧ IsPreconnected ((U \ a.range) \ e.range) := by
  -- the two curves shifted to meet at parameter zero
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ a.range ∩ c.range := by rw [hp]; exact mem_singleton p
  obtain ⟨a', ha', hra, hva⟩ := a.exists_shift s₀
  obtain ⟨c', hc', hrc, hvc⟩ := c.exists_shift t₀
  have h0 : a' 0 = c' 0 := by rw [ha', hc', zero_add, zero_add, hs₀, ht₀]
  have hac' : a'.IsTransverse c' := fun s t h => by
    rw [hva, hvc]
    exact hac _ _ (by rw [← ha', ← hc']; exact h)
  have hone : ∀ s t, a' s = c' t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m := fun s t h => by
    have hmem : a' s ∈ a.range ∩ c.range := ⟨hra ▸ ⟨s, rfl⟩, hrc ▸ ⟨t, h.symm⟩⟩
    rw [hp, mem_singleton_iff] at hmem
    obtain ⟨m, hm⟩ := a.injective_mod s₀ (s + s₀) (by rw [hs₀, ← ha', hmem])
    obtain ⟨n, hn⟩ := c.injective_mod t₀ (t + t₀) (by rw [ht₀, ← hc', ← h, hmem])
    exact ⟨⟨m, by linarith⟩, n, by linarith⟩
  rw [← hra] at ha hax hna hnx ⊢
  rw [← hrc] at hc ⊢
  -- general position of the curve and of a dual
  set V := U \ a'.range
  have hV : IsOpen V := hU.sdiff a'.isCompact_range.isClosed
  obtain ⟨f, hf, hfx, hfV⟩ := exists_annularBand_subset o hV (subset_sdiff.2 ⟨hx, hax.symm⟩)
  obtain ⟨s, -, -, hs⟩ := hf.exists_isTransverse_parallel (fun _ : Unit => c') one_pos finite_empty
  set x' := hf.parallel s
  have hx'V : x'.range ⊆ V :=
    (range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : x'.range ⊆ range f).trans hfV
  have hnx' : IsPreconnected (V \ x'.range) := by
    have hch := IsCrossingChainIn.parallel o hV hf hfV 0 s
    rw [hfx] at hch
    exact hch.isPreconnected_diff o hV hnx
  obtain ⟨d, hdV, htd, hd1⟩ := exists_dual o hV hx'V hnx'
  obtain ⟨g, hg, hgd, hgV⟩ := exists_annularBand_subset o hV hdV
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (hg.eventually_ncard_eq o (g := x') (hgd.symm ▸ htd.symm))
  obtain ⟨r, hrI, hrS, hrc'⟩ := hg.exists_isTransverse_parallel (fun _ : Unit => c') hδ
    ((finite_inter_range o (hs ())).image (bandHeight g))
  obtain ⟨hrx, hcard⟩ := hev (show dist r 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrI.1]; exact hrI.2)
  set d' := hg.parallel r
  rw [hgd, inter_comm d.range, inter_comm d'.range, hd1] at hcard
  have hd'V : d'.range ⊆ V :=
    (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : d'.range ⊆ range g).trans hgV
  refine exists_disjoint_of_dual o hU ha hc h0 hac' hone hna _ x' d'
    (hx'V.trans sdiff_subset) (hd'V.trans sdiff_subset) (subset_sdiff.1 hx'V).2.symm
    (subset_sdiff.1 hd'V).2.symm (hs ()) (hrc' ()) hrx.symm hcard
    (disjoint_left.2 fun z hz hzc => hrS ?_) rfl
  exact ⟨z, ⟨hz.1, hzc⟩, (hg.mem_range_parallel_iff.1 hz.2).2⟩

/-- If curves together with `a` do not separate an open set and `c` crosses `a` once there, then
as many curves missing `a` and `c` do not separate it together with `a`. -/
theorem exists_disjoint_system_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F) :
    ∀ (m : ℕ) {U : Set F}, IsOpen U → ∀ {a c : SimpleClosedCurve (𝓡 2) F}, a.range ⊆ U →
      c.range ⊆ U → a.IsTransverse c → (a.range ∩ c.range).ncard = 1 →
      ∀ x : Fin m → SimpleClosedCurve (𝓡 2) F, (∀ i, (x i).range ⊆ U) →
        (∀ i, Disjoint a.range (x i).range) →
        (Pairwise fun i j => Disjoint (x i).range (x j).range) →
        IsPreconnected ((U \ a.range) \ ⋃ i, (x i).range) →
      ∃ w : Fin m → SimpleClosedCurve (𝓡 2) F, (∀ i, (w i).range ⊆ U) ∧
        (∀ i, Disjoint a.range (w i).range) ∧ (∀ i, Disjoint c.range (w i).range) ∧
        (Pairwise fun i j => Disjoint (w i).range (w j).range) ∧
        IsPreconnected ((U \ a.range) \ ⋃ i, (w i).range) := by
  intro m
  induction m with
  | zero =>
    intro U _ a c _ _ _ _ x hx _ _ hn
    exact ⟨x, hx, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hn⟩
  | succ m ih =>
    intro U hU a c ha hc hac h1 x hx hax hpw hn
    set V := U \ a.range with hV
    have hVo : IsOpen V := hU.sdiff a.isCompact_range.isClosed
    have hna : IsPreconnected V := by
      simpa using isPreconnected_diff_of_subset_curves hVo x hn (empty_subset _)
    have hn0 : IsPreconnected (V \ (x 0).range) :=
      isPreconnected_diff_of_subset_curves hVo x hn (subset_iUnion (fun i => (x i).range) 0)
    obtain ⟨e, he, hae, hce, hne⟩ :=
      exists_disjoint_of_meetsOnce o hU ha hc (hx 0) hac h1 (hax 0) hna hn0
    obtain ⟨T, hT, hfix, him⟩ := isTwistEquivalentIn_of_isPreconnected_diff o hVo hna
      (subset_sdiff.2 ⟨hx 0, (hax 0).symm⟩) (subset_sdiff.2 ⟨he, hae.symm⟩) hn0 hne
    choose y hy _ using fun i : Fin m => (x i.succ).exists_map hT
    have hyr : ∀ i, (y i).range = T '' (x i.succ).range := fun i => by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hy i, range_comp]
    have hTV : T '' V = V := image_eq_of_eqOn_compl hT.bijective hfix
    have hyV : ∀ i, (y i).range ⊆ V := fun i => by
      rw [hyr, ← hTV]
      exact image_mono (subset_sdiff.2 ⟨hx _, (hax _).symm⟩)
    have hye : ∀ i, Disjoint e.range (y i).range := fun i => by
      rw [hyr, ← him, disjoint_image_iff hT.bijective.1]
      exact hpw (Fin.succ_ne_zero i).symm
    have hU' : (U \ e.range) \ a.range = V \ e.range := by
      rw [hV, sdiff_sdiff, sdiff_sdiff, union_comm]
    obtain ⟨w, hwU, haw, hcw, hwpw, hwn⟩ := ih (hU.sdiff e.isCompact_range.isClosed)
      (subset_sdiff.2 ⟨ha, hae⟩) (subset_sdiff.2 ⟨hc, hce⟩) hac h1 y
      (fun i => subset_sdiff.2 ⟨(hyV i).trans sdiff_subset, (hye i).symm⟩)
      (fun i => (subset_sdiff.1 (hyV i)).2.symm)
      (fun i j hij => by
        change Disjoint (y i).range (y j).range
        rw [hyr, hyr]
        exact (disjoint_image_iff hT.bijective.1).2 (hpw fun h => hij (Fin.succ_injective _ h)))
      (by
        have himg : (V \ e.range) \ ⋃ i, (y i).range = T '' (V \ ⋃ i, (x i).range) := by
          rw [image_sdiff hT.bijective.1, hTV, image_iUnion, sdiff_sdiff]
          congr 1
          ext z
          simp only [mem_union, mem_iUnion, ← him, hyr, Fin.exists_fin_succ]
        rw [hU', himg]
        exact hn.image T hT.contMDiff.continuous.continuousOn)
    refine ⟨Fin.cons e w, Fin.cases he fun i => (hwU i).trans sdiff_subset,
      Fin.cases hae fun i => haw i, Fin.cases hce fun i => hcw i, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact (subset_sdiff.1 (hwU j)).2.symm
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (subset_sdiff.1 (hwU i)).2
        | succ j => exact hwpw fun h => hij (congrArg Fin.succ h)
    · rw [hU'] at hwn
      have heq : (V \ ⋃ i, ((Fin.cons e w : Fin (m + 1) → SimpleClosedCurve (𝓡 2) F) i).range) =
          (V \ e.range) \ ⋃ i, (w i).range := by
        have hcons : (⋃ i, ((Fin.cons e w : Fin (m + 1) → SimpleClosedCurve (𝓡 2) F) i).range) =
            e.range ∪ ⋃ i, (w i).range := by
          ext z
          simp [Fin.exists_fin_succ]
        rw [hcons, ← sdiff_sdiff]
      rwa [heq]

end Canon
