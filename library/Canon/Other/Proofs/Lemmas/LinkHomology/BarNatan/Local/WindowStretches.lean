import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Agreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SlicePosition
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.WindowIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chain
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary

/-!
# The stretches of a window step

Let two fine surfaces differ in one window only. Its interval may be widened to one between times
of general position, and then cut at such times so that during each piece either both surfaces
have a column over the disc of the window, or both have the same elementary column, as small as
desired, about an event apart from that disc.

## Main definitions

* `LinkCobordism.IsWindowStretch`.

## Main results

* `LinkCobordism.WindowStep.exists_stretches`;
* `LinkCobordism.IsElementaryColumn.congr_of_isOpen`: an elementary column depends on the surface
  over a neighbourhood of its disc only.
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon

/-- A finite set of times inside an interval is met once at a time by suitable subintervals. -/
theorem exists_reflTransGen_subsingleton {b : ℝ} (Z : Finset ℝ) {a : ℝ} (hab : a < b)
    (hZ : ∀ z ∈ Z, z ∈ Ioo a b) :
    Relation.ReflTransGen
      (fun s t => s < t ∧ a ≤ s ∧ t ≤ b ∧ s ∉ Z ∧ t ∉ Z ∧ ((Z : Set ℝ) ∩ Icc s t).Subsingleton)
      a b := by
  induction Z using Finset.induction_on_max generalizing b with
  | empty => exact .single ⟨hab, le_rfl, le_rfl, by simp, by simp, by simp⟩
  | insert z Z hlt ih =>
    have hz := hZ z (Finset.mem_insert_self z Z)
    obtain ⟨M, hM, hMmax⟩ :=
      (insert a (Z : Set ℝ)).exists_max_image id (Z.finite_toSet.insert a) ⟨a, mem_insert a _⟩
    have hMz : M < z := by
      rcases hM with rfl | hM
      exacts [hz.1, hlt M hM]
    set m := (M + z) / 2
    have haM : a ≤ M := hMmax a (mem_insert a _)
    have hZm : ∀ x ∈ Z, x < m := fun x hx => by
      have : x ≤ M := hMmax x (mem_insert_of_mem a hx)
      simp only [m]
      linarith
    have hmz : m < z := by simp only [m]; linarith
    have ha : a < m := by simp only [m]; linarith
    refine Relation.ReflTransGen.tail (Relation.ReflTransGen.lift id (fun s t h => ?_) _ _ (ih ha
      fun x hx => ⟨(hZ x (Finset.mem_insert_of_mem hx)).1, hZm x hx⟩)) ?_
    · obtain ⟨hst, has, htm, hs, ht, hsub⟩ := h
      simp only [id_eq, Function.onFun]
      refine ⟨hst, has, htm.trans (by linarith [hz.2]), ?_, ?_, fun x hx y hy => ?_⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨by linarith [hst.le], hs⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨by linarith, ht⟩
      · simp only [Finset.coe_insert, mem_inter_iff, mem_insert_iff] at hx hy
        exact hsub ⟨hx.1.resolve_left (by linarith [hx.2.2]), hx.2⟩
          ⟨hy.1.resolve_left (by linarith [hy.2.2]), hy.2⟩
    · refine ⟨hmz.trans hz.2, ha.le, le_rfl, ?_, fun hb => (hZ b hb).2.false, fun x hx y hy => ?_⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨hmz.ne, fun h => (hZm m h).false⟩
      · simp only [Finset.coe_insert, mem_inter_iff, mem_insert_iff] at hx hy
        rw [hx.1.resolve_right fun h => (hZm x h).not_ge hx.2.1,
          hy.1.resolve_right fun h => (hZm y h).not_ge hy.2.1]

namespace LinkCobordism

variable {L₀ L₁ : Link} {T T' G G' : LinkCobordism L₀ L₁} {centre : ℝ × ℝ}
  {radius a b t : ℝ} {U : Set (ℝ × ℝ)}

/-- Over the rim of a window the pictures of its times are in general position. -/
theorem IsWindow.isGenericOver_rim (h : T.IsWindow centre radius a b) (ht : t ∈ Icc a b) :
    T.IsGenericOver t {y | (y.1 - centre.1) ^ 2 + (y.2 - centre.2) ^ 2 = radius ^ 2} := by
  have honly : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = t → q.2 = t →
      (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2 →
      shadowPoint p = shadowPoint q → p = q := fun p hp q hq hpt hqt hr hsh =>
    h.rim_injective p hp q hq (hpt.symm ▸ ht) hr (hpt.trans hqt.symm) hsh
  refine ⟨fun p ⟨hp, hpt, hr⟩ => ⟨fun hc => ?_, fun v hv hv2 hv0 => ?_⟩,
    fun p ⟨hp, hpt, hr⟩ q ⟨hq, hqt, _⟩ hsh hne => absurd (honly p hp q hq hpt hqt hr hsh) hne,
    fun p ⟨hp, hpt, hr⟩ q ⟨hq, hqt, _⟩ _ _ hsh _ => .inl (honly p hp q hq hpt hqt hr hsh)⟩
  · have hd : shadowPoint p ∈ roundDisc centre radius := le_of_eq hr
    have hin : (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 < radius ^ 2 :=
      (h.mem_inner ⟨hp, hd, hpt.symm ▸ ht⟩ hc).1
    exact hin.ne hr
  · obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 hv0
    refine h.rim_transverse p hp (hpt.symm ▸ ht) hr v hv hv2 ?_
    simp only [shadowPoint, Prod.fst_zero, Prod.snd_zero] at e₀ e₁
    simp [e₀, e₁]

/-- The tangle over a disc stays steadily descending for a surface equal over a neighbourhood of
the disc. -/
theorem IsSteadilyDescendingOver.congr_of_isOpen {K₀ K₁ : Link} {T' : LinkCobordism K₀ K₁}
    {n : ℕ} (h : T.IsSteadilyDescendingOver t centre radius n) (hU : IsOpen U)
    (hdisc : roundDisc centre radius ⊆ U)
    (heq : ∀ z, shadowPoint z ∈ U → (z ∈ T'.carrier ↔ z ∈ T.carrier)) :
    T'.IsSteadilyDescendingOver t centre radius n := by
  have hspan : ∀ z, shadowPoint z ∈ U → tangentSpan T'.carrier z = tangentSpan T.carrier z :=
    fun z hz => congrArg (Submodule.span ℝ) <| tangentConeAt_congr <|
      nhdsWithin_eq_iff_eventuallyEq.2 <| eventuallyEq_set.2 <| eventually_of_mem
        ((hU.preimage (by unfold shadowPoint; fun_prop)).mem_nhds hz) heq
  obtain ⟨m, closed, γ, hn, hγ, hsteady⟩ := h
  refine ⟨m, closed, γ, hn, ⟨hγ.continuousOn, ?_, hγ.eq_imp, hγ.closed_eq, hγ.rim,
    hγ.later_higher⟩, fun i s hs => ?_⟩
  · rw [← hγ.cover]
    exact Set.ext fun x => and_congr_left fun hx => heq (x, t) (hdisc hx)
  · have hi : shadowPoint ((γ i s, t) : SpaceTime) ∈ U :=
      hdisc (hγ.cover.symm.subset (mem_iUnion.2 ⟨i, s, hs, rfl⟩)).2
    simpa only [HasNoVerticalTangent, HasNoLevelTangent, hspan _ hi] using hsteady i s hs

/-- An elementary column depends on the surface over a neighbourhood of its disc only. -/
theorem IsElementaryColumn.congr_of_isOpen {K₀ K₁ : Link} {T' : LinkCobordism K₀ K₁} {d : ℤ}
    (h : T.IsElementaryColumn centre radius a b d) (hcol : T'.IsColumn centre radius a b)
        (hU : IsOpen U)
    (hdisc : roundDisc centre radius ⊆ U)
    (heq : ∀ z, shadowPoint z ∈ U → (z ∈ T'.carrier ↔ z ∈ T.carrier)) :
    T'.IsElementaryColumn centre radius a b d := by
  have hnhds : ∀ z, shadowPoint z ∈ U → shadowPoint ⁻¹' U ∈ 𝓝 z := fun z hz =>
    (hU.preimage (by unfold shadowPoint; fun_prop)).mem_nhds hz
  have hwithin : ∀ z, shadowPoint z ∈ U → 𝓝[T'.carrier] z = 𝓝[T.carrier] z := fun z hz =>
    nhdsWithin_eq_iff_eventuallyEq.2 <| eventuallyEq_set.2 <| eventually_of_mem (hnhds z hz) heq
  have hmem : ∀ z, shadowPoint z ∈ roundDisc centre radius →
      (z ∈ T'.carrier ↔ z ∈ T.carrier) := fun z hz => heq z (hdisc hz)
  have hcrit : ∀ z, shadowPoint z ∈ U → (T'.IsCriticalPoint z ↔ T.IsCriticalPoint z) :=
    fun z hz => and_congr (heq z hz) (by
      rw [show tangentSpan T'.carrier z = tangentSpan T.carrier z from
        congrArg (Submodule.span ℝ) (tangentConeAt_congr (hwithin z hz))])
  have hpiece : T'.columnPiece centre radius a b = T.columnPiece centre radius a b :=
    Set.ext fun z => and_congr_left fun hz => hmem z hz.1
  have hwin := hcol.isWindow
  have hloc : ∀ p ∈ T.columnPiece centre radius a b,
      (IsLocalMinOn (fun q : SpaceTime => q.2) T'.carrier p ↔
          IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p) ∧
        (IsLocalMaxOn (fun q : SpaceTime => q.2) T'.carrier p ↔
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) := fun p hp => by
    simp only [IsLocalMinOn, IsLocalMaxOn, hwithin p (hdisc hp.2.1), and_self]
  refine ⟨hcol, h.kind.imp (fun ⟨hd, hw⟩ => ⟨hd, ?_⟩) fun ⟨hw, hk⟩ => ⟨?_, ?_⟩⟩
  · exact
      { toIsWindow := hwin
        regular := fun p hp hc =>
          hw.regular p (hpiece ▸ hp) ((hcrit p (hdisc hp.2.1)).1 hc)
        descending_start := hw.descending_start.congr_of_isOpen hU hdisc heq
        descending_end := hw.descending_end.congr_of_isOpen hU hdisc heq }
  · obtain ⟨p, hp, hnd, honly, hcases⟩ := hw.exists_critical
    have hpU := hdisc hp.2.1
    refine ⟨hwin, p, hpiece.symm ▸ hp, ?_, fun q hq hc => honly q (hpiece ▸ hq)
      ((hcrit q (hdisc hq.2.1)).1 hc), ?_⟩
    · obtain ⟨hc, hpt, f, hf, hf0, hinj, hfmem, hhess⟩ := hnd
      refine ⟨(hcrit p hpU).2 hc, hpt, f, hf, hf0, hinj, ?_, hhess⟩
      filter_upwards [hfmem, hf.continuousAt.eventually (hf0.symm ▸ hnhds p hpU)] with y hy hyU
      exact (heq _ hyU).2 hy
    · rw [(hloc p hp).1, (hloc p hp).2]
      exact hcases.imp
        (fun h => ⟨h.1, h.2.1.congr_of_isOpen hU hdisc heq, h.2.2.congr_of_isOpen hU hdisc heq⟩)
        (Or.imp
          (fun h => ⟨h.1, h.2.1.congr_of_isOpen hU hdisc heq,
            h.2.2.congr_of_isOpen hU hdisc heq⟩)
          fun h => ⟨h.1, h.2.1, h.2.2.1.congr_of_isOpen hU hdisc heq,
            h.2.2.2.congr_of_isOpen hU hdisc heq⟩)
  · intro p hp hc
    rw [hpiece] at hp
    rw [(hloc p hp).1, (hloc p hp).2]
    exact hk p hp ((hcrit p (hdisc hp.2.1)).1 hc)

/-- About an event over a place outside a closed set there is an elementary column whose disc
misses the set. -/
theorem IsFine.exists_elementaryColumn_apart (hT : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    {S : Set (ℝ × ℝ)} (hS : IsClosed S) (h : T.IsGenericOver t S) (hn : ¬ T.IsGenericOver t univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : ℝ × ℝ) (r s u : ℝ) (d : ℤ), r < δ ∧ t - δ < s ∧ s < t ∧ t < u ∧ u < t + δ ∧
      Disjoint (roundDisc x r) S ∧ ¬ T.IsGenericOver t {x} ∧
        T.IsElementaryColumn x r s u d := by
  obtain ⟨-, x, hgen, hx, -⟩ := hT.exists_eventPlace ht hn
  have hxS : x ∉ S := fun hxS => hx (h.mono (singleton_subset_iff.2 hxS))
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl x hxS
  obtain ⟨y, r, s, u, hr, h₁, h₂, h₃, h₄, hy, hcol, hkind⟩ :=
    hT.exists_eventColumn ht hn (lt_min hδ hρ)
  obtain rfl : y = x := by_contra fun hne =>
    hy (hgen.mono fun z hz => by rw [mem_singleton_iff.1 hz]; exact hne)
  have hdist : min δ ρ ≤ δ ∧ min δ ρ ≤ ρ := ⟨min_le_left _ _, min_le_right _ _⟩
  obtain ⟨d, helem⟩ : ∃ d, T.IsElementaryColumn y r s u d := by
    rcases hkind with hw | hw
    · exact ⟨0, hcol, .inl ⟨rfl, hw⟩⟩
    obtain ⟨p, -, -, huniq, hcases⟩ := hw.exists_critical
    rcases hcases with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h', -⟩
    · exact ⟨1, hcol, .inr ⟨hw, fun q hq hc => .inl ⟨rfl, huniq q hq hc ▸ .inl h⟩⟩⟩
    · exact ⟨1, hcol, .inr ⟨hw, fun q hq hc => .inl ⟨rfl, huniq q hq hc ▸ .inr h⟩⟩⟩
    · exact ⟨-1, hcol, .inr ⟨hw, fun q hq hc => .inr ⟨rfl, huniq q hq hc ▸ ⟨h, h'⟩⟩⟩⟩
  refine ⟨y, r, s, u, d, by linarith, by linarith, h₂, h₃, by linarith, ?_, hy, helem⟩
  refine disjoint_left.2 fun z hz hzS => hball ?_ hzS
  have hr0 := hcol.radius_pos.le
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt ((abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz)
      hr0).trans_lt (by linarith))
    ((abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hz) hr0).trans_lt
      (by linarith))

/-- During `[a, b]` both surfaces have a column over the disc, or both one elementary column,
small for the size `δ`, apart from it while their pictures over the disc are in general position. -/
def IsWindowStretch (δ : ℝ) (G G' : LinkCobordism L₀ L₁) (centre : ℝ × ℝ) (radius a b : ℝ) :
    Prop :=
  G.IsColumn centre radius a b ∧ G'.IsColumn centre radius a b ∨
    ∃ (x : ℝ × ℝ) (r : ℝ) (d : ℤ), Disjoint (roundDisc x r) (roundDisc centre radius) ∧
      G.IsElementaryColumn x r a b d ∧ G'.IsElementaryColumn x r a b d ∧
      (G.IsSmallColumn δ 0 x r a b ∧ G'.IsSmallColumn δ 0 x r a b) ∧
      ∀ τ ∈ Icc a b, G.IsGenericOver τ (roundDisc centre radius) ∧
        G'.IsGenericOver τ (roundDisc centre radius)

/-- Surfaces that differ over the open disc of a common window only are cut, at times of general
position, into stretches as small as desired. -/
theorem exists_reflTransGen_isWindowStretch (hG : G.IsFine) (hG' : G'.IsFine)
    (hw : G.IsWindow centre radius a b) (hw' : G'.IsWindow centre radius a b)
    (ha : G.IsGenericOver a univ ∧ G'.IsGenericOver a univ)
    (hb : G.IsGenericOver b univ ∧ G'.IsGenericOver b univ)
    (heq : ∀ z, shadowPoint z ∉ openRoundDisc centre radius →
      (z ∈ G.carrier ↔ z ∈ G'.carrier)) {δ : ℝ} (hδ : 0 < δ) :
    Relation.ReflTransGen
      (fun s t => a ≤ s ∧ s < t ∧ t ≤ b ∧ IsWindowStretch δ G G' centre radius s t) a b := by
  have hclosed : IsClosed (roundDisc centre radius) :=
    isClosed_le (by fun_prop) continuous_const
  have hU : IsOpen (roundDisc centre radius)ᶜ := hclosed.isOpen_compl
  have hopen : openRoundDisc centre radius ⊆ roundDisc centre radius := fun y hy =>
    le_of_lt (show (y.1 - centre.1) ^ 2 + (y.2 - centre.2) ^ 2 < radius ^ 2 from hy)
  have heq' : ∀ z, shadowPoint z ∈ (roundDisc centre radius)ᶜ →
      (z ∈ G'.carrier ↔ z ∈ G.carrier) := fun z hz =>
    (heq z fun h => hz (hopen h)).symm
  have hout : (openRoundDisc centre radius)ᶜ ⊆ (roundDisc centre radius)ᶜ ∪
      {y | (y.1 - centre.1) ^ 2 + (y.2 - centre.2) ^ 2 = radius ^ 2} := fun y hy => by
    by_cases h : y ∈ roundDisc centre radius
    · exact .inr (le_antisymm h (not_lt.1 hy))
    · exact .inl h
  have htransfer : ∀ τ ∈ Icc a b, G.IsGenericOver τ (openRoundDisc centre radius)ᶜ →
      G'.IsGenericOver τ (openRoundDisc centre radius)ᶜ := fun τ hτ h =>
    ((h.mono (compl_subset_compl.2 hopen)).congr hU heq' |>.union
      (hw'.isGenericOver_rim hτ)).mono hout
  have hfin : {τ ∈ Icc a b | ¬ (G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ)}.Finite :=
    (hG.finite.union hG'.finite).subset fun τ ⟨hτ, hn⟩ =>
      (not_and_or.1 hn).imp (⟨hw.subset hτ, ·⟩) (⟨hw.subset hτ, ·⟩)
  have hinner : ∀ z ∈ hfin.toFinset, z ∈ Ioo a b := fun z hz => by
    obtain ⟨hz, hn⟩ := hfin.mem_toFinset.1 hz
    exact ⟨hz.1.lt_of_ne fun e => hn (e ▸ ha), hz.2.lt_of_ne fun e => hn (e.symm ▸ hb)⟩
  -- a column over the disc where nothing happens outside it
  have hcolumn : ∀ s t, a ≤ s → s < t → t ≤ b → G.IsGenericOver s univ →
      G'.IsGenericOver s univ → G.IsGenericOver t univ → G'.IsGenericOver t univ →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (openRoundDisc centre radius)ᶜ) →
      IsWindowStretch δ G G' centre radius s t := fun s t has hst htb hs hs' ht ht' hg => by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
    exact .inl
      ⟨⟨hw.radius_pos, hst, hsub.trans hw.subset, hs, ht, hg,
          fun p hp hpt => hw.rim_transverse p hp (hsub hpt),
          fun p hp q hq hpt => hw.rim_injective p hp q hq (hsub hpt)⟩,
        ⟨hw.radius_pos, hst, hsub.trans hw.subset, hs', ht',
          fun τ hτ => htransfer τ (hsub hτ) (hg τ hτ),
          fun p hp hpt => hw'.rim_transverse p hp (hsub hpt),
          fun p hp q hq hpt => hw'.rim_injective p hp q hq (hsub hpt)⟩⟩
  refine (exists_reflTransGen_subsingleton hfin.toFinset hw.lt hinner).lift' id
    fun s t ⟨hst, has, htb, hsZ, htZ, hone⟩ => ?_
  have hgood : ∀ τ ∈ Icc a b, τ ∉ hfin.toFinset →
      G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ := fun τ hτ h =>
    not_not.1 fun hn => h (hfin.mem_toFinset.2 ⟨hτ, hn⟩)
  obtain ⟨hs, hs'⟩ := hgood s ⟨has, hst.le.trans htb⟩ hsZ
  obtain ⟨ht, ht'⟩ := hgood t ⟨has.trans hst.le, htb⟩ htZ
  by_cases hev : ∃ σ ∈ Icc s t, ¬ G.IsGenericOver σ (openRoundDisc centre radius)ᶜ
  swap
  · push Not at hev
    exact .single ⟨has, hst, htb, hcolumn s t has hst htb hs hs' ht ht' hev⟩
  obtain ⟨σ, hσ, hn⟩ := hev
  have hσab : σ ∈ Icc a b := ⟨has.trans hσ.1, hσ.2.trans htb⟩
  have hnG : ¬ G.IsGenericOver σ univ := fun h => hn (h.mono (subset_univ _))
  have hσZ : σ ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hσab, fun h => hnG h.1⟩
  have hother : ∀ τ ∈ Icc s t, τ ≠ σ → G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ :=
    fun τ hτ hne => hgood τ ⟨has.trans hτ.1, hτ.2.trans htb⟩
      fun h => hne (hone ⟨h, hτ⟩ ⟨hσZ, hσ⟩)
  have hsσ : s < σ := hσ.1.lt_of_ne fun e => hnG (e ▸ hs)
  have hσt : σ < t := hσ.2.lt_of_ne fun e => hnG (e.symm ▸ ht)
  -- the event is over a place off the closed disc
  obtain ⟨hinσ, x, hgen, hx, -⟩ := hG.exists_eventPlace (hw.subset hσab) hnG
  have hxout : x ∉ openRoundDisc centre radius := fun h => hn (hgen.mono fun y hy hyx => hy
    (by rw [mem_singleton_iff.1 hyx]; exact h))
  have hxrim : x ∉ roundDisc centre radius := fun h => hx <|
    (hw.isGenericOver_rim hσab).mono
      (singleton_subset_iff.2 (le_antisymm h (not_lt.1 hxout) : _ = radius ^ 2))
  have hdisc : G.IsGenericOver σ (roundDisc centre radius) :=
    hgen.mono fun y hy hyx => hxrim (mem_singleton_iff.1 hyx ▸ hy)
  obtain ⟨y, r, u, v, d, hr, hu, huσ, hσv, hv, hdisj, hy, helem⟩ :=
    hG.exists_elementaryColumn_apart (hw.subset hσab) hclosed hdisc hnG
      (lt_min (lt_min (sub_pos.2 hsσ) (sub_pos.2 hσt)) (half_pos hδ))
  have hle := min_le_left (min (σ - s) (t - σ)) (δ / 2)
  have hhalf := min_le_right (min (σ - s) (t - σ)) (δ / 2)
  have hsu : s < u := by linarith [min_le_left (σ - s) (t - σ)]
  have hvt : v < t := by linarith [min_le_right (σ - s) (t - σ)]
  have hrδ : r < δ := by linarith
  have huvδ : v - u < δ := by linarith
  obtain rfl : y = x := by_contra fun hne =>
    hy (hgen.mono fun z hz => by rw [mem_singleton_iff.1 hz]; exact hne)
  -- the other surface has its event over the same place
  have hy' : ¬ G'.IsGenericOver σ {y} := fun h => by
    have hsub : {y} ⊆ (roundDisc centre radius)ᶜ := singleton_subset_iff.2 hxrim
    by_cases hG'σ : G'.IsGenericOver σ (roundDisc centre radius)ᶜ
    · exact hy ((hG'σ.congr hU fun z hz => (heq' z hz).symm).mono hsub)
    obtain ⟨-, x', hgen', -, -⟩ := hG'.exists_eventPlace (hw.subset hσab)
      fun hu => hG'σ (hu.mono (subset_univ _))
    rcases eq_or_ne x' y with rfl | hne
    · exact hG'σ ((hgen'.union h).mono fun z _ => em' (z = x') |>.imp id id)
    refine hG'σ (((hgen.mono (show (roundDisc centre radius)ᶜ ∩ {y}ᶜ ⊆ {y}ᶜ from
      inter_subset_right)).congr (hU.inter isOpen_compl_singleton)
        fun z hz => heq' z hz.1).union h |>.mono fun z hz => ?_)
    rcases eq_or_ne z y with e | e
    exacts [.inr e, .inl ⟨hz, e⟩]
  have hout' : ∀ τ ∈ Icc u v, G'.IsGenericOver τ {y}ᶜ := fun τ hτ => by
    rcases eq_or_ne τ σ with rfl | hne
    · obtain ⟨-, x', hgen', -, -⟩ := hG'.exists_eventPlace (hw.subset hσab)
        fun h => hy' (h.mono (subset_univ _))
      obtain rfl : x' = y := by_contra fun hne => hy' (hgen'.mono fun z hz => by
        rw [mem_singleton_iff.1 hz]; exact Ne.symm hne)
      exact hgen'
    · exact (hother τ ⟨hsu.le.trans hτ.1, hτ.2.trans hvt.le⟩ hne).2.mono (subset_univ _)
  have huI : u ∈ Icc s t := ⟨hsu.le, by linarith⟩
  have hvI : v ∈ Icc s t := ⟨by linarith, hvt.le⟩
  obtain ⟨hu₁, hu₂⟩ := hother u huI huσ.ne
  obtain ⟨hv₁, hv₂⟩ := hother v hvI hσv.ne'
  have hrin : roundDisc y r ⊆ (roundDisc centre radius)ᶜ := fun z hz hz' =>
    disjoint_left.1 hdisj hz hz'
  have hcol' : G'.IsColumn y r u v := by
    have hc := helem.toIsColumn
    have hmem : ∀ p : SpaceTime, (p.1 0 - y.1) ^ 2 + (p.1 1 - y.2) ^ 2 = r ^ 2 →
        shadowPoint p ∈ (roundDisc centre radius)ᶜ := fun p hp => hrin (le_of_eq hp)
    refine ⟨hc.radius_pos, hc.lt, hc.subset, hu₂, hv₂, fun τ hτ => (hout' τ hτ).mono ?_,
      fun p hp hpt hpr v hv => ?_, fun p hp q hq hpt hpr hpq hsh => ?_⟩
    · intro z hz hzy
      refine hz ?_
      rw [mem_singleton_iff.1 hzy]
      show (y.1 - y.1) ^ 2 + (y.2 - y.2) ^ 2 < r ^ 2
      simpa using pow_pos hc.radius_pos 2
    · have hspan : tangentSpan G'.carrier p = tangentSpan G.carrier p :=
        congrArg (Submodule.span ℝ) <| tangentConeAt_congr <|
          nhdsWithin_eq_iff_eventuallyEq.2 <| eventuallyEq_set.2 <| eventually_of_mem
            ((hU.preimage (by unfold shadowPoint; fun_prop)).mem_nhds (hmem p hpr)) heq'
      exact hc.rim_transverse p ((heq' p (hmem p hpr)).1 hp) hpt hpr v (hspan ▸ hv)
    · exact hc.rim_injective p ((heq' p (hmem p hpr)).1 hp) q
        ((heq' q (hsh ▸ hmem p hpr)).1 hq) hpt hpr hpq hsh
  have hstretch : IsWindowStretch δ G G' centre radius u v :=
    .inr ⟨y, r, d, hdisj, helem, helem.congr_of_isOpen hcol' hU hrin heq',
      ⟨⟨hrδ, huvδ, .inl ⟨σ, ⟨huσ, hσv⟩, hy⟩⟩, hrδ, huvδ, .inl ⟨σ, ⟨huσ, hσv⟩, hy'⟩⟩,
      fun τ hτ => by
      rcases eq_or_ne τ σ with rfl | hne
      · exact ⟨hdisc, (hout' τ hτ).mono fun z hz hzy => hxrim (mem_singleton_iff.1 hzy ▸ hz)⟩
      · obtain ⟨h₁, h₂⟩ := hother τ ⟨hsu.le.trans hτ.1, hτ.2.trans hvt.le⟩ hne
        exact ⟨h₁.mono (subset_univ _), h₂.mono (subset_univ _)⟩⟩
  have hquiet : ∀ l m, s ≤ l → l < m → m ≤ t → (m < σ ∨ σ < l) →
      IsWindowStretch δ G G' centre radius l m := fun l m hl hlm hm hside => by
    have hall : ∀ τ ∈ Icc l m, G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ := fun τ hτ =>
      hother τ ⟨hl.trans hτ.1, hτ.2.trans hm⟩ (by
        rcases hside with h | h
        exacts [(hτ.2.trans_lt h).ne, (h.trans_le hτ.1).ne'])
    obtain ⟨hl₁, hl₂⟩ := hall l (left_mem_Icc.2 hlm.le)
    obtain ⟨hm₁, hm₂⟩ := hall m (right_mem_Icc.2 hlm.le)
    exact hcolumn l m (has.trans hl) hlm (hm.trans htb) hl₁ hl₂ hm₁ hm₂
      fun τ hτ => (hall τ hτ).1.mono (subset_univ _)
  exact ((Relation.ReflTransGen.single
      ⟨has, hsu, by linarith, hquiet s u le_rfl hsu (by linarith) (.inl huσ)⟩).tail
        ⟨by linarith, huσ.trans hσv, by linarith, hstretch⟩).tail
      ⟨by linarith, hvt, htb, hquiet v t (by linarith) hvt le_rfl (.inr hσv)⟩

/-- Times of general position near a time of the slab for two fine surfaces, on the given side. -/
private lemma exists_time_before (hG : G.IsFine) (hG' : G'.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s, (G.IsGenericOver s univ ∧ G'.IsGenericOver s univ) ∧ s ∈ Icc (0 : ℝ) 1 ∧ s ≤ t ∧
      |s - t| ≤ ε ∧ (s < t ∨ t = 0) ∧ (t = 0 → s = 0) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact ⟨0, ⟨hG.generic_zero, hG'.generic_zero⟩, ht, le_rfl, by simpa using hε.le, .inr rfl,
      fun _ => rfl⟩
  obtain ⟨s, hs, hn⟩ := ((Ioo_infinite (show max (t - ε) 0 < t from
    max_lt (by linarith) h0)).sdiff (hG.finite.union hG'.finite)).nonempty
  have hs0 := (le_max_right _ _).trans hs.1.le
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs.2.le.trans ht.2⟩
  simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hn
  exact ⟨s, ⟨hn.1 hsI, hn.2 hsI⟩, hsI, hs.2.le,
    abs_le.2 ⟨by linarith [le_max_left (t - ε) 0, hs.1], by linarith [hs.2]⟩, .inl hs.2,
    fun h => absurd h h0.ne'⟩

/-- Times of general position after a time of the slab for two fine surfaces. -/
private lemma exists_time_after (hG : G.IsFine) (hG' : G'.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s, (G.IsGenericOver s univ ∧ G'.IsGenericOver s univ) ∧ s ∈ Icc (0 : ℝ) 1 ∧ t ≤ s ∧
      |s - t| ≤ ε ∧ (t < s ∨ t = 1) ∧ (t = 1 → s = 1) := by
  rcases ht.2.eq_or_lt with rfl | h1
  · exact ⟨1, ⟨hG.generic_one, hG'.generic_one⟩, ht, le_rfl, by simpa using hε.le, .inr rfl,
      fun _ => rfl⟩
  obtain ⟨s, hs, hn⟩ := ((Ioo_infinite (show t < min (t + ε) 1 from
    lt_min (by linarith) h1)).sdiff (hG.finite.union hG'.finite)).nonempty
  have hs1 := hs.2.le.trans (min_le_right _ _)
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hs.1.le, hs1⟩
  simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hn
  exact ⟨s, ⟨hn.1 hsI, hn.2 hsI⟩, hsI, hs.1.le,
    abs_le.2 ⟨by linarith [hs.1], by linarith [min_le_left (t + ε) 1, hs.2]⟩, .inl hs.1,
    fun h => absurd h h1.ne⟩

/-- Near two given times of general position all times are so, for two fine surfaces. -/
private lemma exists_forall_isGenericOver (hG : G.IsFine) (hG' : G'.IsFine)
    (ha : G.IsGenericOver a univ ∧ G'.IsGenericOver a univ)
    (hb : G.IsGenericOver b univ ∧ G'.IsGenericOver b univ) :
    ∃ η > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - a| ≤ η ∨ |τ - b| ≤ η →
      G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ := by
  have hfin : {τ ∈ Icc (0 : ℝ) 1 | ¬ (G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ)}.Finite :=
    (hG.finite.union hG'.finite).subset fun τ ⟨hτ, hn⟩ =>
      (not_and_or.1 hn).imp (⟨hτ, ·⟩) (⟨hτ, ·⟩)
  have hev : ∀ x, (G.IsGenericOver x univ ∧ G'.IsGenericOver x univ) → ∀ᶠ τ in 𝓝 x,
      τ ∈ Icc (0 : ℝ) 1 → G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ := fun x hx =>
    eventually_of_mem (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 hx) fun τ hτ hI =>
      not_not.1 fun hn => hτ ⟨hI, hn⟩
  obtain ⟨η₁, hη₁, h₁⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hev a ha)
  obtain ⟨η₂, hη₂, h₂⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hev b hb)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun τ hI h => h.elim (fun h => h₁ ?_ hI) fun h => h₂ ?_ hI⟩
  · rw [Metric.mem_closedBall, Real.dist_eq]
    exact h.trans (min_le_left _ _)
  · rw [Metric.mem_closedBall, Real.dist_eq]
    exact h.trans (min_le_right _ _)

/-- A window step of fine surfaces has a window between times of general position, outside which
the surfaces agree, cut into stretches as small as desired. -/
theorem WindowStep.exists_stretches (hG : G.IsFine) (hG' : G'.IsFine) (h : WindowStep G G') :
    ∃ (centre : ℝ × ℝ) (radius a b : ℝ),
      (G.IsIsotopyWindow centre radius a b ∧ G'.IsIsotopyWindow centre radius a b ∨
        G.IsLayeredWindow centre radius a b ∧ G'.IsLayeredWindow centre radius a b ∨
        G.IsFlatWindow centre radius a b ∧ G'.IsFlatWindow centre radius a b) ∧
      (G.IsGenericOver a univ ∧ G'.IsGenericOver a univ) ∧
      (G.IsGenericOver b univ ∧ G'.IsGenericOver b univ) ∧
      (∃ a₁ b₁, a < a₁ ∧ b₁ < b ∧
        (∀ p u v, (0 < a ∧ p.2 < a₁ ∨ b < 1 ∧ b₁ < p.2 ∨
            shadowPoint p ∉ openRoundDisc centre radius) →
          (G.IsPositiveFrame p u v ↔ G'.IsPositiveFrame p u v)) ∧
        ∃ e : SpaceTime ≃ₜ SpaceTime, e '' G.carrier = G'.carrier ∧
          ∀ p, (0 < a ∧ p.2 < a₁ ∨ b < 1 ∧ b₁ < p.2 ∨
            shadowPoint p ∉ openRoundDisc centre radius) → e p = p) ∧
      ∃ s t, (G.IsColumn centre radius a s ∧ G'.IsColumn centre radius a s) ∧
        (G.IsColumn centre radius t b ∧ G'.IsColumn centre radius t b) ∧
        ∀ δ > 0, Relation.ReflTransGen
          (fun u v => s ≤ u ∧ u < v ∧ v ≤ t ∧ IsWindowStretch δ G G' centre radius u v) s t := by
  obtain ⟨c, r, a, b, hkind, hframe, e, he, hfix⟩ := h
  have hw : G.IsWindow c r a b ∧ G'.IsWindow c r a b := by
    rcases hkind with h | h | h <;> exact ⟨h.1.toIsWindow, h.2.toIsWindow⟩
  obtain ⟨ε, hε, hkeep⟩ : ∃ ε > 0, ∀ a' b', Icc a' b' ⊆ Icc 0 1 → |a' - a| ≤ ε → |b' - b| ≤ ε →
      (a = 0 → a' = 0) → (b = 1 → b' = 1) →
      (G.IsIsotopyWindow c r a' b' ∧ G'.IsIsotopyWindow c r a' b' ∨
        G.IsLayeredWindow c r a' b' ∧ G'.IsLayeredWindow c r a' b' ∨
        G.IsFlatWindow c r a' b' ∧ G'.IsFlatWindow c r a' b') := by
    have h0 : ∀ T : LinkCobordism L₀ L₁,
        T.carrier = (fun q => q + (fun _ : SpaceTime => (0 : SpaceTime)) q) '' T.carrier :=
      fun T => by simp
    rcases hkind with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    all_goals
      obtain ⟨ε₁, hε₁, k₁⟩ := h.exists_stable
      obtain ⟨ε₂, hε₂, k₂⟩ := h'.exists_stable
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun a' b' hI ha hb ha0 hb1 => ?_⟩
      have ha₁ := ha.trans (min_le_left _ _)
      have hb₁ := hb.trans (min_le_left _ _)
      have ha₂ := ha.trans (min_le_right _ _)
      have hb₂ := hb.trans (min_le_right _ _)
      have z₁ := isSmallShift_zero hε₁.le
      have z₂ := isSmallShift_zero hε₂.le
    · exact .inl ⟨k₁ _ z₁ G (h0 G) a' b' hI ha₁ hb₁ ha0 hb1,
        k₂ _ z₂ G' (h0 G') a' b' hI ha₂ hb₂ ha0 hb1⟩
    · exact .inr (.inl ⟨k₁ _ z₁ G (h0 G) a' b' hI ha₁ hb₁ ha0 hb1,
        k₂ _ z₂ G' (h0 G') a' b' hI ha₂ hb₂ ha0 hb1⟩)
    · exact .inr (.inr ⟨k₁ _ z₁ G (h0 G) a' b' ha₁ hb₁, k₂ _ z₂ G' (h0 G') a' b' ha₂ hb₂⟩)
  have hlt := hw.1.lt
  obtain ⟨a', ha', ha'I, ha'a, ha'ε, ha'lt, ha'0⟩ :=
    exists_time_before hG hG' (hw.1.subset (left_mem_Icc.2 hlt.le)) hε
  obtain ⟨b', hb', hb'I, hbb', hb'ε, hb'lt, hb'1⟩ :=
    exists_time_after hG hG' (hw.1.subset (right_mem_Icc.2 hlt.le)) hε
  have hkind' := hkeep a' b' (Icc_subset_Icc ha'I.1 hb'I.2) ha'ε hb'ε ha'0 hb'1
  set a₁ := if a = 0 then a' + 1 else a
  set b₁ := if b = 1 then b' - 1 else b
  have ha₁ : a' < a₁ := by
    by_cases h0 : a = 0
    · simp [a₁, h0]
    · simpa [a₁, h0] using ha'lt
  have hb₁ : b₁ < b' := by
    by_cases h1 : b = 1
    · simp [b₁, h1]
    · simpa [b₁, h1] using hb'lt
  have hregion : ∀ p : SpaceTime, (0 < a' ∧ p.2 < a₁ ∨ b' < 1 ∧ b₁ < p.2 ∨
      shadowPoint p ∉ openRoundDisc c r) → ¬ (shadowPoint p ∈ openRoundDisc c r ∧
        (a < p.2 ∨ a = 0) ∧ (p.2 < b ∨ b = 1)) := by
    rintro p (⟨h0, hp⟩ | ⟨h1, hp⟩ | hp) ⟨hin, hl, hr⟩
    · have h0' : a ≠ 0 := fun e => h0.ne' (ha'0 e)
      simp only [a₁, if_neg h0'] at hp
      exact (hl.resolve_right h0').not_gt hp
    · have h1' : b ≠ 1 := fun e => h1.ne (hb'1 e)
      simp only [b₁, if_neg h1'] at hp
      exact (hr.resolve_right h1').not_gt hp
    · exact hp hin
  have hw' : G.IsWindow c r a' b' ∧ G'.IsWindow c r a' b' := by
    rcases hkind' with h | h | h <;> exact ⟨h.1.toIsWindow, h.2.toIsWindow⟩
  -- a little time at both ends without events
  obtain ⟨η, hη, hquiet⟩ := exists_forall_isGenericOver hG hG' ha' hb'
  have hlt' := hw'.1.lt
  set d := min η ((b' - a') / 3)
  have hd : 0 < d := lt_min hη (by linarith)
  have hdle : d ≤ η ∧ d ≤ (b' - a') / 3 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hnear : ∀ τ ∈ Icc a' b', τ ≤ a' + d ∨ b' - d ≤ τ →
      G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ := fun τ hτ h =>
    hquiet τ (hw'.1.subset hτ) <| h.imp
      (fun h => abs_le.2 ⟨by linarith [hτ.1], by linarith [hdle.1]⟩)
      (fun h => abs_le.2 ⟨by linarith [hdle.1], by linarith [hτ.2]⟩)
  have hs := hnear (a' + d) ⟨by linarith, by linarith [hdle.2]⟩ (.inl le_rfl)
  have ht := hnear (b' - d) ⟨by linarith [hdle.2], by linarith⟩ (.inr le_rfl)
  have hcol : ∀ l m, a' ≤ l → l < m → m ≤ b' → m ≤ a' + d ∨ b' - d ≤ l →
      G.IsColumn c r l m ∧ G'.IsColumn c r l m := fun l m hl hlm hm h => by
    have hsub : Icc l m ⊆ Icc a' b' := Icc_subset_Icc hl hm
    have hall : ∀ τ ∈ Icc l m, G.IsGenericOver τ univ ∧ G'.IsGenericOver τ univ := fun τ hτ =>
      hnear τ (hsub hτ) (h.imp hτ.2.trans (fun h => h.trans hτ.1))
    obtain ⟨h₁, h₁'⟩ := hall l (left_mem_Icc.2 hlm.le)
    obtain ⟨h₂, h₂'⟩ := hall m (right_mem_Icc.2 hlm.le)
    exact ⟨⟨hw'.1.radius_pos, hlm, hsub.trans hw'.1.subset, h₁, h₂,
        fun τ hτ => (hall τ hτ).1.mono (subset_univ _),
        fun p hp hpt => hw'.1.rim_transverse p hp (hsub hpt),
        fun p hp q hq hpt => hw'.1.rim_injective p hp q hq (hsub hpt)⟩,
      ⟨hw'.2.radius_pos, hlm, hsub.trans hw'.2.subset, h₁', h₂',
        fun τ hτ => (hall τ hτ).2.mono (subset_univ _),
        fun p hp hpt => hw'.2.rim_transverse p hp (hsub hpt),
        fun p hp q hq hpt => hw'.2.rim_injective p hp q hq (hsub hpt)⟩⟩
  have hmid : ∀ T : LinkCobordism L₀ L₁, T.IsWindow c r a' b' → T.IsGenericOver (a' + d) univ →
      T.IsGenericOver (b' - d) univ → T.IsWindow c r (a' + d) (b' - d) := fun T hT h₁ h₂ => by
    have hsub : Icc (a' + d) (b' - d) ⊆ Icc a' b' := Icc_subset_Icc (by linarith) (by linarith)
    exact ⟨hT.radius_pos, by linarith [hdle.2], hsub.trans hT.subset,
      fun p hp hpt _ => (h₁.1 p ⟨hp, hpt, mem_univ _⟩).1,
      fun p hp hpt _ => (h₂.1 p ⟨hp, hpt, mem_univ _⟩).1,
      fun p hp hpt => hT.rim_transverse p hp (hsub hpt),
      fun p hp q hq hpt => hT.rim_injective p hp q hq (hsub hpt)⟩
  refine ⟨c, r, a', b', hkind', ha', hb', ⟨a₁, b₁, ha₁, hb₁,
      fun p u v hp => hframe p u v (hregion p hp), e, he, fun p hp => hfix p (hregion p hp)⟩,
    a' + d, b' - d,
    hcol a' _ le_rfl (by linarith) (by linarith [hdle.2]) (.inl le_rfl),
    hcol _ b' (by linarith [hdle.2]) (by linarith) le_rfl (.inr le_rfl),
    fun δ hδ => exists_reflTransGen_isWindowStretch hG hG' (hmid G hw'.1 hs.1 ht.1)
      (hmid G' hw'.2 hs.2 ht.2) hs ht (fun z hz => ?_) hδ⟩
  simp only [mem_carrier_iff_exists_frame]
  exact exists₂_congr fun u v => hframe z u v fun h => hz h.1

end LinkCobordism

end Canon
