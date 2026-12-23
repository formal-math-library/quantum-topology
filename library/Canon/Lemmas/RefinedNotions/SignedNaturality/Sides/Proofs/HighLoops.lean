/-
Loops of steps off a parallel copy of the upper part are trivial.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.BentFunctions
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.HighCollars
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.RaisedLevels

/-!
# Loops of steps off the upper part

The complement of a thin lens over the boundary of a side holds a copy of the upper part, and the
loops of steps off this copy are trivial. It is reached by steps off a core of the side, also after
bends off the upper part, and the loops off this core are trivial as well. So composites of bends
off the upper part do not depend on the bends.

## Main results

* `RefinedNotions.SignedNaturality.bendsAgreeOff_high`: composites of bends off the upper part;
* `RefinedNotions.SignedNaturality.isSimpleOffParallels`: loops of steps off either part are trivial.
-/

open CategoryTheory Set Filter Function Canon FloerAnalysis HandleCalculus
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {R : SideReading S T} {U V W : BasedSide X} {N : Set X.carrier}

/-- **Thin lenses**: the edge and the upper part are near a given high core. -/
theorem exists_isLensIn (R : SideReading S T) {f b : X.carrier → ℝ} {Z : X.carrier → E3}
    (hf : IsOrdered f Z) (hb : IsSplitting f Z b) (hbw : b X.basepoint = 0)
    (hfw : f X.basepoint = 0) (h : ∀ x, x ≠ X.basepoint → f x ≤ 0 → b x < 0)
    (hU : U.carrier = {x | f x < 0}) (hN : IsOpen N) (hbN : ∀ x, 0 ≤ b x → x ∈ N) :
    ∃ (L : R.Lens U) (c : ℝ), IsLensIn L c N := by
  obtain ⟨F, Y, Φ, hΦ, hFf, hFN, hΦN⟩ := exists_isCollared_of_isSplitting hf hb hbw hfw h hN hbN
  have hUF : U.carrier = {x | F x < 0} := hU.trans (Set.ext fun x => (hFf x).symm)
  set K : Set (R.surface U) := Prod.snd '' {z : ℝ × R.surface U | z.1 ∈ Icc (-16 : ℝ) 16 ∧
    Φ z.1 (R.incl U z.2) ∉ N}
  have hK : IsClosed K := by
    refine IsCompact.isClosed (IsCompact.image (IsCompact.of_isClosed_subset
      (isCompact_Icc.prod isCompact_univ) ?_ fun z hz => ⟨hz.1, mem_univ _⟩) continuous_snd)
    exact (isClosed_Icc.preimage continuous_fst).inter (hN.isClosed_compl.preimage
      (hΦ.isFlowOf.continuous.comp (continuous_fst.prodMk
        ((R.incl U).continuous.comp continuous_snd))))
  obtain ⟨e, m, d, c, he, hc, hKe⟩ := exists_isLensHeight_disc (R.surface U) hK (by
    rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact hz (R.incl_point U ▸ hΦN t ht))
  obtain ⟨a, ha⟩ := exists_isFold
  obtain ⟨L, rfl, -, rfl, -, rfl, -⟩ := R.exists_lens hΦ hUF ha he
  exact ⟨L, c, hc.mem_Ioo.1, hFN, fun x hx t ht => by_contra fun h0 =>
    (hKe x ⟨(t, x), ⟨ht, h0⟩, rfl⟩).not_ge hx⟩

variable {L : R.Lens U} {k a : X.carrier → ℝ}

/-- **From a bent side to the complement of the lens with the same bends** there is a composite of
steps off every closed set in the side which is near the upper part in the core `a`. -/
theorem IsRaised.exists_isCompositeOff (hk : IsRaised L N k) (hN : IsOpen N)
    (hwN : X.basepoint ∈ N) (hL : aboveEdge L ⊆ N) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (haw : a X.basepoint = 0) (hak : ∀ x, x ≠ X.basepoint → a x ≤ 0 → k x < 0)
    {s : S.obj U ≅ S.obj V} (hs : IsBendComposite S (N ∪ {x | a x ≤ 0}) U s)
    (hW : ∀ x ∈ N, x ∈ W.carrier ↔ x ∈ L.side.carrier)
    (hW' : ∀ x ∉ aboveEdge L, x ∈ W.carrier ↔ x ∈ V.carrier) {K : Set X.carrier} (hK : IsClosed K)
    (hKN : ∀ x ∈ K, x ∈ N → a x ≤ 0) (hKV : ∀ x ∈ K, x ≠ X.basepoint → x ∈ V.carrier) :
    ∃ φ : S.obj V ≅ S.obj W, S.IsCompositeOff (fun _ => True) K φ := by
  have htw : L.time X.basepoint = 0 := R.incl_point U ▸ L.time_incl _
  set w := X.basepoint
  obtain ⟨f, Z, hf, hV, hfK⟩ :=
    exists_isOrdered_of_isBendComposite L.isCollared.isOrdered L.carrier_eq hs
  obtain ⟨g, Y, hg, hgs, hgt⟩ := exists_isOrdered_side L
  obtain ⟨G, hGN, hG, hwG, hkG⟩ := hk.exists_eq_time
  have hkw : k w = 0 := (hkG w hwG).trans htw
  have hfN : ∀ x ∈ N, f =ᶠ[𝓝 x] L.time := fun x hx => hfK x (.inl hx)
  -- the functions of the lens are added to the bent one
  set g' : X.carrier → ℝ := fun x => f x + (g x - L.time x)
  set k' : X.carrier → ℝ := fun x => f x + (k x - L.time x)
  have hgN : ∀ x ∈ N, g' =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [hfN x hx] with y hy
    simp [g', hy]
  have hgf : ∀ x ∉ aboveEdge L, g' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hgt x hx] with y hy
    simp [g', hy]
  have hkN : ∀ x ∈ N, k' =ᶠ[𝓝 x] k := fun x hx => by
    filter_upwards [hfN x hx] with y hy
    simp [k', hy]
  have hkf : ∀ x ∉ N, k' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hG.isOpen_compl.mem_nhds fun h => hx (hGN h)] with y hy
    simp [k', hkG y hy]
  obtain ⟨Y', hg'⟩ : ∃ Y', IsOrdered g' Y' := exists_isOrdered_of_forall fun x => by
    by_cases hx : x ∈ N
    · exact ⟨g, Y, hg, hgN x hx⟩
    · exact ⟨f, Z, hf, hgf x fun h => hx (hL h)⟩
  obtain ⟨Z', k₂, hk₂, hk₂'⟩ := isSplittingSet_of_forall hf.morse
    (hf.morse.1.add (hk.isSplitting.cut.contMDiff.sub L.contMDiff_time)) (k := k') (fun x hx => by
      by_cases hxN : x ∈ N
      · obtain ⟨v, h1, h2⟩ := IsSplitting.exists_rise hk.isSplitting ((hkN x hxN).eq_of_nhds ▸ hx)
        exact ⟨v, h1.trans_eq (differential_congr (hfN x hxN) v).symm,
          h2.trans_eq (differential_congr (hkN x hxN) v).symm⟩
      · obtain ⟨v, h1, -⟩ := IsSplitting.exists_rise hf.splitting ((hkf x hxN).eq_of_nhds ▸ hx)
        exact ⟨v, h1, h1.trans_eq (differential_congr (hkf x hxN) v).symm⟩) fun p hp => by
      by_cases hpN : p ∈ N
      · rw [(hkN p hpN).eq_of_nhds, isLowCritical_iff_of_eventuallyEq (hfN p hpN)]
        exact hk.isSplitting.neg_iff p ((isCriticalPoint_iff_of_eventuallyEq (hfN p hpN)).1 hp)
      · rw [(hkf p hpN).eq_of_nhds]
        exact hf.splitting.neg_iff p hp
  have hneg : ∀ x, k₂ x < 0 ↔ k' x < 0 := fun x => Set.ext_iff.1 hk₂' x
  have hk₂w : k₂ w = 0 := by
    have h1 := (mem_frontier_iff_of_eventually (A := {x | k' x < 0}) (B := {x | k x < 0})
      ((hkN w hwN).mono fun y hy => by simp [hy])).2 ((frontier_setOf_lt hk.isSplitting).ge hkw)
    rw [← hk₂'] at h1
    exact (frontier_setOf_lt hk₂).le h1
  have hA : ∀ x, x ≠ w → a x ≤ 0 → k₂ x < 0 := fun x hxw hx => by
    rw [hneg]
    show f x + (k x - L.time x) < 0
    rw [(hfK x (.inr hx)).eq_of_nhds, add_sub_cancel]
    exact hak x hxw hx
  -- a cut above the set
  obtain ⟨a', ha', ha'w, haK, hak'⟩ := exists_isSplitting_above hk₂ ha hk₂w haw
    (fun x hxw hx => not_le.1 fun h => hx.not_gt (hA x hxw h)) hK (fun x hx hxw => by
      by_cases hxN : x ∈ N
      · exact hA x hxw (hKN x hx hxN)
      · rw [hneg, (hkf x hxN).eq_of_nhds]
        exact hV.le (hKV x hx hxw))
    (by filter_upwards [hN.mem_nhds hwN] with x hx hxK using hKN x hxK hx)
  have hfZ' : IsOrdered f Z' := ⟨hf.morse, hk₂.pseudoGradient, ⟨hf.morse.1, fun x hx =>
    hk₂.pseudoGradient.pos x fun hc => (hf.splitting.cut.pos x hx).ne' (DFunLike.congr_fun hc.2 _)⟩,
    hf.splitting.neg_iff⟩
  have hoff : ∀ x, a' x ≤ 0 → x ∉ aboveEdge L := fun x hx hxL => by
    have h1 := hk.pos x hxL
    have hxw : x ≠ w := fun h => by rw [h, hkw] at h1; exact h1.false
    have h2 := (hneg x).1 (hak' x hxw hx)
    rw [(hkN x (hL hxL)).eq_of_nhds] at h2
    exact h1.not_gt h2
  obtain ⟨φ, hφ⟩ := exists_isCompositeOff_of_germ S hfZ' hg' ha' ha'w
    ((hfN w hwN).eq_of_nhds.trans htw) (fun x hxw hx => (le_add_of_nonneg_right
      (sub_nonneg.2 (hk.time_le x))).trans_lt ((hneg x).1 (hak' x hxw hx)))
    (fun x hx => hgf x (hoff x hx)) hV (W := W) (Set.ext fun x => by
      by_cases hxN : x ∈ N
      · rw [hW x hxN, mem_ofPred_eq, (hgN x hxN).eq_of_nhds, hgs]
        rfl
      · rw [hW' x fun h => hxN (hL h), mem_ofPred_eq, (hgf x fun h => hxN (hL h)).eq_of_nhds, hV]
        rfl)
  exact ⟨φ, hφ.mono (fun _ _ => trivial) haK⟩

/-- Composites of bends off the upper part and a core of the side do not depend on the bends, though
a diffeomorphism need not be at rest near the core. -/
theorem IsRaised.carry_eq (hk : IsRaised L N k) {c : ℝ} (hL : IsLensIn L c N) (hT : T.TowersAgree)
    (hn : S.IsNatural) (hN : IsOpen N) (hwN : X.basepoint ∈ N) (ha : IsSplitting L.time L.field a)
    (haw : a X.basepoint = 0) (hak : ∀ x, x ≠ X.basepoint → a x ≤ 0 → k x < 0) {V' : BasedSide X}
    {s : S.obj U ≅ S.obj V} {s' : S.obj U ≅ S.obj V'}
    (hs : IsBendComposite S (N ∪ {x | a x ≤ 0}) U s)
    (hs' : IsBendComposite S (N ∪ {x | a x ≤ 0}) U s') (d : BasedDiffeomorphism X X)
    (hd : d.IsIsotopicToId) (hV : d.toDiffeomorph '' V.carrier = V'.carrier)
    (hdN : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, d y = y) : s ≪≫ S.carry d hd hV = s' := by
  set A : Set X.carrier := {x | a x ≤ 0}
  have hLN := hL.aboveEdge_subset
  have hA : IsClosed A := isClosed_le ha.cut.contMDiff.continuous continuous_const
  have hUL : ∀ x ∉ aboveEdge L, x ∈ L.side.carrier ↔ x ∈ U.carrier := fun x hx => by
    obtain ⟨g, Y, -, hgs, hgt⟩ := exists_isOrdered_side L
    rw [hgs, L.carrier_eq, mem_ofPred_eq, (hgt x hx).eq_of_nhds]
    rfl
  -- the same bends of the complement of the lens
  obtain ⟨W, t, ht, hW, hW'⟩ :=
    exists_isBendComposite_other (hLN.trans subset_union_left) hUL hs
  obtain ⟨Q, t', ht', hQ, hQ'⟩ :=
    exists_isBendComposite_other (hLN.trans subset_union_left) hUL hs'
  have hdx : ∀ x ∈ N, d x = x := fun x hx => (hdN x hx).self_of_nhds
  have hdN' : ∀ x, d x ∈ N → d x = x := fun x hx => d.toDiffeomorph.injective (hdx _ hx)
  have hVd : ∀ x, d x ∈ V'.carrier ↔ x ∈ V.carrier := fun x => by
    rw [← hV]
    exact d.toDiffeomorph.injective.mem_set_image
  have hWd : ∀ x, d x ∈ Q.carrier ↔ x ∈ W.carrier := fun x => by
    by_cases hx : x ∈ N
    · rw [hdx x hx, hQ x (.inl hx), hW x (.inl hx)]
    · rw [hQ' _ fun h => hx (hdN' x (hLN h) ▸ hLN h), hW' _ fun h => hx (hLN h), hVd]
  have hWQ : d.toDiffeomorph '' W.carrier = Q.carrier := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hWd x).2 hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := d.toDiffeomorph.surjective y
    exact mem_image_of_mem _ ((hWd x).1 hy)
  obtain ⟨K, hKN, -, hKs⟩ := hL.exists_isSimpleOff hT hn
  have hKA : K ⊆ N ∪ A := hKN.trans subset_union_left
  have e1 : t ≪≫ S.carry d hd hWQ = t' := hKs.unique
    ((isCompositeOff_of_isBendComposite (isBendComposite_mono hKA ht)).trans
      (.carry d hd trivial trivial hWQ fun x hx => hdN x (hKN hx)))
    (isCompositeOff_of_isBendComposite (isBendComposite_mono hKA ht'))
  -- steps to the complement of the lens off the core
  have hAU : ∀ x ∈ A, x ≠ X.basepoint → L.time x < 0 := fun x hx hxw =>
    (hk.time_le x).trans_lt (hak x hxw hx)
  obtain ⟨q, hq⟩ := hk.exists_isCompositeOff hN hwN hLN ha.cut.contMDiff haw hak
    (.refl : IsBendComposite S (N ∪ A) U _) (W := L.side) (fun _ _ => .rfl) hUL hA
    (fun x hx _ => hx) fun x hx hxw => L.carrier_eq.ge (hAU x hx hxw)
  have hAL : ∀ x ∈ A, x ≠ X.basepoint → x ∉ aboveEdge L ∧ x ∈ L.side.carrier := fun x hx hxw => by
    have h1 : x ∉ aboveEdge L := fun h => (hk.pos x h).not_gt (hak x hxw hx)
    exact ⟨h1, (hUL x h1).2 (L.carrier_eq.ge (hAU x hx hxw))⟩
  obtain ⟨q', hq'⟩ := hk.exists_isCompositeOff hN hwN hLN ha.cut.contMDiff haw hak hs'
    (fun x hx => hQ x (.inl hx)) hQ' (K := A ∪ d.toDiffeomorph '' A)
    (hA.union (d.toDiffeomorph.toHomeomorph.isClosedMap _ hA)) (by
      rintro _ (hx | ⟨x, hx, rfl⟩) hxN
      · exact hx
      · exact (congrArg a (hdN' x hxN)).trans_le hx) (by
      rintro _ (hx | ⟨x, hx, rfl⟩) hxw
      · have h1 := hAL _ hx hxw
        exact (hQ' _ h1.1).1 ((hQ _ (.inr hx)).2 h1.2)
      · have h1 := hAL x hx fun h => hxw (by rw [h]; exact d.map_basepoint)
        exact (hVd x).2 ((hW' x h1.1).1 ((hW x (.inr hx)).2 h1.2)))
  obtain ⟨φ, hφ, e2⟩ := exists_isCompositeOff_carry hn (isIsotopicToId_inv hd) (image_inv hV)
    (image_inv hWQ) hq'
  rw [carry_inv hn hd hV, carry_inv hn hd hWQ] at e2
  have e3 : S.carry d hd hV ≪≫ q' = φ ≪≫ S.carry d hd hWQ := by
    rw [← Iso.trans_refl (S.carry d hd hV ≪≫ q'), ← Iso.symm_self_id (S.carry d hd hWQ),
      ← Iso.trans_assoc, Iso.trans_assoc _ q', e2, ← Iso.trans_assoc, Iso.self_symm_id,
      Iso.refl_trans]
  -- loops off the core are trivial
  have ho := L.isCollared.isOrdered
  have hAs := isSimpleOff_core R hT hn ho.morse ha ho.splitting haw
    (R.incl_point U ▸ L.time_incl _) (fun x hxw hx => hAU x hx hxw) L.carrier_eq fun _ => True
  have e4 : s ≪≫ φ = q ≪≫ t := hAs.unique
    ((isCompositeOff_of_isBendComposite (isBendComposite_mono subset_union_right hs)).trans
      (hφ.mono (fun _ _ => trivial) fun x hx => ⟨d x, .inr ⟨x, hx, rfl⟩, d.inv_apply_apply x⟩))
    (hq.trans (isCompositeOff_of_isBendComposite (isBendComposite_mono subset_union_right ht)))
  have e5 : s' ≪≫ q' = q ≪≫ t' := hAs.unique
    ((isCompositeOff_of_isBendComposite (isBendComposite_mono subset_union_right hs')).trans
      (hq'.mono (fun _ _ => trivial) subset_union_left))
    (hq.trans (isCompositeOff_of_isBendComposite (isBendComposite_mono subset_union_right ht')))
  have e6 : (s ≪≫ S.carry d hd hV) ≪≫ q' = s' ≪≫ q' := by
    rw [Iso.trans_assoc, e3, ← Iso.trans_assoc, e4, Iso.trans_assoc, e1, e5]
  rw [← Iso.trans_refl (s ≪≫ _), ← Iso.self_symm_id q', ← Iso.trans_assoc, e6, Iso.trans_assoc,
    Iso.self_symm_id, Iso.trans_refl]

/-- **Composites of bends off the upper part do not depend on the bends.** -/
theorem bendsAgreeOff_high (R : SideReading S T) (hT : T.TowersAgree) (hn : S.IsNatural)
    {f b : X.carrier → ℝ} {Z : X.carrier → E3} (hf : IsOrdered f Z) (hb : IsSplitting f Z b)
    (hbw : b X.basepoint = 0) (hfw : f X.basepoint = 0)
    (h : ∀ x, x ≠ X.basepoint → f x ≤ 0 → b x < 0) (hU : U.carrier = {x | f x < 0}) :
    BendsAgreeOff S {x | 0 ≤ b x} U := by
  intro V V' s s' hs hs' d hd hV hdb
  -- a neighbourhood of the upper part, and a lens with its edge and upper part there
  obtain ⟨N₁, hN₁, hbN₁, hs⟩ := exists_isOpen_isBendComposite hn hs
  obtain ⟨N₂, hN₂, hbN₂, hs'⟩ := exists_isOpen_isBendComposite hn hs'
  set N := N₁ ∩ N₂ ∩ {x | ∀ᶠ y in 𝓝 x, d y = y}
  have hN : IsOpen N := (hN₁.inter hN₂).inter isOpen_setOfPred_eventually_nhds
  have hbN : ∀ x, 0 ≤ b x → x ∈ N := fun x hx => ⟨⟨hbN₁ hx, hbN₂ hx⟩, hdb x hx⟩
  have hwN : X.basepoint ∈ N := hbN _ hbw.ge
  obtain ⟨L, c, hL⟩ := exists_isLensIn R hf hb hbw hfw h hU hN hbN
  obtain ⟨k, hk⟩ := hL.exists_isRaised
  -- a core of the side
  obtain ⟨a, ha, haw, hak⟩ := hk.exists_core
  have hA : IsClosed {x | a x ≤ 0} := isClosed_le ha.cut.contMDiff.continuous continuous_const
  have hAU : frontier U.carrier ∩ {x | a x ≤ 0} ⊆ {X.basepoint} := fun x hx => by_contra fun hxw =>
    ((hk.time_le x).trans_lt (hak x hxw hx.2)).ne (frontier_lt_subset_eq
      L.contMDiff_time.continuous continuous_const (L.carrier_eq ▸ hx.1))
  obtain ⟨V₁, s₁, hs₁, h₁⟩ := exists_isBendComposite_union hn hwN hA hAU
    (isBendComposite_mono (fun x hx => hx.1.1) hs)
  obtain ⟨V₂, s₂, hs₂, e, he, hVe, heN, rfl⟩ := exists_isBendComposite_union hn hwN hA hAU
    (isBendComposite_mono (fun x hx => hx.1.2) hs')
  obtain ⟨d₁, hd₁, hV₁, hd₁N, e1⟩ := ((h₁.symm hn).trans ⟨d, hd, hV, fun x hx => hx.2, rfl⟩).trans
    (⟨e, he, hVe, heN, rfl⟩ : AgreeOff N _ ((s ≪≫ S.carry d hd hV) ≪≫ S.carry e he hVe))
  rw [hk.carry_eq hL hT hn hN hwN ha haw hak hs₁ hs₂ d₁ hd₁ hV₁ hd₁N] at e1
  rw [← Iso.trans_refl (s ≪≫ _), ← Iso.self_symm_id (S.carry e he hVe), ← Iso.trans_assoc, ← e1,
    Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- **Loops of steps off either part of a splitting are trivial** when the steps are read off a
theory of bends of curves in which towers agree. -/
theorem isSimpleOffParallels (R : SideReading S T) (hT : T.TowersAgree) (hn : S.IsNatural) :
    S.IsSimpleOffParallels where
  high {f b Z U} hf hb hs hbw hfw h hU := by
    refine isSimpleOff_of_isBendComposite hn (bendsCommute_of_bendsAgreeOff hn
      fun hf ha hh haw hhw hle hU => R.bendsAgreeOff hT hf ha hh haw hhw hle hU)
      (isClosed_le continuous_const hb.cut.contMDiff.continuous) hbw.ge
      (fun x hx => by_contra fun hne => (h x hne (le_of_eq ?_)).not_ge hx.2)
      (bendsAgreeOff_high R hT hn ⟨hf, hs⟩ hb hbw hfw h hU) _
    exact frontier_lt_subset_eq hf.1.continuous continuous_const (hU ▸ hx.1)
  low hf ha hs haw hfw h hU := R.isSimpleOffLower hT hn hf ha hs haw hfw h hU

end RefinedNotions.SignedNaturality

end
