/-
Points of the complex of orbits from weights on chains of labels.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ChainOrbits
import Canon.Lemmas.LowDimensionalTopology.Tower.SecondWeights
import Canon.Triangulation.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Points of the complex of orbits

Weights on a chain of labels are a point of a simplex of labels; its weights in the subdivision,
read on the orbits, are a point of the complex of orbits of chains.  Two weights give the same
point exactly when one is a translate of the other, and every point comes from weights: the
complex is the quotient of the space of weights by translations.

## Main definitions

* `LowDimensionalTopology.Tower.IsLabelWeight`, `LowDimensionalTopology.Tower.modelPoint`.

## Main results

* `LowDimensionalTopology.Tower.IsLabelFamily.exists_smul_of_modelPoint_eq`,
  `LowDimensionalTopology.Tower.exists_modelPoint_eq`,
  `LowDimensionalTopology.Tower.IsLabelWeight.modelPoint_eq_sum`.
-/

open Set Pointwise
open scoped Classical

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G : Type*} [Group G] {L : Set (Set G)} {w w' : Set G →₀ ℝ}

/-- Weights on a chain of labels. -/
structure IsLabelWeight (L : Set (Set G)) (w : Set G →₀ ℝ) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ A, 0 ≤ w A
  /-- They are on labels. -/
  support_subset : ↑w.support ⊆ L
  /-- The labels are a chain. -/
  isChain : IsChain (· ⊆ ·) (w.support : Set (Set G))
  /-- They add up to one. -/
  sum_eq : ∑ A ∈ w.support, w A = 1

/-- The point of the complex of orbits. -/
def modelPoint (L : Set (Set G)) (w : Set G →₀ ℝ) (v : ChainOrbit L) : ℝ :=
  ∑ c ∈ w.support.powerset,
    if ∃ d : LabelChain L, d.1 = c ∧ d.orbit = v then secondWeight w.support w c else 0

theorem modelPoint_nonneg (v : ChainOrbit L) : 0 ≤ modelPoint L w v :=
  Finset.sum_nonneg fun c _ => by split_ifs; exacts [secondWeight_nonneg, le_rfl]

namespace IsLabelWeight

variable (h : IsLabelWeight L w)
include h

/-- A nonempty part of the support is a chain of labels. -/
def part (c : Finset (Set G)) (hc : c ⊆ w.support) (hne : c.Nonempty) : LabelChain L :=
  ⟨c, hne, fun _ hA => h.support_subset (hc hA), h.isChain.mono (Finset.coe_subset.2 hc)⟩

omit h in
/-- A translation of the weights keeps them weights. -/
theorem mapDomain (hL : IsLabelFamily L) (h : IsLabelWeight L w) (g : G) :
    IsLabelWeight L (w.mapDomain (g • ·)) := by
  have hinj : Function.Injective fun A : Set G => g • A := MulAction.injective g
  have hsupp := Finsupp.mapDomain_support_of_injective hinj w
  refine ⟨fun A => ?_, fun A hA => ?_, ?_, ?_⟩
  · by_cases hA : A ∈ range fun B : Set G => g • B
    · obtain ⟨B, rfl⟩ := hA
      rw [Finsupp.mapDomain_apply hinj]
      exact h.nonneg B
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hA]
  · rw [hsupp, Finset.coe_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    exact hL.smul_mem g B (h.support_subset hB)
  · rw [hsupp, Finset.coe_image]
    intro _ hA _ hB _
    obtain ⟨A, hA, rfl⟩ := hA
    obtain ⟨B, hB, rfl⟩ := hB
    exact (h.isChain.total hA hB).imp (smul_set_mono (a := g)) (smul_set_mono (a := g))
  · rw [hsupp, Finset.sum_image fun A _ B _ hAB => hinj hAB]
    simp only [Finsupp.mapDomain_apply hinj]
    exact h.sum_eq

omit h in
/-- The point may be computed on any finite set of labels that holds the support. -/
theorem modelPoint_eq_sum {S : Finset (Set G)} (hS : w.support ⊆ S) (v : ChainOrbit L) :
    modelPoint L w v = ∑ c ∈ S.powerset,
      if ∃ d : LabelChain L, d.1 = c ∧ d.orbit = v then secondWeight S w c else 0 := by
  have key : ∀ c ⊆ w.support, secondWeight S w c = secondWeight w.support w c := by
    intro c hc
    have ho : outerBound S w c = outerBound w.support w c := by
      refine le_antisymm ((Finset.fold_max_le _).2 ⟨outerBound_nonneg, fun a ha => ?_⟩)
        ((Finset.fold_max_le _).2 ⟨outerBound_nonneg, fun a ha => ?_⟩)
      · rw [Finset.mem_sdiff] at ha
        by_cases haw : a ∈ w.support
        · exact le_outerBound haw ha.2
        · exact (Finsupp.notMem_support_iff.1 haw).le.trans outerBound_nonneg
      · rw [Finset.mem_sdiff] at ha
        exact le_outerBound (hS ha.1) ha.2
    rw [secondWeight, secondWeight]
    split_ifs with hne
    · rw [ho]
    · rfl
  refine (Finset.sum_congr rfl fun c hc => ?_).trans
    (Finset.sum_subset (Finset.powerset_mono.2 hS) fun c hc hc' => ?_)
  · rw [key c (Finset.mem_powerset.1 hc)]
  · split_ifs
    · rw [Finset.mem_powerset] at hc'
      refine le_antisymm (not_lt.1 fun hlt => hc' fun a ha => ?_) secondWeight_nonneg
      exact Finsupp.mem_support_iff.2 (pos_of_secondWeight_pos hlt ha).ne'
    · rfl

/-- The chains of positive weight are nested and carry the whole point. -/
theorem exists_nested : ∃ D : Finset (LabelChain L), IsNested (D : Set (LabelChain L)) ∧
    (∀ d ∈ D, d.1 ⊆ w.support ∧ 0 < secondWeight w.support w d.1) ∧
    (∀ c ⊆ w.support, 0 < secondWeight w.support w c → ∃ d ∈ D, d.1 = c) ∧
    (∀ d ∈ D, modelPoint L w d.orbit = secondWeight w.support w d.1) ∧
    ∀ v, modelPoint L w v ≠ 0 → ∃ d ∈ D, d.orbit = v := by
  let P := w.support.powerset.filter fun c => 0 < secondWeight w.support w c
  have hP : ∀ c ∈ P, c ⊆ w.support ∧ 0 < secondWeight w.support w c := fun c hc =>
    ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2⟩
  let D : Finset (LabelChain L) := P.attach.image fun c =>
    h.part c.1 (hP c.1 c.2).1 (outerBound_lt_of_secondWeight_pos (hP c.1 c.2).2).1
  have hmem : ∀ d ∈ D, d.1 ⊆ w.support ∧ 0 < secondWeight w.support w d.1 := by
    intro d hd
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hd
    exact hP c.1 c.2
  have hfull : ∀ c ⊆ w.support, 0 < secondWeight w.support w c → ∃ d ∈ D, d.1 = c :=
    fun c hc hpos => ⟨_, Finset.mem_image.2 ⟨⟨c, Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 hc, hpos⟩⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hnest : IsNested (D : Set (LabelChain L)) := fun d hd e he _ =>
    secondWeight_nested (hmem d hd).1 (hmem e he).1 (hmem d hd).2 (hmem e he).2
  refine ⟨D, hnest, hmem, hfull, fun d hd => ?_, fun v hv => ?_⟩
  · rw [modelPoint, Finset.sum_eq_single d.1]
    · rw [if_pos ⟨d, rfl, rfl⟩]
    · intro c hc hne
      split_ifs with hex
      · obtain ⟨e, rfl, he⟩ := hex
        refine le_antisymm (not_lt.1 fun hpos => hne ?_) secondWeight_nonneg
        obtain ⟨e', he', hee⟩ := hfull _ (Finset.mem_powerset.1 hc) hpos
        obtain rfl : e' = e := Subtype.ext hee
        rw [hnest.injOn_orbit he' hd he]
      · rfl
    · exact fun hd' => absurd (Finset.mem_powerset.2 (hmem d hd).1) hd'
  · obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    obtain ⟨⟨e, rfl, he⟩, hne⟩ := ite_ne_right_iff.1 hne
    obtain ⟨d, hd, hde⟩ :=
      hfull _ (Finset.mem_powerset.1 hc) (secondWeight_nonneg.lt_of_ne' hne)
    exact ⟨d, hd, by rw [Subtype.ext hde]; exact he⟩

omit [Group G] in
/-- A weight is given back by the chains of positive weight that hold it. -/
theorem apply_eq_sum {D : Finset (LabelChain L)}
    (hD : ∀ d ∈ D, d.1 ⊆ w.support ∧ 0 < secondWeight w.support w d.1)
    (hfull : ∀ c ⊆ w.support, 0 < secondWeight w.support w c → ∃ d ∈ D, d.1 = c) (A : Set G) :
    w A = ∑ d ∈ D.filter (fun d => A ∈ d.1),
      secondWeight w.support w d.1 / d.1.card := by
  by_cases hA : A ∈ w.support
  · conv_lhs => rw [← sum_secondWeight_div (S := w.support) (fun B _ => h.nonneg B) hA]
    symm
    refine Finset.sum_bij_ne_zero (fun d _ _ => d.1)
      (fun d hd _ => Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (hD d (Finset.mem_filter.1 hd).1).1, (Finset.mem_filter.1 hd).2⟩)
      (fun d _ _ e _ _ he => Subtype.ext he) (fun c hc hne => ?_) fun d _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_powerset] at hc
    have hpos : 0 < secondWeight w.support w c :=
      secondWeight_nonneg.lt_of_ne' fun h0 => hne (by rw [h0, zero_div])
    obtain ⟨d, hd, rfl⟩ := hfull c hc.1 hpos
    exact ⟨d, Finset.mem_filter.2 ⟨hd, hc.2⟩, hne, rfl⟩
  · rw [Finsupp.notMem_support_iff.1 hA, Finset.filter_eq_empty_iff.2 fun d hd hAd =>
      hA ((hD d hd).1 hAd), Finset.sum_empty]

/-- The coordinates add up to one. -/
theorem sum_modelPoint [Fintype (ChainOrbit L)] : ∑ v, modelPoint L w v = 1 := by
  simp only [modelPoint]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun c hc => ?_).trans
    ((sum_secondWeight fun A _ => h.nonneg A).trans h.sum_eq)
  rcases c.eq_empty_or_nonempty with rfl | hne
  · simp [secondWeight]
  · have hd := h.part c (Finset.mem_powerset.1 hc) hne
    rw [Finset.sum_eq_single (h.part c (Finset.mem_powerset.1 hc) hne).orbit]
    · rw [if_pos ⟨_, rfl, rfl⟩]
    · rintro v - hv
      rw [if_neg]
      rintro ⟨d, hdc, rfl⟩
      exact hv (congrArg _ (Subtype.ext hdc))
    · exact fun hv => absurd (Finset.mem_univ _) hv

/-- The point is in the complex. -/
theorem modelPoint_mem [Fintype (ChainOrbit L)] :
    modelPoint L w ∈ (chainComplex L).stdRealization := by
  obtain ⟨D, hnest, hD, hfull, hval, hsupp⟩ := h.exists_nested
  have hne : D.Nonempty := by
    obtain ⟨v, -, hv⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (h.sum_modelPoint.trans_ne one_ne_zero)
    exact let ⟨d, hd, _⟩ := hsupp v hv; ⟨d, hd⟩
  refine mem_iUnion₂.2 ⟨D.image LabelChain.orbit, ⟨hne.image _, D, hnest, by simp⟩,
    ⟨modelPoint_nonneg, h.sum_modelPoint⟩, fun v hv => ?_⟩
  by_contra hne'
  obtain ⟨d, hd, rfl⟩ := hsupp v hne'
  exact hv (Finset.mem_image_of_mem _ hd)

end IsLabelWeight

namespace IsLabelFamily

variable (hL : IsLabelFamily L)
include hL

/-- Weights with the same point are translates. -/
theorem exists_smul_of_modelPoint_eq (h : IsLabelWeight L w) (h' : IsLabelWeight L w')
    (he : modelPoint L w = modelPoint L w') : ∃ g : G, w' = w.mapDomain (g • ·) := by
  obtain ⟨D, hnest, hD, hfull, hval, hsupp⟩ := h.exists_nested
  obtain ⟨D', hnest', hD', hfull', hval', hsupp'⟩ := h'.exists_nested
  have himage : LabelChain.orbit '' (D : Set (LabelChain L)) =
      LabelChain.orbit '' (D' : Set (LabelChain L)) := by
    ext v
    refine ⟨?_, ?_⟩ <;> rintro ⟨d, hd, rfl⟩
    · exact hsupp' _ (he ▸ hval d hd ▸ (hD d hd).2.ne')
    · exact hsupp _ (he ▸ hval' d hd ▸ (hD' d hd).2.ne')
  obtain ⟨A₀, hA₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.sum_eq.trans_ne one_ne_zero)
  have hne : D.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact hne₀ (by rw [h.apply_eq_sum hD hfull A₀, h0]; simp)
  obtain ⟨g, hg⟩ := hL.exists_smul_eq_of_image_eq hne hnest hnest' himage
  choose f hf hfeq using hg
  refine ⟨g, Finsupp.ext fun A => ?_⟩
  obtain ⟨B, rfl⟩ : ∃ B, g • B = A := ⟨g⁻¹ • A, smul_inv_smul g A⟩
  rw [Finsupp.mapDomain_apply (MulAction.injective g), h.apply_eq_sum hD hfull B,
    h'.apply_eq_sum hD' hfull' (g • B)]
  symm
  refine Finset.sum_bij (fun d hd => f d (Finset.mem_filter.1 hd).1) (fun d hd => ?_)
    (fun d hd e he' hde => ?_) (fun d' hd' => ?_) fun d hd => ?_
  · refine Finset.mem_filter.2 ⟨hf _ _, ?_⟩
    rw [hfeq, mem_translateChain, inv_smul_smul]
    exact (Finset.mem_filter.1 hd).2
  · refine hnest.injOn_orbit (Finset.mem_filter.1 hd).1 (Finset.mem_filter.1 he').1 ?_
    rw [LabelChain.orbit_eq_iff.2 ⟨g, hfeq d (Finset.mem_filter.1 hd).1⟩, hde,
      ← LabelChain.orbit_eq_iff.2 ⟨g, hfeq e (Finset.mem_filter.1 he').1⟩]
  · rw [Finset.mem_filter] at hd'
    obtain ⟨d, hd, hde⟩ := himage.symm.subset (mem_image_of_mem _ hd'.1)
    obtain rfl : f d hd = d' := hnest'.injOn_orbit (hf d hd) hd'.1
      ((LabelChain.orbit_eq_iff.2 ⟨g, hfeq d hd⟩).symm.trans hde)
    refine ⟨d, Finset.mem_filter.2 ⟨hd, ?_⟩, rfl⟩
    have := hd'.2
    rwa [hfeq, mem_translateChain, inv_smul_smul] at this
  · have hd1 := (Finset.mem_filter.1 hd).1
    rw [← hval d hd1, ← hval' _ (hf d hd1), ← he,
      LabelChain.orbit_eq_iff.2 ⟨g, hfeq d hd1⟩, hfeq, card_translateChain]

/-- Translates have the same point. -/
theorem modelPoint_mapDomain (h : IsLabelWeight L w) (g : G) :
    modelPoint L (w.mapDomain (g • ·)) = modelPoint L w := by
  have hinj : Function.Injective fun A : Set G => g • A := MulAction.injective g
  funext v
  rw [modelPoint, modelPoint, Finsupp.mapDomain_support_of_injective hinj]
  refine (Finset.sum_bij (fun c _ => c.image (g • ·)) (fun c hc => ?_)
    (fun c _ d _ hcd => Finset.image_injective hinj hcd) (fun c hc => ?_) fun c hc => ?_).symm
  · exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hc))
  · rw [Finset.mem_powerset] at hc
    obtain ⟨d, hd, rfl⟩ := Finset.subset_image_iff.1 hc
    exact ⟨d, Finset.mem_powerset.2 hd, rfl⟩
  · have himg : c.image (g • ·) = translateChain g c := rfl
    have hcs := Finset.mem_powerset.1 hc
    have hout : ∀ e : Finset (Set G), outerBound (w.support.image (g • ·))
        (w.mapDomain (g • ·)) (e.image (g • ·)) = outerBound w.support w e := fun e => by
      rw [outerBound, outerBound, ← Finset.image_sdiff _ _ hinj,
        Finset.fold_image fun _ _ _ _ h => hinj h]
      exact Finset.fold_congr fun A _ => Finsupp.mapDomain_apply hinj w A
    have hsec : secondWeight (w.support.image (g • ·)) (w.mapDomain (g • ·))
        (c.image (g • ·)) = secondWeight w.support w c := by
      rw [secondWeight, secondWeight, hout, Finset.card_image_of_injective _ hinj]
      by_cases hne : c.Nonempty
      · rw [dif_pos hne, dif_pos (hne.image _), Finset.inf'_image]
        simp only [Function.comp_def, Finsupp.mapDomain_apply hinj]
      · rw [dif_neg hne, dif_neg (by simpa using hne)]
    rw [hsec]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨d, rfl, rfl⟩
      refine ⟨(h.mapDomain hL g).part (d.1.image (g • ·)) ?_ (d.2.1.image _), rfl,
        (LabelChain.orbit_eq_iff.2 ⟨g, ?_⟩).symm⟩
      · rw [Finsupp.mapDomain_support_of_injective hinj]
        exact Finset.image_subset_image hcs
      · exact himg
    · rintro ⟨d, hd, rfl⟩
      have hne : c.Nonempty := by
        have := d.2.1
        rwa [hd, Finset.image_nonempty] at this
      exact ⟨h.part c hcs hne, rfl, LabelChain.orbit_eq_iff.2 ⟨g, hd.trans himg⟩⟩

end IsLabelFamily

/-- **Every point of the complex comes from weights.** -/
theorem exists_modelPoint_eq [Fintype (ChainOrbit L)] {x : ChainOrbit L → ℝ}
    (hx : x ∈ (chainComplex L).stdRealization) :
    ∃ w, IsLabelWeight L w ∧ modelPoint L w = x := by
  obtain ⟨s, ⟨hsne, D₀, hnest, hsD⟩, hxs, hzero⟩ := mem_iUnion₂.1 hx
  have hfin : D₀.Finite :=
    Finite.of_finite_image (hsD ▸ s.finite_toSet) hnest.injOn_orbit
  lift D₀ to Finset (LabelChain L) using hfin with D
  let S : Finset (Set G) := D.biUnion fun d => d.1
  let w : Set G →₀ ℝ := ∑ d ∈ D, ∑ A ∈ d.1, Finsupp.single A (x d.orbit / d.1.card)
  have hw : ∀ A, w A = ∑ d ∈ D.filter (fun d => A ∈ d.1), x d.orbit / d.1.card := by
    intro A
    simp only [w, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.sum_filter]
  have hsupp : w.support ⊆ S := fun A hA => by
    by_contra hAS
    refine Finsupp.mem_support_iff.1 hA (by
      rw [hw, Finset.filter_eq_empty_iff.2 fun d hd hAd =>
        hAS (Finset.mem_biUnion.2 ⟨d, hd, hAd⟩), Finset.sum_empty])
  have hSchain : IsChain (· ⊆ ·) (S : Set (Set G)) := by
    intro A hA B hB _
    obtain ⟨d, hd, hAd⟩ := Finset.mem_biUnion.1 hA
    obtain ⟨e, he, hBe⟩ := Finset.mem_biUnion.1 hB
    rcases hnest.total hd he with hde | hde
    · exact e.2.2.2.total (hde hAd) hBe
    · exact d.2.2.2.total hAd (hde hBe)
  have hsum : ∑ A ∈ w.support, w A = 1 := by
    rw [Finset.sum_subset hsupp fun A _ hA => Finsupp.notMem_support_iff.1 hA]
    simp only [hw]
    calc ∑ A ∈ S, ∑ d ∈ D.filter (fun d => A ∈ d.1), x d.orbit / d.1.card
        = ∑ d ∈ D, ∑ _A ∈ d.1, x d.orbit / d.1.card := by
          refine Finset.sum_comm' fun A d => ?_
          simp only [Finset.mem_filter, S, Finset.mem_biUnion]
          exact ⟨fun ⟨_, hd, hAd⟩ => ⟨hAd, hd⟩, fun ⟨hAd, hd⟩ => ⟨⟨d, hd, hAd⟩, hd, hAd⟩⟩
      _ = ∑ d ∈ D, x d.orbit := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have : (d.1.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 d.2.1).ne'
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
      _ = ∑ v ∈ s, x v := by
          rw [show s = D.image LabelChain.orbit from
            Finset.coe_injective (by rw [hsD, Finset.coe_image]),
            Finset.sum_image hnest.injOn_orbit]
      _ = 1 := (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hzero v hv).trans hxs.2
  have hwt : IsLabelWeight L w :=
    ⟨fun A => hw A ▸ Finset.sum_nonneg fun d _ => div_nonneg (hxs.1 _) (Nat.cast_nonneg _),
      fun A hA => by
        obtain ⟨d, hd, hAd⟩ := Finset.mem_biUnion.1 (hsupp hA)
        exact d.2.2.1 hAd,
      hSchain.mono (Finset.coe_subset.2 hsupp), hsum⟩
  refine ⟨w, hwt, funext fun v => ?_⟩
  rw [IsLabelWeight.modelPoint_eq_sum hsupp]
  let β : Finset (Set G) → ℝ := fun c => ∑ d ∈ D.filter (fun d => d.1 = c), x d.orbit
  have hβ : ∀ d ∈ D, β d.1 = x d.orbit := fun d hd => by
    simp only [β]
    refine Finset.sum_eq_single d (fun e he hne => absurd ?_ hne) fun h => absurd ?_ h
    · exact Subtype.ext (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨hd, rfl⟩
  have hrec : ∀ c ⊆ S, secondWeight S w c = if c ∈ D.image (·.1) then β c else 0 := by
    intro c hc
    refine secondWeight_sum_indicator (fun d hd => ?_) (fun d hd e he => ?_)
      (fun d _ => Finset.sum_nonneg fun e _ => hxs.1 _) hc fun A _ => ?_
    · obtain ⟨d, hd', rfl⟩ := Finset.mem_image.1 hd
      exact ⟨d.2.1, fun A hA => Finset.mem_biUnion.2 ⟨d, hd', hA⟩⟩
    · obtain ⟨d, hd', rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 he
      exact hnest.total hd' he'
    · rw [hw, Finset.filter_image, Finset.sum_image Subtype.val_injective.injOn]
      exact Finset.sum_congr rfl fun d hd => by rw [hβ d (Finset.mem_filter.1 hd).1]
  by_cases hv : v ∈ s
  · obtain ⟨d, hd, rfl⟩ := hsD.subset hv
    have hdS : d.1 ⊆ S := fun A hA => Finset.mem_biUnion.2 ⟨d, hd, hA⟩
    rw [Finset.sum_eq_single d.1]
    · rw [if_pos ⟨d, rfl, rfl⟩, hrec _ hdS, if_pos (Finset.mem_image_of_mem _ hd), hβ d hd]
    · intro c hc hne
      split_ifs with hex
      · obtain ⟨e, rfl, he⟩ := hex
        rw [hrec _ (Finset.mem_powerset.1 hc), if_neg]
        intro hmem
        obtain ⟨e', he', hee⟩ := Finset.mem_image.1 hmem
        obtain rfl : e' = e := Subtype.ext hee
        exact hne (by rw [hnest.injOn_orbit he' hd he])
      · rfl
    · exact fun hnot => absurd (Finset.mem_powerset.2 hdS) hnot
  · rw [hzero v hv]
    refine Finset.sum_eq_zero fun c hc => ?_
    split_ifs with hex
    · obtain ⟨e, rfl, he⟩ := hex
      rw [hrec _ (Finset.mem_powerset.1 hc), if_neg]
      intro hmem
      obtain ⟨e', he', hee⟩ := Finset.mem_image.1 hmem
      obtain rfl : e' = e := Subtype.ext hee
      exact hv (he ▸ hsD.symm.subset (mem_image_of_mem _ he'))
    · rfl

end LowDimensionalTopology.Tower
