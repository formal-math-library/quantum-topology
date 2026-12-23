/-
The sides of a pattern without a settled pair.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.RemovePairBand

/-!
# The sides without a settled pair

Let a colouring of the pattern without the pair come from one with it. The side with the pair
has two gaps more and, on the band, as many cycles, up to the merged gaps.

## Main results

* `PatternedComplex.Pattern.card_cycles_mateBand`: the cycles on the band.
* `PatternedComplex.Pattern.card_sideGaps_withoutPair`: the gaps on a side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {x : Fin C.size} {j : Fin C.size → ℕ}

section Band

variable (hj : IsPairFamily P.count x j) (hsep : C.HasSeparateCaps) (hx : C.kind x = .lake)
  (hpx : IsSettled P x j x)
  (ha : P.arc (pairLow hj (circleSetoid_boundaryMate x)) ≠
    pairHigh hj (circleSetoid_boundaryMate x))
  (hall : ∀ e, circleSetoid C.flip C.glue x e →
    IsSettled (bandPair (p := pairLow hj (circleSetoid_boundaryMate x))
      (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl ha) x j e)

include hsep hx hpx ha

omit ha in
/-- The gaps on both sides of the pair are joined on a side. -/
theorem sideJoined_pairGaps {col : Place P.count → Bool} (hcolP : P.IsColouring col)
    {e : Fin C.size} (he : circleSetoid C.flip C.glue x e) (hk : C.kind e = .lake)
    (h₁ : C.kind e = .lake ∧ col (P.gapBefore (pairLow hj he)) = true)
    (h₂ : C.kind e = .lake ∧ col (pairHigh hj he).place = true) :
    P.SideJoined col ⟨P.gapBefore (pairLow hj he), h₁⟩ ⟨(pairHigh hj he).place, h₂⟩ := by
  set q₀ := C.boundaryMate x with hq₀
  have hkey := pairNumber_mate hj hx
  obtain ⟨_, he₀, a₀⟩ := id hpx
  have he₁ : circleSetoid C.flip C.glue x q₀ := circleSetoid_boundaryMate x
  let low : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    P.gapBefore (pairLow hj he)
  let high : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    (pairHigh hj he).place
  have hxface : P.nextGap (low x he₀) = high x he₀ := by
    rw [show low x he₀ = P.gapBefore (pairLow hj he₀) from rfl, nextGap_gapBefore P, a₀]
  have hlinkx : ∀ h₁ h₂, P.SideJoined col ⟨low x he₀, h₁⟩ ⟨high x he₀, h₂⟩ := fun h₁ h₂ => by
    have := sideJoined_sidePerm hcolP (⟨low x he₀, h₁⟩ : P.sideGaps col)
    rwa [show sidePerm hcolP (⟨low x he₀, h₁⟩ : P.sideGaps col) = ⟨high x he₀, h₂⟩ from
      Subtype.ext ((val_sidePerm hcolP _).trans hxface)] at this
  have hlink₁ : ∀ h₁ h₂, P.SideJoined col ⟨low q₀ he₁, h₁⟩ ⟨high q₀ he₁, h₂⟩ := fun h₁ h₂ => by
    have e₁ : P.mateGap (low q₀ he₁) = high x he₀ := Place.ext_val
      (boundaryMate_boundaryMate x) (by
        rw [val_mateGap]
        show P.count q₀ - j q₀ = j x + 2
        rw [hq₀, P.count_boundaryMate]
        omega)
    have e₂ : P.mateGap (high q₀ he₁) = low x he₀ := Place.ext_val
      (boundaryMate_boundaryMate x) (by
        rw [val_mateGap]
        show P.count q₀ - (j q₀ + 2) = j x
        rw [hq₀, P.count_boundaryMate]
        omega)
    have u₁ := sideJoined_sideMate hcolP hsep (⟨low q₀ he₁, h₁⟩ : P.sideGaps col)
    have u₂ := sideJoined_sideMate hcolP hsep (⟨high q₀ he₁, h₂⟩ : P.sideGaps col)
    have h₁' := hcolP.mem_side_mateGap hsep (⟨low q₀ he₁, h₁⟩ : P.sideGaps col)
    have h₂' := hcolP.mem_side_mateGap hsep (⟨high q₀ he₁, h₂⟩ : P.sideGaps col)
    simp only [e₁] at h₁'
    simp only [e₂] at h₂'
    rw [show sideMate hcolP hsep (⟨low q₀ he₁, h₁⟩ : P.sideGaps col) = ⟨high x he₀, h₁'⟩ from
      Subtype.ext e₁] at u₁
    rw [show sideMate hcolP hsep (⟨high q₀ he₁, h₂⟩ : P.sideGaps col) = ⟨low x he₀, h₂'⟩ from
      Subtype.ext e₂] at u₂
    exact Relation.EqvGen.trans _ _ _ u₁ (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hlinkx h₂' h₁')) (Relation.EqvGen.symm _ _ u₂))
  rcases eq_or_eq_mate_of_edge hx hk he with rfl | rfl
  · exact hlinkx h₁ h₂
  · exact hlink₁ h₁ h₂

include hall in
omit hsep hx hpx in
/-- On the band the gap above a pair follows the gap below it. -/
theorem nextGap_mateBand_gapBefore_pairLow {e : Fin C.size}
    (he : circleSetoid C.flip C.glue x e) :
    (mateBand hj ha).nextGap (P.gapBefore (pairLow hj he)) = (pairHigh hj he).place := by
  obtain ⟨_, he', a⟩ := hall e he
  rw [show P.gapBefore (pairLow hj he) = (mateBand hj ha).gapBefore (pairLow hj he') from
      Place.ext_val rfl rfl,
    nextGap_gapBefore (mateBand hj ha)]
  exact (congrArg Point.place a).trans (Place.ext_val rfl rfl)

include hall in
/-- Gaps that become one are joined and follow each other on the band. -/
theorem sideJoined_of_mergeGap_eq {col : Place P.count → Bool} (hcolP : P.IsColouring col)
    (hcolT : (mateBand hj ha).IsColouring col) {u w : P.sideGaps col} (hum : ¬ P.IsMiddle x j u.1)
    (hwm : ¬ P.IsMiddle x j w.1) (h : mergeGap hj u.1 = mergeGap hj w.1) :
    P.SideJoined col u w ∧ (sidePerm hcolT).SameCycle u w := by
  set T := mateBand hj ha
  let low : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    P.gapBefore (pairLow hj he)
  let high : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    (pairHigh hj he).place
  have hface : ∀ e (he : circleSetoid C.flip C.glue x e), T.nextGap (low e he) = high e he :=
    fun e he => nextGap_mateBand_gapBefore_pairLow hj ha hall he
  have main : ∀ e (he : circleSetoid C.flip C.glue x e) (u w : P.sideGaps col),
      C.kind e = .lake → u.1 = low e he → w.1 = high e he →
      P.SideJoined col u w ∧ (sidePerm hcolT).SameCycle u w := by
    intro e he u w hk hu hw
    refine ⟨?_, 1, by
      rw [zpow_one]
      exact Subtype.ext ((val_sidePerm hcolT u).trans (by rw [hu, hface e he, hw]))⟩
    obtain ⟨u₀, hu'⟩ := u
    obtain ⟨w₀, hw'⟩ := w
    obtain rfl : u₀ = low e he := hu
    obtain rfl : w₀ = high e he := hw
    exact sideJoined_pairGaps hj hsep hx hpx hcolP he hk hu' hw'
  rcases eq_or_of_mergeGap_eq hj hx u.2.1 hum hwm h with e | ⟨he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · rw [Subtype.ext e]
    exact ⟨Relation.EqvGen.refl _, Perm.SameCycle.refl _ _⟩
  · exact main u.1.1 he u w u.2.1 (Place.ext_val rfl h₁)
      (Place.ext_val (congrArg Sigma.fst h).symm h₂)
  · obtain ⟨a, b⟩ := main u.1.1 he w u u.2.1 (Place.ext_val (congrArg Sigma.fst h).symm h₂)
      (Place.ext_val rfl h₁)
    exact ⟨Relation.EqvGen.symm _ _ a, b.symm⟩

section Sides

variable {colR : Place (withoutPair hj ha hall).count → Bool} {col : Place P.count → Bool}
  {g : Bool}
  (hout : ∀ z : Place P.count, C.kind z.1 = .lake → ¬ P.IsMiddle x j z →
    col z = colR (mergeGap hj z))
  (hmid : ∀ z : Place P.count, P.IsMiddle x j z → col z = !g)

omit hsep hx hpx in
/-- A gap on a side without the pair, raised to the side with it. -/
noncomputable def splitSideGap (y : (withoutPair hj ha hall).sideGaps colR) : P.sideGaps col :=
  ⟨splitGap hj y.1, y.2.1, by
    rw [hout (splitGap hj y.1) y.2.1 (not_isMiddle_splitGap hj y.1), mergeGap_splitGap]
    exact y.2.2⟩

omit hsep hpx in
/-- The next raised gap merges to the next gap. -/
theorem mergeGap_sidePerm_splitSideGap (hR' : (withoutPair hj ha hall).IsColouring colR)
    (hcolT : (mateBand hj ha).IsColouring col) (y : (withoutPair hj ha hall).sideGaps colR) :
    mergeGap hj (sidePerm hcolT (splitSideGap hj ha hall hout y)).1 = (sidePerm hR' y).1 := by
  refine (congrArg (mergeGap hj)
    (val_sidePerm hcolT (splitSideGap hj ha hall hout y))).trans
    ((mergeGap_nextGap_mateBand hj hx ha hall (z := splitGap hj y.1) y.2.1
      (not_isMiddle_splitGap hj y.1) (splitGap_ne_low hj y.1)).trans ?_)
  rw [mergeGap_splitGap]
  exact (val_sidePerm hR' y).symm

include hout hmid in
/-- The pieces of the band on a side: those without the pair, and one for each middle gap there. -/
theorem card_cycles_mateBand (hR' : (withoutPair hj ha hall).IsColouring colR)
    (hcolP : P.IsColouring col) (hcolT : (mateBand hj ha).IsColouring col) :
    Nat.card (Quotient (Perm.SameCycle.setoid (sidePerm hcolT))) =
      Nat.card (Quotient (Perm.SameCycle.setoid (sidePerm hR'))) + if g then 0 else 2 := by
  classical
  let R := withoutPair hj ha hall
  set T := mateBand hj ha
  set q₀ := C.boundaryMate x with hq₀
  have hx' : C.kind q₀ = .lake := hsep _ hx
  have hne : q₀ ≠ x := boundaryMate_ne (ne_glued_of_lake hx)
  have he₁ : circleSetoid C.flip C.glue x q₀ := circleSetoid_boundaryMate x
  let low : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    P.gapBefore (pairLow hj he)
  let high : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    (pairHigh hj he).place
  have hlowhigh : ∀ e (he : circleSetoid C.flip C.glue x e),
      mergeGap hj (low e he) = mergeGap hj (high e he) := fun e he =>
    mergeGap_gapBefore_pairLow hj he
  have hhigh : ∀ e (he : circleSetoid C.flip C.glue x e), ¬ P.IsMiddle x j (high e he) :=
    fun e he => not_isMiddle_place_pairHigh hj he
  have hface : ∀ e (he : circleSetoid C.flip C.glue x e), T.nextGap (low e he) = high e he :=
    fun e he => nextGap_mateBand_gapBefore_pairLow hj ha hall he
  let up : R.sideGaps colR → P.sideGaps col := splitSideGap hj ha hall hout
  have hupnext : ∀ y : R.sideGaps colR, mergeGap hj (sidePerm hcolT (up y)).1 =
      (sidePerm hR' y).1 :=
    mergeGap_sidePerm_splitSideGap hj hx ha hall hout hR' hcolT
  have hnm : ∀ y : R.sideGaps colR, ¬ P.IsMiddle x j (sidePerm hcolT (up y)).1 := fun y h =>
    not_isMiddle_nextGap_splitGap hj hx ha hall y.1 y.2.1 (val_sidePerm hcolT (up y) ▸ h)
  have hmem : ∀ u : P.sideGaps col, ¬ P.IsMiddle x j u.1 →
      C.kind (mergeGap hj u.1).1 = .lake ∧ colR (mergeGap hj u.1) = true := fun u hu =>
    ⟨u.2.1, (hout u.1 u.2.1 hu).symm.trans u.2.2⟩
  let Z := {e : Fin C.size // (e = x ∨ e = q₀) ∧ g = false}
  let r : P.sideGaps col → R.sideGaps colR ⊕ Z := fun u =>
    if hu : P.IsMiddle x j u.1 then .inr ⟨u.1.1, hu.1, by
      have := (hmid u.1 hu).symm.trans u.2.2
      simpa using this⟩
    else .inl ⟨mergeGap hj u.1, hmem u hu⟩
  have hrup : ∀ y, r (up y) = .inl y := fun y => by
    simp only [r, up, splitSideGap, dif_neg (not_isMiddle_splitGap hj y.1)]
    exact congrArg Sum.inl (Subtype.ext (mergeGap_splitGap hj y.1))
  have hZmid : ∀ e : Z, ∃ u : P.sideGaps col, r u = .inr e ∧ P.IsMiddle x j u.1 := fun e => by
    have he : circleSetoid C.flip C.glue x e.1 := by
      rcases e.2.1 with h | h <;> rw [h]
      exact he₁
    have hm : P.IsMiddle x j ⟨e.1, ⟨j e.1 + 1, (hj.lt _ he).trans (Nat.lt_succ_self _)⟩⟩ :=
      ⟨e.2.1, rfl⟩
    refine ⟨⟨_, ?_, (hmid _ hm).trans (by rw [e.2.2]; rfl)⟩, by simp [r, dif_pos hm], hm⟩
    show C.kind e.1 = .lake
    rcases e.2.1 with h | h <;> rw [h] <;> assumption
  have hsurj : Surjective r := fun s => by
    rcases s with y | e
    exacts [⟨up y, hrup y⟩, (hZmid e).imp fun u hu => hu.1]
  have hmid_next : ∀ u : P.sideGaps col, P.IsMiddle x j u.1 → sidePerm hcolT u = u := by
    intro u hu
    have he : circleSetoid C.flip C.glue x u.1.1 := by
      rcases hu.1 with h | h <;> rw [h]
      exact he₁
    refine Subtype.ext ((val_sidePerm hcolT u).trans ?_)
    obtain ⟨_, he', a⟩ := hall u.1.1 he
    have e₁ : u.1 = T.gapBefore (pairHigh hj he') := Place.ext_val rfl hu.2
    conv_lhs => rw [e₁, nextGap_gapBefore T]
    rw [show T.arc (pairHigh hj he') = pairLow hj he' from
      (congrArg T.arc a.symm).trans (T.arc_arc _)]
    exact Place.ext_val rfl hu.2.symm
  have hcyc : Nat.card (Quotient (Perm.SameCycle.setoid (sidePerm hcolT))) =
      Nat.card (Quotient (Perm.SameCycle.setoid
        (Equiv.sumCongr (sidePerm hR') (1 : Perm Z)))) := by
    refine card_cycles_eq_of_map r hsurj (fun u w h => ?_) (fun u => ?_) fun s => ?_
    · by_cases hu : P.IsMiddle x j u.1 <;> by_cases hw : P.IsMiddle x j w.1 <;>
        simp only [r, hu, hw, dite_true, dite_false, reduceCtorEq] at h
      · have hd : u.1.1 = w.1.1 := congrArg Subtype.val (Sum.inr.inj h)
        rw [show u = w from Subtype.ext (Place.ext_val hd (by rw [hu.2, hw.2, hd]))]
      · exact (sideJoined_of_mergeGap_eq hj hsep hx hpx ha hall hcolP hcolT hu hw
          (congrArg Subtype.val (Sum.inl.inj h))).2
    · by_cases hu : P.IsMiddle x j u.1
      · rw [hmid_next u hu]
      · have hr : r u = .inl ⟨mergeGap hj u.1, hmem u hu⟩ := dif_neg hu
        by_cases hl : circleSetoid C.flip C.glue x u.1.1 ∧ u.1.2.1 = j u.1.1
        · have hul : u.1 = low u.1.1 hl.1 := Place.ext_val rfl hl.2
          have hval : (sidePerm hcolT u).1 = high u.1.1 hl.1 :=
            (val_sidePerm hcolT u).trans ((congrArg T.nextGap hul).trans
              (hface u.1.1 hl.1))
          have hn : ¬ P.IsMiddle x j (sidePerm hcolT u).1 := hval ▸ hhigh u.1.1 hl.1
          rw [show r (sidePerm hcolT u) = r u from (dif_neg hn).trans (Eq.trans (congrArg Sum.inl
            (Subtype.ext ((congrArg (mergeGap hj) hval).trans ((hlowhigh u.1.1 hl.1).symm.trans
              (congrArg _ hul.symm))))) hr.symm)]
        · have hup : up ⟨mergeGap hj u.1, hmem u hu⟩ = u := by
            refine Subtype.ext ?_
            rcases eq_or_of_mergeGap_eq hj hx u.2.1 hu
              (not_isMiddle_splitGap hj (mergeGap hj u.1))
              (mergeGap_splitGap hj (mergeGap hj u.1)).symm with e | ⟨he, ⟨h₁, -⟩ | ⟨h₁, h₂⟩⟩
            · exact e.symm
            · exact absurd ⟨he, h₁⟩ hl
            · exact absurd ⟨he, h₂⟩ (splitGap_ne_low hj (mergeGap hj u.1))
          have hn := hnm ⟨mergeGap hj u.1, hmem u hu⟩
          have hnx := hupnext ⟨mergeGap hj u.1, hmem u hu⟩
          rw [hup] at hn hnx
          rw [hr, show r (sidePerm hcolT u) =
            .inl (sidePerm hR' ⟨mergeGap hj u.1, hmem u hu⟩) from
              (dif_neg hn).trans (congrArg Sum.inl (Subtype.ext hnx))]
          exact ⟨1, by rw [zpow_one]; rfl⟩
    · rcases s with y | e
      · refine ⟨up y, sidePerm hcolT (up y), hrup y, ?_, ⟨1, by simp⟩⟩
        exact (dif_neg (hnm y)).trans (congrArg Sum.inl (Subtype.ext (hupnext y)))
      · obtain ⟨u, hu, hum⟩ := hZmid e
        exact ⟨u, u, hu, by simpa using hu, Perm.SameCycle.refl _ _⟩
  have hZ : Nat.card Z = if g then 0 else 2 := by
    cases hgv : g
    · rw [if_neg (by simp)]
      refine Nat.card_eq_two_iff.2 ⟨⟨x, Or.inl rfl, hgv⟩, ⟨q₀, Or.inr rfl, hgv⟩,
        fun h => hne (congrArg Subtype.val h).symm, Set.eq_univ_of_forall fun e => ?_⟩
      rcases e.2.1 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rw [if_pos rfl]
      have : IsEmpty Z := ⟨fun e => by simpa [hgv] using e.2.2⟩
      exact Nat.card_of_isEmpty
  rw [hcyc, Perm.card_cycles_sumCongr, Perm.card_cycles_one, hZ]

include hout hmid in
omit hpx in
/-- A side with the pair has two gaps more. -/
theorem card_sideGaps_withoutPair (hgap : ∀ e (he : circleSetoid C.flip C.glue x e),
      C.kind e = .lake → colR (mergeGap hj (P.gapBefore (pairLow hj he))) = g) :
    Nat.card (P.sideGaps col) = Nat.card ((withoutPair hj ha hall).sideGaps colR) + 2 := by
  classical
  let R := withoutPair hj ha hall
  set q₀ := C.boundaryMate x with hq₀
  have hx' : C.kind q₀ = .lake := hsep _ hx
  have hne : q₀ ≠ x := boundaryMate_ne (ne_glued_of_lake hx)
  have he₀ : circleSetoid C.flip C.glue x x := Setoid.refl' _ x
  have he₁ : circleSetoid C.flip C.glue x q₀ := circleSetoid_boundaryMate x
  let low : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    P.gapBefore (pairLow hj he)
  have hlow : ∀ e (he : circleSetoid C.flip C.glue x e), ¬ P.IsMiddle x j (low e he) :=
    fun e he => not_isMiddle_gapBefore_pairLow hj he
  let up : R.sideGaps colR → P.sideGaps col := splitSideGap hj ha hall hout
  have hmem : ∀ u : P.sideGaps col, ¬ P.IsMiddle x j u.1 →
      C.kind (mergeGap hj u.1).1 = .lake ∧ colR (mergeGap hj u.1) = true := fun u hu =>
    ⟨u.2.1, (hout u.1 u.2.1 hu).symm.trans u.2.2⟩
  let W := {u : P.sideGaps col // ¬ ∃ y, up y = u}
  have hupinj : Injective up := fun y y' h => Subtype.ext (by
    have e := congrArg (fun u : P.sideGaps col => mergeGap hj u.1) h
    rwa [show (up y).1 = splitGap hj y.1 from rfl, show (up y').1 = splitGap hj y'.1 from rfl,
      mergeGap_splitGap, mergeGap_splitGap] at e)
  have e₀ : R.sideGaps colR ⊕ W ≃ P.sideGaps col :=
    ((Equiv.ofInjective up hupinj).sumCongr (Equiv.refl W)).trans
      (Equiv.sumCompl fun u : P.sideGaps col => ∃ y, up y = u)
  rw [← Nat.card_congr e₀, Nat.card_sum]
  congr 1
  let mid : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    ⟨e, ⟨j e + 1, (hj.lt e he).trans (Nat.lt_succ_self _)⟩⟩
  let v : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    if g then low e he else mid e he
  have hv : ∀ e (he : circleSetoid C.flip C.glue x e), (v e he).1 = e := fun e he => by
    simp only [v]
    cases g <;> rfl
  have hvside : ∀ e (he : circleSetoid C.flip C.glue x e), C.kind e = .lake →
      C.kind (v e he).1 = .lake ∧ col (v e he) = true := fun e he hk => by
    refine ⟨by rw [hv e he]; exact hk, ?_⟩
    simp only [v]
    cases hgv : g
    · have hm : P.IsMiddle x j (mid e he) := ⟨eq_or_eq_mate_of_edge hx hk he, rfl⟩
      simpa [hgv] using (hmid _ hm).trans (by rw [hgv]; rfl)
    · simpa [hgv] using (hout _ hk (hlow e he)).trans ((hgap e he hk).trans hgv)
  have hvW : ∀ e (he : circleSetoid C.flip C.glue x e) (hk : C.kind e = .lake),
      ¬ ∃ y, up y = (⟨v e he, hvside e he hk⟩ : P.sideGaps col) := fun e he hk ⟨y, hy⟩ => by
    have hy' : splitGap hj y.1 = v e he := congrArg Subtype.val hy
    simp only [v] at hy'
    cases hgv : g <;> rw [hgv] at hy'
    · exact not_isMiddle_splitGap hj y.1
        (hy' ▸ ⟨eq_or_eq_mate_of_edge hx hk he, rfl⟩)
    · exact splitGap_ne_low hj y.1 (hy' ▸ ⟨he, rfl⟩)
  refine Nat.card_eq_two_iff.2 ⟨⟨⟨_, hvside x he₀ hx⟩, hvW x he₀ hx⟩,
    ⟨⟨_, hvside q₀ he₁ hx'⟩, hvW q₀ he₁ hx'⟩, fun h => hne ?_, Set.eq_univ_of_forall
      fun w => ?_⟩
  · have := congrArg (fun t : W => t.1.1.1) h
    simp only [hv] at this
    exact this.symm
  obtain ⟨u, hu⟩ := w
  have hd : circleSetoid C.flip C.glue x u.1.1 ∧
      u.1.2.1 = if g then j u.1.1 else j u.1.1 + 1 := by
    by_cases hm : P.IsMiddle x j u.1
    · refine ⟨by rcases hm.1 with e | e <;> rw [e]; exact he₁, ?_⟩
      have := (hmid u.1 hm).symm.trans u.2.2
      rw [if_neg (by simpa using this)]
      exact hm.2
    · rcases eq_or_of_mergeGap_eq hj hx u.2.1 hm
        (not_isMiddle_splitGap hj (mergeGap hj u.1))
        (mergeGap_splitGap hj (mergeGap hj u.1)).symm with e | ⟨he, ⟨h₁, -⟩ | ⟨-, h₂⟩⟩
      · exact absurd ⟨⟨_, hmem u hm⟩, Subtype.ext e.symm⟩ hu
      · refine ⟨he, ?_⟩
        have hl : u.1 = low u.1.1 he := Place.ext_val rfl h₁
        have := u.2.2
        rw [hl, hout (low u.1.1 he) u.2.1 (hlow _ he), hgap u.1.1 he u.2.1] at this
        rw [if_pos this]
        exact h₁
      · exact absurd ⟨he, h₂⟩ (splitGap_ne_low hj (mergeGap hj u.1))
  have hval : ∀ e (he : circleSetoid C.flip C.glue x e), u.1.1 = e → u.1 = v e he :=
    fun e he h => by
      refine Place.ext_val (h.trans (hv e he).symm) ?_
      rw [hd.2, h]
      simp only [v]
      cases g <;> rfl
  rcases eq_or_eq_mate_of_edge hx u.2.1 hd.1 with e | e
  · exact Or.inl (Subtype.ext (Subtype.ext (hval x he₀ e)))
  · exact Or.inr (Subtype.ext (Subtype.ext (hval q₀ he₁ e)))

end Sides

end Band

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
