/-
Deleting a pair of neighbours joined by an arc in a lake.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.RemovePairSides

/-!
# Deleting a return in a lake

Let two neighbouring points of a lake edge of a disc be joined by an arc in the lake. Either the
boundary of the disc is two such arcs and trivial, or bands join the pair in all regions at the
edge, without raising the defect of the double, and the pair is a component. The rest holds a disc
with two points fewer on that edge, and a trivial side of that disc gives one of the disc.

## Main results

* `PatternedComplex.Pattern.hasTrivialBoundary_of_withoutPair`: sides pass back over the pair.
* `PatternedComplex.Pattern.IsDisc.exists_removePair`.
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

/-- **A trivial side without the pair gives one with it.** -/
theorem hasTrivialBoundary_of_withoutPair (hR : (withoutPair hj ha hall).HasTrivialBoundary) :
    P.HasTrivialBoundary := by
  classical
  let R := withoutPair hj ha hall
  obtain ⟨colR, htr⟩ := hR
  have hR' := htr.isColouring
  obtain ⟨col, g, hcolP, hout, hmid, hgap⟩ :=
    exists_colouring_of_withoutPair hj hsep hx ha hall hR'
  set q₀ := C.boundaryMate x with hq₀
  have hx' : C.kind q₀ = .lake := hsep _ hx
  have he₁ : circleSetoid C.flip C.glue x q₀ := circleSetoid_boundaryMate x
  let low : ∀ e, circleSetoid C.flip C.glue x e → Place P.count := fun e he =>
    P.gapBefore (pairLow hj he)
  have hlow : ∀ e (he : circleSetoid C.flip C.glue x e), ¬ P.IsMiddle x j (low e he) :=
    fun e he => not_isMiddle_gapBefore_pairLow hj he
  have hg₁ : colR (mergeGap hj (low q₀ he₁)) = g := hgap q₀ he₁ hx'
  set T := mateBand hj ha
  have hcolT : T.IsColouring col := (isColouring_bandPair_iff
    (p := pairLow hj (circleSetoid_boundaryMate x))
    (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl ha).2 hcolP
  let up : R.sideGaps colR → P.sideGaps col := splitSideGap hj ha hall hout
  have hupnext : ∀ y : R.sideGaps colR, mergeGap hj (sidePerm hcolT (up y)).1 =
      (sidePerm hR' y).1 :=
    mergeGap_sidePerm_splitSideGap hj hx ha hall hout hR' hcolT
  have hnm : ∀ y : R.sideGaps colR, ¬ P.IsMiddle x j (sidePerm hcolT (up y)).1 := fun y h =>
    not_isMiddle_nextGap_splitGap hj hx ha hall y.1 y.2.1 (val_sidePerm hcolT (up y) ▸ h)
  have hmem : ∀ u : P.sideGaps col, ¬ P.IsMiddle x j u.1 →
      C.kind (mergeGap hj u.1).1 = .lake ∧ colR (mergeGap hj u.1) = true := fun u hu =>
    ⟨u.2.1, (hout u.1 u.2.1 hu).symm.trans u.2.2⟩
  have hiff : ∀ d, C.kind d = .lake ∧ col ⟨d, 0⟩ = true ↔
      C.kind d = .lake ∧ colR ⟨d, 0⟩ = true := fun d =>
    and_congr_right fun hd => by rw [hout ⟨d, 0⟩ hd (not_isMiddle_zero d), mergeGap_zero]
  have hmark : ∀ d, P.IsMarkedTail col d ↔ R.IsMarkedTail colR d := fun d =>
    and_congr_right fun _ => hiff d
  refine ⟨col, hcolP, isDiscSide_iff.2 ⟨?_, ?_⟩, fun d d' hd hd' => ?_, fun A hA hev => ?_⟩
  · refine sideJoined_of_map hR' (isDiscSide_iff.1 htr.isDiscSide).1 up
      (fun y y' hy => ?_) (fun y => ?_) fun u => ?_
    · have hm := hcolP.mem_side_mateGap hsep (up y)
      refine Relation.EqvGen.trans (up y) (⟨P.mateGap (up y).1, hm⟩ : P.sideGaps col) (up y')
        (sideJoined_sideMate hcolP hsep (up y))
        (sideJoined_of_mergeGap_eq hj hsep hx hpx ha hall hcolP hcolT
          (u := ⟨P.mateGap (up y).1, hm⟩) ?_ (not_isMiddle_splitGap hj y'.1) ?_).1
      · exact fun h => not_isMiddle_splitGap hj y.1 ((isMiddle_mateGap_iff hj hx _).1 h)
      · show mergeGap hj (P.mateGap (splitGap hj y.1)) = mergeGap hj (splitGap hj y'.1)
        rw [mergeGap_mateGap hj hx ha hall (z := splitGap hj y.1) y.2.1
          (not_isMiddle_splitGap hj y.1), mergeGap_splitGap,
          mergeGap_splitGap, hy]
    · refine Relation.EqvGen.trans _ (sidePerm hcolT (up y) : P.sideGaps col) _ ?_
        (sideJoined_of_mergeGap_eq hj hsep hx hpx ha hall hcolP hcolT (hnm y)
          (not_isMiddle_splitGap hj _) ?_).1
      · exact sideJoined_band_le (p := pairLow hj (circleSetoid_boundaryMate x))
          (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl ha hx' hcolP
          (fun h₁ h₂ => sideJoined_pairGaps hj hsep hx hpx hcolP he₁ hx' h₁ h₂)
          (sideJoined_sidePerm hcolT (up y))
      · rw [hupnext, show (up (sidePerm hR' y)).1 = splitGap hj (sidePerm hR' y).1 from rfl,
          mergeGap_splitGap]
    · have base : ∀ u : P.sideGaps col, ¬ P.IsMiddle x j u.1 →
          ∃ y, P.SideJoined col (up y) u := fun u hu =>
        ⟨⟨_, hmem u hu⟩, (sideJoined_of_mergeGap_eq hj hsep hx hpx ha hall hcolP hcolT
          (not_isMiddle_splitGap hj _) hu (mergeGap_splitGap hj _)).1⟩
      by_cases hu : P.IsMiddle x j u.1
      swap
      · exact base u hu
      have atMate : ∀ u : P.sideGaps col, P.IsMiddle x j u.1 → u.1.1 = q₀ →
          ∃ y, P.SideJoined col (up y) u := by
        intro u hu hd
        set p := pairLow hj (circleSetoid_boundaryMate x)
        have hup : u.1 = p.place := Place.ext_val hd (by rw [hu.2, hd]; rfl)
        have hb₀ : col (P.gapBefore (P.arc p)) = true := by
          obtain ⟨-, -, c₃, c₄⟩ := colours_bandPair (p := p)
            (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl hx' hcolP
          rw [c₄, ← c₃, ← hup]
          exact u.2.2
        let w : P.sideGaps col := ⟨P.gapBefore (P.arc p), (P.kind_arc p).trans hx', hb₀⟩
        have hw : ¬ P.IsMiddle x j w.1 := fun h => by
          refine (not_isPairPoint_arc_mate hj hsep hx hpx ha).1 ⟨?_, Or.inr h.2⟩
          rcases h.1 with e | e <;> change (P.arc p).1 = _ at e <;> rw [e]
          exact he₁
        obtain ⟨y, hy⟩ := base w hw
        refine ⟨y, Relation.EqvGen.trans _ _ _ hy ?_⟩
        have := sideJoined_sidePerm hcolP w
        rwa [show sidePerm hcolP w = u from Subtype.ext ((val_sidePerm hcolP w).trans (by
          show P.nextGap (P.gapBefore (P.arc p)) = u.1
          rw [nextGap_gapBefore P, P.arc_arc, hup]))] at this
      rcases hu.1 with e | e
      · obtain ⟨y, hy⟩ := atMate (sideMate hcolP hsep u)
          ((isMiddle_mateGap_iff hj hx _).2 hu) (by
            show C.boundaryMate u.1.1 = q₀
            rw [e])
        exact ⟨y, Relation.EqvGen.trans _ _ _ hy
          (Relation.EqvGen.symm _ _ (sideJoined_sideMate hcolP hsep u))⟩
      · exact atMate u hu e
  · have hband := sideEuler_band (p := pairLow hj (circleSetoid_boundaryMate x))
      (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl ha hx' hcolP
    have hlowcol : col (P.gapBefore (pairLow hj (circleSetoid_boundaryMate x))) = g := by
      rw [show P.gapBefore (pairLow hj (circleSetoid_boundaryMate x)) = low q₀ he₁ from
        Place.ext_val rfl rfl, hout _ hx' (hlow q₀ he₁), hg₁]
    rw [hlowcol] at hband
    rw [hband]
    show T.sideEuler col + _ = 1
    have hone := (isDiscSide_iff.1 htr.isDiscSide).2
    have hE := two_mul_card_segments hcolT hsep
    have hER := two_mul_card_segments hR' hsep
    have hV : T.innerVertices col = (withoutPair hj ha hall).innerVertices colR :=
      Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight hiff)
        (ra := C.vertexSetoid.comap Subtype.val) (rb := C.vertexSetoid.comap Subtype.val)
        fun _ _ => Iff.rfl)
    have hF := card_faces_eq hcolT
    rw [card_cycles_mateBand hj hsep hx hpx ha hall hout hmid hR' hcolP hcolT,
      ← card_faces_eq hR'] at hF
    have hcardT : Nat.card (T.sideGaps col) = Nat.card (P.sideGaps col) := rfl
    rw [hcardT, card_sideGaps_withoutPair hj hsep hx ha hall hout hmid hgap] at hE
    simp only [sideEuler] at hone ⊢
    rw [hV, hF]
    cases g <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_zero] at * <;> omega
  · have hbr : ∀ d, P.IsBranch col d → R.IsBranch colR d := fun d hd =>
      ⟨(hmark d).1 hd.1, hd.2.trans_eq (Nat.card_congr (Equiv.subtypeEquivRight fun u =>
        and_congr (hmark u) Iff.rfl))⟩
    exact htr.branch_unique d d' (hbr d hd) (hbr d' hd')
  · refine htr.no_circle A (fun d hd => ?_) hev
    obtain ⟨hm, hc, e', he', hne', hg'⟩ := hA d hd
    have hR0 : R.count d = 0 := by
      have h : partCount (fun u => ¬ P.IsPairPoint x j u) d + _ = P.count d :=
        partCount_not_pair hj d
      show partCount (fun u => ¬ P.IsPairPoint x j u) d = 0
      omega
    refine ⟨(hmark d).1 hm, hR0, e', he', hne', ?_⟩
    have hm' := (hA e' he').1
    have hgd : C.kind d ≠ .glued := ne_glued_of_lake hm.2.1
    rcases (P.gapSetoid_iff_mateGap (x := ⟨d, 0⟩) (y := ⟨e', 0⟩) hgd
      (ne_glued_of_lake hm'.2.1)).1 hg' with e | e
    · exact absurd (congrArg Sigma.fst e) hne'
    · refine (R.gapSetoid_iff_mateGap (x := ⟨d, 0⟩) (y := ⟨e', 0⟩) hgd
        (ne_glued_of_lake hm'.2.1)).2 (Or.inr ?_)
      have h1 : e' = C.boundaryMate d := congrArg Sigma.fst e
      exact Place.ext_val h1 (by simp [val_mateGap, hR0])

end Band

/-- What deleting a settled pair gives, by induction on the glued darts where it is not joined. -/
theorem exists_removePair_aux (hsep : C.HasSeparateCaps) (hx : C.kind x = .lake) (n : ℕ) :
    ∀ (P : C.Pattern) (s : Point P.count → Bool), P.IsCoorientation s → P.HasDiscBoundary →
      IsSettled P x j x →
      Nat.card {e // circleSetoid C.flip C.glue x e ∧ C.kind e = .glued ∧ ¬ IsSettled P x j e}
        ≤ n →
      P.HasTrivialBoundary ∨ ∃ R : C.Pattern, R.HasDiscBoundary ∧ R.IsPairRemoved P x ∧
        (R.HasTrivialBoundary → P.HasTrivialBoundary) := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro P s hs hb hset hn
  obtain ⟨hj, he₀, hx₀⟩ := id hset
  have hd : s (pairLow hj (Setoid.refl' _ x)) ≠ s (pairHigh hj (Setoid.refl' _ x)) := by
    rw [← hx₀, hs.arc]
    simp
  have hcurve : ∀ e (he : circleSetoid C.flip C.glue x e), IsSettled P x j (C.flip e) →
      P.SameCurve (pairLow hj he) (pairHigh hj he) := fun e he ⟨_, hf, hse⟩ => by
    obtain ⟨a, b⟩ := flipPoint_pair hj he
    have h₁ := P.sameCurve_flipPoint (pairLow hj he)
    have h₂ := P.sameCurve_flipPoint (pairHigh hj he)
    rw [a] at h₁
    rw [b] at h₂
    have h₃ := P.sameCurve_arc (pairLow hj hf)
    rw [hse] at h₃
    exact h₁.trans (h₃.symm.trans h₂.symm)
  have hdef : ∀ e (he : circleSetoid C.flip C.glue x e)
      (hband : P.IsBandable (pairLow hj he) (pairHigh hj he)), IsSettled P x j (C.flip e) →
      (band hband).doubleDefect = 0 := fun e he hband hf => by
    have h := cost_band_le_of_sameCurve hs hband (hcurve e he hf) (sign_pair_ne hj hs hd he)
    have hc : (band hband).crossings = P.crossings := rfl
    have := (band hband).doubleDefect_nonneg
    have := hb.defect
    unfold cost at h
    omega
  rcases glued_settled_or_exists hset hx with ⟨hglued, hfm⟩ | ⟨f, hf, hk, hns, hff⟩
  · by_cases hm : IsSettled P x j (C.boundaryMate x)
    · exact Or.inl (hasTrivialBoundary_of_settled_mate hj hsep hx hb hset hm)
    have ha : P.arc (pairLow hj (circleSetoid_boundaryMate x)) ≠
        pairHigh hj (circleSetoid_boundaryMate x) :=
      fun e => hm ⟨hj, circleSetoid_boundaryMate x, e⟩
    have hband := P.isBandable_of_succ (p := pairLow hj (circleSetoid_boundaryMate x))
      (q := pairHigh hj (circleSetoid_boundaryMate x)) rfl rfl ha
    obtain ⟨h₁, h₂⟩ := isSettled_band hj (circleSetoid_boundaryMate x) hband
    have hall : ∀ e, circleSetoid C.flip C.glue x e → IsSettled (mateBand hj ha) x j e := by
      intro e he
      rcases hk : C.kind e with _ | _ | _
      all_goals first
        | exact h₂ e (hglued e he hk)
        | (rcases eq_or_eq_mate_of_edge hx hk he with rfl | rfl
           exacts [h₂ _ hset, h₁])
        | (exfalso
           have := hj.lt e he
           have := P.count_eq_zero_of_cap e hk
           omega)
    exact Or.inr ⟨withoutPair hj ha hall,
      hasDiscBoundary_withoutPair hj hsep hx hset ha hall hb (hdef _ _ hband hfm),
      isPairRemoved_withoutPair hj hsep hx ha hall,
      hasTrivialBoundary_of_withoutPair hj hsep hx hset ha hall⟩
  have hns' : P.arc (pairLow hj hf) ≠ pairHigh hj hf := fun e => hns ⟨hj, hf, e⟩
  have hband := P.isBandable_of_succ (p := pairLow hj hf) (q := pairHigh hj hf) rfl rfl hns'
  obtain ⟨h₁, h₂⟩ := isSettled_band hj hf hband
  have harc : ∀ z : Point P.count, C.kind z.1 = .lake → (band hband).arc z = P.arc z :=
    fun z hz => band_arc_of_lake hband hk hz
  have hb' : (band hband).HasDiscBoundary := by
    refine ⟨hdef f hf hband hff, hb.exists_lake, fun p q hp hq => ?_⟩
    have key : ∀ u v, P.LakeJoined u v → (band hband).LakeJoined u v := fun u v h => by
      induction h with
      | rel u v h =>
        refine Relation.EqvGen.rel _ _ ⟨h.1, h.2.imp (fun e => ?_) fun e => e⟩
        exact e.trans (harc u h.1).symm
      | refl => exact Setoid.refl' _ _
      | symm _ _ _ ih => exact Setoid.symm' _ ih
      | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    exact key p q (hb.joined p q hp hq)
  have hs' := isCoorientation_band hs hband (sign_pair_ne hj hs hd hf)
  have hlt : Nat.card {e // circleSetoid C.flip C.glue x e ∧ C.kind e = .glued ∧
      ¬ IsSettled (band hband) x j e} < n := by
    refine lt_of_lt_of_le ?_ hn
    refine Set.ncard_lt_ncard ⟨fun e he => ⟨he.1, he.2.1, fun h => he.2.2 (h₂ e h)⟩,
      fun h => (h (a := f) ⟨hf, hk, hns⟩).2.2 h₁⟩ (Set.toFinite _)
  have hcopy : (band hband).IsLakeCopy P := ⟨fun _ _ => rfl, fun z p hp e₁ e₂ => by
    obtain rfl : z = p := Point.ext_val e₁ e₂
    rw [harc z hp]
    exact ⟨rfl, rfl⟩⟩
  rcases ih _ hlt (band hband) s hs' hb' (h₂ x hset) le_rfl with h | ⟨R, hR, hrem, htr⟩
  · exact Or.inl (hcopy.hasTrivialBoundary hsep h)
  refine Or.inr ⟨R, hR, ⟨hrem.count_lake, hrem.count_le, fun a b h0 h1 h2 h3 h4 hb₁ hb₂ => ?_⟩,
    fun h => hcopy.hasTrivialBoundary hsep (htr h)⟩
  have e := harc a h0
  obtain ⟨e₁, e₂⟩ := hrem.arc a b h0 h1 h2 (e ▸ h3) (e ▸ h4) hb₁ hb₂
  exact ⟨e₁.trans (congrArg Sigma.fst e), e₂.trans (congrArg (fun u : Point P.count => u.2.1) e)⟩

/-- **A return between neighbours in a lake of a disc can be deleted.** Either the boundary is
trivial, or a disc has two points fewer on that edge, and a trivial boundary of that disc gives
one of the disc. -/
theorem IsDisc.exists_removePair (hsep : C.HasSeparateCaps) (hP : P.IsDisc) {p q : Point P.count}
    (hd : p.1 = q.1) (hi : q.2.1 = p.2.1 + 1) (hk : C.kind p.1 = .lake) (ha : P.arc p = q) :
    P.HasTrivialBoundary ∨ ∃ Q : C.Pattern, Q.IsDisc ∧ Q.IsPairRemoved P p.1 ∧
      (Q.HasTrivialBoundary → P.HasTrivialBoundary) := by
  have hlt : p.2.1 + 1 < P.count p.1 := by
    have := q.2.2
    have := congrArg P.count hd
    omega
  obtain ⟨j, hj, hjp⟩ := P.exists_isPairFamily hlt
  have hset : IsSettled P p.1 j p.1 := ⟨hj, Setoid.refl' _ _, by
    rw [show pairLow hj (Setoid.refl' _ p.1) = p from Point.ext_val rfl hjp, ha]
    exact Point.ext_val hd.symm (by rw [hi]; exact congrArg (· + 1) hjp.symm)⟩
  obtain ⟨s, hs⟩ := hP.exists_isCoorientation
  rcases exists_removePair_aux hsep hk _ P s hs hP.hasDiscBoundary hset le_rfl with
    h | ⟨R, hR, hrem, htr⟩
  · exact Or.inl h
  obtain ⟨Q, hQ, hcopy, hle⟩ := hR.exists_disc
  exact Or.inr ⟨Q, hQ, hrem.of_isLakeCopy hcopy hle,
    fun h => htr (hcopy.hasTrivialBoundary hsep h)⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
