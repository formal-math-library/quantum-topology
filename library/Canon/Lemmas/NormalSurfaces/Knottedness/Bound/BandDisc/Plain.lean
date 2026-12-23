/-
Band discs as band discs cut along no sides of their own.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims

/-!
# Band discs cut along no sides

A band disc is a cut band disc that keeps every side between two of its curves: then its frontier
and rim are those of the band disc, and its open Euler characteristic is that of the piece cut out.

## Main results

* `PatternedComplex.Pattern.IsBandDisc.isCutBandDisc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- Keeping every side within a set of whole curves, the rim is the old one. -/
theorem isCutRim_iff_isRim (hflip : ∀ p, A (P.flipPoint p) ↔ A p) {p : Point P.count} :
    P.IsCutRim A (fun p => A p ∧ A (P.gluePoint p)) p ↔ P.IsRim A p := by
  constructor
  · rintro ⟨q, hq, hA, hn⟩
    exact ⟨⟨q, hq, hA⟩, _, Setoid.trans' _ hq (circleSetoid_right _ _ q),
      fun h => hn ⟨hA, h⟩⟩
  · rintro ⟨⟨a, ha, hA⟩, b, hb, hn⟩
    refine (isCutRim_congr ha).2 ?_
    by_contra hno
    let S : Point P.count → Prop := fun u => A u ∧ circleSetoid P.flipPoint P.gluePoint a u
    have hf : ∀ u, S u → S (P.flipPoint u) := fun u ⟨hu, e⟩ =>
      ⟨(hflip u).2 hu, Setoid.trans' _ e (circleSetoid_left _ _ u)⟩
    have hg : ∀ u, S u → S (P.gluePoint u) := fun u ⟨hu, e⟩ =>
      ⟨(not_not.1 fun h => hno ⟨u, e, hu, h⟩ : A u ∧ A (P.gluePoint u)).2,
        Setoid.trans' _ e (circleSetoid_right _ _ u)⟩
    exact hn (Eq.mp (show S a = S b from circleSetoid_le (r := Setoid.ker S)
      (fun u => propext ⟨hf u, fun h => P.flipPoint_flipPoint u ▸ hf _ h⟩)
      (fun u => propext ⟨hg u, fun h => P.gluePoint_gluePoint u ▸ hg _ h⟩)
      (Setoid.trans' _ (Setoid.symm' _ ha) hb)) ⟨hA, Setoid.refl' _ a⟩).1

/-- An inner point is a point of the set off the rim. -/
theorem isInner_iff_not_isRim {p : Point P.count} (hp : A p) :
    P.IsInner A p ↔ ¬ P.IsRim A p :=
  ⟨IsInner.not_isRim, (isInner_or_isRim hp).resolve_right⟩

open Classical in
/-- **A band disc is a cut band disc** that keeps all the sides between two of its curves. -/
theorem IsBandDisc.isCutBandDisc (h : P.IsBandDisc s A) :
    P.IsCutBandDisc s A (fun p => A p ∧ A (P.gluePoint p)) := by
  let I : Point P.count → Prop := fun p => A p ∧ A (P.gluePoint p)
  have hside : ∀ p, A p → P.pieceGlue I p = if A (P.gluePoint p) then P.gluePoint p else p :=
    fun p hp => by simp [pieceGlue, I, hp]
  refine ⟨h.arc, h.flip, fun p hp => hp, fun p => ?_, fun p => ?_, ?_,
    fun p q hp hq => ?_, ?_, fun p hp hn => h.strip p ⟨hp, fun e => hn ⟨hp, e⟩⟩,
    fun p q _ hr => h.apart p q ((isCutRim_iff_isRim h.flip).1 hr), ?_⟩
  · rw [h.arc, ← P.arc_gluePoint, h.arc]
  · rw [P.gluePoint_gluePoint]
    exact and_comm
  · obtain ⟨p, hp, hn⟩ := h.exists_frontier
    exact ⟨p, hp, fun e => hn e.2⟩
  · refine (h.connected p q hp hq).mono fun a b hab => ?_
    obtain ⟨ha, hb, e | e | e⟩ := hab
    · exact ⟨ha, Or.inl e⟩
    · exact ⟨ha, Or.inr (Or.inl e)⟩
    · exact ⟨ha, Or.inr (Or.inr (e.trans (by rw [hside a ha, if_pos (e ▸ hb)])))⟩
  · have hinv : Function.Involutive (P.pieceGlue I) := fun p => by
      by_cases hp : I p
      · rw [show P.pieceGlue I p = P.gluePoint p from if_pos hp,
          show P.pieceGlue I (P.gluePoint p) = P.gluePoint (P.gluePoint p) from
            if_pos ⟨hp.2, by rw [P.gluePoint_gluePoint]; exact hp.1⟩, P.gluePoint_gluePoint]
      · rw [show P.pieceGlue I p = p from if_neg hp]
        exact if_neg hp
    have hmem : ∀ p, A (hinv.toPerm (P.pieceGlue I) p) ↔ A p := fun p => by
      show A (P.pieceGlue I p) ↔ A p
      by_cases hp : A p ∧ A (P.gluePoint p)
      · simp [pieceGlue, I, hp.1, hp.2]
      · simp [pieceGlue, I, hp]
    let a : Perm {p // A p} := P.arc.subtypePerm (p := fun x => x ∈ {p | A p}) h.arc
    let b : Perm {p // A p} := P.flipPoint.subtypePerm (p := fun x => x ∈ {p | A p}) h.flip
    let g : Perm {p // A p} :=
      (hinv.toPerm (P.pieceGlue I)).subtypePerm (p := fun x => x ∈ {p | A p}) hmem
    have e₁ : circleSetoid b g = (circleSetoid P.flipPoint (P.pieceGlue I)).comap Subtype.val :=
      FlagMove.circleSetoid_subtypePerm _ hmem
    have e₂ : circleSetoid a g = (circleSetoid P.arc (P.pieceGlue I)).comap Subtype.val :=
      FlagMove.circleSetoid_subtypePerm _ hmem
    have e₃ : circleSetoid a b = (circleSetoid P.arc P.flipPoint).comap Subtype.val :=
      FlagMove.circleSetoid_subtypePerm _ _
    rw [← h.openEuler_eq, openEuler_eq_eulerChar h.arc h.flip a b g (fun p => rfl) (fun p => rfl)
      fun p => hside p.1 p.2]
    simp only [pieceEuler, numCircles, e₁, e₂, e₃]
  · refine le_of_eq_of_le ?_ h.crossings_le
    refine congrArg₂ (fun a b => a + b / 2) ?_ ?_
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_right fun hp =>
        and_congr_right fun hk => ⟨fun e => (isCutRim_iff_isRim h.flip).1 e.2, fun e =>
          ⟨⟨hp, by rwa [P.gluePoint_eq_self (by rw [hk]; decide)]⟩,
            (isCutRim_iff_isRim h.flip).2 e⟩⟩)
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_right fun hp =>
        and_congr_right fun _ => and_congr_right fun _ => by
          rw [isInner_iff_not_isRim hp, isCutRim_iff_isRim h.flip])

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
