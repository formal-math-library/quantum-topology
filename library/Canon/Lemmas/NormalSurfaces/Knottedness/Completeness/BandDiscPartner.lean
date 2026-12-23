/-
The chain of a set round a point between two of its boundary sides.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.BandLemma
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.KComponent
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainEnd
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.BandDiscSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleBandDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeArcs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Piece
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerRim

/-!
# Sets of whole curves round a point

Whole curves have evenly many lake points on the rim, two sheets at one gap stay at one gap along
the curves, and round a point the part of a set between two of its boundary sides is a chain.

## Main definitions

* `Pattern.IsRoundStep`: one step round a point inside a set.

## Main results

* `Pattern.exists_partner`: the other end of the chain.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- Whole curves have evenly many lake points on the rim. -/
theorem even_card_rim_lake {S : Point P.count → Prop} (harc : ∀ p, S (P.arc p) ↔ S p) :
    Even (Nat.card {p // S p ∧ C.kind p.1 = .lake ∧ P.IsRim S p}) := by
  classical
  have hfix : ∀ {p : Point P.count}, C.kind p.1 = .lake → P.gluePoint p = p := fun hp =>
    P.gluePoint_eq_self (by rw [hp]; decide)
  let π := chainEnd P.flipPoint P.gluePoint P.flipPoint_flipPoint P.flipPoint_ne
    P.gluePoint_gluePoint
  let Tot : Finset (Point P.count) := Finset.univ.filter fun p => S p ∧ C.kind p.1 = .lake
  have htot : 2 ∣ Tot.card := (Equiv.Perm.even_card_of_involutive (fun x _ => P.arc_arc x)
    (fun x _ => P.arc_ne x) fun x hx => by simpa [Tot, harc, P.kind_arc] using hx).two_dvd
  have hin : 2 ∣ (Tot.filter fun p => ¬ P.IsRim S p).card := by
    refine (Equiv.Perm.even_card_of_involutive (f := π) (fun x _ => chainEnd_chainEnd _ _ _ x)
      (fun x hx => ?_) fun x hx => ?_).two_dvd <;>
      simp only [Tot, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rotate_left
    · simp only [Tot, Finset.mem_filter, Finset.mem_univ, true_and]
      have hc : circleSetoid P.flipPoint P.gluePoint x (π x) :=
        circleSetoid_chainEnd _ _ _ (hfix hx.1.2)
      refine ⟨⟨(isInner_or_isRim hx.1.1).resolve_right hx.2 _ hc, ?_⟩,
        fun e => hx.2 ((isRim_congr hc).2 e)⟩
      have hg : P.gluePoint (π x) = π x := apply_chainEnd _ _ _ (hfix hx.1.2)
      cases hk : C.kind (π x).1 with
      | lake => rfl
      | glued =>
        exact absurd (by rw [← P.fst_gluePoint, hg]) ((C.glue_ne_iff (π x).1).2 hk)
      | cap => exact absurd (π x).2.2 (by simp [P.count_eq_zero_of_cap _ hk])
    · exact chainEnd_ne _ _ _ (hfix hx.1.2)
  have hadd := Finset.card_filter_add_card_filter_not (s := Tot) fun p => P.IsRim S p
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, even_iff_two_dvd,
    show (Finset.univ.filter fun p => S p ∧ C.kind p.1 = .lake ∧ P.IsRim S p) =
      Tot.filter (fun p => P.IsRim S p) by ext; simp [Tot, and_assoc]]
  omega

/-- Two sheets at one gap are seen at one gap all along the curves. -/
theorem facing_sameCurve (hs : P.IsCoorientation s) (harc : ∀ p, A (P.arc p) ↔ A p)
    (hflip : ∀ p, A (P.flipPoint p) ↔ A p) {w f : Point P.count}
    (hpar : ∀ u, P.SameCurve f u → P.IsParallelGap (P.upperGap s u)) (hw : P.SameCurve f w)
    (hb : ∃ b, A b ∧ b ≠ w ∧ P.upperGap s b = P.upperGap s w) :
    ∃ b, A b ∧ b ≠ f ∧ P.upperGap s b = P.upperGap s f := by
  let T : Point P.count → Prop := fun u =>
    P.SameCurve f u ∧ ∃ b, A b ∧ b ≠ u ∧ P.upperGap s b = P.upperGap s u
  have ha : ∀ u, T u → T (P.arc u) := by
    rintro u ⟨hu, b, hbA, hne, e⟩
    refine ⟨hu.trans (P.sameCurve_arc u), P.arc b, (harc b).2 hbA,
      fun e' => hne (P.arc.injective e'), ?_⟩
    rw [upperGap_arc hs (e ▸ (hpar u hu).isStrip), upperGap_arc hs (hpar u hu).isStrip, e]
  have hf : ∀ u, T u → T (P.flipPoint u) := by
    rintro u ⟨hu, b, hbA, hne, e⟩
    refine ⟨hu.trans (P.sameCurve_flipPoint u), P.flipPoint b, (hflip b).2 hbA,
      fun e' => hne (P.flipPoint.injective e'), ?_⟩
    rw [upperGap_flipPoint hs, upperGap_flipPoint hs, e]
  exact ((Iff.of_eq (circleSetoid_le (r := Setoid.ker T)
    (fun u => propext ⟨ha u, fun h => P.arc_arc u ▸ ha _ h⟩)
    (fun u => propext ⟨hf u, fun h => P.flipPoint_flipPoint u ▸ hf _ h⟩) hw)).2
    ⟨hw, hb⟩).2

/-- One step round a point inside a set. -/
def IsRoundStep (P : C.Pattern) (S : Point P.count → Prop) (a b : Point P.count) : Prop :=
  S a ∧ S b ∧ (b = P.flipPoint a ∨ b = P.gluePoint a)

/-- Steps round a point inside a set are round one point. -/
theorem circleSetoid_of_roundStep {S : Point P.count → Prop} {a b : Point P.count}
    (hab : Relation.EqvGen (IsRoundStep P S) a b) :
    circleSetoid P.flipPoint P.gluePoint a b := by
  induction hab with
  | rel a b e =>
    rcases e.2.2 with rfl | rfl
    exacts [circleSetoid_left _ _ a, circleSetoid_right _ _ a]
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Round an inner point all steps are inside. -/
theorem roundStep_of_isInner {x y : Point P.count} (hx : P.IsInner A x)
    (hxy : circleSetoid P.flipPoint P.gluePoint x y) :
    Relation.EqvGen (IsRoundStep P A) x y := by
  let R : Setoid (Point P.count) := Relation.EqvGen.setoid (IsRoundStep P A)
  let T : Point P.count → Prop := fun u => circleSetoid P.flipPoint P.gluePoint x u ∧ R x u
  have hf : ∀ u, T u → T (P.flipPoint u) := fun u hu =>
    have hu' := Setoid.trans' _ hu.1 (circleSetoid_left _ _ u)
    ⟨hu', R.trans' hu.2 (.rel _ _ ⟨hx _ hu.1, hx _ hu', .inl rfl⟩)⟩
  have hg : ∀ u, T u → T (P.gluePoint u) := fun u hu =>
    have hu' := Setoid.trans' _ hu.1 (circleSetoid_right _ _ u)
    ⟨hu', R.trans' hu.2 (.rel _ _ ⟨hx _ hu.1, hx _ hu', .inr rfl⟩)⟩
  exact ((Iff.of_eq (circleSetoid_le (r := Setoid.ker T)
    (fun u => propext ⟨hf u, fun h => P.flipPoint_flipPoint u ▸ hf _ h⟩)
    (fun u => propext ⟨hg u, fun h => P.gluePoint_gluePoint u ▸ hg _ h⟩) hxy)).1
    ⟨Setoid.refl' _ x, R.refl' x⟩).2

/-- **Round a point the part of a set between two of its boundary sides is a chain.** -/
theorem exists_partner {S : Point P.count → Prop} (hflip : ∀ p, S (P.flipPoint p) ↔ S p)
    {q : Point P.count} (hq : S q) (hqb : ¬ S (P.gluePoint q) ∨ P.gluePoint q = q) :
    ∃ q', S q' ∧ (¬ S (P.gluePoint q') ∨ P.gluePoint q' = q') ∧ q' ≠ q ∧
      Relation.EqvGen (IsRoundStep P S) q q' ∧
      ∀ u, Relation.EqvGen (IsRoundStep P S) q u →
        (¬ S (P.gluePoint u) ∨ P.gluePoint u = u) → u = q ∨ u = q' := by
  classical
  let σ : Point P.count → Point P.count := fun p =>
    if S p ∧ S (P.gluePoint p) then P.gluePoint p else p
  have hσσ : Function.Involutive σ := fun p => by
    by_cases hp : S p ∧ S (P.gluePoint p)
    · simp [σ, hp.1, hp.2, P.gluePoint_gluePoint]
    · simp [σ, hp]
  have hσ' : ∀ p, hσσ.toPerm σ (hσσ.toPerm σ p) = p := hσσ
  have hfix : ∀ u, (¬ S (P.gluePoint u) ∨ P.gluePoint u = u) → hσσ.toPerm σ u = u := fun u hu => by
    show σ u = u
    rcases hu with hu | hu <;> simp [σ, hu]
  let R : Setoid (Point P.count) := Relation.EqvGen.setoid (IsRoundStep P S)
  let T : Point P.count → Prop := fun u => S u ∧ R q u
  have hf : ∀ u, T u → T (P.flipPoint u) := fun u hu =>
    ⟨(hflip u).2 hu.1, R.trans' hu.2 (.rel _ _ ⟨hu.1, (hflip u).2 hu.1, .inl rfl⟩)⟩
  have hg : ∀ u, T u → T (hσσ.toPerm σ u) := fun u hu => by
    show T (σ u)
    by_cases hug : S (P.gluePoint u)
    · rw [show σ u = P.gluePoint u from if_pos ⟨hu.1, hug⟩]
      exact ⟨hug, R.trans' hu.2 (.rel _ _ ⟨hu.1, hug, .inr rfl⟩)⟩
    · rwa [show σ u = u from if_neg fun e => hug e.2]
  obtain ⟨hSq', hqq'⟩ : T (chainEnd P.flipPoint (hσσ.toPerm σ) P.flipPoint_flipPoint P.flipPoint_ne
      hσ' q) :=
    (Iff.of_eq (circleSetoid_le (r := Setoid.ker T)
      (fun u => propext ⟨hf u, fun h => P.flipPoint_flipPoint u ▸ hf _ h⟩)
      (fun u => propext ⟨hg u, fun h => hσ' u ▸ hg _ h⟩)
      (circleSetoid_chainEnd _ _ _ (hfix q hqb)))).1 ⟨hq, R.refl' q⟩
  refine ⟨_, hSq', ?_, chainEnd_ne _ _ _ (hfix q hqb), hqq', fun u hu hub =>
    eq_or_eq_chainEnd P.flipPoint_flipPoint P.flipPoint_ne hσ' (hfix q hqb) (hfix u hub) ?_⟩
  · refine or_iff_not_imp_left.2 fun hg' => ?_
    exact (show σ _ = _ from if_pos ⟨hSq', not_not.1 hg'⟩).symm.trans
      (apply_chainEnd P.flipPoint_flipPoint P.flipPoint_ne hσ' (hfix q hqb))
  · suffices ∀ {a b}, Relation.EqvGen (IsRoundStep P S) a b →
        circleSetoid P.flipPoint (hσσ.toPerm σ) a b from this hu
    intro a b hab
    induction hab with
    | rel a b e =>
      rcases e.2.2 with rfl | rfl
      · exact circleSetoid_left _ _ a
      · have h := circleSetoid_right P.flipPoint (hσσ.toPerm σ) a
        rwa [show hσσ.toPerm σ a = P.gluePoint a from if_pos ⟨e.1, e.2.1⟩] at h
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
