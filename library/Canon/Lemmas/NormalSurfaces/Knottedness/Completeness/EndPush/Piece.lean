/-
The piece of a set of whole curves, for end balls.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Piece
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims

/-!
# The piece of a set of whole curves

A set of whole curves, glued along its inner sides, is a surface with boundary. So its open Euler
characteristic is at most one when it is connected and has a frontier, and when it is one the
boundary is a single circle: no boundary circle runs in lake sides alone.

## Main results

* `PatternedComplex.Pattern.four_mul_openEuler`: the open Euler characteristic without sides.
* `PatternedComplex.Pattern.openEuler_le_one`: a connected piece with a frontier.
* `PatternedComplex.Pattern.not_closedBoundary`, `boundary_subset_of_closed`: an open disc has one
  boundary circle.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {P : C.Pattern} {A : Point P.count → Prop}

/-- Piece steps join flags of the piece. -/
private theorem flagSetoid_of_pieceStep [DecidablePred A] {a b g : Perm {p // A p}}
    (ha : ∀ p, (a p).1 = P.arc p.1) (hb : ∀ p, (b p).1 = P.flipPoint p.1)
    (hg : ∀ p, (g p).1 = if A (P.gluePoint p.1) then P.gluePoint p.1 else p.1)
    {p q : Point P.count} (h : Relation.EqvGen (P.IsPieceStep A) p q) :
    ∀ u v : {p // A p}, u.1 = p → v.1 = q → flagSetoid a b g u v := by
  suffices key : (A p ↔ A q) ∧ ∀ u v : {p // A p}, u.1 = p → v.1 = q → flagSetoid a b g u v from
    key.2
  induction h with
  | rel p q h =>
    obtain ⟨hp, hq, e⟩ := h
    refine ⟨iff_of_true hp hq, fun u v hu hv => ?_⟩
    subst hu
    rcases e with rfl | rfl | rfl
    · rw [Subtype.ext (hv.trans (ha u).symm) (a2 := a u)]
      exact flagSetoid_apply₀ a b g u
    · rw [Subtype.ext (hv.trans (hb u).symm) (a2 := b u)]
      exact flagSetoid_apply₁ a b g u
    · rw [Subtype.ext (hv.trans ((hg u).trans (if_pos hq)).symm) (a2 := g u)]
      exact flagSetoid_apply₂ a b g u
  | refl p =>
    refine ⟨Iff.rfl, fun u v hu hv => ?_⟩
    rw [Subtype.ext (hu.trans hv.symm)]
  | symm p q _ ih => exact ⟨ih.1.symm, fun u v hu hv => Setoid.symm' _ (ih.2 v u hv hu)⟩
  | trans p q r _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun u v hu hv => ?_⟩
    have hq : A q := ih.1.1 (hu ▸ u.2)
    exact Setoid.trans' _ (ih.2 u ⟨q, hq⟩ hu rfl) (ih'.2 ⟨q, hq⟩ v rfl hv)

variable (harc : ∀ p, A (P.arc p) ↔ A p) (hflip : ∀ p, A (P.flipPoint p) ↔ A p)
include harc

/-- **An inner side is seen four times**: so four times the open Euler characteristic is given by
the inner points, the curves and the glued points whose partners are in the set. -/
theorem four_mul_openEuler :
    4 * P.openEuler A +
        (Nat.card {p // A p ∧ C.kind p.1 = .glued ∧ A (P.gluePoint p)} : ℤ) =
      4 * (Nat.card (Quotient ((circleSetoid P.flipPoint P.gluePoint).comap
        (Subtype.val : {p // A p ∧ P.IsInner A p ∧
          ∀ q, circleSetoid P.flipPoint P.gluePoint p q → C.kind q.1 = .glued} → _))) : ℤ) +
      4 * Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
        (Subtype.val : {p // A p} → _))) := by
  let T : Set (Point P.count) := {p | A p ∧ C.kind p.1 = .glued ∧ A (P.gluePoint p)}
  have ha : ∀ p, P.arc p ∈ T ↔ p ∈ T := fun p => by
    simp only [T, Set.mem_ofPred_eq, harc, P.kind_arc, ← P.arc_gluePoint]
  have hg : ∀ p, P.gluePoint p ∈ T ↔ p ∈ T := fun p => by
    simp only [T, Set.mem_ofPred_eq, fst_gluePoint, C.kind_glue, P.gluePoint_gluePoint]
    tauto
  have hS : IsFlagSurface (P.arc.subtypePerm ha) (P.arc.subtypePerm ha)
      (P.gluePoint.subtypePerm hg) :=
    { invol₀ := fun p => Subtype.ext (P.arc_arc _)
      invol₁ := fun p => Subtype.ext (P.arc_arc _)
      invol₂ := fun p => Subtype.ext (P.gluePoint_gluePoint _)
      ne₀ := fun p e => P.arc_ne p.1 (congrArg Subtype.val e)
      ne₁ := fun p e => P.arc_ne p.1 (congrArg Subtype.val e)
      ne₂ := fun p e => (C.glue_ne_iff p.1.1).2 p.2.2.1 (by
        rw [← P.fst_gluePoint]
        exact congrArg (fun q => q.1.1) e)
      comm := fun p => Subtype.ext (P.arc_gluePoint _)
      ne₀₂ := fun p e => P.isBorderedSurface.ne₀₂ p.1 (congrArg Subtype.val e) }
  have h := hS.card_eq_four_mul
  rw [numCircles, FlagMove.circleSetoid_subtypePerm ha hg] at h
  change Nat.card {p // A p ∧ C.kind p.1 = .glued ∧ A (P.gluePoint p)} =
    4 * Nat.card (Quotient ((circleSetoid P.arc P.gluePoint).comap
      (Subtype.val : {p // A p ∧ C.kind p.1 = .glued ∧ A (P.gluePoint p)} → _))) at h
  rw [h, openEuler]
  push_cast
  ring

include hflip

/-- The curves glued along the sides between two of them are a surface with boundary. -/
private theorem exists_piece [DecidablePred A] :
    ∃ a b g : Perm {p // A p},
      ((∀ p, (a p).1 = P.arc p.1) ∧ (∀ p, (b p).1 = P.flipPoint p.1) ∧
        ∀ p, (g p).1 = if A (P.gluePoint p.1) then P.gluePoint p.1 else p.1) ∧
      IsBorderedSurface a b g := by
  classical
  let G : Point P.count → Point P.count := P.pieceGlue fun p => A p ∧ A (P.gluePoint p)
  have hG : Function.Involutive G := fun p => by
    by_cases hp : A p ∧ A (P.gluePoint p)
    · simp [G, pieceGlue, hp.1, hp.2, P.gluePoint_gluePoint]
    · simp [G, pieceGlue, hp]
  have hmem : ∀ p, A (G p) ↔ A p := fun p => by
    by_cases hp : A p ∧ A (P.gluePoint p)
    · simp [G, pieceGlue, hp.1, hp.2]
    · simp [G, pieceGlue, hp]
  have hside : ∀ p, A (P.arc p) ∧ A (P.gluePoint (P.arc p)) ↔ A p ∧ A (P.gluePoint p) := fun p => by
    rw [harc, ← P.arc_gluePoint, harc]
  have hb : IsBorderedSurface P.arc P.flipPoint hG.toPerm :=
    { P.isBorderedSurface with
      invol₂ := hG
      comm := fun p => by
        show P.arc (G p) = G (P.arc p)
        by_cases hp : A p ∧ A (P.gluePoint p)
        · simp [G, pieceGlue, hp.1, hp.2, (hside p).2 hp, P.arc_gluePoint]
        · simp [G, pieceGlue, hp, mt (hside p).1 hp]
      ne₀₂ := fun p => by
        show P.arc p ≠ G p
        by_cases hp : A p ∧ A (P.gluePoint p)
        · simp only [G, pieceGlue, if_pos hp]
          exact P.isBorderedSurface.ne₀₂ p
        · simp only [G, pieceGlue, if_neg hp]
          exact P.arc_ne p }
  refine ⟨_, _, _, ⟨fun p => rfl, fun p => rfl, fun p => ?_⟩,
    hb.subtypePerm (K := {p | A p}) harc hflip hmem⟩
  show G p.1 = _
  by_cases h : A (P.gluePoint p.1) <;> simp [G, pieceGlue, p.2, h]

/-- **A connected piece with a frontier has open Euler characteristic at most one.** -/
theorem openEuler_le_one (hconn : ∀ p q, A p → A q → Relation.EqvGen (P.IsPieceStep A) p q)
    (hfr : ∃ p, P.IsFrontier A p) : P.openEuler A ≤ 1 := by
  classical
  obtain ⟨a, b, g, ⟨ha, hb, hg⟩, hS⟩ := exists_piece harc hflip
  obtain ⟨f, hf⟩ := hfr
  rw [openEuler_eq_eulerChar harc hflip a b g ha hb hg]
  refine hS.eulerChar_le_one (fun u v => ?_)
    (φ₀ := ⟨f, hf.1⟩) (Subtype.ext ((hg _).trans (if_neg hf.2)))
  exact flagSetoid_of_pieceStep ha hb hg (hconn u.1 v.1 u.2 v.2) u v rfl rfl

/-- **An open disc has one boundary circle**, so there is no closed run of lake sides in its
boundary. -/
theorem not_closedBoundary (hconn : ∀ p q, A p → A q → Relation.EqvGen (P.IsPieceStep A) p q)
    (hfr : ∃ p, P.IsFrontier A p) (hone : P.openEuler A = 1) {S : Point P.count → Prop}
    (hS : ∀ p, S p → A p ∧ C.kind p.1 = .lake) (hSarc : ∀ p, S p → S (P.arc p))
    (hclosed : ∀ p q, S p → circleSetoid P.flipPoint P.gluePoint p q →
      ¬ P.IsFrontier A q ∧ (C.kind q.1 = .lake → S q)) : ∀ p, ¬ S p := by
  classical
  intro p hp
  obtain ⟨a, b, g, ⟨ha, hb, hg⟩, hB⟩ := exists_piece harc hflip
  obtain ⟨f, hf⟩ := hfr
  have hconn' : FlagSurface.IsConnected a b g := fun u v =>
    flagSetoid_of_pieceStep ha hb hg (hconn u.1 v.1 u.2 v.2) u v rfl rfl
  have hχ : FlagSurface.eulerChar a b g = 1 := by
    rw [← hone, openEuler_eq_eulerChar harc hflip a b g ha hb hg]
    rfl
  have hg' : ∀ u : {p // A p}, circleSetoid P.flipPoint P.gluePoint u.1 (g u).1 := fun u => by
    rw [hg]
    split_ifs
    · exact circleSetoid_right _ _ _
    · exact Setoid.refl' _ _
  have hfix : ∀ u v : {p // A p}, g v = v → circleSetoid b g u v → S u.1 → S v.1 := by
    intro u v hv huv hu
    have hc : circleSetoid P.flipPoint P.gluePoint u.1 v.1 :=
      circleSetoid_le (r := (circleSetoid P.flipPoint P.gluePoint).comap Subtype.val)
        (fun x => by
          rw [Setoid.comap_rel, hb]
          exact circleSetoid_left _ _ _) hg' huv
    obtain ⟨hnf, hlake⟩ := hclosed _ _ hu hc
    refine hlake ?_
    have hA : A (P.gluePoint v.1) := not_not.1 fun h => hnf ⟨v.2, h⟩
    have he : P.gluePoint v.1 = v.1 := by
      have := congrArg Subtype.val hv
      rwa [hg, if_pos hA] at this
    cases hk : C.kind v.1.1 with
    | lake => rfl
    | cap => exact absurd v.1.2.2 (by simp [P.count_eq_zero_of_cap _ hk])
    | glued =>
      exact absurd (by rw [← P.fst_gluePoint, he]) ((C.glue_ne_iff v.1.1).2 hk)
  have key : ∀ u v, boundarySetoid a b g u v → (S u.1 ↔ S v.1) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl | hc⟩ := huv
      · exact ⟨fun h => (ha u).symm ▸ hSarc _ h, fun h => by
          simpa [ha, P.arc_arc] using hSarc _ h⟩
      · exact ⟨hfix u v hv hc, hfix v u hu (Setoid.symm' _ hc)⟩
    | refl u => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hpfix : g ⟨p, (hS p hp).1⟩ = ⟨p, (hS p hp).1⟩ := Subtype.ext <| by
    rw [hg, P.gluePoint_eq_self (by rw [(hS p hp).2]; decide)]
    simp
  have hSf : S f := (key _ ⟨f, hf.1⟩ (hB.boundarySetoid_of_eulerChar_eq_one hconn' hχ hpfix
    (Subtype.ext ((hg _).trans (if_neg hf.2))))).1 hp
  have := hf.kind_eq
  rw [(hS f hSf).2] at this
  cases this

omit harc hflip in
/-- Steps round a point within the piece join flags of the piece. -/
private theorem circleSetoid_of_pointStep [DecidablePred A] {b g : Perm {p // A p}}
    (hb : ∀ p, (b p).1 = P.flipPoint p.1)
    (hg : ∀ p, (g p).1 = if A (P.gluePoint p.1) then P.gluePoint p.1 else p.1) {p q : Point P.count}
    (h : Relation.EqvGen
      (fun x y => A x ∧ A y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x)) p q) :
    (A p ↔ A q) ∧ ∀ u v : {p // A p}, u.1 = p → v.1 = q → circleSetoid b g u v := by
  induction h with
  | rel p q h =>
    obtain ⟨hp, hq, e⟩ := h
    refine ⟨iff_of_true hp hq, fun u v hu hv => ?_⟩
    subst hu
    rcases e with rfl | rfl
    · rw [Subtype.ext (hv.trans (hb u).symm) (a2 := b u)]
      exact circleSetoid_left b g u
    · rw [Subtype.ext (hv.trans ((hg u).trans (if_pos hq)).symm) (a2 := g u)]
      exact circleSetoid_right b g u
  | refl p =>
    refine ⟨Iff.rfl, fun u v hu hv => ?_⟩
    rw [Subtype.ext (hu.trans hv.symm)]
  | symm p q _ ih => exact ⟨ih.1.symm, fun u v hu hv => Setoid.symm' _ (ih.2 v u hv hu)⟩
  | trans p q r _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun u v hu hv => ?_⟩
    exact Setoid.trans' _ (ih.2 u ⟨q, ih.1.1 (hu ▸ u.2)⟩ hu rfl) (ih'.2 ⟨q, _⟩ v rfl hv)

/-- **Boundary flags closed along the sides and round the points are all of them**, as an open
disc has one boundary circle. -/
theorem boundary_subset_of_closed
    (hconn : ∀ p q, A p → A q → Relation.EqvGen (P.IsPieceStep A) p q)
    (hone : P.openEuler A = 1) {S : Point P.count → Prop}
    (hS : ∀ p, S p → A p ∧ (¬ A (P.gluePoint p) ∨ P.gluePoint p = p))
    (hSarc : ∀ p, S p → S (P.arc p))
    (hSpoint : ∀ p, S p → ∃ q, S q ∧ q ≠ p ∧ Relation.EqvGen
      (fun x y => A x ∧ A y ∧ (y = P.flipPoint x ∨ y = P.gluePoint x)) p q)
    {p q : Point P.count} (hp : S p) (hq : A q)
    (hq' : ¬ A (P.gluePoint q) ∨ P.gluePoint q = q) : S q := by
  classical
  obtain ⟨a, b, g, ⟨ha, hb, hg⟩, hB⟩ := exists_piece harc hflip
  have hconn' : FlagSurface.IsConnected a b g := fun u v =>
    flagSetoid_of_pieceStep ha hb hg (hconn u.1 v.1 u.2 v.2) u v rfl rfl
  have hχ : FlagSurface.eulerChar a b g = 1 := by
    rw [← hone, openEuler_eq_eulerChar harc hflip a b g ha hb hg]
    rfl
  have hfix : ∀ u : {p // A p}, ¬ A (P.gluePoint u.1) ∨ P.gluePoint u.1 = u.1 → g u = u := by
    intro u hu
    refine Subtype.ext ((hg u).trans ?_)
    split_ifs with h
    · exact hu.resolve_left fun e => e h
    · rfl
  have hclass : ∀ u v : {p // A p}, g v = v → circleSetoid b g u v → S u.1 → S v.1 := by
    intro u v hv huv hu
    obtain ⟨r, hr, hne, hur⟩ := hSpoint _ hu
    let w : {p // A p} := ⟨r, (hS r hr).1⟩
    have hcw : circleSetoid b g u w := (circleSetoid_of_pointStep hb hg hur).2 u w rfl rfl
    rcases eq_or_eq_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ (hfix u (hS _ hu).2) hv huv with rfl | e
    · exact hu
    · have e' := (eq_or_eq_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ (hfix u (hS _ hu).2)
        (hfix w (hS r hr).2) hcw).resolve_left fun e' => hne (congrArg Subtype.val e')
      rw [e, ← e']
      exact hr
  have key : ∀ u v, boundarySetoid a b g u v → (S u.1 ↔ S v.1) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl | hc⟩ := huv
      · exact ⟨fun h => (ha u).symm ▸ hSarc _ h, fun h => by
          simpa [ha, P.arc_arc] using hSarc _ h⟩
      · exact ⟨hclass u v hv hc, hclass v u hu (Setoid.symm' _ hc)⟩
    | refl u => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key ⟨p, (hS p hp).1⟩ ⟨q, hq⟩ (hB.boundarySetoid_of_eulerChar_eq_one hconn' hχ
    (hfix ⟨p, _⟩ (hS p hp).2) (hfix ⟨q, hq⟩ hq'))).1 hp

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
