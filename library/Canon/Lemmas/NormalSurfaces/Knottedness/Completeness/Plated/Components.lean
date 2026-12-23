/-
The components of a pattern pushed into a part and the circles of the cell.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.RefinedCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.RefinedFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Components
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern

/-!
# Components and circles

A point in the lakes of a pushed pattern separates gaps that stand for the two faces at a point of
the cell, and that point is one of a single arc. Points in lakes that stand for one arc are joined
in the surface, as the fall below a gap is followed through the refined faces. In an exact pattern
a component with boundary is a disc and has one boundary circle, so it stands for one circle.

## Main definitions

* `PatternedComplex.Pattern.joinedSetoid`: the components of a surface.
* `PatternedComplex.IsRefinement.StandsFor`: a point standing for a point of the cell.

## Main results

* `PatternedComplex.IsRefinement.IsPushed.joined_of_standsFor`,
  `PatternedComplex.IsRefinement.IsPushed.circle_of_joined`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagSurface

namespace Pattern

variable {C : PatternedComplex} (P : C.Pattern)

/-- The components of the surface. -/
def joinedSetoid : Setoid (Point P.count) :=
  Relation.EqvGen.setoid fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x

/-- An arc is in one component. -/
theorem joined_arc (p : Point P.count) : P.joinedSetoid p (P.arc p) :=
  Relation.EqvGen.rel _ _ (.inl rfl)

/-- A point from both sides is in one component. -/
theorem joined_flipPoint (p : Point P.count) : P.joinedSetoid p (P.flipPoint p) :=
  Relation.EqvGen.rel _ _ (.inr (.inl rfl))

/-- A point from both glued regions is in one component. -/
theorem joined_gluePoint (p : Point P.count) : P.joinedSetoid p (P.gluePoint p) :=
  Relation.EqvGen.rel _ _ (.inr (.inr rfl))

/-- The copies of a point in the boundary are in one component. -/
theorem joined_matePoint {p : Point P.count} (h : C.kind p.1 ≠ .glued) :
    P.joinedSetoid p (P.matePoint p) :=
  (circleSetoid_le P.joined_flipPoint P.joined_gluePoint)
    ((P.circleSetoid_iff_matePoint h (by rw [fst_matePoint]; exact kind_boundaryMate_ne h)).2
      (.inr rfl))

/-- **A value kept along the boundary of an exact surface is one on a component**: a component
with boundary is a disc with one boundary circle. -/
theorem IsExact.eq_of_joined {P : C.Pattern} (hP : P.IsExact) {β : Type*}
    {f : Point P.count → β} (harc : ∀ p, C.kind p.1 = .lake → f (P.arc p) = f p)
    (hmate : ∀ p, C.kind p.1 = .lake → f (P.matePoint p) = f p) {p q : Point P.count}
    (hp : C.kind p.1 = .lake) (hq : C.kind q.1 = .lake) (h : P.joinedSetoid p q) : f p = f q := by
  have hh : P.IsPartition (P.joinedSetoid p) := P.isPartition_component p
  set R := Pattern.part hh
  obtain ⟨p', hp'⟩ := exists_oldPoint (P.joinedSetoid p) (Setoid.refl' _ p)
  obtain ⟨q', hq'⟩ := exists_oldPoint (P.joinedSetoid p) h
  have hk : ∀ {x : Point R.count}, C.kind (oldPoint (P.joinedSetoid p) x).1 = C.kind x.1 :=
    fun {x} => rfl
  have hpk : C.kind p'.1 = .lake :=
    (congrArg (fun z : Point P.count => C.kind z.1) hp').trans hp
  have hqk : C.kind q'.1 = .lake :=
    (congrArg (fun z : Point P.count => C.kind z.1) hq').trans hq
  have hc : R.IsConnected := P.isConnected_component p
  obtain ⟨-, hone, -⟩ := (hP.part hh).isDisc hc ⟨p', hpk⟩
  have hconn : FlagSurface.IsConnected R.arc R.flipPoint R.gluePoint := fun x y => by
    induction hc x y with
    | rel a b hab =>
      rcases hab with rfl | rfl | rfl
      · exact flagSetoid_apply₀ _ _ _ a
      · exact flagSetoid_apply₁ _ _ _ a
      · exact flagSetoid_apply₂ _ _ _ a
    | refl a => exact Setoid.refl' _ a
    | symm a b _ ih => exact Setoid.symm' _ ih
    | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hb := R.isBorderedSurface.boundarySetoid_of_eulerChar_eq_one hconn hone
    (R.gluePoint_eq_self (p := p') (by rw [hpk]; exact nofun))
    (R.gluePoint_eq_self (p := q') (by rw [hqk]; exact nofun))
  rw [← hp', ← hq']
  have hlake : ∀ {x : Point R.count}, R.gluePoint x = x → C.kind x.1 = .lake := fun {x} hx => by
    have hne : C.kind x.1 ≠ .glued := fun e => by
      refine (C.glue_ne_iff x.1).2 e ?_
      conv_rhs => rw [← hx, fst_gluePoint]
    cases hkx : C.kind x.1 with
    | glued => exact absurd hkx hne
    | lake => rfl
    | cap => exact absurd x.2.2 (by simp [R.count_eq_zero_of_cap _ hkx])
  refine (?_ : Knottedness.boundarySetoid R.arc R.flipPoint R.gluePoint ≤
    Setoid.ker fun x => f (oldPoint (P.joinedSetoid p) x)) hb
  refine Setoid.eqvGen_le fun x y ⟨hx, hy, hxy⟩ => ?_
  have hxk := hlake hx
  have hyk := hlake hy
  rcases hxy with rfl | hcirc
  · exact ((congrArg f (oldPoint_partArc hh x)).trans (harc _ (hk.trans hxk))).symm
  · have hold : circleSetoid P.flipPoint P.gluePoint (oldPoint (P.joinedSetoid p) x)
        (oldPoint (P.joinedSetoid p) y) :=
      (circleSetoid_le (r := Setoid.comap (oldPoint (P.joinedSetoid p))
        (circleSetoid P.flipPoint P.gluePoint))
        (fun z => by
          show circleSetoid _ _ _ (oldPoint _ ((Pattern.part hh).flipPoint z))
          exact (oldPoint_flipPoint hh z).symm ▸ circleSetoid_left _ _ _)
        (fun z => by
          show circleSetoid _ _ _ (oldPoint _ ((Pattern.part hh).gluePoint z))
          exact (oldPoint_gluePoint hh z).symm ▸ circleSetoid_right _ _ _)) hcirc
    show f _ = f _
    rcases (P.circleSetoid_iff_matePoint (by rw [hk, hxk]; exact nofun)
      (by rw [hk, hyk]; exact nofun)).1 hold with e | e <;> rw [e]
    rw [hmate _ (hk.trans hxk)]

end Pattern

namespace IsRefinement

variable {X Y : PatternedComplex} {cell : Fin X.size → Prop}
  {path : Fin X.size → List (Fin Y.size)} {face : Fin Y.size → Fin X.size}
  {P : X.Pattern} {hP g : Place P.count → ℤ} {Q : Y.Pattern} {H G : Place Q.count → ℤ}

/-- The gaps beside a point stand for the faces beside a point of the cell, either way round. -/
def StandsFor (cell : Fin X.size → Prop) (path : Fin X.size → List (Fin Y.size))
    (face : Fin Y.size → Fin X.size) (P : X.Pattern) (hP : Place P.count → ℤ)
    (p : Point Q.count) (q : Point P.count) : Prop :=
  (P.faceSetoid (refGap P hP cell path face p.1 p.2.1) q.before ∧
      P.faceSetoid (refGap P hP cell path face p.1 (p.2.1 + 1)) q.place) ∨
    (P.faceSetoid (refGap P hP cell path face p.1 (p.2.1 + 1)) q.before ∧
      P.faceSetoid (refGap P hP cell path face p.1 p.2.1) q.place)

/-- Of two pairs of faces at points that are one, the points are one or the ends of one arc. -/
theorem eq_or_eq_arc (hd : P.IsDepth hP) {q q' : Point P.count}
    (hF : (P.faceSetoid q.before q'.before ∧ P.faceSetoid q.place q'.place) ∨
      (P.faceSetoid q.before q'.place ∧ P.faceSetoid q.place q'.before)) :
    q' = q ∨ q' = P.arc q := by
  have key : ∀ s : Point P.count, ∃ (x : Place P.count) (r : Point P.count),
      (s = r ∨ s = P.arc r) ∧ x = (if hP s.before < hP s.place then s.place else s.before) ∧
      IsHeight.IsFall hP x (min (hP s.before) (hP s.place)) r ∧
        min (hP s.before) (hP s.place) < hP x := fun s => by
    by_cases hu : IsHeight.IsUp hP s
    · obtain ⟨r, hr⟩ := hd.height.exists_isFall_of_isUp hu
      have hlt : hP s.before < hP s.place := hu
      refine ⟨s.place, r, .inr ?_, (if_pos hlt).symm, by rwa [min_eq_left hlt.le], by omega⟩
      rw [hd.arc, hd.height.arcFun_fall hr]
    · have hv := hd.height.of_not_isUp hu
      refine ⟨s.before, s, .inl rfl, (if_neg (by omega)).symm,
        ⟨0, rfl, fun j hj => ?_, ?_⟩, by omega⟩
      · rw [Nat.le_zero.1 hj, iterate_zero, id]
        omega
      · omega
  have hv : min (hP q.before) (hP q.place) = min (hP q'.before) (hP q'.place) := by
    rcases hF with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [hd.apply_eq a, hd.apply_eq b]
    exact min_comm _ _
  obtain ⟨x, r, hq, rfl, hr, hlt⟩ := key q
  obtain ⟨x', r', hq', rfl, hr', -⟩ := key q'
  have hs := hd.height.step q
  have hxx : P.faceSetoid (if hP q.before < hP q.place then q.place else q.before)
      (if hP q'.before < hP q'.place then q'.place else q'.before) := by
    rcases hF with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← hd.apply_eq a, ← hd.apply_eq b] <;>
      split_ifs <;> first | exact a | exact b | omega
  rw [← hv, ← hd.isFall_iff hxx hlt] at hr'
  obtain rfl := IsHeight.isFall_unique hr hr'
  rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
  exacts [.inl rfl, .inr rfl, .inr (P.arc_arc _).symm, .inl rfl]

/-- Two points of the cell that one point stands for are of one arc. -/
theorem StandsFor.unique (hd : P.IsDepth hP) {p : Point Q.count} {q q' : Point P.count}
    (h₁ : StandsFor cell path face P hP p q) (h₂ : StandsFor cell path face P hP p q') :
    q' = q ∨ q' = P.arc q := by
  refine eq_or_eq_arc hd ?_
  have t := fun {a b c : Place P.count} (h : P.faceSetoid a b) (h' : P.faceSetoid a c) =>
    P.faceSetoid.iseqv.trans (P.faceSetoid.iseqv.symm h) h'
  rcases h₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h₂ with ⟨c, d⟩ | ⟨c, d⟩
  exacts [.inl ⟨t a c, t b d⟩, .inr ⟨t a d, t b c⟩, .inr ⟨t a d, t b c⟩,
    .inl ⟨t a c, t b d⟩]

/-- A point standing for a point of the cell stands for the other end of its arc. -/
theorem StandsFor.arc {p : Point Q.count} {q : Point P.count}
    (hq : StandsFor cell path face P hP p q) : StandsFor cell path face P hP p (P.arc q) := by
  have step : ∀ z : Point P.count, P.faceSetoid z.before (P.arc z).place := fun z =>
    Relation.EqvGen.rel _ _ (show P.nextGap z.before = (P.arc z).place from dif_pos z.2.2).symm
  have back : P.faceSetoid (P.arc q).before q.place := by
    have := step (P.arc q)
    rwa [P.arc_arc] at this
  have t := fun {a b c : Place P.count} (h : P.faceSetoid a b) (h' : P.faceSetoid b c) =>
    P.faceSetoid.iseqv.trans h h'
  rcases hq with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inr ⟨t b (P.faceSetoid.iseqv.symm back), t a (step q)⟩
  · exact .inl ⟨t b (P.faceSetoid.iseqv.symm back), t a (step q)⟩

variable (h : IsRefinement cell path face) (hd : P.IsDepth hP)
  (hQ : IsPushed cell path face P hP g Q H G)

namespace IsPushed

include h hd hQ

/-- A point in the lakes stands for a point of the cell. -/
theorem exists_standsFor {p : Point Q.count} (hp : Y.kind p.1 = .lake) :
    ∃ q, StandsFor cell path face P hP p q :=
  h.exists_refGap_succ hd hp (by rw [← hQ.count_lake _ hp]; exact p.2.2)

/-- The other end of an arc in a lake stands for the same point. -/
theorem standsFor_arc {p : Point Q.count} {q : Point P.count} (hp : Y.kind p.1 = .lake)
    (hq : StandsFor cell path face P hP p q) :
    StandsFor cell path face P hP (Q.arc p) q := by
  have e₁ : Q.nextGap p.before = (Q.arc p).place := dif_pos p.2.2
  have e₂ : Q.nextGap (Q.arc p).before = p.place :=
    (show Q.nextGap (Q.arc p).before = (Q.arc (Q.arc p)).place from dif_pos (Q.arc p).2.2).trans
      (congrArg Point.place (Q.arc_arc p))
  have hp' : Y.kind (Q.arc p).1 = .lake :=
    (Y.kind_eq_of_sameRegion (Q.sameRegion_arc p)).trans hp
  have f₁ := hQ.faceSetoid_refGap_nextGap h hd (x := p.before) hp
  have f₂ := hQ.faceSetoid_refGap_nextGap h hd (x := (Q.arc p).before) hp'
  rw [e₁] at f₁
  rw [e₂] at f₂
  simp only [Point.place, Point.before, Fin.val_succ, Fin.val_castSucc] at f₁ f₂
  have t := fun {a b c : Place P.count} (h : P.faceSetoid a b) (h' : P.faceSetoid b c) =>
    P.faceSetoid.iseqv.trans h h'
  rcases hq with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inr ⟨t (P.faceSetoid.iseqv.symm f₁) a, t f₂ b⟩
  · exact .inl ⟨t f₂ a, t (P.faceSetoid.iseqv.symm f₁) b⟩

omit hd in
/-- The gaps at a point of the rim, from both sides. -/
theorem refGap_matePoint {p : Point Q.count} (hp : Y.kind p.1 = .lake) {a : Fin X.size}
    (ha : cell a) (hmem : p.1 ∈ path a) :
    ∃ i : Fin (P.count a), i.1 = p.2.1 ∧
      StandsFor cell path face P hP p ⟨a, i⟩ ∧
      StandsFor cell path face P hP (Q.matePoint p) (P.flipPoint ⟨a, i⟩) := by
  have hseg : segDart path a = some p.1 := by
    by_contra hne
    exact absurd p.2.2 (by
      simp [hQ.count_lake _ hp, h.refCount_rim ha hmem, if_neg hne])
  have hc : Q.count p.1 = P.count a := by
    rw [hQ.count_lake _ hp, h.refCount_rim ha hmem, if_pos hseg]
  have hk : ∀ j, refGap P hP cell path face p.1 j = ⟨a, ⟨min j (P.count a), by omega⟩⟩ :=
    fun j => by rw [h.refGap_rim ha hmem, if_pos hseg]
  refine ⟨⟨p.2.1, hc ▸ p.2.2⟩, rfl, .inl ⟨?_, ?_⟩, .inl ⟨?_, ?_⟩⟩
  · rw [hk]
    rw [show (⟨a, ⟨min p.2.1 (P.count a), by omega⟩⟩ : Place P.count) =
      Point.before ⟨a, ⟨p.2.1, hc ▸ p.2.2⟩⟩ from Place.ext_val rfl (by
        have := p.2.2
        simp [Point.before]
        omega)]
  · rw [hk]
    rw [show (⟨a, ⟨min (p.2.1 + 1) (P.count a), by omega⟩⟩ : Place P.count) =
      Point.place ⟨a, ⟨p.2.1, hc ▸ p.2.2⟩⟩ from Place.ext_val rfl (by
        have := p.2.2
        simp [Point.place]
        omega)]
  all_goals
    have hne : Y.kind p.1 ≠ .glued := by rw [hp]; exact nofun
    have := p.2.2
    have hv := P.val_flipPoint ⟨a, ⟨p.2.1, hc ▸ p.2.2⟩⟩
  · rw [congrArg₂ (refGap P hP cell path face) (Q.fst_matePoint p) (Q.val_matePoint hne),
      show Q.count p.1 - 1 - p.2.1 = refCount P hP cell path face p.1 - (p.2.1 + 1) by
      rw [← hQ.count_lake _ hp]; omega,
      h.refGap_boundaryMate_of_isRim ⟨a, ha, hmem⟩ (by rw [← hQ.count_lake _ hp]; omega), hk]
    rw [show P.reverseGap X.flip P.count_flip
        (⟨a, ⟨min (p.2.1 + 1) (P.count a), by omega⟩⟩ : Place P.count) =
      Point.before (P.flipPoint ⟨a, ⟨p.2.1, hc ▸ p.2.2⟩⟩) from
        Place.ext_val (P.fst_flipPoint ⟨a, ⟨p.2.1, hc ▸ p.2.2⟩⟩).symm (by
          simp only [Pattern.reverseGap, Point.before, Fin.val_castSucc]
          simp only at hv
          omega)]
  · rw [congrArg₂ (refGap P hP cell path face) (Q.fst_matePoint p)
        (congrArg (· + 1) (Q.val_matePoint hne)),
      show Q.count p.1 - 1 - p.2.1 + 1 = refCount P hP cell path face p.1 - p.2.1 by
      rw [← hQ.count_lake _ hp]; omega,
      h.refGap_boundaryMate_of_isRim ⟨a, ha, hmem⟩ (by rw [← hQ.count_lake _ hp]; omega), hk]
    rw [show P.reverseGap X.flip P.count_flip
        (⟨a, ⟨min p.2.1 (P.count a), by omega⟩⟩ : Place P.count) =
      Point.place (P.flipPoint ⟨a, ⟨p.2.1, hc ▸ p.2.2⟩⟩) from
        Place.ext_val (P.fst_flipPoint ⟨a, ⟨p.2.1, hc ▸ p.2.2⟩⟩).symm (by
          simp only [Pattern.reverseGap, Point.place, Fin.val_succ]
          simp only at hv
          omega)]

/-- Across an edge off the rim a point stands for the same point. -/
theorem standsFor_matePoint {p : Point Q.count} {q : Point P.count} (hp : Y.kind p.1 = .lake)
    (hr : ¬ Y.IsRim cell path p.1) (hq : StandsFor cell path face P hP p q) :
    StandsFor cell path face P hP (Q.matePoint p) q := by
  have hne : Y.kind p.1 ≠ .glued := by rw [hp]; exact nofun
  have := p.2.2
  have key : ∀ i ≤ Q.count p.1, refGap P hP cell path face (Y.boundaryMate p.1)
      (Q.count p.1 - i) = refGap P hP cell path face p.1 i := fun i hi => by
    rw [hQ.count_lake _ hp] at hi ⊢
    exact h.refGap_boundaryMate_of_not_isRim hd hp hr hi
  have e₁ := key (p.2.1 + 1) (by omega)
  have e₂ := key p.2.1 (by omega)
  rw [show Q.count p.1 - (p.2.1 + 1) = Q.count p.1 - 1 - p.2.1 by omega] at e₁
  rw [show Q.count p.1 - p.2.1 = Q.count p.1 - 1 - p.2.1 + 1 by omega] at e₂
  unfold StandsFor
  rw [congrArg₂ (refGap P hP cell path face) (Q.fst_matePoint p) (Q.val_matePoint hne), e₁,
    congrArg₂ (refGap P hP cell path face) (Q.fst_matePoint p)
      (congrArg (· + 1) (Q.val_matePoint hne)), e₂]
  exact hq.symm.imp id id

omit hd in
/-- A point on the rim of the cell has a point standing for it on the path of its dart. -/
theorem exists_rimPoint {q : Point P.count} (ha : cell q.1) :
    ∃ p : Point Q.count, Y.kind p.1 = .lake ∧ p.1 ∈ path q.1 ∧ p.2.1 = q.2.1 ∧
      StandsFor cell path face P hP p q := by
  obtain ⟨e, hseg, hmem⟩ := h.exists_segDart (a := q.1) ha
  have hk := h.kind_path q.1 ha e hmem
  have hc : Q.count e = P.count q.1 := by
    rw [hQ.count_lake e hk, h.refCount_rim ha hmem, if_pos hseg]
  let p : Point Q.count := ⟨e, ⟨q.2.1, by rw [hc]; exact q.2.2⟩⟩
  obtain ⟨i, hi, hs, -⟩ := hQ.refGap_matePoint h (p := p) hk ha hmem
  exact ⟨p, hk, hmem, rfl, (Point.ext_val rfl hi.symm : q = ⟨q.1, i⟩).symm ▸ hs⟩

/-- **A component stands for one circle**, when the pattern is exact. -/
theorem circle_of_joined (hex : Q.IsExact) {p p' : Point Q.count} {q q' : Point P.count}
    (hp : Y.kind p.1 = .lake) (hp' : Y.kind p'.1 = .lake) (hpp : Q.joinedSetoid p p')
    (hq : StandsFor cell path face P hP p q) (hq' : StandsFor cell path face P hP p' q') :
    circleSetoid P.arc P.flipPoint q q' := by
  classical
  let f : Point Q.count → Option (Quotient (circleSetoid P.arc P.flipPoint)) := fun x =>
    if hx : ∃ z, StandsFor cell path face P hP x z then some ⟦hx.choose⟧ else none
  have hf : ∀ {x z}, StandsFor cell path face P hP x z → f x = some ⟦z⟧ :=
      fun {x z} hz => by
    have hx : ∃ z, StandsFor cell path face P hP x z := ⟨z, hz⟩
    simp only [f, dif_pos hx]
    refine congrArg some (Quotient.sound ?_)
    rcases hx.choose_spec.unique hd hz with e | e
    · rw [e]
    · exact e ▸ circleSetoid_left P.arc P.flipPoint _
  have key := hex.eq_of_joined (f := f)
    (fun x hx => by
      obtain ⟨z, hz⟩ := hQ.exists_standsFor h hd hx
      rw [hf hz, hf (hQ.standsFor_arc h hd hx hz)])
    (fun x hx => by
      obtain ⟨z, hz⟩ := hQ.exists_standsFor h hd hx
      by_cases hr : Y.IsRim cell path x.1
      · obtain ⟨a, ha, hmem⟩ := hr
        obtain ⟨i, -, h₁, h₂⟩ := hQ.refGap_matePoint h hx ha hmem
        rw [hf h₁, hf h₂]
        exact congrArg some (Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ _)))
      · rw [hf hz, hf (hQ.standsFor_matePoint h hd hx hr hz)])
    hp hp' hpp
  rw [hf hq, hf hq'] at key
  exact Quotient.exact (Option.some.inj key)

/-- Two gaps of one height with falls to the height below in one component. -/
def FallJoined (Q : Y.Pattern) (H : Place Q.count → ℤ) (x y : Place Q.count) : Prop :=
  H x = H y ∧ (0 < H x → ∀ r r', IsHeight.IsFall H x (H x - 1) r →
    IsHeight.IsFall H y (H y - 1) r' → Q.joinedSetoid r r')

omit h hd hQ in
/-- Falls in one component from both sides. -/
theorem FallJoined.symm {x y : Place Q.count} (hxy : FallJoined Q H x y) : FallJoined Q H y x :=
  ⟨hxy.1.symm, fun hy r r' hr hr' => Setoid.symm' _ (hxy.2 (hxy.1.symm ▸ hy) r' r hr' hr)⟩

/-- The falls below the gaps on the two sides of an edge off the rim are in one component. -/
theorem fallJoined_mate {x : Place Q.count} (hx : Y.kind x.1 = .lake)
    (hr : ¬ Y.IsRim cell path x.1) : FallJoined Q H x (Q.mateGap x) := by
  have hm : ∀ {z : Place Q.count}, Y.kind z.1 = .lake → ¬ Y.IsRim cell path z.1 →
      Y.kind (Q.mateGap z).1 = .lake ∧ H (Q.mateGap z) = H z := fun {z} hz hzr => by
    have hz' : Y.kind (Q.mateGap z).1 = .lake := h.kind_mate _ hz
    exact ⟨hz', by rw [hQ.apply_lake _ hz', hQ.apply_lake _ hz, hQ.refGap_mateGap h hd hz hzr]⟩
  have key : ∀ {p : Point Q.count}, Y.kind p.1 = .lake → ¬ Y.IsRim cell path p.1 →
      H p.before < H p.place → FallJoined Q H p.place (Q.mateGap p.place) := by
    intro p hp hpr hup
    have hne : Y.kind p.1 ≠ .glued := by rw [hp]; exact nofun
    obtain ⟨-, e₁⟩ := hm (z := p.place) hp hpr
    obtain ⟨-, e₀⟩ := hm (z := p.before) hp hpr
    rw [show p.before = Q.gapBefore p from rfl, Q.mateGap_gapBefore hne] at e₀
    rw [Q.mateGap_place hne] at e₁ ⊢
    change H (Q.matePoint p).before = _ at e₁
    have hs := hQ.height.of_isUp (p := p) hup
    refine ⟨e₁.symm, fun _ r r' hfall hfall' => ?_⟩
    rw [show H p.place - 1 = H p.before by omega] at hfall
    have e : Q.arc p = r := by rw [hQ.arc, hQ.height.arcFun_of_isUp hup hfall]
    have hfall₀ : IsHeight.IsFall H (Q.matePoint p).before (H (Q.gapBefore (Q.matePoint p)) - 1)
        (Q.matePoint p) := by
      change IsHeight.IsFall H _ (H (Q.matePoint p).before - 1) _
      refine ⟨0, rfl, fun j hj => ?_, ?_⟩
      · rw [Nat.le_zero.1 hj, iterate_zero, id]
        omega
      · have : H (Q.matePoint p).place = H (Q.gapBefore p) := e₀
        change _ ≤ _
        rw [this, e₁]
        change H p.before ≤ H p.place - 1
        omega
    rw [← IsHeight.isFall_unique hfall₀ hfall', ← e]
    exact Setoid.trans' _ (Setoid.symm' _ (Q.joined_arc p)) (Q.joined_matePoint hne)
  obtain ⟨hx', hHx⟩ := hm hx hr
  rcases lt_or_ge 0 (H x) with hpos | hle
  swap
  · exact ⟨hHx.symm, fun h0 => absurd h0 (not_lt.2 hle)⟩
  have hxv := h.apply_inner hd hQ hx hr
  set d : ℤ := (depth P hP cell path face x.1 : ℤ)
  have hlt : x.2.1 < Q.count x.1 + 1 := x.2.2
  by_cases hi : (x.2.1 : ℤ) < d
  · have hc := hQ.count_lake _ hx
    rw [refCount, if_neg hr] at hc
    have hn : x.2.1 < Q.count x.1 := by omega
    let p : Point Q.count := ⟨x.1, ⟨x.2.1, hn⟩⟩
    have hxp : x = p.before := rfl
    have hpl := h.apply_inner hd hQ (x := p.place) hx hr
    have hne : Y.kind p.1 ≠ .glued := by rw [hx]; exact nofun
    have hk' : Y.kind (Q.matePoint p).1 = .lake := by
      rw [Q.fst_matePoint]; exact h.kind_mate _ hx
    have hr' : ¬ Y.IsRim cell path (Q.matePoint p).1 := by
      rw [Q.fst_matePoint]
      exact mt h.isRim_boundaryMate_iff.1 hr
    have hup : H (Q.matePoint p).before < H (Q.matePoint p).place := by
      obtain ⟨-, e₁⟩ := hm (z := p.place) hx hr
      rw [Q.mateGap_place hne] at e₁
      change H (Q.matePoint p).before = _ at e₁
      rw [e₁, ← Q.mateGap_gapBefore hne]
      change _ < H (Q.mateGap x)
      rw [hHx, hxv, hpl]
      simp only [Point.place, Fin.val_succ, p]
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
    have := key hk' hr' hup
    rw [← Q.mateGap_gapBefore hne, Q.mateGap_mateGap] at this
    exact this.symm
  · have hi₀ : 0 < x.2.1 := by
      rcases Nat.eq_zero_or_pos x.2.1 with e | e
      · exfalso
        rw [hxv, e] at hpos
        have : d = 0 := by omega
        simp [this] at hpos
      · exact e
    let p : Point Q.count := ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩
    have hxp : x = p.place := Place.ext_val rfl (by simp [p, Point.place]; omega)
    rw [hxp]
    refine key hx hr ?_
    rw [← hxp, hxv, h.apply_inner hd hQ (x := p.before) hx hr]
    simp only [Point.before, Fin.val_castSucc, p]
    have hpos' : d < x.2.1 := by
      rcases lt_or_eq_of_le (not_lt.1 hi) with e | e
      · exact e
      · rw [hxv, e] at hpos
        simp at hpos
    rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
    omega

/-- Gaps of one refined face have their falls in one component. -/
theorem fallJoined_of_eqvGen {x y : Place Q.count} (hx : Y.kind x.1 = .lake)
    (hxy : Relation.EqvGen (IsRefinedStep Q cell path) x y) : FallJoined Q H x y := by
  suffices ∀ {u v}, Relation.EqvGen (IsRefinedStep Q cell path) u v →
      (Y.kind u.1 = .lake ↔ Y.kind v.1 = .lake) ∧
        (Y.kind u.1 = .lake → FallJoined Q H u v) from
    (this hxy).2 hx
  intro u v huv
  induction huv with
  | rel u v huv =>
    obtain ⟨hu, rfl | ⟨hr, rfl⟩⟩ := huv
    · refine ⟨by rw [Q.kind_nextGap], fun _ =>
        ⟨(hQ.height.apply_nextGap hQ.arc u).symm, fun hpos r r' hr hr' => ?_⟩⟩
      rw [hQ.height.apply_nextGap hQ.arc, hQ.height.isFall_nextGap hQ.arc (by omega)] at hr'
      rw [IsHeight.isFall_unique hr hr']
    · exact ⟨iff_of_true hu (by rw [Q.fst_mateGap]; exact h.kind_mate _ hu),
        fun _ => hQ.fallJoined_mate h hd hu hr⟩
  | refl u => exact ⟨Iff.rfl, fun _ => ⟨rfl, fun _ r r' hr hr' => by
      rw [IsHeight.isFall_unique hr hr']⟩⟩
  | symm u v _ ih => exact ⟨ih.1.symm, fun hv => (ih.2 (ih.1.2 hv)).symm⟩
  | trans u v w _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hu => ⟨(ih.2 hu).1.trans (ih'.2 (ih.1.1 hu)).1,
      fun hpos r r' hr hr' => ?_⟩⟩
    have hv := ih.1.1 hu
    obtain ⟨y, hvy, hy⟩ := h.exists_zero_lake hd hQ hv
    have hHv : 0 < H v := (ih.2 hu).1 ▸ hpos
    obtain ⟨s, hs⟩ := hQ.height.exists_isFall (l := H v - 1) hvy (by omega) (by omega)
    exact Setoid.trans' _ ((ih.2 hu).2 hpos r s hr hs) ((ih'.2 hv).2 hHv s r' hs hr')

/-- Points standing for the two faces at one point are in one component. -/
theorem joined_of_standsFor {p p' : Point Q.count} {q : Point P.count}
    (hp : Y.kind p.1 = .lake) (hp' : Y.kind p'.1 = .lake)
    (hq : StandsFor cell path face P hP p q) (hq' : StandsFor cell path face P hP p' q) :
    Q.joinedSetoid p p' := by
  -- each point is joined to the fall below its higher gap
  have key : ∀ {z : Point Q.count}, Y.kind z.1 = .lake → StandsFor cell path face P hP z q →
      ∃ x : Place Q.count, Y.kind x.1 = .lake ∧ 0 < H x ∧
        P.faceSetoid (refGap P hP cell path face x.1 x.2.1)
          (if hP q.before < hP q.place then q.place else q.before) ∧
        ∃ r, IsHeight.IsFall H x (H x - 1) r ∧ Q.joinedSetoid z r := by
    intro z hz hzq
    have hb := hQ.apply_lake z.before hz
    have hpl := hQ.apply_lake z.place hz
    simp only [Point.before, Point.place, Fin.val_castSucc, Fin.val_succ] at hb hpl
    have hst := hQ.height.step z
    have hnn : 0 ≤ H z.before ∧ 0 ≤ H z.place := ⟨by
      rw [show H z.before = _ from hb]; exact hd.nonneg _, by
      rw [show H z.place = _ from hpl]; exact hd.nonneg _⟩
    by_cases hu : IsHeight.IsUp H z
    · obtain ⟨r, hr⟩ := hQ.height.exists_isFall_of_isUp hu
      have hv := hQ.height.of_isUp hu
      refine ⟨z.place, hz, by omega, ?_, r, by rwa [show H z.place - 1 = H z.before by omega],
        ?_⟩
      · rw [show z.place.2.1 = z.2.1 + 1 from Fin.val_succ _]
        rcases hzq with ⟨a, b⟩ | ⟨a, b⟩
        · rw [if_pos ?_]
          · exact b
          rw [← hd.apply_eq a, ← hd.apply_eq b, ← show H z.before = _ from hb,
            ← show H z.place = _ from hpl]
          exact hu
        · rw [if_neg ?_]
          · exact a
          rw [← hd.apply_eq a, ← hd.apply_eq b, ← show H z.before = _ from hb,
            ← show H z.place = _ from hpl]
          omega
      · rw [← hQ.height.arcFun_of_isUp hu hr, ← hQ.arc]
        exact Q.joined_arc z
    · have hv := hQ.height.of_not_isUp hu
      refine ⟨z.before, hz, by omega, ?_, z,
        ⟨0, rfl, fun j hj => by rw [Nat.le_zero.1 hj, iterate_zero, id]; omega, by omega⟩,
        Setoid.refl' _ _⟩
      rw [show z.before.2.1 = z.2.1 from Fin.val_castSucc _]
      rcases hzq with ⟨a, b⟩ | ⟨a, b⟩
      · rw [if_neg ?_]
        · exact a
        rw [← hd.apply_eq a, ← hd.apply_eq b, ← show H z.before = _ from hb,
          ← show H z.place = _ from hpl]
        omega
      · rw [if_pos ?_]
        · exact b
        rw [← hd.apply_eq a, ← hd.apply_eq b, ← show H z.before = _ from hb,
          ← show H z.place = _ from hpl]
        omega
  obtain ⟨x, hx, hpos, hxF, r, hr, hzr⟩ := key hp hq
  obtain ⟨x', hx', -, hxF', r', hr', hzr'⟩ := key hp' hq'
  have hj := hQ.fallJoined_of_eqvGen h hd hx ((hQ.faceSetoid_refGap_iff h hd hx hx').1
    (P.faceSetoid.iseqv.trans hxF (P.faceSetoid.iseqv.symm hxF')))
  exact Setoid.trans' _ hzr (Setoid.trans' _ (hj.2 hpos r r' hr hr') (Setoid.symm' _ hzr'))

end IsPushed

end IsRefinement

end NormalSurfaces.Knottedness.PatternedComplex
