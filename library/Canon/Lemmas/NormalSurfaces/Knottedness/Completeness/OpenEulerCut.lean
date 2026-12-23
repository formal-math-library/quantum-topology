/-
The open Euler characteristic of a set of whole curves, through its closure cut out.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Basic
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleProductSet

/-!
# The Euler characteristic of a piece cut out

For a set of whole curves of a pattern, its inner points, inner sides and curves count the same
as the classes of the three permutations of the set cut out along its frontier: the classes that
contain a side without a partner number the same for points and for sides.

## Main results

* `PatternedComplex.Pattern.openEuler_eq_eulerChar`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P : C.Pattern}

variable {A : Point P.count → Prop} (harc : ∀ p, A (P.arc p) ↔ A p)
  (hflip : ∀ p, A (P.flipPoint p) ↔ A p)

variable [DecidablePred A] {a b g : Perm {p // A p}}
  (ha : ∀ p, (a p).1 = P.arc p.1) (hb : ∀ p, (b p).1 = P.flipPoint p.1)
  (hg : ∀ p, (g p).1 = if A (P.gluePoint p.1) then P.gluePoint p.1 else p.1)

include hg in
/-- A side is fixed by the gluing within the set when it has no partner there. -/
private theorem mem_fixed_iff (p : {p // A p}) :
    g p = p ↔ ¬ (C.kind p.1.1 = .glued ∧ A (P.gluePoint p.1)) := by
  rw [Subtype.ext_iff, hg p]
  constructor
  · rintro e ⟨hk', h⟩
    rw [if_pos h] at e
    exact (C.glue_ne_iff _).2 hk' ((P.fst_gluePoint p.1).symm.trans (congrArg Sigma.fst e))
  · intro h
    split_ifs with h'
    · exact P.gluePoint_eq_self fun hk' => h ⟨hk', h'⟩
    · rfl

include harc ha hg in
/-- The classes of sides inside the set are the classes without a fixed side. -/
private theorem card_edgeClasses :
    Nat.card (Quotient ((circleSetoid P.arc P.gluePoint).comap
      (Subtype.val : {p // A p ∧ C.kind p.1 = .glued ∧ A (P.gluePoint p)} → _))) =
      Nat.card {q : Quotient (circleSetoid a g) // ¬ ∃ x, g x = x ∧ Quotient.mk _ x = q} := by
  have haa : ∀ p, a (a p) = p := fun p => Subtype.ext <| by rw [ha, ha, P.arc_arc]
  have hfg : ∀ p, g p = p → g (a p) = a p := fun p h => (mem_fixed_iff hg _).2 fun ⟨hk', h'⟩ =>
    (mem_fixed_iff hg p).1 h ⟨by rwa [ha, P.kind_arc] at hk',
      by rwa [ha, ← P.arc_gluePoint, harc] at h'⟩
  have hedge : ∀ u v, circleSetoid a g u v → (g u = u ↔ g v = v) := fun u v h =>
    Iff.of_eq (circleSetoid_le (r := Setoid.ker fun p => g p = p)
      (fun p => propext ⟨hfg p, fun h => by simpa only [haa] using hfg _ h⟩)
      (fun p => propext ⟨fun h => congrArg g h, fun h => g.injective h⟩) h)
  have fwd : ∀ u v, circleSetoid P.arc P.gluePoint u v →
      ((A u ∧ C.kind u.1 = .glued ∧ A (P.gluePoint u)) ↔
        (A v ∧ C.kind v.1 = .glued ∧ A (P.gluePoint v))) ∧
      ∀ hu hv, A u ∧ C.kind u.1 = .glued ∧ A (P.gluePoint u) →
        circleSetoid a g ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v h
    induction h with
    | rel u v h =>
      rcases h with rfl | rfl
      · refine ⟨?_, fun hu hv _ => ?_⟩
        · rw [harc, P.kind_arc, ← P.arc_gluePoint, harc]
        · rw [show (⟨P.arc u, hv⟩ : {p // A p}) = a ⟨u, hu⟩ from Subtype.ext (ha ⟨u, hu⟩).symm]
          exact circleSetoid_left a g _
      · refine ⟨?_, fun hu hv hh => ?_⟩
        · rw [fst_gluePoint, C.kind_glue, P.gluePoint_gluePoint]
          tauto
        · rw [show (⟨P.gluePoint u, hv⟩ : {p // A p}) = g ⟨u, hu⟩ from
            Subtype.ext (by rw [hg, if_pos hh.2.2])]
          exact circleSetoid_right a g _
    | refl u => exact ⟨Iff.rfl, fun _ _ _ => Setoid.refl' _ _⟩
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun hu hv h => Setoid.symm' _ (ih.2 hv hu (ih.1.2 h))⟩
    | trans u v w _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hu hw h =>
        Setoid.trans' _ (ih.2 hu (ih.1.1 h).1 h) (ih'.2 _ hw (ih.1.1 h))⟩
  have back : ∀ u v, circleSetoid a g u v → circleSetoid P.arc P.gluePoint u.1 v.1 :=
    fun u v h => circleSetoid_le (r := (circleSetoid P.arc P.gluePoint).comap Subtype.val)
      (fun p => by
        show circleSetoid P.arc P.gluePoint p.1 (a p).1
        rw [ha]
        exact circleSetoid_left _ _ _)
      (fun p => by
        show circleSetoid P.arc P.gluePoint p.1 (g p).1
        rw [hg]
        split_ifs
        · exact circleSetoid_right _ _ _
        · exact Setoid.refl' _ _) h
  refine Nat.card_eq_of_bijective (Quotient.lift (fun p => ⟨Quotient.mk _ ⟨p.1, p.2.1⟩, ?_⟩)
    ?_) ⟨?_, ?_⟩
  · rintro ⟨x, hx, e⟩
    exact (mem_fixed_iff hg _).1 ((hedge x _ (Quotient.exact e)).1 hx) p.2.2
  · intro p q hpq
    exact Subtype.ext (Quotient.sound ((fwd _ _ hpq).2 _ _ p.2))
  · rintro ⟨p⟩ ⟨q⟩ e
    exact Quotient.sound (back _ _ (Quotient.exact (congrArg Subtype.val e)))
  · rintro ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    have hp : ¬ g p = p := fun e => hq ⟨p, e, rfl⟩
    exact ⟨Quotient.mk _ ⟨p.1, p.2, not_not.1 fun hn => hp ((mem_fixed_iff hg p).2 hn)⟩, rfl⟩

include hflip hb hg in
/-- The inner points are the classes at points without a fixed side. -/
private theorem card_innerClasses :
    Nat.card (Quotient ((circleSetoid P.flipPoint P.gluePoint).comap
      (Subtype.val : {p // A p ∧ P.IsInner A p ∧
        ∀ q, circleSetoid P.flipPoint P.gluePoint p q → C.kind q.1 = .glued} → _))) =
      Nat.card {q : Quotient (circleSetoid b g) // ¬ ∃ x, g x = x ∧ Quotient.mk _ x = q} := by
  have back : ∀ u v, circleSetoid b g u v → circleSetoid P.flipPoint P.gluePoint u.1 v.1 :=
    fun u v h => circleSetoid_le (r := (circleSetoid P.flipPoint P.gluePoint).comap Subtype.val)
      (fun p => by
        show circleSetoid P.flipPoint P.gluePoint p.1 (b p).1
        rw [hb]
        exact circleSetoid_left _ _ _)
      (fun p => by
        show circleSetoid P.flipPoint P.gluePoint p.1 (g p).1
        rw [hg]
        split_ifs
        · exact circleSetoid_right _ _ _
        · exact Setoid.refl' _ _) h
  have fwd : ∀ u v, circleSetoid P.flipPoint P.gluePoint u v →
      ((∀ w, circleSetoid P.flipPoint P.gluePoint u w → A w ∧ C.kind w.1 = .glued) →
        ∀ hu hv, circleSetoid b g ⟨u, hu⟩ ⟨v, hv⟩) := by
    intro u v h
    induction h with
    | rel u v h =>
      intro _ hu hv
      rcases h with rfl | rfl
      · rw [show (⟨P.flipPoint u, hv⟩ : {p // A p}) = b ⟨u, hu⟩ from
          Subtype.ext (hb ⟨u, hu⟩).symm]
        exact circleSetoid_left b g _
      · rw [show (⟨P.gluePoint u, hv⟩ : {p // A p}) = g ⟨u, hu⟩ from
          Subtype.ext (by rw [hg, if_pos hv])]
        exact circleSetoid_right b g _
    | refl u => exact fun _ _ _ => Setoid.refl' _ _
    | symm u v huv ih =>
      exact fun hall hu hv => Setoid.symm' _ (ih (fun w hw =>
        hall w (Setoid.trans' _ (Setoid.symm' _ huv) hw)) hv hu)
    | trans u v w huv _ ih ih' =>
      exact fun hall hu hw => Setoid.trans' _ (ih hall hu (hall v huv).1)
        (ih' (fun x hx => hall x (Setoid.trans' _ huv hx)) _ hw)
  have hall : ∀ p : {p // A p}, (∀ x, g x = x → ¬ circleSetoid b g x p) →
      ∀ w, circleSetoid P.flipPoint P.gluePoint p.1 w →
        ∃ hw, circleSetoid b g p ⟨w, hw⟩ := by
    intro p hp
    have step : ∀ u v, circleSetoid P.flipPoint P.gluePoint u v →
        ((∃ hu, circleSetoid b g p ⟨u, hu⟩) ↔ ∃ hv, circleSetoid b g p ⟨v, hv⟩) := by
      intro u v h
      induction h with
      | rel u v h =>
        rcases h with rfl | rfl
        · refine ⟨fun ⟨hu, h⟩ => ⟨(hflip u).2 hu, ?_⟩, fun ⟨hv, h⟩ => ⟨(hflip u).1 hv, ?_⟩⟩
          · refine Setoid.trans' _ h ?_
            rw [show (⟨P.flipPoint u, _⟩ : {p // A p}) = b ⟨u, hu⟩ from
              Subtype.ext (hb ⟨u, hu⟩).symm]
            exact circleSetoid_left b g _
          · refine Setoid.trans' _ h ?_
            rw [show (⟨u, _⟩ : {p // A p}) = b ⟨P.flipPoint u, hv⟩ from
              Subtype.ext (by rw [hb, P.flipPoint_flipPoint])]
            exact circleSetoid_left b g _
        · have hin : ∀ z : {p // A p}, circleSetoid b g p z → A (P.gluePoint z.1) := fun z hz =>
            (not_not.1 fun hn => hp z ((mem_fixed_iff hg z).2 hn) (Setoid.symm' _ hz)).2
          refine ⟨fun ⟨hu, h⟩ => ⟨hin _ h, ?_⟩, fun ⟨hv, h⟩ => ?_⟩
          · refine Setoid.trans' _ h ?_
            rw [show (⟨P.gluePoint u, _⟩ : {p // A p}) = g ⟨u, hu⟩ from
              Subtype.ext (by rw [hg, if_pos (hin _ h)])]
            exact circleSetoid_right b g _
          · have hu := hin _ h
            simp only [P.gluePoint_gluePoint] at hu
            refine ⟨hu, Setoid.trans' _ h ?_⟩
            rw [show (⟨u, hu⟩ : {p // A p}) = g ⟨P.gluePoint u, hv⟩ from
              Subtype.ext (by rw [hg, P.gluePoint_gluePoint, if_pos hu])]
            exact circleSetoid_right b g _
      | refl u => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact fun w hw => (step _ w hw).1 ⟨p.2, Setoid.refl' _ p⟩
  refine Nat.card_eq_of_bijective (Quotient.lift (fun p => ⟨Quotient.mk _ ⟨p.1, p.2.1⟩, ?_⟩)
    ?_) ⟨?_, ?_⟩
  · rintro ⟨x, hx, e⟩
    have hr := back _ _ (Setoid.symm' _ (Quotient.exact e))
    refine (mem_fixed_iff hg x).1 hx ⟨p.2.2.2 _ hr, p.2.2.1 _ (Setoid.trans' _ hr ?_)⟩
    exact circleSetoid_right _ _ _
  · intro p q hpq
    exact Subtype.ext (Quotient.sound (fwd _ _ hpq
      (fun w hw => ⟨p.2.2.1 w hw, p.2.2.2 w hw⟩) _ _))
  · rintro ⟨p⟩ ⟨q⟩ e
    exact Quotient.sound (back _ _ (Quotient.exact (congrArg Subtype.val e)))
  · rintro ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    have hp : ∀ x, g x = x → ¬ circleSetoid b g x p :=
      fun x hx h => hq ⟨x, hx, Quotient.sound h⟩
    refine ⟨Quotient.mk _ ⟨p.1, p.2, fun w hw => (hall p hp w hw).1, fun w hw => ?_⟩, rfl⟩
    obtain ⟨hw', h⟩ := hall p hp w hw
    exact (not_not.1 fun hn => hp _ ((mem_fixed_iff hg ⟨w, hw'⟩).2 hn) (Setoid.symm' _ h)).1

include harc hflip in
/-- The open Euler characteristic of a set of whole curves is that of its closure cut out: the
classes that contain a side without a partner number the same for points and for sides. -/
theorem openEuler_eq_eulerChar (a b g : Perm {p // A p})
    (ha : ∀ p, (a p).1 = P.arc p.1)
    (hb : ∀ p, (b p).1 = P.flipPoint p.1)
    (hg : ∀ p, (g p).1 = if A (P.gluePoint p.1) then P.gluePoint p.1 else p.1) :
    P.openEuler A = (numCircles b g : ℤ) - numCircles a g + numCircles a b := by
  have hgg : ∀ p, g (g p) = p := fun p => Subtype.ext <| by
    rw [hg (g p)]
    by_cases h : A (P.gluePoint p.1)
    · rw [hg p, if_pos h, P.gluePoint_gluePoint, if_pos p.2]
    · rw [hg p, if_neg h, if_neg h]
  have haa : ∀ p, a (a p) = p := fun p => Subtype.ext <| by rw [ha, ha, P.arc_arc]
  have hbb : ∀ p, b (b p) = p := fun p => Subtype.ext <| by rw [hb, hb, P.flipPoint_flipPoint]
  have han : ∀ p, a p ≠ p := fun p e => P.arc_ne p.1 ((ha p).symm.trans (congrArg Subtype.val e))
  have hbn : ∀ p, b p ≠ p := fun p e =>
    P.flipPoint_ne p.1 ((hb p).symm.trans (congrArg Subtype.val e))
  -- the curves
  have hF : Nat.card (Quotient ((circleSetoid P.arc P.flipPoint).comap
      (Subtype.val : {p // A p} → _))) = numCircles a b := by
    classical
    have := card_quotient_comap_eq_numCircles (s := univ.filter A) (a := P.arc) (b := P.flipPoint)
      (a' := a) (b' := b) (fun x => by simp [harc]) (fun x => by simp [hflip])
      (Equiv.subtypeEquivRight fun x => by simp)
      (fun x => Subtype.ext (ha _)) (fun x => Subtype.ext (hb _))
    rw [← this]
    refine Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun x => by simp) fun x y => ?_)
    rfl
  have split : ∀ c : Perm {p // A p}, (∀ p, c (c p) = p) → (∀ p, c p ≠ p) →
      2 * numCircles c g = 2 * Nat.card {q : Quotient (circleSetoid c g) //
        ¬ ∃ x, g x = x ∧ Quotient.mk _ x = q} + Nat.card {x // g x = x} := by
    intro c hc hcn
    classical
    rw [numCircles, ← two_mul_card_fixed_classes hc hcn hgg, ← mul_add, ← Nat.card_sum]
    exact congrArg _ (Nat.card_congr (((Equiv.sumComm _ _).trans
      (Equiv.sumCompl fun q => ∃ x, g x = x ∧ Quotient.mk _ x = q)).symm))
  have h1 := split b hbb hbn
  have h2 := split a haa han
  rw [openEuler, card_innerClasses hflip hb hg, card_edgeClasses harc ha hg, hF]
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
