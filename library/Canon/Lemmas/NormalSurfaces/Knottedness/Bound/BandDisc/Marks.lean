/-
The pattern of a band disc pushed into the gap on its upper side.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.RunPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Lift

/-!
# A band disc pushed into its gap

In the complex cut along the surface a band disc has a parallel in the gap on its upper side. It
crosses the segments at the inner points. The segments at the rim are avoided: there the parallel
turns down onto the sheet above and crosses the new edge along it, except along the frontier sides,
where it lies in the strip. All this is a marking of the darts of the cut complex.

## Main definitions

* `PatternedComplex.Pattern.IsWSide`: arcs of the sheet above beside frontier sides.
* `PatternedComplex.Pattern.discBand`, `discTail`, `discHead`: the marking.

## Main results

* `PatternedComplex.Pattern.IsCutBandDisc.isRunMarking`: the marking is a run marking.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern) (s : Point P.count → Bool) (A I : Point P.count → Prop)

/-- The arc from the point runs on the sheet above a frontier side, beside its strip. -/
def IsWSide (q : Point P.count) : Prop :=
  ∃ p, s p = true ∧ p.place = P.gapBefore q ∧
    ((A p ∧ ¬ I p) ∨ (A (P.gluePoint p) ∧ ¬ I (P.gluePoint p)))

/-- The points of the parallel near the tails of the cut darts. -/
def discTail : P.CutDart → Prop
  | .seg x => ∃ p, A p ∧ ¬ P.IsCutRim A I p ∧ s p = true ∧ p.place = x
  | .along q => ∃ p, A p ∧ P.IsCutRim A I p ∧ I p ∧ s p = true ∧ p.place = P.gapBefore q
  | .beside r => ∃ p, A p ∧ P.IsCutRim A I p ∧ I p ∧ s p = false ∧
      P.gapBefore p = (P.arc r).place

/-- The points of the parallel near the heads. -/
def discHead (u : P.CutDart) : Prop :=
  P.discTail s A I (P.cutFlip u)

/-- The edges along which the parallel runs. -/
def discBand : P.CutDart → Prop
  | .seg x => ∃ p, P.IsCutRim A I p ∧ P.upperGap s p = x
  | .along r => (s r = false ∧ (A r ∨ A (P.gluePoint r))) ∨ P.IsWSide s A I r
  | .beside r => P.IsWSide s A I r

variable {P s A I}

/-- A point above a gap is determined by it. -/
theorem eq_of_gapBefore_eq {p q : Point P.count} (h : P.gapBefore p = P.gapBefore q) : p = q := by
  obtain ⟨h1, h2⟩ := (P.gapBefore_eq_iff).1 h
  exact Point.ext_val h1 h2

/-- A point is not both neighbours of a gap. -/
theorem ne_of_place_eq_gapBefore {p q : Point P.count} (h : p.place = P.gapBefore q) : q ≠ p := by
  rintro rfl
  have := congrArg (fun y : Place P.count => (y.2 : ℕ)) h
  simp [Point.place, gapBefore] at this

namespace IsCutBandDisc

variable (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)

include h

include hs

/-- A frontier side has a strip on the upper side, seen from both regions. -/
theorem strip_of_frontier {p : Point P.count}
    (hp : (A p ∧ ¬ I p) ∨ (A (P.gluePoint p) ∧ ¬ I (P.gluePoint p))) :
    P.IsStrip (P.upperGap s p) := by
  rcases hp with hp | hg
  · exact h.strip p hp.1 hp.2
  · by_cases hk : C.kind p.1 = .glued
    · have h1 := h.strip _ hg.1 hg.2
      rw [upperGap_gluePoint hs hk] at h1
      have h2 := h1.glueGap (by rw [fst_glueGap, C.kind_glue]; cases h3 : s p <;>
        simp [upperGap, h3, hk, Point.place, gapBefore])
      rwa [glueGap_glueGap] at h2
    · rw [P.gluePoint_eq_self hk] at hg
      exact h.strip p hg.1 hg.2

/-- The rim has a sheet above: the gap on the upper side of a rim point is between two points. -/
theorem upperGap_inner {p : Point P.count} (hp : P.IsCutRim A I p) :
    0 < (P.upperGap s p).2.1 ∧ (P.upperGap s p).2.1 < P.count (P.upperGap s p).1 := by
  obtain ⟨q, hq, hfA, hfI⟩ := hp
  have hQ : 0 < (P.upperGap s q).2.1 ∧ (P.upperGap s q).2.1 < P.count (P.upperGap s q).1 := by
    obtain ⟨a, b, ha, hb, -, -⟩ := h.strip q hfA hfI
    rw [← ha]
    refine ⟨by simp [Point.place], ?_⟩
    have h1 := (P.gapBefore_eq_iff).1 (hb.trans ha.symm)
    have := b.2.2
    have hc : P.count b.1 = P.count a.place.1 := congrArg P.count h1.1
    omega
  let T : Setoid (Point P.count) := Setoid.ker fun a =>
    0 < (P.upperGap s a).2.1 ∧ (P.upperGap s a).2.1 < P.count (P.upperGap s a).1
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ T := by
    refine circleSetoid_le (fun a => ?_) fun a => ?_
    · refine propext ?_
      dsimp only
      rw [upperGap_flipPoint hs]
      have := (P.upperGap s a).2.2
      simp only [flipGap, reverseGap, P.count_flip]
      omega
    · refine propext ?_
      dsimp only
      by_cases hk : C.kind a.1 = .glued
      · rw [upperGap_gluePoint hs hk]
        have := (P.upperGap s a).2.2
        simp only [glueGap, reverseGap, P.count_glue]
        omega
      · rw [P.gluePoint_eq_self hk]
  exact Eq.mpr (hle hq) hQ

/-- The point above a rim point that the dart crosses upwards. -/
theorem exists_above {p : Point P.count} (hp : P.IsCutRim A I p) (hu : s p = true) :
    ∃ q, p.place = P.gapBefore q := by
  have := (h.upperGap_inner hs hp).2
  rw [upperGap_of_up hu] at this
  exact ⟨⟨p.1, ⟨p.place.2.1, this⟩⟩, Place.ext_val rfl rfl⟩

/-- A point with no side of the frontier faces a point of the piece from every point of a vertex
that it faces. -/
theorem exists_facing {p r a : Point P.count} (hA : A p) (hi : ¬ P.IsCutRim A I p)
    (ha : circleSetoid P.flipPoint P.gluePoint r a) (he : P.upperGap s r = P.upperGap s p) :
    ∃ b, circleSetoid P.flipPoint P.gluePoint p b ∧ A b ∧ P.upperGap s a = P.upperGap s b := by
  let T : Point P.count → Prop := fun a => ∃ b,
    circleSetoid P.flipPoint P.gluePoint p b ∧ A b ∧ P.upperGap s a = P.upperGap s b
  have hflip : ∀ a, T a → T (P.flipPoint a) := fun a ⟨b, hb, hbA, hab⟩ =>
    ⟨P.flipPoint b, Setoid.trans' _ hb (circleSetoid_left _ _ b), (h.flip b).2 hbA,
      by rw [upperGap_flipPoint hs, upperGap_flipPoint hs, hab]⟩
  have hglue : ∀ a, T a → T (P.gluePoint a) := fun a ⟨b, hb, hbA, hab⟩ =>
    ⟨P.gluePoint b, Setoid.trans' _ hb (circleSetoid_right _ _ b),
      (h.mem b (h.side_of_not_isCutRim hA hi hb)).2, by
      have hfst : a.1 = b.1 := by
        have e := congrArg (fun x : Place P.count => x.1) hab
        cases h1 : s a <;> cases h2 : s b <;>
          simpa [upperGap, h1, h2, Point.place, gapBefore] using e
      by_cases hk : C.kind b.1 = .glued
      · rw [upperGap_gluePoint hs (hfst ▸ hk), upperGap_gluePoint hs hk, hab]
      · rw [P.gluePoint_eq_self (hfst ▸ hk), P.gluePoint_eq_self hk, hab]⟩
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker T :=
    circleSetoid_le (fun a => propext ⟨hflip a, fun e => P.flipPoint_flipPoint a ▸ hflip _ e⟩)
      fun a => propext ⟨hglue a, fun e => P.gluePoint_gluePoint a ▸ hglue _ e⟩
  exact cast (hle ha) ⟨p, Setoid.refl' _ p, hA, he⟩

/-- The marked darts are off the band. -/
theorem not_band_of_tail {u : P.CutDart} (hu : P.discTail s A I u) : ¬ P.discBand s A I u := by
  rcases u with x | q | r
  · rintro ⟨r, hr, hrx⟩
    obtain ⟨p, hA, hi, hup, hx⟩ := hu
    obtain ⟨a, ha, haA, haI⟩ := hr
    obtain ⟨b, hb, hbA, hba⟩ := h.exists_facing hs hA hi ha
      (by rw [hrx, upperGap_of_up hup, hx])
    obtain rfl := h.apart a b haA ⟨a, Setoid.refl' _ _, haA, haI⟩ hbA hba
    exact hi ⟨b, hb, haA, haI⟩
  · obtain ⟨p, hA, hr, hg, hup, hpq⟩ := hu
    rintro (⟨hq, hq' | hq'⟩ | ⟨p', -, hp', hn⟩)
    · exact ne_of_place_eq_gapBefore hpq
        (h.apart p q hA hr hq' (by rw [upperGap_of_up hup, upperGap_of_down hq, hpq]))
    · by_cases hk : C.kind q.1 = .glued
      · have hkp : C.kind p.1 = .glued := by
          rw [show p.1 = q.1 from congrArg (fun y : Place P.count => y.1) hpq, hk]
        have := h.apart (P.gluePoint p) _ (h.mem p hg).2
          ((isCutRim_congr (circleSetoid_right _ _ p)).1 hr) hq'
          (by rw [upperGap_gluePoint hs hkp, upperGap_gluePoint hs hk, upperGap_of_up hup,
            upperGap_of_down hq, hpq])
        exact ne_of_place_eq_gapBefore hpq (P.gluePoint.injective this)
      · rw [P.gluePoint_eq_self hk] at hq'
        exact ne_of_place_eq_gapBefore hpq
          (h.apart p q hA hr hq' (by rw [upperGap_of_up hup, upperGap_of_down hq, hpq]))
    · obtain rfl := Pattern.place_injective (hp'.trans hpq.symm)
      exact hn.elim (fun hn => hn.2 hg) fun hn => hn.2 ((h.side_glue _).2 hg)
  · obtain ⟨p, hA, -, hg, -, hpr⟩ := hu
    rintro ⟨p', hup', hp', hn⟩
    obtain ⟨a, b, ha, hb, hd, he⟩ := (upperGap_of_up hup') ▸ h.strip_of_frontier hs hn
    obtain rfl := Pattern.place_injective ha
    obtain rfl := eq_of_gapBefore_eq (hb.trans hp')
    have he' : p = P.arc a := by
      obtain ⟨h1, h2⟩ := (P.gapBefore_eq_iff).1 hpr
      simp only [Point.place, Fin.val_succ] at h1 h2
      exact Point.ext_val (h1.trans hd) (by omega)
    subst he'
    rw [h.side_arc] at hg
    exact hn.elim (fun hn => hn.2 hg) fun hn => hn.2 ((h.side_glue _).2 hg)

end IsCutBandDisc

/-- Two neighbours of a gap seen from the glued region. -/
theorem place_gluePoint_eq {p q : Point P.count} (hk : C.kind q.1 = .glued)
    (h : q.place = P.gapBefore p) : (P.gluePoint p).place = P.gapBefore (P.gluePoint q) := by
  obtain ⟨e1, e2⟩ := reverseGap_neighbours (hf := C.glue_glue) P.count_glue h rfl
    (by rw [show (P.gapBefore p).1 = q.1 from (congrArg (fun y : Place P.count => y.1) h).symm]
        exact (C.glue_ne_iff _).2 hk)
  exact e1.trans e2.symm

/-- The marking of the tails at the glued segment. -/
theorem IsCutBandDisc.discTail_glue_seg (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)
    {x : Place P.count} (hk : C.kind x.1 = .glued) (hu : P.discHead s A I (.seg x)) :
    P.discTail s A I (.seg (P.glueGap x)) := by
  obtain ⟨p, hA, hi, hup, hp⟩ :
      ∃ p, A p ∧ ¬ P.IsCutRim A I p ∧ s p = true ∧ p.place = P.flipGap x := hu
  have hgap : P.gapBefore (P.flipPoint p) = x := by
    rw [← flipGap_place, hp, flipGap_flipGap]
  have hkp : C.kind (P.flipPoint p).1 = .glued := by
    rw [show (P.flipPoint p).1 = x.1 from congrArg (fun y : Place P.count => y.1) hgap, hk]
  have hcls : circleSetoid P.flipPoint P.gluePoint p (P.gluePoint (P.flipPoint p)) :=
    Setoid.trans' _ (circleSetoid_left _ _ p) (circleSetoid_right _ _ _)
  refine ⟨P.gluePoint (P.flipPoint p),
    (h.mem _ (h.side_of_not_isCutRim hA hi (circleSetoid_left _ _ p))).2,
    fun e => hi ((isCutRim_congr hcls).2 e),
    by rw [hs.glue _ hkp, hs.flip, hup]; rfl, ?_⟩
  have e := upperGap_gluePoint hs hkp
  rwa [upperGap_of_up (by rw [hs.glue _ hkp, hs.flip, hup]; rfl),
    upperGap_of_down (by rw [hs.flip, hup]; rfl), hgap] at e

/-- The head of a glued dart is the tail of its partner. -/
theorem IsCutBandDisc.discTail_cutGlue (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)
    {u : P.CutDart} (hk : P.cutKind u = .glued) (hu : P.discHead s A I u) :
    P.discTail s A I (P.cutGlue u) := by
  rcases u with x | r | r
  · replace hk : C.kind x.1 = .glued := hk
    simp only [cutGlue, if_pos hk]
    exact h.discTail_glue_seg hs hk hu
  · replace hk : C.kind r.1 = .glued := hk
    obtain ⟨p, hA, hr, hg, hd, hp⟩ := hu
    have hkq : C.kind (P.arc r).1 = .glued := (P.kind_arc r).trans hk
    have hkp : C.kind p.1 = .glued := by
      rw [show p.1 = (P.arc r).1 from congrArg (fun y : Place P.count => y.1) hp, hkq]
    simp only [cutGlue, if_pos hk]
    exact ⟨P.gluePoint p, (h.mem p hg).2, (isCutRim_congr (circleSetoid_right _ _ p)).1 hr,
      (h.side_glue p).2 hg, by rw [hs.glue p hkp, hd]; rfl,
      place_gluePoint_eq hkq hp.symm⟩
  · cases hk

/-- The tail of a glued dart is the head of its partner. -/
theorem IsCutBandDisc.discHead_of_discTail_cutGlue (h : P.IsCutBandDisc s A I)
    (hs : P.IsCoorientation s) {u : P.CutDart}
    (hk : P.cutKind u = .glued) (hu : P.discTail s A I (P.cutGlue u)) : P.discHead s A I u := by
  rcases u with x | r | r
  · replace hk : C.kind x.1 = .glued := hk
    simp only [cutGlue, if_pos hk] at hu
    obtain ⟨p, hA, hi, hup, hp⟩ : ∃ p, A p ∧ ¬ P.IsCutRim A I p ∧ s p = true ∧
      p.place = P.glueGap x := hu
    have hkp : C.kind p.1 = .glued := by
      rw [show p.1 = C.glue x.1 from congrArg (fun y : Place P.count => y.1) hp, C.kind_glue, hk]
    have hdn : s (P.gluePoint p) = false := by rw [hs.glue p hkp, hup]; rfl
    have hgap : P.gapBefore (P.gluePoint p) = x := by
      have e := upperGap_gluePoint hs hkp
      rwa [upperGap_of_down hdn, upperGap_of_up hup, hp, glueGap_glueGap] at e
    have hcls : circleSetoid P.flipPoint P.gluePoint p (P.flipPoint (P.gluePoint p)) :=
      Setoid.trans' _ (circleSetoid_right _ _ p) (circleSetoid_left _ _ _)
    refine ⟨P.flipPoint (P.gluePoint p),
      (h.flip _).2 (h.mem p (h.side_of_not_isCutRim hA hi (Setoid.refl' _ p))).2,
      fun e => hi ((isCutRim_congr hcls).2 e),
      by rw [hs.flip, hdn]; rfl, ?_⟩
    rw [← P.flipGap_flipGap (P.flipPoint (P.gluePoint p)).place, flipGap_place,
      P.flipPoint_flipPoint, hgap]
    rfl
  · replace hk : C.kind r.1 = .glued := hk
    have hkq : C.kind (P.arc r).1 = .glued := (P.kind_arc r).trans hk
    simp only [cutGlue, if_pos hk] at hu
    obtain ⟨p, hA, hr, hg, hup, hp⟩ := hu
    have hkp : C.kind p.1 = .glued := by
      rw [show p.1 = (P.gluePoint (P.arc r)).1 from congrArg (fun y : Place P.count => y.1) hp,
        P.fst_gluePoint, C.kind_glue, hkq]
    refine ⟨P.gluePoint p, (h.mem p hg).2, (isCutRim_congr (circleSetoid_right _ _ p)).1 hr,
      (h.side_glue p).2 hg, by rw [hs.glue p hkp, hup]; rfl, ?_⟩
    have := place_gluePoint_eq hkp hp
    rw [P.gluePoint_gluePoint] at this
    exact this.symm
  · cases hk

/-- No point of the parallel is on a cap. -/
theorem cutKind_ne_cap_of_tail {u : P.CutDart} (hu : P.discTail s A I u) : P.cutKind u ≠ .cap := by
  rcases u with x | q | r
  · obtain ⟨p, -, -, -, rfl⟩ := hu
    intro e
    have := P.count_eq_zero_of_cap p.1 e
    have := p.2.2
    omega
  · intro e
    have := P.count_eq_zero_of_cap q.1 e
    have := q.2.2
    omega
  · simp [cutKind]

/-- No point of the parallel is near a head on a cap. -/
theorem cutKind_ne_cap_of_head {u : P.CutDart} (hu : P.discHead s A I u) : P.cutKind u ≠ .cap := by
  rcases u with x | q | r
  · obtain ⟨p, -, -, -, hp⟩ :
        ∃ p, A p ∧ ¬ P.IsCutRim A I p ∧ s p = true ∧ p.place = P.flipGap x := hu
    intro e
    have h1 := P.count_eq_zero_of_cap x.1 e
    have hp1 : p.1 = C.flip x.1 := congrArg (fun y : Place P.count => y.1) hp
    have := p.2.2
    have h2 : P.count p.1 = 0 := by rw [hp1, P.count_flip, h1]
    omega
  · intro e
    have := P.count_eq_zero_of_cap q.1 e
    have := q.2.2
    omega
  · simp [cutKind]

/-- A run that reaches a dart goes on to a tail. -/
private def GoesToTail (P : C.Pattern) (s : Point P.count → Bool) (A I : Point P.count → Prop)
    (u : P.CutDart) : Prop :=
  ∀ n, (∀ j < n, P.discBand s A I (P.cutNext^[j] u)) → ¬ P.discBand s A I (P.cutNext^[n] u) →
    P.discTail s A I (P.cutNext^[n] u)

/-- A dart goes to a tail if it is one or if its successor does. -/
private theorem GoesToTail.intro {u : P.CutDart} (h₀ : ¬ P.discBand s A I u → P.discTail s A I u)
    (h₁ : P.discBand s A I u → GoesToTail P s A I (P.cutNext u)) : GoesToTail P s A I u := by
  rintro (_ | n) hb hn
  · exact h₀ hn
  · exact h₁ (hb 0 n.succ_pos) n (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)) hn

/-- The rim has a side on the disc's upper sheet at a dart crossing downwards. -/
private def AtLake (P : C.Pattern) (s : Point P.count → Bool) (A I : Point P.count → Prop)
    (u : P.CutDart) : Prop :=
  ∃ r a, u = .beside r ∧ A a ∧ P.IsCutRim A I a ∧ s a = false ∧ P.gapBefore a = (P.arc r).place

namespace IsCutBandDisc

variable (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)

include h hs

/-- The band is seen alike from glued regions. -/
theorem band_glue {u : P.CutDart} (hu : P.discBand s A I u) : P.discBand s A I (P.cutGlue u) := by
  rcases u with x | r | r
  · obtain ⟨p, hp, hx⟩ := hu
    by_cases hk : C.kind x.1 = .glued
    · have hkp : C.kind p.1 = .glued := by
        rw [← hk, ← hx]
        cases h3 : s p <;> simp [upperGap, h3, Point.place, gapBefore]
      simp only [cutGlue, if_pos hk]
      exact ⟨P.gluePoint p, (isCutRim_congr (circleSetoid_right _ _ p)).1 hp,
        by rw [upperGap_gluePoint hs hkp, hx]; rfl⟩
    · simp only [cutGlue, if_neg hk]
      exact ⟨p, hp, hx⟩
  · by_cases hk : C.kind r.1 = .glued
    · simp only [cutGlue, if_pos hk]
      have hkq : C.kind (P.arc r).1 = .glued := (P.kind_arc r).trans hk
      rcases hu with ⟨hd, hA⟩ | ⟨p, hup, hp, hn⟩
      · refine Or.inl ⟨?_, hA.symm.imp (fun ha => ?_) fun ha => ?_⟩
        · rw [hs.glue _ hkq, hs.arc, Bool.not_not]
          exact hd
        · rw [← P.arc_gluePoint, h.arc]
          exact ha
        · rw [P.gluePoint_gluePoint, h.arc]
          exact ha
      · obtain ⟨a, b, ha, hb, hd', he⟩ := (upperGap_of_up hup) ▸ h.strip_of_frontier hs hn
        obtain rfl := Pattern.place_injective ha
        obtain rfl := eq_of_gapBefore_eq (hb.trans hp)
        have hka : C.kind (P.arc a).1 = .glued := by rw [← hd', hkq]
        have hka' : C.kind a.1 = .glued := (P.kind_arc a).symm.trans hka
        refine Or.inr ⟨P.gluePoint (P.arc a), ?_, ?_, ?_⟩
        · rw [hs.glue _ hka, hs.arc, hup]; rfl
        · refine place_gluePoint_eq hkq ((P.gapBefore_eq_iff).2 ?_).symm
          exact ⟨hd'.symm, by simp only [Point.place, Fin.val_succ]; omega⟩
        · rw [P.gluePoint_gluePoint, h.arc, h.side_arc, ← P.arc_gluePoint, h.arc, h.side_arc]
          exact hn.symm
    · simp only [cutGlue, if_neg hk]
      exact hu
  · exact hu

/-- The darts with points near heads are off the band. -/
theorem not_band_of_head {u : P.CutDart} (hu : P.discHead s A I u) : ¬ P.discBand s A I u := by
  rcases u with x | r | r
  · rintro ⟨p', hr, hx⟩
    exact h.not_band_of_tail hs hu ⟨P.flipPoint p',
      (isCutRim_congr (circleSetoid_left _ _ p')).1 hr,
      by rw [upperGap_flipPoint hs, hx]; rfl⟩
  · rintro (⟨hd, hA⟩ | hW)
    · obtain ⟨a, hA', hr, hg, ha, har⟩ := hu
      have hu' : P.upperGap s a = P.upperGap s (P.arc r) := by
        rw [upperGap_of_down ha, upperGap_of_up (by rw [hs.arc, hd]; rfl), har]
      have hne : P.arc r ≠ a := fun e => by
        rw [← e, hs.arc, hd] at ha
        exact Bool.noConfusion ha
      rcases hA with hA | hA
      · exact hne (h.apart a _ hA' hr ((h.arc r).2 hA) hu')
      · by_cases hk : C.kind a.1 = .glued
        · have hkr : C.kind (P.arc r).1 = .glued := by
            rw [← show a.1 = (P.arc r).1 from ((P.gapBefore_eq_iff).1 har).1, hk]
          refine hne (P.gluePoint.injective (h.apart (P.gluePoint a) _ (h.mem a hg).2
            ((isCutRim_congr (circleSetoid_right _ _ a)).1 hr)
            (by rw [← P.arc_gluePoint, h.arc]; exact hA) ?_))
          rw [upperGap_gluePoint hs hk, upperGap_gluePoint hs hkr, hu']
        · rw [P.gluePoint_eq_self (fun e => hk ?_)] at hA
          · exact hne (h.apart a _ hA' hr ((h.arc r).2 hA) hu')
          · rw [show a.1 = (P.arc r).1 from ((P.gapBefore_eq_iff).1 har).1]
            exact (P.kind_arc r).trans e
    · exact h.not_band_of_tail hs hu hW
  · exact fun hW => h.not_band_of_tail hs hu (Or.inr hW)

/-- The disc runs from the upper end of one of its sides to a tail. -/
private theorem goesToTail_seg {b : Point P.count} (hb : A b) (hg : I b)
    (hu : s b = true) : GoesToTail P s A I (.seg b.place) := by
  by_cases hr : P.IsCutRim A I b
  swap
  · exact .intro (fun _ => ⟨b, hb, hr, hu, rfl⟩)
      fun hband => absurd hband (h.not_band_of_tail hs ⟨b, hb, hr, hu, rfl⟩)
  · obtain ⟨q, hq⟩ := h.exists_above hs hr hu
    refine .intro (fun hn => absurd ⟨b, hr, upperGap_of_up hu⟩ hn) fun _ => ?_
    rw [P.cutNext_seg_eq_along (q := q) ((P.gapBefore_eq_iff).1 hq.symm).1
      ((P.gapBefore_eq_iff).1 hq.symm).2]
    exact .intro (fun _ => ⟨b, hb, hr, hg, hu, hq⟩)
      fun hband => absurd hband (h.not_band_of_tail hs ⟨b, hb, hr, hg, hu, hq⟩)

/-- The disc runs along one of its sides to a tail. -/
private theorem goesToTail_along {a : Point P.count} (ha : A a) (hg : I a)
    (hd : s a = false) : GoesToTail P s A I (.along a) :=
  .intro (fun hn => absurd (Or.inl ⟨hd, Or.inl ha⟩) hn) fun _ =>
    h.goesToTail_seg hs ((h.arc a).2 ha) ((h.side_arc a).2 hg)
      (by rw [hs.arc, hd]; rfl)

omit h in
/-- The lake after a point above the rim. -/
private theorem atLake_of_place_eq (hflip : ∀ q, A (P.flipPoint q) ↔ A q) {r p : Point P.count}
    (hp : A p) (hr : P.IsCutRim A I p) (hu : s p = true) (hpr : p.place = P.gapBefore r) :
    AtLake P s A I (P.cutNext (.beside r)) := by
  refine ⟨P.arc (P.flipPoint r), P.flipPoint p, rfl, (hflip p).2 hp,
    (isCutRim_congr (circleSetoid_left _ _ p)).1 hr, by rw [hs.flip, hu]; rfl, ?_⟩
  rw [← flipGap_place, hpr, P.arc_arc, ← P.flipGap_flipGap (P.flipPoint r).place, flipGap_place,
    P.flipPoint_flipPoint]

/-- Along the lake the disc runs beside frontier sides to a tail. -/
private theorem goesToTail_lake {u : P.CutDart} (hu : AtLake P s A I u) : GoesToTail P s A I u := by
  intro n
  induction n generalizing u with
  | zero =>
    intro _ hn
    obtain ⟨r, a, rfl, ha, hr, hd, hpr⟩ := hu
    by_cases hg : I a
    · exact ⟨a, ha, hr, hg, hd, hpr⟩
    · obtain ⟨p, q, hp, hq, h1, h2⟩ := upperGap_of_down hd ▸ h.strip a ha hg
      obtain rfl := eq_of_gapBefore_eq hq
      obtain rfl := Pattern.place_injective (hp.trans hpr)
      refine absurd
        ⟨P.arc q, by rw [hs.arc, hd]; rfl, ?_, Or.inl ⟨(h.arc q).2 ha, fun hh => hg ?_⟩⟩ hn
      · refine ((P.gapBefore_eq_iff).2 ⟨?_, ?_⟩).symm
        · rw [P.arc_arc] at h1
          exact h1.symm
        · rw [P.arc_arc] at h2
          simp only [Point.place, Fin.val_succ]
          omega
      · exact (h.side_arc q).1 hh
  | succ n ih =>
    intro hb hn
    refine ih ?_ (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj)) hn
    obtain ⟨r, a, rfl, ha, hr, hd, hpr⟩ := hu
    obtain ⟨p, hup, hp, hne⟩ : P.IsWSide s A I r := hb 0 n.succ_pos
    have hg : ¬ I a := fun hg =>
      h.not_band_of_tail hs (u := .beside r) ⟨a, ha, hr, hg, hd, hpr⟩ ⟨p, hup, hp, hne⟩
    obtain ⟨p', q, hp', hq, h1, h2⟩ := upperGap_of_down hd ▸ h.strip a ha hg
    obtain rfl := eq_of_gapBefore_eq hq
    obtain rfl := Pattern.place_injective (hp'.trans hpr)
    rw [P.arc_arc] at h1 h2
    have he : p = P.arc q := Pattern.place_injective <| hp.trans <| (P.gapBefore_eq_iff).2
      ⟨h1.symm, by simp only [Point.place, Fin.val_succ]; omega⟩
    subst he
    exact atLake_of_place_eq hs h.flip ((h.arc q).2 ha)
      ⟨_, Setoid.refl' _ _, h.frontier_arc ⟨ha, hg⟩⟩ hup hp

/-- **After a head the run goes on to a tail.** -/
theorem tail_of_run {u : P.CutDart} (hu : P.discHead s A I u) {n : ℕ}
    (hb : ∀ j < n, P.discBand s A I (P.cutNext^[j + 1] u))
    (hn : ¬ P.discBand s A I (P.cutNext^[n + 1] u)) : P.discTail s A I (P.cutNext^[n + 1] u) := by
  refine (show GoesToTail P s A I (P.cutNext u) from ?_) n hb hn
  rcases u with x | r | r
  · obtain ⟨p, hA, hi, hup, hp⟩ :
        ∃ p, A p ∧ ¬ P.IsCutRim A I p ∧ s p = true ∧ p.place = P.flipGap x := hu
    have hgap : P.gapBefore (P.flipPoint p) = x := by rw [← flipGap_place, hp, flipGap_flipGap]
    rw [P.cutNext_seg_eq_along ((P.gapBefore_eq_iff).1 hgap).1 ((P.gapBefore_eq_iff).1 hgap).2]
    exact h.goesToTail_along hs ((h.flip p).2 hA)
      (h.side_of_not_isCutRim hA hi (circleSetoid_left _ _ p))
      (by rw [hs.flip, hup]; rfl)
  · obtain ⟨a, hA, hr, hg, hd, ha⟩ := hu
    show GoesToTail P s A I (.seg (P.arc r).place)
    refine .intro (fun hn => absurd ⟨a, hr, (upperGap_of_down hd).trans ha⟩ hn) fun _ => ?_
    rw [P.cutNext_seg_eq_along ((P.gapBefore_eq_iff).1 ha).1 ((P.gapBefore_eq_iff).1 ha).2]
    exact h.goesToTail_along hs hA hg hd
  · obtain ⟨p, hA, hr, -, hup, hp⟩ := hu
    exact h.goesToTail_lake hs (atLake_of_place_eq hs h.flip hA hr hup hp)

end IsCutBandDisc

variable (P s A I)

/-- The tails of the parallel in the complex cut along the surface. -/
def discTailMark (d : Fin (C.cut P).size) : Prop :=
  P.discTail s A I ((cutEquiv P).symm d)

/-- The heads of the parallel in the complex cut along the surface. -/
def discHeadMark (d : Fin (C.cut P).size) : Prop :=
  P.discHead s A I ((cutEquiv P).symm d)

/-- The band of the parallel in the complex cut along the surface. -/
def discBandMark (d : Fin (C.cut P).size) : Prop :=
  P.discBand s A I ((cutEquiv P).symm d)

variable {P s A I}

/-- **The marking of a band disc is a run marking.** -/
theorem IsCutBandDisc.isRunMarking (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s) :
    (C.cut P).IsRunMarking (P.discBandMark s A I) (P.discTailMark s A I)
      (P.discHeadMark s A I) := by
  have hflip : ∀ d, P.discTailMark s A I ((C.cut P).flip d) ↔ P.discHeadMark s A I d := fun d => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp only [discTailMark, discHeadMark, cut_flip, Equiv.symm_apply_apply]
    rfl
  have htail : ∀ {d}, P.discTailMark s A I d → ¬ P.discBandMark s A I d := fun hd =>
    h.not_band_of_tail hs hd
  have hhead : ∀ {d}, P.discHeadMark s A I d → ¬ P.discBandMark s A I d := by
    intro d hd hb
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp only [discBandMark, discHeadMark, Equiv.symm_apply_apply] at hd hb
    exact h.not_band_of_head hs hd hb
  refine isRunMarking_of_tail_firstReturn htail hhead ?_ hflip ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    have hu : P.discHead s A I u := by simpa [discHeadMark] using hd
    have hnext : ∀ n, ((C.cut P).next ^ n) (cutEquiv P u) = cutEquiv P (P.cutNext^[n] u) :=
      fun n => by rw [Perm.coe_pow, iterate_cut_next]
    set K := returnTime (C.cut P).next (fun e => ¬ P.discBandMark s A I e)
      ⟨cutEquiv P u, hhead hd⟩ with hK
    show P.discTailMark s A I (((C.cut P).next ^ (K + 1)) (cutEquiv P u))
    rw [hnext, discTailMark, Equiv.symm_apply_apply]
    refine h.tail_of_run hs hu (fun j hj => not_not.1 fun hn => ?_) ?_
    · refine not_mem_of_le_returnTime (π := (C.cut P).next)
        (P := fun e => ¬ P.discBandMark s A I e) (a := ⟨cutEquiv P u, hhead hd⟩) (Nat.succ_pos j)
        hj ?_
      rwa [hnext, discBandMark, Equiv.symm_apply_apply]
    · have := (firstReturn (C.cut P).next (fun e => ¬ P.discBandMark s A I e)
        ⟨cutEquiv P u, hhead hd⟩).2
      simp only [firstReturn, hnext, discBandMark, Equiv.symm_apply_apply] at this
      exact this
  · intro d hd
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cut_kind] at hd
    simp only [discTailMark, discHeadMark, cut_glue, Equiv.symm_apply_apply]
    exact ⟨h.discHead_of_discTail_cutGlue hs hd, h.discTail_cutGlue hs hd⟩
  · intro d
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    simp only [discBandMark, cut_glue, Equiv.symm_apply_apply]
    exact ⟨fun hb => P.cutGlue_cutGlue u ▸ h.band_glue hs hb, h.band_glue hs⟩
  · intro d hd ht
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cut_kind] at hd
    simp only [discTailMark, Equiv.symm_apply_apply] at ht
    exact cutKind_ne_cap_of_tail ht hd
  · intro d hd ht
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cut_kind] at hd
    simp only [discHeadMark, Equiv.symm_apply_apply] at ht
    exact cutKind_ne_cap_of_head ht hd

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
