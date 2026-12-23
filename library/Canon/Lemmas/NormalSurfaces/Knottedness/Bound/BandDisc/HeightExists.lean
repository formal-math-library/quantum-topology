/-
Heights exist beside a band disc whose parallel separates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Height
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CutExact
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeastFacts
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.CutSpherical
import Canon.Lemmas.NormalSurfaces.Knottedness.RunSign

/-!
# Heights from a parallel that separates

When the parallel of a band disc in the cut complex is connected and bounds in the lakes it has
zero class there: it is the change of an integer on the vertices. At a point of the surface there is
a vertex of each of the two copies. Its integer, raised by one when the disc reaches that copy at
its rim, is the height of the copy.

## Main results

* `PatternedComplex.Pattern.IsCutBandDisc.exists_height`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I : Point P.count → Prop}

open Classical in
/-- One when the disc reaches the gap at its rim from another point than the given one. -/
private noncomputable def rimTerm (P : C.Pattern) (s : Point P.count → Bool)
    (A I : Point P.count → Prop) (q : Point P.count) (x : Place P.count) : ℤ :=
  if ∃ p, p ≠ q ∧ A p ∧ P.IsCutRim A I p ∧ P.upperGap s p = x then 1 else 0

/-- The height of the copy on the side `t`. -/
private noncomputable def copyHeight (s : Point P.count → Bool) (A I : Point P.count → Prop)
    (g : Fin (C.cut P).size → ℤ) (t : Point P.count → Bool) (q : Point P.count) : ℤ :=
  g (cutEquiv P (if t q then .seg q.place else .along q)) + rimTerm P s A I q (P.upperGap t q)

open Classical in
/-- The crossings of a dart of the cut complex with the parallel, with signs. -/
private noncomputable def discStep (P : C.Pattern) (s : Point P.count → Bool)
    (A I : Point P.count → Prop) (u : P.CutDart) : ℤ :=
  (if P.discTail s A I u then 1 else 0) - if P.discHead s A I u then 1 else 0

/-- The place of a point is not the gap before it. -/
private theorem place_ne_gapBefore (p : Point P.count) : p.place ≠ P.gapBefore p := fun e =>
  ne_of_place_eq_gapBefore e rfl

/-- The rim points above the gap after a point. -/
private theorem rimTerm_place_iff (q : Point P.count) :
    (∃ p, p ≠ q ∧ A p ∧ P.IsCutRim A I p ∧ P.upperGap s p = q.place) ↔
      ∃ p, (A p ∧ P.IsCutRim A I p) ∧ s p = false ∧ P.gapBefore p = q.place := by
  refine ⟨fun ⟨p, hne, hA, hr, hx⟩ => ?_, fun ⟨p, ⟨hA, hr⟩, hd, hx⟩ =>
    ⟨p, fun e => place_ne_gapBefore q (e ▸ hx).symm, hA, hr, (upperGap_of_down hd).trans hx⟩⟩
  cases hp : s p
  · exact ⟨p, ⟨hA, hr⟩, hp, (upperGap_of_down hp).symm.trans hx⟩
  · exact absurd (place_injective ((upperGap_of_up hp).symm.trans hx)) hne

/-- The rim points below the gap before a point. -/
private theorem rimTerm_gapBefore_iff (q : Point P.count) :
    (∃ p, p ≠ q ∧ A p ∧ P.IsCutRim A I p ∧ P.upperGap s p = P.gapBefore q) ↔
      ∃ p, (A p ∧ P.IsCutRim A I p) ∧ s p = true ∧ p.place = P.gapBefore q := by
  refine ⟨fun ⟨p, hne, hA, hr, hx⟩ => ?_, fun ⟨p, ⟨hA, hr⟩, hu, hx⟩ =>
    ⟨p, fun e => place_ne_gapBefore q (e ▸ hx), hA, hr, (upperGap_of_up hu).trans hx⟩⟩
  cases hp : s p
  · exact absurd (eq_of_gapBefore_eq ((upperGap_of_down hp).symm.trans hx)) hne
  · exact ⟨p, ⟨hA, hr⟩, hp, (upperGap_of_up hp).symm.trans hx⟩

section Vertex

variable {g : Fin (C.cut P).size → ℤ}
  (hg : ∀ d e, (C.cut P).vertexSetoid d e → g d = g e)
include hg

/-- A vertex seen from both ends of an edge. -/
private theorem value_flip (q : Point P.count) :
    g (cutEquiv P (.seg q.place)) = g (cutEquiv P (.along (P.flipPoint q))) := by
  refine hg _ _ (Relation.EqvGen.rel _ _ (Or.inl ?_))
  rw [cut_rot]
  refine congrArg (cutEquiv P) (P.cutNext_seg_eq_along (P.fst_flipPoint q) ?_).symm
  have := q.2.2
  rw [val_flipPoint]
  simp only [Point.place, Fin.val_succ]
  omega

/-- A side of a cut starts at the vertex after the other end of its arc. -/
private theorem value_beside (r : Point P.count) :
    g (cutEquiv P (.beside r)) = g (cutEquiv P (.seg (P.arc r).place)) :=
  hg _ _ (Relation.EqvGen.rel _ _ (Or.inl (cut_rot P (.beside r)).symm))

/-- A vertex seen from the glued region. -/
private theorem value_glue (p : Point P.count) (hk : C.kind p.1 = .glued) :
    g (cutEquiv P (.along p)) = g (cutEquiv P (.seg (P.gluePoint p).place)) := by
  refine hg _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(cut_kind P _).trans hk, ?_⟩))
  rw [cut_glue, cut_next]
  simp only [cutGlue, if_pos hk, cutNext, P.arc_gluePoint, P.arc_arc]

/-- The vertices of the complex are vertices of the cut complex. -/
private theorem value_vertex {d e : Fin C.size} (hde : C.vertexSetoid d e) :
    g (cutEquiv P (.seg ⟨d, 0⟩)) = g (cutEquiv P (.seg ⟨e, 0⟩)) := by
  induction hde with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨hx, rfl⟩
    · refine hg _ _ (Relation.EqvGen.rel _ _ (Or.inl ?_))
      rw [cut_rot]
      exact congrArg (cutEquiv P) (P.cutNext_seg_eq_seg (y := ⟨C.rot x, 0⟩)
        (by simp [P.count_flip]) (C.next_flip x).symm rfl).symm
    · refine hg _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(cut_kind P _).trans hx, ?_⟩))
      rw [cut_glue, cut_next]
      simp only [cutGlue, if_pos hx]
      exact congrArg (cutEquiv P) (P.cutNext_seg_eq_seg (y := ⟨C.next (C.glue x), 0⟩)
        (by simp [P.count_glue]) rfl rfl).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s) {t : Point P.count → Bool}
  (ht : P.IsCoorientation t)
  (hgw : ∀ u, g (cutEquiv P (P.cutNext u)) = g (cutEquiv P u) + discStep P s A I u)

include h hs ht

/-- A copy has one height seen from both ends of an edge. -/
private theorem copyHeight_flipPoint (q : Point P.count) :
    copyHeight s A I g t (P.flipPoint q) = copyHeight s A I g t q := by
  classical
  have hiff : (∃ p, p ≠ P.flipPoint q ∧ A p ∧ P.IsCutRim A I p ∧
        P.upperGap s p = P.upperGap t (P.flipPoint q)) ↔
      ∃ p, p ≠ q ∧ A p ∧ P.IsCutRim A I p ∧ P.upperGap s p = P.upperGap t q := by
    rw [upperGap_flipPoint ht]
    constructor <;> rintro ⟨p, hne, hA, hr, hx⟩ <;>
      refine ⟨P.flipPoint p, fun e => hne ?_, (h.flip p).2 hA,
        (isCutRim_congr (StateCircles.circleSetoid_left _ _ p)).1 hr, ?_⟩
    · rw [← e, flipPoint_flipPoint]
    · rw [upperGap_flipPoint hs, hx, flipGap_flipGap]
    · exact P.flipPoint.injective e
    · rw [upperGap_flipPoint hs, hx]
  simp only [copyHeight, rimTerm, hiff, ht.flip]
  refine congrArg (· + _) ?_
  cases t q
  · simpa [flipPoint_flipPoint] using value_flip hg (P.flipPoint q)
  · simpa using (value_flip hg q).symm

include hgw

omit ht in
/-- Along a side of a cut the height is kept. -/
private theorem value_side (r : Point P.count) :
    g (cutEquiv P (.along r)) + rimTerm P s A I r (P.gapBefore r) =
      g (cutEquiv P (.seg (P.arc r).place)) + rimTerm P s A I (P.arc r) (P.arc r).place := by
  classical
  have hnext := hgw (.beside r)
  rw [show P.cutNext (.beside r) = .beside (P.arc (P.flipPoint r)) from rfl, value_beside hg,
    P.arc_arc, value_flip hg (P.flipPoint r), flipPoint_flipPoint, value_beside hg] at hnext
  -- frontier points at the two ends lie across one strip
  have hfr : (∃ p, A p ∧ ¬ I p ∧ s p = false ∧ P.gapBefore p = (P.arc r).place) ↔
      ∃ p, A p ∧ ¬ I p ∧ s p = true ∧ p.place = P.gapBefore r := by
    constructor
    · rintro ⟨p, hA, hI, hd, hx⟩
      obtain ⟨a, b, ha, hb, hdd, hn⟩ := (upperGap_of_down hd).trans hx ▸ h.strip p hA hI
      obtain rfl := place_injective ha
      obtain rfl := eq_of_gapBefore_eq (hb.trans hx.symm)
      rw [P.arc_arc] at hdd hn
      refine ⟨P.arc b, (h.arc b).2 hA, fun e => hI ((h.side_arc b).1 e),
        by rw [hs.arc, hd]; rfl, Place.ext_val hdd ?_⟩
      simpa [Point.place, gapBefore] using hn
    · rintro ⟨p, hA, hI, hu, hx⟩
      obtain ⟨a, b, ha, hb, hdd, hn⟩ := (upperGap_of_up hu).trans hx ▸ h.strip p hA hI
      obtain rfl := place_injective (ha.trans hx.symm)
      obtain rfl := eq_of_gapBefore_eq hb
      refine ⟨P.arc a, (h.arc a).2 hA, fun e => hI ((h.side_arc a).1 e),
        by rw [hs.arc, hu]; rfl, Place.ext_val hdd.symm ?_⟩
      simpa [Point.place, gapBefore] using hn.symm
  have htail : P.discTail s A I (.beside r) ↔
      ∃ p, A p ∧ P.IsCutRim A I p ∧ I p ∧ s p = false ∧ P.gapBefore p = (P.arc r).place :=
    Iff.rfl
  have hhead : P.discHead s A I (.beside r) ↔
      ∃ p, A p ∧ P.IsCutRim A I p ∧ I p ∧ s p = true ∧ p.place = P.gapBefore r :=
    Iff.rfl
  have hrim : ∀ {p}, A p → ¬ I p → P.IsCutRim A I p := fun {p} hA hI =>
    ⟨p, Setoid.refl' _ p, hA, hI⟩
  simp only [discStep, htail, hhead] at hnext
  simp only [rimTerm, rimTerm_place_iff, rimTerm_gapBefore_iff]
  rw [hnext]
  by_cases ha : ∃ p, (A p ∧ P.IsCutRim A I p) ∧ s p = false ∧ P.gapBefore p = (P.arc r).place
  · obtain ⟨p, ⟨hA, hr⟩, hd, hx⟩ := id ha
    by_cases hI : I p
    · rw [if_pos ha, if_pos ⟨p, hA, hr, hI, hd, hx⟩]
      by_cases hb : ∃ p, (A p ∧ P.IsCutRim A I p) ∧ s p = true ∧ p.place = P.gapBefore r
      · obtain ⟨q, ⟨hA', hr'⟩, hu, hy⟩ := id hb
        by_cases hI' : I q
        · rw [if_pos hb, if_pos ⟨q, hA', hr', hI', hu, hy⟩]
          ring
        · obtain ⟨p', -, hI'', -, hx'⟩ := hfr.2 ⟨q, hA', hI', hu, hy⟩
          exact absurd (eq_of_gapBefore_eq (hx'.trans hx.symm) ▸ hI) hI''
      · rw [if_neg hb, if_neg fun ⟨q, hA', hr', _, hu, hy⟩ => hb ⟨q, ⟨hA', hr'⟩, hu, hy⟩]
        ring
    · obtain ⟨q, hA', hI', hu, hy⟩ := hfr.1 ⟨p, hA, hI, hd, hx⟩
      have hb : ∃ p, (A p ∧ P.IsCutRim A I p) ∧ s p = true ∧ p.place = P.gapBefore r :=
        ⟨q, ⟨hA', hrim hA' hI'⟩, hu, hy⟩
      have hT : ¬ ∃ p, A p ∧ P.IsCutRim A I p ∧ I p ∧ s p = false ∧
          P.gapBefore p = (P.arc r).place := fun ⟨p', _, _, hI'', _, hx'⟩ =>
        hI (eq_of_gapBefore_eq (hx'.trans hx.symm) ▸ hI'')
      have hH : ¬ ∃ p, A p ∧ P.IsCutRim A I p ∧ I p ∧ s p = true ∧ p.place = P.gapBefore r :=
        fun ⟨q', _, _, hI'', _, hy'⟩ => hI' (place_injective (hy'.trans hy.symm) ▸ hI'')
      rw [if_pos ha, if_pos hb, if_neg hT, if_neg hH]
      ring
  · rw [if_neg ha, if_neg fun ⟨p, hA, hr, _, hd, hx⟩ => ha ⟨p, ⟨hA, hr⟩, hd, hx⟩]
    by_cases hb : ∃ p, (A p ∧ P.IsCutRim A I p) ∧ s p = true ∧ p.place = P.gapBefore r
    · obtain ⟨q, ⟨hA', hr'⟩, hu, hy⟩ := id hb
      by_cases hI' : I q
      · rw [if_pos hb, if_pos ⟨q, hA', hr', hI', hu, hy⟩]
        ring
      · obtain ⟨p, hA, hI, hd, hx⟩ := hfr.2 ⟨q, hA', hI', hu, hy⟩
        exact absurd ⟨p, ⟨hA, hrim hA hI⟩, hd, hx⟩ ha
    · rw [if_neg hb, if_neg fun ⟨q, hA', hr', _, hu, hy⟩ => hb ⟨q, ⟨hA', hr'⟩, hu, hy⟩]
      ring

/-- A copy of a curve has one height. -/
private theorem copyHeight_arc (q : Point P.count) :
    copyHeight s A I g t (P.arc q) = copyHeight s A I g t q := by
  have key : ∀ r, t r = false →
      copyHeight s A I g t (P.arc r) = copyHeight s A I g t r := fun r hr => by
    have ha : t (P.arc r) = true := by rw [ht.arc, hr]; rfl
    simp only [copyHeight, upperGap_of_down hr, upperGap_of_up ha, ha, hr, if_true,
      Bool.false_eq_true, if_false]
    exact (value_side hg h hs hgw r).symm
  cases hq : t q
  · exact key q hq
  · have := key (P.arc q) (by rw [ht.arc, hq]; rfl)
    rwa [P.arc_arc, eq_comm] at this

omit hgw in
/-- The height is kept across a side away from the frontier. -/
private theorem copyHeight_gluePoint (q : Point P.count)
    (hn : ¬ P.IsBesideFrontier s A I q (P.upperGap t q)) :
    copyHeight s A I g t (P.gluePoint q) = copyHeight s A I g t q := by
  classical
  by_cases hk : C.kind q.1 = .glued
  swap
  · rw [P.gluePoint_eq_self hk]
  have hg' : C.kind (P.gluePoint q).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hk]
  have hgap : ∀ (t : Point P.count → Bool) p, (P.upperGap t p).1 = p.1 := fun t p => by
    cases hp : t p
    · rw [upperGap_of_down hp]; rfl
    · rw [upperGap_of_up hp]; rfl
  -- a rim point across the side is one of the disc, as it is not frontier
  have hiff : (∃ p, p ≠ P.gluePoint q ∧ A p ∧ P.IsCutRim A I p ∧
        P.upperGap s p = P.upperGap t (P.gluePoint q)) ↔
      ∃ p, p ≠ q ∧ A p ∧ P.IsCutRim A I p ∧ P.upperGap s p = P.upperGap t q := by
    constructor
    · rintro ⟨p, hne, hA, hr, hx⟩
      have hkp : C.kind p.1 = .glued := by
        rw [← hgap s p, hx, hgap, hg']
      have hne' : P.gluePoint p ≠ q := fun e => hne (by rw [← e, gluePoint_gluePoint])
      have hx' : P.upperGap s (P.gluePoint p) = P.upperGap t q := by
        rw [upperGap_gluePoint hs hkp, hx, upperGap_gluePoint ht hk, glueGap_glueGap]
      have hI : I p := by_contra fun hI =>
        hn ⟨_, hne', hx', Or.inr (by rw [gluePoint_gluePoint]; exact ⟨hA, hI⟩)⟩
      exact ⟨_, hne', (h.mem p hI).2,
        (isCutRim_congr (StateCircles.circleSetoid_right _ _ p)).1 hr, hx'⟩
    · rintro ⟨p, hne, hA, hr, hx⟩
      have hkp : C.kind p.1 = .glued := by rw [← hgap s p, hx, hgap, hk]
      have hI : I p := by_contra fun hI => hn ⟨p, hne, hx, Or.inl ⟨hA, hI⟩⟩
      exact ⟨_, fun e => hne (P.gluePoint.injective e), (h.mem p hI).2,
        (isCutRim_congr (StateCircles.circleSetoid_right _ _ p)).1 hr,
        by rw [upperGap_gluePoint hs hkp, hx, upperGap_gluePoint ht hk]⟩
  simp only [copyHeight, rimTerm, hiff, ht.glue q hk]
  refine congrArg (· + _) ?_
  cases t q
  · simpa using (value_glue hg q hk).symm
  · have := value_glue hg _ hg'
    rw [gluePoint_gluePoint] at this
    simpa using this

omit hg ht in
open Classical in
/-- Across the gap at the rim the heights differ by the discs that reach it from the other side. -/
private theorem copyHeight_above {p q : Point P.count} (hr : P.IsCutRim A I p) (hne : q ≠ p)
    (hx : P.upperGap t q = P.upperGap s p) :
    copyHeight s A I g t q + (if A q ∧ P.upperGap s q = P.upperGap s p then 1 else 0) =
      copyHeight s A I g s p + if A p then 1 else 0 := by
  classical
  have hrim : ∀ b, A b → P.upperGap s b = P.upperGap s p → P.IsCutRim A I b := fun b hb he => by
    by_contra hi
    obtain ⟨a, ha, haA, haI⟩ := hr
    obtain ⟨c, hc, hcA, hac⟩ := h.exists_facing hs hb hi ha he.symm
    obtain rfl := h.apart a c haA ⟨a, Setoid.refl' _ _, haA, haI⟩ hcA hac
    exact hi ⟨c, hc, haA, haI⟩
  -- the gap has only the two neighbours
  have hother : ∀ r, r ≠ p → P.upperGap s r = P.upperGap s p → r = q := fun r hrp hr' => by
    cases hu : s p <;> cases hv : t q <;> cases hw : s r
    all_goals simp only [upperGap, hu, hv, hw, if_true, if_false, Bool.false_eq_true] at hx hr'
    all_goals first
      | exact absurd (eq_of_gapBefore_eq hx) hne
      | exact absurd (place_injective hx) hne
      | exact absurd (eq_of_gapBefore_eq hr') hrp
      | exact absurd (place_injective hr') hrp
      | exact eq_of_gapBefore_eq (hr'.trans hx.symm)
      | exact place_injective (hr'.trans hx.symm)
  have hp : rimTerm P s A I p (P.upperGap s p) =
      if A q ∧ P.upperGap s q = P.upperGap s p then 1 else 0 := by
    refine if_congr ⟨fun ⟨p', hne', hA, _, hx'⟩ => ?_,
      fun ⟨hA, he⟩ => ⟨q, hne, hA, hrim q hA he, he⟩⟩ rfl rfl
    obtain rfl := hother p' hne' hx'
    exact ⟨hA, hx'⟩
  have hq : rimTerm P s A I q (P.upperGap t q) = if A p then 1 else 0 := by
    refine if_congr ⟨fun ⟨p', hne', hA, _, hx'⟩ => ?_, fun hA => ⟨p, Ne.symm hne, hA, hr, hx.symm⟩⟩
      rfl rfl
    obtain rfl : p' = p := by_contra fun e => hne' (hother p' e (hx'.trans hx))
    exact hA
  -- the parallel does not cross the segment above the rim
  have hzero : discStep P s A I (.seg (P.upperGap s p)) = 0 := by
    rw [discStep, if_neg, if_neg, sub_zero]
    · rintro ⟨p', hA, hi, hu, hp'⟩
      refine hi ((isCutRim_congr (StateCircles.circleSetoid_left _ _ p')).2
        (hrim _ ((h.flip p').2 hA) ?_))
      rw [upperGap_flipPoint hs, upperGap_of_up hu, hp']
      exact P.flipGap_flipGap _
    · rintro ⟨p', hA, hi, hu, hp'⟩
      exact hi (hrim p' hA (by rw [upperGap_of_up hu, hp']))
  have hend : ∀ a b : Point P.count, a.place = P.upperGap s p → P.gapBefore b = P.upperGap s p →
      g (cutEquiv P (.along b)) = g (cutEquiv P (.seg a.place)) := fun a b ha hb => by
    have := hgw (.seg (P.upperGap s p))
    rw [P.cutNext_seg_eq_along (q := b) ((P.gapBefore_eq_iff).1 hb).1
      ((P.gapBefore_eq_iff).1 hb).2, hzero, add_zero] at this
    rwa [ha]
  simp only [copyHeight, hq, hp]
  rw [add_right_comm, add_left_inj, add_left_inj]
  cases hu : s p <;> cases hv : t q
  · rw [upperGap_of_down hu, upperGap_of_down hv] at hx
    exact absurd (eq_of_gapBefore_eq hx) hne
  · rw [upperGap_of_up hv] at hx
    simpa using (hend q p hx (upperGap_of_down hu).symm).symm
  · rw [upperGap_of_down hv] at hx
    simpa using hend p q (upperGap_of_up hu).symm hx
  · rw [upperGap_of_up hu, upperGap_of_up hv] at hx
    exact absurd (place_injective hx) hne

end Vertex

open Classical in
/-- One when a point of the set with the given sign has the gap on its upper side. -/
private noncomputable def gapTerm (P : C.Pattern) (s : Point P.count → Bool)
    (B : Point P.count → Prop) (b : Bool) (x : Place P.count) : ℤ :=
  if ∃ p, B p ∧ s p = b ∧ P.upperGap s p = x then 1 else 0

/-- The upper gap of a point with a given sign. -/
private theorem exists_upperGap_iff (B : Point P.count → Prop) (x : Place P.count) :
    ((∃ p, B p ∧ s p = true ∧ P.upperGap s p = x) ↔ ∃ p, B p ∧ s p = true ∧ p.place = x) ∧
      ((∃ p, B p ∧ s p = false ∧ P.upperGap s p = x) ↔
        ∃ p, B p ∧ s p = false ∧ P.gapBefore p = x) :=
  ⟨exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun hu => by rw [upperGap_of_up hu],
    exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun hu => by rw [upperGap_of_down hu]⟩

/-- The term of a gap, by an equivalent condition. -/
private theorem gapTerm_eq_ite {B : Point P.count → Prop} {b : Bool} {x : Place P.count} {Q : Prop}
    {_ : Decidable Q} (h : (∃ p, B p ∧ s p = b ∧ P.upperGap s p = x) ↔ Q) :
    gapTerm P s B b x = if Q then 1 else 0 := by
  classical
  rw [gapTerm]
  exact if_congr h rfl rfl

open Classical in
/-- The points of a set with their signs, counted on the gaps. -/
private theorem sum_gapTerm (B : Point P.count → Prop) (d : Fin C.size) :
    ∑ x : Fin (P.count d + 1), (gapTerm P s B true ⟨d, x⟩ - gapTerm P s B false ⟨d, x⟩) =
      ∑ i : Fin (P.count d), sideSign (s ⟨d, i⟩) * if B ⟨d, i⟩ then 1 else 0 := by
  simp only [gapTerm, (exists_upperGap_iff _ _).1, (exists_upperGap_iff _ _).2]
  rw [Finset.sum_sub_distrib,
    Fin.sum_univ_succ
      (f := fun x => if ∃ p, B p ∧ s p = true ∧ p.place = ⟨d, x⟩ then (1 : ℤ) else 0),
    Fin.sum_univ_castSucc
      (f := fun x => if ∃ p, B p ∧ s p = false ∧ P.gapBefore p = ⟨d, x⟩ then (1 : ℤ) else 0)]
  rw [if_neg, if_neg, zero_add, add_zero, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : (∃ p, B p ∧ s p = true ∧ p.place = ⟨d, i.succ⟩) ↔ B ⟨d, i⟩ ∧ s ⟨d, i⟩ = true :=
      ⟨fun ⟨p, hB, hu, hp⟩ => by
        obtain rfl : p = ⟨d, i⟩ := place_injective hp
        exact ⟨hB, hu⟩, fun hB => ⟨_, hB.1, hB.2, rfl⟩⟩
    have h₂ : (∃ p, B p ∧ s p = false ∧ P.gapBefore p = ⟨d, i.castSucc⟩) ↔
        B ⟨d, i⟩ ∧ s ⟨d, i⟩ = false :=
      ⟨fun ⟨p, hB, hu, hp⟩ => by
        obtain rfl : p = ⟨d, i⟩ := eq_of_gapBefore_eq hp
        exact ⟨hB, hu⟩, fun hB => ⟨_, hB.1, hB.2, rfl⟩⟩
    simp only [h₁, h₂, sideSign]
    by_cases hB : B ⟨d, i⟩ <;> cases s ⟨d, i⟩ <;> simp [hB]
  · rintro ⟨p, -, -, hp⟩
    obtain ⟨h₁, h₂⟩ := (P.gapBefore_eq_iff).1 hp
    have := p.2.2
    have : P.count p.1 = P.count d := congrArg P.count h₁
    simp only [Fin.val_last] at h₂
    omega
  · rintro ⟨p, -, -, hp⟩
    simpa [Point.place] using congrArg (fun y : Place P.count => (y.2 : ℕ)) hp

open Classical in
/-- **The heights.** The parallel and the surface weighted by the difference of the heights have
zero class. -/
private theorem isNull_copyHeight (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)
    {g : Fin (C.cut P).size → ℤ} (hg : ∀ d e, (C.cut P).vertexSetoid d e → g d = g e)
    (hgw : ∀ u, g (cutEquiv P (P.cutNext u)) = g (cutEquiv P u) + discStep P s A I u) :
    C.IsNull fun d => ∑ i : Fin (P.count d), sideSign (s ⟨d, i⟩) *
      ((if A ⟨d, i⟩ then 1 else 0) + copyHeight s A I g s ⟨d, i⟩ -
        copyHeight s A I g (fun q => !s q) ⟨d, i⟩) := by
  classical
  refine ⟨fun d => g (cutEquiv P (.seg ⟨d, 0⟩)), fun d e hde => value_vertex hg hde, fun d => ?_⟩
  let a : Fin (P.count d + 1) → ℤ := fun x => g (cutEquiv P (.seg ⟨d, x⟩))
  let w : Fin (P.count d + 1) → ℤ := fun x => discStep P s A I (.seg ⟨d, x⟩)
  let T : Fin (P.count d + 1) → ℤ := fun x =>
    gapTerm P s (fun p => A p ∧ P.IsCutRim A I p) true ⟨d, x⟩
  let H : Fin (P.count d + 1) → ℤ := fun x =>
    gapTerm P s (fun p => A p ∧ P.IsCutRim A I p) false ⟨d, x⟩
  have hlast : g (cutEquiv P (.seg ⟨C.next d, 0⟩)) = a (Fin.last _) + w (Fin.last _) := by
    have := hgw (.seg ⟨d, Fin.last _⟩)
    rwa [P.cutNext_seg_eq_seg (y := ⟨C.next d, 0⟩) rfl rfl rfl] at this
  have halong : ∀ i : Fin (P.count d),
      g (cutEquiv P (.along ⟨d, i⟩)) = a i.castSucc + w i.castSucc := fun i => by
    have := hgw (.seg ⟨d, i.castSucc⟩)
    rwa [P.cutNext_seg_eq_along (q := ⟨d, i⟩) rfl rfl] at this
  have hdiff : ∀ i : Fin (P.count d), sideSign (s ⟨d, i⟩) *
      ((if A ⟨d, i⟩ then 1 else 0) + copyHeight s A I g s ⟨d, i⟩ -
        copyHeight s A I g (fun q => !s q) ⟨d, i⟩) =
      sideSign (s ⟨d, i⟩) * (if A ⟨d, i⟩ then 1 else 0) + a i.succ - a i.castSucc -
        w i.castSucc + H i.succ - T i.castSucc := fun i => by
    have h₁ : rimTerm P s A I ⟨d, i⟩ (Point.place (⟨d, i⟩ : Point P.count)) = H i.succ :=
      (gapTerm_eq_ite ((exists_upperGap_iff _ _).2.trans (rimTerm_place_iff _).symm)).symm
    have h₂ : rimTerm P s A I ⟨d, i⟩ (P.gapBefore ⟨d, i⟩) = T i.castSucc :=
      (gapTerm_eq_ite ((exists_upperGap_iff _ _).1.trans (rimTerm_gapBefore_iff _).symm)).symm
    have h₃ : g (cutEquiv P (.seg (Point.place (⟨d, i⟩ : Point P.count)))) = a i.succ := rfl
    cases hu : s ⟨d, i⟩
    · have hl : (fun q => !s q) ⟨d, i⟩ = true := by simp [hu]
      simp only [copyHeight, upperGap_of_down hu, upperGap_of_up (s := fun q => !s q) hl,
        hu, Bool.not_false, if_true,
        Bool.false_eq_true, if_false, h₁, h₂, h₃, halong, sideSign]
      ring
    · have hl : (fun q => !s q) ⟨d, i⟩ = false := by simp [hu]
      simp only [copyHeight, upperGap_of_up hu, upperGap_of_down (s := fun q => !s q) hl,
        hu, Bool.not_true, if_true,
        Bool.false_eq_true, if_false, h₁, h₂, h₃, halong, sideSign]
      ring
  have hinner : ∀ {p x}, A p ∧ P.IsCutRim A I p → P.upperGap s p = x →
      0 < x.2.1 ∧ x.2.1 < P.count x.1 := fun {p x} hp e => e ▸ h.upperGap_inner hs hp.2
  have hH : H 0 = 0 := if_neg fun ⟨p, hp, hd, hx⟩ =>
    lt_irrefl 0 (hinner hp hx).1
  have hT : T (Fin.last _) = 0 := if_neg fun ⟨p, hp, hu, hx⟩ =>
    lt_irrefl (P.count d) (hinner hp hx).2
  have hw : ∀ x, w x = gapTerm P s (fun p => A p ∧ ¬ P.IsCutRim A I p) true ⟨d, x⟩ -
      gapTerm P s (fun p => A p ∧ ¬ P.IsCutRim A I p) false ⟨d, x⟩ := by
    intro x
    refine congrArg₂ (· - ·)
      (gapTerm_eq_ite ((exists_upperGap_iff _ _).1.trans (Iff.symm ?_))).symm
      (gapTerm_eq_ite ((exists_upperGap_iff _ _).2.trans (Iff.symm ?_))).symm
    · exact ⟨fun ⟨p, a, b, c, e⟩ => ⟨p, ⟨a, b⟩, c, e⟩, fun ⟨p, ⟨a, b⟩, c, e⟩ => ⟨p, a, b, c, e⟩⟩
    · constructor
      · rintro ⟨p, hA, hi, hu, hp⟩
        refine ⟨P.flipPoint p, ⟨(h.flip p).2 hA, fun e => hi
          ((isCutRim_congr (StateCircles.circleSetoid_left _ _ p)).2 e)⟩,
          by rw [hs.flip, hu]; rfl, ?_⟩
        rw [← flipGap_place, hp]
        exact P.flipGap_flipGap _
      · rintro ⟨p, ⟨hA, hi⟩, hd, hp⟩
        refine ⟨P.flipPoint p, (h.flip p).2 hA, fun e => hi
          ((isCutRim_congr (StateCircles.circleSetoid_left _ _ p)).2 e),
          by rw [hs.flip, hd]; rfl, ?_⟩
        have := upperGap_flipPoint hs p
        rwa [upperGap_of_up (by rw [hs.flip, hd]; rfl), upperGap_of_down hd, hp] at this
  have hoff : ∑ x, w x = ∑ i : Fin (P.count d), sideSign (s ⟨d, i⟩) *
      if A ⟨d, i⟩ ∧ ¬ P.IsCutRim A I ⟨d, i⟩ then 1 else 0 :=
    (Finset.sum_congr rfl fun x _ => hw x).trans <|
      (sum_gapTerm (s := s) (fun p => A p ∧ ¬ P.IsCutRim A I p) d).trans
        (Finset.sum_congr rfl fun i _ => by congr)
  have hrim : ∑ x, T x - ∑ x, H x = ∑ i : Fin (P.count d), sideSign (s ⟨d, i⟩) *
      if A ⟨d, i⟩ ∧ P.IsCutRim A I ⟨d, i⟩ then 1 else 0 :=
    (Finset.sum_sub_distrib T H).symm.trans <|
      (sum_gapTerm (s := s) (fun p => A p ∧ P.IsCutRim A I p) d).trans
        (Finset.sum_congr rfl fun i _ => by congr)
  show g (cutEquiv P (.seg ⟨C.next d, 0⟩)) = a 0 + _
  rw [hlast]
  have hsplit : ∀ i : Fin (P.count d), (if A ⟨d, i⟩ then (1 : ℤ) else 0) =
      (if A ⟨d, i⟩ ∧ P.IsCutRim A I ⟨d, i⟩ then 1 else 0) +
        if A ⟨d, i⟩ ∧ ¬ P.IsCutRim A I ⟨d, i⟩ then 1 else 0 := fun i => by
    by_cases hA : A ⟨d, i⟩ <;> by_cases hr : P.IsCutRim A I ⟨d, i⟩ <;> simp [hA, hr]
  beta_reduce
  rw [Finset.sum_congr rfl fun i _ => hdiff i]
  simp only [hsplit, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e₁ := (Fin.sum_univ_succ (f := a)).symm.trans (Fin.sum_univ_castSucc (f := a))
  have e₂ := Fin.sum_univ_castSucc (f := w)
  have e₃ := Fin.sum_univ_succ (f := H)
  have e₄ := Fin.sum_univ_castSucc (f := T)
  linarith

/-- **Heights exist** beside a band disc in a good stage when its parallel is connected and bounds
in the lakes. -/
theorem IsCutBandDisc.exists_height (h : P.IsCutBandDisc s A I) (hG : C.IsGoodStage)
    (hs : P.IsCoorientation s) (hr : (C.cut P).HasRegularVertices)
    (hE : (runPattern (h.isRunMarking hs)).IsConnected)
    (hcol : ∃ col, (runPattern (h.isRunMarking hs)).IsColouring col) :
    ∃ up low, P.IsHeight s A I up low := by
  classical
  obtain ⟨col, hcol⟩ := hcol
  have hnull := (IsRunMarking.isCoorientation (h.isRunMarking hs)).isNull_signedCount
    (hG.spherical.cut P) hE (hcol.isNull_count (hG.exact.cut hG.spherical P) (hG.spherical.cut P) hr
      (hG.separateCaps.cut hG.steady P))
  obtain ⟨g, hg, hgw⟩ := hnull
  have hgw' : ∀ u, g (cutEquiv P (P.cutNext u)) = g (cutEquiv P u) + discStep P s A I u := by
    intro u
    rw [← cut_next, hgw, signedCount_markSide]
    simp only [discStep, discTailMark, discHeadMark, symm_apply_apply]
  have ht : P.IsCoorientation fun q => !s q :=
    ⟨fun p => by simp [hs.flip p], fun p => by simp [hs.arc p],
      fun p hp => by simp [hs.glue p hp]⟩
  refine ⟨copyHeight s A I g s, copyHeight s A I g (fun q => !s q),
    copyHeight_arc hg h hs hs hgw', copyHeight_flipPoint hg h hs hs,
    copyHeight_arc hg h hs ht hgw', copyHeight_flipPoint hg h hs ht,
    copyHeight_gluePoint hg h hs hs, copyHeight_gluePoint hg h hs ht,
    fun p q hp hne hx => ?_, fun p q hp hx => ?_,
    isNull_copyHeight h hs hg hgw'⟩
  · simpa [hx] using copyHeight_above h hs hgw' hp hne hx
  · have hne : P.upperGap s q ≠ P.lowerGap s q := by
      cases hq : s q
      · rw [upperGap_of_down hq, lowerGap, upperGap_of_up (by simp [hq])]
        exact fun e => place_ne_gapBefore q e.symm
      · rw [upperGap_of_up hq, lowerGap, upperGap_of_down (by simp [hq])]
        exact place_ne_gapBefore q
    have := copyHeight_above h hs hgw' hp (fun e => hne (by rw [hx, e])) hx
    simpa [if_neg fun e : A q ∧ P.upperGap s q = P.upperGap s p => hne (e.2.trans hx.symm)]
      using this

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
