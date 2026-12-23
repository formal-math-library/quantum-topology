/-
A band disc under a sheet that runs the same way.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.ShiftPair

/-!
# Coherent band discs

Let the sheets above the frontier of a band disc turn their lower sides to it. The heights then
take one value above the surface and two below, and the sheet that follows the disc is where they
differ. Double the disc and leave that sheet out. When the copies make the surface again, twice
the shift of a point plus the change of its copies, seen from the upper side, less one in the disc
and less one in the following sheet, is one number on the whole surface, also across the sides
where the disc ends. Either it is zero, and the disc has a parallel above, or the surface moves
down by one layer: the points without a parallel above of their sign are in the disc, those
without one below are in the following sheet.

## Main definitions

* `PatternedComplex.Pattern.IsFollowingSheet`: the sheet that follows a band disc.
* `PatternedComplex.Pattern.IsShiftedLayer`: a layer by which a surface is shifted.

## Main results

* `PatternedComplex.Pattern.IsHeight.isFollowingSheet`: the heights give the following sheet.
* `PatternedComplex.Pattern.IsFollowingSheet.isShiftPair`: the copies glue up.
* `PatternedComplex.Pattern.IsFollowingSheet.hasParallelAbove_or_isShiftedLayer`: the dichotomy.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (A I u : Point P.count → Prop)

/-- The sheet that follows a band disc whose frontier sides have coherent gaps. -/
structure IsFollowingSheet : Prop where
  /-- There is a band disc. -/
  disc : P.IsCutBandDisc s A I
  /-- The surface is two-sided. -/
  coorientation : P.IsCoorientation s
  /-- The sheets above the frontier turn their lower sides to it. -/
  coherent : ∀ p, A p → ¬ I p → ∃ q, P.lowerGap s q = P.upperGap s p
  /-- The sheet consists of whole curves. -/
  arc : ∀ p, u (P.arc p) ↔ u p
  /-- It is seen alike from both sides of the edges. -/
  flip : ∀ p, u (P.flipPoint p) ↔ u p
  /-- It goes on across the sides, except above frontier sides. -/
  glue : ∀ p, ¬ P.IsBesideFrontier s A I p (P.lowerGap s p) → (u (P.gluePoint p) ↔ u p)
  /-- Above the rim it follows the disc, and only it does. -/
  following : ∀ p q, P.IsCutRim A I p → P.lowerGap s q = P.upperGap s p → (u q ↔ A p)

/-- A surface shifted down by one layer, from the first to the second set. -/
structure IsShiftedLayer : Prop where
  /-- Outside the first set a point has a parallel above, with its sign. -/
  above : ∀ p, ¬ A p →
    ∃ q, P.lowerGap s q = P.upperGap s p ∧ P.curveType q = P.curveType p
  /-- Outside the second set a point has a parallel below, with its sign. -/
  below : ∀ p, ¬ u p →
    ∃ q, P.upperGap s q = P.lowerGap s p ∧ P.curveType q = P.curveType p
  /-- Sheets facing each other are in the first set. -/
  inward : ∀ p, P.IsInwardGap s (P.upperGap s p) → A p
  /-- Sheets turned from each other are in the second set. -/
  outward : ∀ p, P.IsInwardGap (fun q => !s q) (P.lowerGap s p) → u p

variable {P s A I u}

/-- A gap between two points whose lower and upper sides are there has them as neighbours. -/
theorem exists_lowerGap_eq_of_not_isInwardGap {p : Point P.count}
    (hst : P.IsStrip (P.upperGap s p)) (hn : ¬ P.IsInwardGap s (P.upperGap s p)) :
    ∃ q, P.lowerGap s q = P.upperGap s p := by
  obtain ⟨a, b, ha, hb, -⟩ := hst
  cases hp : s p
  · refine ⟨a, ?_⟩
    have hpb : p = b := eq_of_gapBefore_eq ((upperGap_of_down hp).symm.trans hb.symm)
    cases hsa : s a
    · rw [lowerGap_of_down hsa, ha]
    · exact absurd ⟨a, b, ha, hb, hsa, hpb ▸ hp⟩ hn
  · refine ⟨b, ?_⟩
    have hpa : p = a := place_injective ((upperGap_of_up hp).symm.trans ha.symm)
    cases hsb : s b
    · exact absurd ⟨a, b, ha, hb, hpa ▸ hp, hsb⟩ hn
    · rw [lowerGap_of_up hsb, hb]

/-- Outside a shifted layer the sheet above runs parallel with the sign of the point. -/
theorem IsShiftedLayer.hasParallelAbove (h : P.IsShiftedLayer s A u) {p : Point P.count}
    (hp : ¬ A p) : P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p := by
  obtain ⟨q, hq, ht⟩ := h.above p hp
  obtain ⟨e, ⟨hsp, hsq, e'⟩ | ⟨hsp, hsq, e'⟩⟩ := adjacent_of_upperGap_eq_lowerGap hq.symm
  · have hm : P.upperMate s p = q := by
      have := q.2.2
      have : P.count p.1 = P.count q.1 := congrArg P.count e
      rw [upperMate, if_pos hsp, dif_pos (by omega)]
      exact Point.ext_val e e'.symm
    refine ⟨⟨q, fun g => ?_, Or.inr ?_, ht⟩, by rw [hm, hsp, hsq]⟩
    · rw [g] at e'
      omega
    · rw [upperGap_of_up hsp]
      exact (place_eq_gapBefore e.symm e').symm
  · have hm : P.upperMate s p = q := by
      rw [upperMate, if_neg (by simp [hsp]), dif_pos (by omega)]
      refine Point.ext_val e ?_
      show p.2.1 - 1 = q.2.1
      omega
    refine ⟨⟨q, fun g => ?_, Or.inl ?_, ht⟩, by rw [hm, hsp, hsq]⟩
    · rw [g] at e'
      omega
    · rw [upperGap_of_down hsp]
      exact place_eq_gapBefore e e'

/-- A point whose shift is not zero runs parallel to the point below it on its dart. -/
theorem curveType_eq_of_excess_ne_zero (hN : P.IsNormal) {μ : Point P.count → ℕ}
    {hA : IsArcSystem P.arc} {hμ : (P.selfCarrier hA).SolvesMatching μ}
    (he : Carrier.blow hμ = P) {b : Point P.count} (hb : P.excess μ b ≠ 0) :
    ∃ a : Point P.count, b.1 = a.1 ∧ b.2.1 = a.2.1 + 1 ∧
      P.curveType a = P.curveType b := by
  rw [excess_eq_sum_sameType hN he] at hb
  obtain ⟨r, hr, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  obtain ⟨d, i⟩ := b
  obtain ⟨e, j⟩ := r
  obtain ⟨rfl, ht, hji⟩ := hr
  have hj : j.1 < i.1 := hji
  have hi : i.1 < P.count e := i.2
  refine ⟨⟨e, ⟨i.1 - 1, by omega⟩⟩, rfl, ?_, ?_⟩
  · show i.1 = i.1 - 1 + 1
    omega
  · exact (hN.curveType_between (i := j) (j := ⟨i.1 - 1, by omega⟩) (k := i)
      (Fin.le_def.2 (by simp only; omega)) (Fin.le_def.2 (by simp only; omega)) ht).trans ht

/-- Above the last point of a dart there is no shift. -/
theorem excess_add_eq_zero_of_last {μ : Point P.count → ℕ} (hA : IsArcSystem P.arc)
    (hμ : (P.selfCarrier hA).IsWeight μ) {p : Point P.count}
    (hcount : (P.selfCarrier hA).blownCount μ p.1 = P.count p.1)
    (hp : P.count p.1 = p.2.1 + 1) : P.excess μ p + ((μ p : ℤ) - 1) = 0 := by
  have h0 : P.excess μ (P.flipPoint p) = 0 := by
    unfold excess
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, P.val_flipPoint] at hj
    omega
  linarith [P.excess_flipPoint hA hμ hcount]

/-- The copies of a point lie at points of its type. -/
theorem exists_curveType_eq_of_copy {μ : Point P.count → ℕ}
    {hA : IsArcSystem P.arc} {hμ : (P.selfCarrier hA).SolvesMatching μ}
    (he : Carrier.blow hμ = P) (p : Point P.count) {c : ℕ} (hc : c < μ p) :
    ∃ q : Point P.count, q.1 = p.1 ∧ (q.2.1 : ℤ) = p.2.1 + P.excess μ p + c ∧
      P.curveType q = P.curveType p := by
  have hcount : (P.selfCarrier hA).blownCount μ p.1 = P.count p.1 :=
    congrArg (fun Q : C.Pattern => Q.count p.1) he
  have hval := (P.selfCarrier hA).copyPoint_val μ p ⟨c, hc⟩
  have h1 := P.excess_eq hA μ p
  have h2 := ((P.selfCarrier hA).copyPoint μ ⟨p, ⟨c, hc⟩⟩).2.2
  have h3 : ((P.selfCarrier hA).copyPoint μ ⟨p, ⟨c, hc⟩⟩).1 = p.1 :=
    (P.selfCarrier hA).copyPoint_fst μ p ⟨c, hc⟩
  rw [hval] at h2
  have h4 : (P.selfCarrier hA).copyStart μ p + c < P.count p.1 := by
    rw [← hcount]
    exact lt_of_lt_of_eq h2 (congrArg _ h3)
  refine ⟨⟨p.1, ⟨_, h4⟩⟩, rfl, ?_, curveType_eq_of_val_eq he (p := p) hc ?_⟩
  · show (((P.selfCarrier hA).copyStart μ p + c : ℕ) : ℤ) = _
    rw [h1]
    push_cast
    ring
  · show (((P.selfCarrier hA).copyStart μ p + c : ℕ) : ℤ) = _
    rw [h1]
    push_cast
    ring

open Classical in
/-- The heights of a band disc with coherent frontier give the following sheet, and the disc less
that sheet has zero class. -/
theorem IsHeight.isFollowingSheet {up low : Point P.count → ℤ} (hu : P.IsHeight s A I up low)
    (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hout : ∀ p, A p → ¬ I p → ∃ q, P.lowerGap s q = P.upperGap s p) :
    ∃ u, P.IsFollowingSheet s A I u ∧ C.IsNull fun d => ∑ i : Fin (P.count d),
      sideSign (s ⟨d, i⟩) * ((if A ⟨d, i⟩ then 1 else 0) - if u ⟨d, i⟩ then 1 else 0) := by
  obtain ⟨a₀, ha₀, hI₀⟩ := h.exists_frontier
  have hone : ∀ f g, P.upperGap s f = P.upperGap s g → P.IsFrontierEnd A I f → g = f := by
    intro f g e hf
    obtain ⟨q, hq⟩ : ∃ q, P.lowerGap s q = P.upperGap s f := by
      rcases hf with e' | e'
      · exact hout f e'.1 e'.2
      by_cases hk : C.kind f.1 = .glued
      · obtain ⟨q, hq⟩ := hout _ e'.1 e'.2
        have hkq : C.kind q.1 = .glued := by
          rw [← kind_upperGap (s := fun r => !s r) q]
          show C.kind (P.lowerGap s q).1 = _
          rw [hq, kind_upperGap, fst_gluePoint, C.kind_glue, hk]
        refine ⟨P.gluePoint q, (upperGap_gluePoint hs.not hkq).trans ?_⟩
        show P.glueGap (P.lowerGap s q) = _
        rw [hq, upperGap_gluePoint hs hk, glueGap_glueGap]
      · rw [P.gluePoint_eq_self hk] at e'
        exact hout f e'.1 e'.2
    exact eq_of_upperGap_eq_lowerGap hq.symm (e.symm.trans hq.symm)
  have hup : ∀ p, up p = up a₀ := fun p => by
    suffices ∀ a b, Relation.EqvGen
        (fun a b => b = P.arc a ∨ b = P.flipPoint a ∨ b = P.gluePoint a) a b → up a = up b from
      (this _ _ (hconn a₀ p)).symm
    intro a b hab
    induction hab with
    | rel a b e =>
      rcases e with rfl | rfl | rfl
      exacts [(hu.up_arc a).symm, (hu.up_flip a).symm,
        (hu.up_glue a fun ⟨f, hne, hf, hf'⟩ => hne (hone f a hf hf').symm).symm]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  let T : Point P.count → Prop := fun p => low p = up a₀ ∨ low p = up a₀ + 1
  have habove : ∀ p q, P.IsCutRim A I p → P.lowerGap s q = P.upperGap s p →
      low q = up a₀ + if A p then 1 else 0 := fun p q hp hq => by
    rw [hu.low_above p q hp hq, hup p]
  have hT : ∀ p q, P.IsCutRim A I p → P.lowerGap s q = P.upperGap s p → T q := fun p q hp hq => by
    have := habove p q hp hq
    by_cases hA : A p
    · exact Or.inr (by rw [this, if_pos hA])
    · exact Or.inl (by rw [this, if_neg hA, add_zero])
  have hbeside : ∀ v, P.IsBesideFrontier s A I v (P.lowerGap s v) → T v :=
    fun v ⟨f, _, hf, hf'⟩ => hT f v (IsFrontierEnd.isCutRim hf') hf.symm
  have hall : ∀ p, T p := fun p => by
    obtain ⟨q, hq⟩ := hout a₀ ha₀ hI₀
    suffices ∀ a b, Relation.EqvGen
        (fun a b => b = P.arc a ∨ b = P.flipPoint a ∨ b = P.gluePoint a) a b → (T a ↔ T b) from
      (this _ _ (hconn q p)).1 (hT a₀ q ⟨a₀, Setoid.refl' _ a₀, ha₀, hI₀⟩ hq)
    intro a b hab
    induction hab with
    | rel a b e =>
      rcases e with rfl | rfl | rfl
      · simp only [T, hu.low_arc]
      · simp only [T, hu.low_flip]
      · by_cases ha : P.IsBesideFrontier s A I a (P.lowerGap s a)
        · refine iff_of_true (hbeside a ha) (hbeside _ ?_)
          obtain ⟨f, hne, hf, hf'⟩ := ha
          refine ⟨P.gluePoint f, fun e => hne (P.gluePoint.injective e), ?_,
            (isFrontierEnd_gluePoint f).2 hf'⟩
          by_cases hk : C.kind a.1 = .glued
          · have hkf : C.kind f.1 = .glued := by
              rw [← kind_upperGap (s := s) f, hf]
              exact (kind_upperGap (s := fun r => !s r) a).trans hk
            rw [upperGap_gluePoint hs hkf, hf]
            exact (upperGap_gluePoint hs.not hk).symm
          · have hkf : ¬ C.kind f.1 = .glued := by
              rw [← kind_upperGap (s := s) f, hf]
              exact fun e => hk ((kind_upperGap (s := fun r => !s r) a).symm.trans e)
            rw [P.gluePoint_eq_self hkf, P.gluePoint_eq_self hk, hf]
        · simp only [T, hu.low_glue a ha]
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun p => low p = up a₀ + 1, ⟨h, hs, hout, fun p => by rw [hu.low_arc], fun p => by
    rw [hu.low_flip], fun p hp => by rw [hu.low_glue p hp], fun p q hp hq => ?_⟩, ?_⟩
  · rw [habove p q hp hq]
    by_cases hA : A p <;> simp [hA]
  refine Eq.mp (congrArg _ (funext fun d => Finset.sum_congr rfl fun i _ => ?_)) hu.isNull
  refine congrArg (sideSign (s ⟨d, i⟩) * ·) ?_
  rcases hall ⟨d, i⟩ with e | e
  · simp [hup ⟨d, i⟩, e]
  · simp [hup ⟨d, i⟩, e]
    omega

namespace IsFollowingSheet

variable (h : P.IsFollowingSheet s A I u)
include h

open Classical in
/-- Above a point the following sheet changes across the gluing as the disc does at the point. -/
theorem layerChange_eq {f q : Point P.count} (hk : C.kind q.1 = .glued)
    (hfq : P.upperGap s f = P.lowerGap s q) : P.layerChange u q = P.layerChange A f := by
  have hkf : C.kind f.1 = .glued := by rwa [(adjacent_of_upperGap_eq_lowerGap hfq).1]
  unfold layerChange
  by_cases hf : P.IsFrontierEnd A I f
  · have hr := hf.isCutRim
    have hg : P.lowerGap s (P.gluePoint q) = P.upperGap s (P.gluePoint f) := by
      rw [upperGap_gluePoint h.coorientation hkf, hfq]
      exact upperGap_gluePoint h.coorientation.not hk
    rw [propext (h.following f q hr hfq.symm),
      propext (h.following _ _ ((isCutRim_congr (circleSetoid_right _ _ f)).1 hr) hg)]
  · rw [propext (h.glue q fun ⟨g, _, hg, hg'⟩ => hf (eq_of_upperGap_eq_lowerGap hfq hg ▸ hg')),
      sub_self]
    have e : A (P.gluePoint f) ↔ A f :=
      ⟨fun e => (h.disc.mem f ((h.disc.side_glue f).1 (by_contra fun hn => hf (Or.inr ⟨e, hn⟩)))).1,
        fun e => (h.disc.mem f (by_contra fun hn => hf (Or.inl ⟨e, hn⟩))).2⟩
    rw [propext e, sub_self]

/-- Where the disc changes there is an end of a frontier side. -/
theorem isFrontierEnd_of_layerChange_ne {f : Point P.count} (hne : P.layerChange A f ≠ 0) :
    P.IsFrontierEnd A I f := by
  classical
  by_contra hf
  refine hne ?_
  have e : A (P.gluePoint f) ↔ A f :=
    ⟨fun e => (h.disc.mem f ((h.disc.side_glue f).1 (by_contra fun hn => hf (Or.inr ⟨e, hn⟩)))).1,
      fun e => (h.disc.mem f (by_contra fun hn => hf (Or.inl ⟨e, hn⟩))).2⟩
  unfold layerChange
  rw [propext e, sub_self]

/-- Above an end of a frontier side runs a sheet of its side. -/
theorem exists_above {f : Point P.count} (hf : P.IsFrontierEnd A I f) :
    ∃ q, P.lowerGap s q = P.upperGap s f := by
  rcases hf with e | e
  · exact h.coherent f e.1 e.2
  obtain ⟨q, hq⟩ := h.coherent _ e.1 e.2
  by_cases hk : C.kind f.1 = .glued
  · have hkq : C.kind q.1 = .glued := by
      rw [← (adjacent_of_upperGap_eq_lowerGap hq.symm).1, fst_gluePoint, C.kind_glue, hk]
    refine ⟨P.gluePoint q, (upperGap_gluePoint h.coorientation.not hkq).trans ?_⟩
    show P.glueGap (P.lowerGap s q) = _
    rw [hq, upperGap_gluePoint h.coorientation hk, glueGap_glueGap]
  · rw [P.gluePoint_eq_self hk] at hq
    exact ⟨q, hq⟩

/-- **The disc and the following sheet change in step.** -/
theorem isShiftPair : P.IsShiftPair s A u where
  coorientation := h.coorientation
  arc_fst := h.disc.arc
  flip_fst := h.disc.flip
  arc_snd := h.arc
  flip_snd := h.flip
  step _ _ hq e := h.layerChange_eq hq e
  upper f _ hn := by_contra fun hne => by
    obtain ⟨q, hq⟩ := h.exists_above (h.isFrontierEnd_of_layerChange_ne hne)
    exact hn q hq
  lower q _ hn := by
    classical
    unfold layerChange
    rw [propext (h.glue q fun ⟨g, _, hg, _⟩ => hn g hg), sub_self]
  strip f q _ e hne := by
    obtain ⟨a, b, ha, hb, hab, -⟩ :=
      h.disc.strip_of_frontier h.coorientation (h.isFrontierEnd_of_layerChange_ne hne)
    obtain ⟨e₁, ⟨hf, hq, e₂⟩ | ⟨hf, hq, e₂⟩⟩ := adjacent_of_upperGap_eq_lowerGap e
    · rw [upperGap_of_up hf] at ha
      rw [e, lowerGap_of_up hq] at hb
      rw [← place_injective ha, ← eq_of_gapBefore_eq hb]
      exact hab
    · rw [upperGap_of_down hf] at hb
      rw [e, lowerGap_of_down hq] at ha
      rw [← place_injective ha, ← eq_of_gapBefore_eq hb]
      exact hab.symm

/-- The shifts of glued points, up to the copies, differ by the change of the layer. -/
theorem excess_gluePoint (hA : IsArcSystem P.arc)
    (hcount : ∀ d, (P.selfCarrier hA).blownCount (P.followWeight A u) d = P.count d)
    (p : Point P.count) (hk : C.kind p.1 = .glued) :
    P.excess (P.followWeight A u) (P.gluePoint p) + P.excess (P.followWeight A u) p +
        ((P.followWeight A u p : ℤ) - 1) =
      if s p then P.layerChange A p else -P.layerChange u p := by
  have e := h.isShiftPair.copyStart_gluePoint hA p hk
  rw [hcount] at e
  rw [P.excess_eq hA, P.excess_eq hA, P.val_gluePoint hk]
  have := p.2.2
  omega

open Classical in
/-- One on the set, none outside. -/
private noncomputable def layerBit (B : Point P.count → Prop) (v : Point P.count) : ℤ :=
  if B v then 1 else 0

omit h in
/-- A bit is none or one, and one on the set only. -/
private theorem layerBit_le (B : Point P.count → Prop) (v : Point P.count) :
    0 ≤ layerBit B v ∧ layerBit B v ≤ 1 ∧ (layerBit B v = 1 → B v) := by
  by_cases hv : B v <;> simp [layerBit, hv]

omit h in
/-- The copies of a point, by the bits. -/
private theorem cast_followWeight (v : Point P.count) :
    (P.followWeight A u v : ℤ) = 1 + layerBit A v - layerBit u v := by
  simp only [followWeight, layerBit]
  by_cases hA : A v <;> by_cases hu : u v <;> simp [hA, hu]

/-- Twice the shift of a point plus the change of its copies, seen from the upper side, less one
in each of the two sets. -/
private noncomputable def levelNumber (s : Point P.count → Bool) (A u : Point P.count → Prop)
    (v : Point P.count) : ℤ :=
  sideSign (s v) * (2 * P.excess (P.followWeight A u) v + P.followWeight A u v - 1) -
    layerBit A v - layerBit u v

variable (hN : P.IsNormal) (hP : P.IsConnected) {hA : IsArcSystem P.arc}
  {hμ : (P.selfCarrier hA).SolvesMatching (P.followWeight A u)} (he : Carrier.blow hμ = P)
include hN hP he

/-- When the copies make the surface again, the number is one on the whole surface. -/
private theorem levelNumber_eq (v w : Point P.count) :
    levelNumber s A u v = levelNumber s A u w := by
  classical
  have hs := h.coorientation
  have hcount : ∀ d, (P.selfCarrier hA).blownCount (P.followWeight A u) d = P.count d := fun d =>
    congrArg (fun Q : C.Pattern => Q.count d) he
  have harc : ∀ x, levelNumber s A u (P.arc x) = levelNumber s A u x := fun x => by
    have := excess_arc hN he x
    simp only [levelNumber, hs.arc, sideSign_not, cast_followWeight, layerBit, h.disc.arc,
      h.arc] at this ⊢
    linear_combination (-2 * sideSign (s x)) * this
  have hflip : ∀ x, levelNumber s A u (P.flipPoint x) = levelNumber s A u x := fun x => by
    have := P.excess_flipPoint hA hμ.toIsWeight (p := x) (hcount x.1)
    simp only [levelNumber, hs.flip, sideSign_not, cast_followWeight, layerBit, h.disc.flip,
      h.flip] at this ⊢
    linear_combination (-2 * sideSign (s x)) * this
  have hglue : ∀ x, levelNumber s A u (P.gluePoint x) = levelNumber s A u x := fun x => by
    by_cases hk : C.kind x.1 = .glued
    swap
    · rw [P.gluePoint_eq_self hk]
    have e := h.excess_gluePoint hA hcount x hk
    rw [cast_followWeight] at e
    simp only [levelNumber, hs.glue x hk, sideSign_not, cast_followWeight]
    cases hx : s x <;> simp only [hx, Bool.false_eq_true, if_false, if_true] at e <;>
      simp only [sideSign, layerChange, layerBit, Bool.false_eq_true, ↓reduceIte] at e ⊢ <;> omega
  induction hP v w with
  | rel x y e =>
    rcases e with rfl | rfl | rfl
    exacts [(harc x).symm, (hflip x).symm, (hglue x).symm]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The number is none or minus two, as the lowest point of a type has no shift. -/
private theorem levelNumber_cases (p : Point P.count) :
    levelNumber s A u p = 0 ∨ levelNumber s A u p = -2 := by
  classical
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun q : Point P.count => q.1 = p.1 ∧ P.curveType q = P.curveType p)
    (fun q => q.2.1) ⟨p, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hmin
  have h0 : P.excess (P.followWeight A u) q = 0 := by
    rw [excess_eq_sum_sameType hN he]
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact absurd (hmin r ⟨hr.1.trans hq.1, hr.2.1.trans hq.2⟩) (not_le.2 hr.2.2)
  rw [h.levelNumber_eq hN hP he p q]
  simp only [levelNumber, h0, cast_followWeight, layerBit]
  cases s q <;> by_cases hA : A q <;> by_cases hu : u q <;> simp [sideSign, hA, hu]

omit h hN hP in
/-- With the number none the copies lie at a point of the disc and above it. -/
private theorem hasParallelAbove_of_levelNumber {p : Point P.count} (hp : A p)
    (hΦ : levelNumber s A u p = 0) : P.HasParallelAbove s p := by
  classical
  have hwp := cast_followWeight (A := A) (u := u) p
  simp only [levelNumber, cast_followWeight, layerBit, if_pos hp] at hΦ
  simp only [layerBit, if_pos hp] at hwp
  obtain ⟨c, hc, hpos⟩ : ∃ c : ℕ, c < P.followWeight A u p ∧
      P.excess (P.followWeight A u) p + (c : ℤ) = sideSign (s p) := by
    by_cases hu : u p
    · rw [if_pos hu] at hΦ hwp
      refine ⟨0, by omega, ?_⟩
      cases hsp : s p <;>
        simp only [sideSign, hsp, Bool.false_eq_true, if_false, if_true] at hΦ ⊢ <;> omega
    · rw [if_neg hu] at hΦ hwp
      cases hsp : s p <;>
        simp only [sideSign, hsp, Bool.false_eq_true, if_false, if_true] at hΦ ⊢
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
  obtain ⟨q, hq₁, hq₂, ht⟩ := exists_curveType_eq_of_copy he p hc
  cases hsp : s p
  · simp only [hsp, sideSign, Bool.false_eq_true, if_false] at hpos
    refine ⟨q, fun e => ?_, Or.inl ?_, ht⟩
    · rw [e] at hq₂
      omega
    · rw [upperGap_of_down hsp]
      exact place_eq_gapBefore hq₁.symm (by omega)
  · simp only [hsp, sideSign, if_true] at hpos
    refine ⟨q, fun e => ?_, Or.inr ?_, ht⟩
    · rw [e] at hq₂
      omega
    · rw [upperGap_of_up hsp]
      exact (place_eq_gapBefore hq₁ (by omega)).symm

omit h hN hP in
/-- A point with a shift above it has a next point. -/
private theorem exists_next_point (v : Point P.count)
    (hv : P.excess (P.followWeight A u) v + ((P.followWeight A u v : ℤ) - 1) ≠ 0) :
    ∃ w : Point P.count, w.1 = v.1 ∧ w.2.1 = v.2.1 + 1 := by
  by_contra hn
  refine hv (excess_add_eq_zero_of_last hA hμ.toIsWeight
    (congrArg (fun Q : C.Pattern => Q.count v.1) he) ?_)
  by_contra hlast
  exact hn ⟨⟨v.1, ⟨v.2.1 + 1, by have := v.2.2; omega⟩⟩, rfl, rfl⟩

omit h hP in
/-- With the number minus two the surface moves down by one layer. -/
private theorem isShiftedLayer_of_levelNumber (hΦ₂ : ∀ v, levelNumber s A u v = -2) :
    P.IsShiftedLayer s A u := by
  classical
  have hΦ : ∀ v, P.excess (P.followWeight A u) v =
        (if s v then layerBit u v - 1 else 1 - layerBit A v) ∧
      P.excess (P.followWeight A u) v + ((P.followWeight A u v : ℤ) - 1) =
        if s v then layerBit A v - 1 else 1 - layerBit u v := fun v => by
    have := hΦ₂ v
    simp only [levelNumber, cast_followWeight] at this ⊢
    cases hv : s v <;>
      simp only [hv, sideSign, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega
  have hstep : ∀ x y : Point P.count, y.1 = x.1 → y.2.1 = x.2.1 + 1 →
      P.excess (P.followWeight A u) y =
        P.excess (P.followWeight A u) x + ((P.followWeight A u x : ℤ) - 1) := fun x y h₁ h₂ => by
    rw [excess_eq_add hA _ h₁ h₂]
    ring
  have hnext := exists_next_point he (hA := hA)
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨e₁, e₂⟩ := hΦ v
    simp only [show layerBit A v = 0 from if_neg hv] at e₁ e₂
    cases hsv : s v <;> rw [hsv] at e₁ e₂ <;>
      simp only [Bool.false_eq_true, if_false, if_true] at e₁ e₂
    · obtain ⟨w, h₁, h₂, ht⟩ := curveType_eq_of_excess_ne_zero hN he (b := v) (by omega)
      refine ⟨w, ?_, ht⟩
      have hsw : s w = false := by
        have := hstep w v h₁ h₂
        have := (hΦ w).2
        have := layerBit_le A w
        by_contra hsw
        simp only [(Bool.not_eq_false (s w)) ▸ hsw, if_true] at *
        omega
      rw [lowerGap_of_down hsw, upperGap_of_down hsv]
      exact place_eq_gapBefore h₁ h₂
    · obtain ⟨w, h₁, h₂⟩ := hnext v (by omega)
      have hE := hstep v w h₁ h₂
      obtain ⟨x, g₁, g₂, ht⟩ := curveType_eq_of_excess_ne_zero hN he (b := w) (by omega)
      obtain rfl : x = v := Point.ext_val (g₁.symm.trans h₁) (by omega)
      refine ⟨w, ?_, ht.symm⟩
      have hsw : s w = true := by
        have := (hΦ w).1
        have := layerBit_le A w
        by_contra hsw
        simp only [(Bool.not_eq_true (s w)) ▸ hsw, if_false, Bool.false_eq_true] at *
        omega
      rw [lowerGap_of_up hsw, upperGap_of_up hsv]
      exact (place_eq_gapBefore h₁ h₂).symm
  · obtain ⟨e₁, e₂⟩ := hΦ v
    simp only [show layerBit u v = 0 from if_neg hv] at e₁ e₂
    cases hsv : s v <;> rw [hsv] at e₁ e₂ <;>
      simp only [Bool.false_eq_true, if_false, if_true] at e₁ e₂
    · obtain ⟨w, h₁, h₂⟩ := hnext v (by omega)
      have hE := hstep v w h₁ h₂
      obtain ⟨x, g₁, g₂, ht⟩ := curveType_eq_of_excess_ne_zero hN he (b := w) (by omega)
      obtain rfl : x = v := Point.ext_val (g₁.symm.trans h₁) (by omega)
      refine ⟨w, ?_, ht.symm⟩
      have hsw : s w = false := by
        have := (hΦ w).1
        have := layerBit_le u w
        by_contra hsw
        simp only [(Bool.not_eq_false (s w)) ▸ hsw, if_true] at *
        omega
      rw [upperGap_of_down hsw, lowerGap_of_down hsv]
      exact (place_eq_gapBefore h₁ h₂).symm
    · obtain ⟨w, h₁, h₂, ht⟩ := curveType_eq_of_excess_ne_zero hN he (b := v) (by omega)
      refine ⟨w, ?_, ht⟩
      have hsw : s w = true := by
        have := hstep w v h₁ h₂
        have := (hΦ w).2
        have := layerBit_le u w
        by_contra hsw
        simp only [(Bool.not_eq_true (s w)) ▸ hsw, if_false, Bool.false_eq_true] at *
        omega
      rw [upperGap_of_up hsw, lowerGap_of_up hsv]
      exact place_eq_gapBefore h₁ h₂
  · obtain ⟨x, y, h₁, h₂, hsx, hsy, -, -, hxy⟩ := hv.exists_neighbours
    have e := hstep x y h₁ h₂
    have ex := (hΦ x).2
    have ey := (hΦ y).1
    simp only [hsx, hsy, Bool.false_eq_true, if_false, if_true] at ex ey
    have := layerBit_le A x
    have := layerBit_le A y
    rcases hxy v rfl with rfl | rfl
    · exact (layerBit_le A v).2.2 (by omega)
    · exact (layerBit_le A v).2.2 (by omega)
  · obtain ⟨x, y, h₁, h₂, hsx, hsy, -, -, hxy⟩ :=
      IsInwardGap.exists_neighbours (s := fun q => !s q) hv
    have hsx' : s x = false := by simpa using hsx
    have hsy' : s y = true := by simpa using hsy
    have e := hstep x y h₁ h₂
    have ex := (hΦ x).2
    have ey := (hΦ y).1
    simp only [hsx', hsy', Bool.false_eq_true, if_false, if_true] at ex ey
    have := layerBit_le u x
    have := layerBit_le u y
    rcases hxy v rfl with rfl | rfl
    · exact (layerBit_le u v).2.2 (by omega)
    · exact (layerBit_le u v).2.2 (by omega)

omit hN hP he in
/-- **The coherent case of the band disc lemma**: when the copies make a connected normal surface
again, the disc has a parallel above, or it is a layer by which the surface is shifted. -/
theorem hasParallelAbove_or_isShiftedLayer (hN : P.IsNormal) (hP : P.IsConnected)
    {hA : IsArcSystem P.arc} {hμ : (P.selfCarrier hA).SolvesMatching (P.followWeight A u)}
    (he : Carrier.blow hμ = P) :
    (∀ p, A p → P.HasParallelAbove s p) ∨ P.IsShiftedLayer s A u := by
  obtain ⟨p₀, -, -⟩ := h.disc.exists_frontier
  rcases h.levelNumber_cases hN hP he p₀ with e | e
  · exact Or.inl fun p hp => hasParallelAbove_of_levelNumber he hp
      ((h.levelNumber_eq hN hP he p p₀).trans e)
  · exact Or.inr (isShiftedLayer_of_levelNumber hN he fun v =>
      (h.levelNumber_eq hN hP he v p₀).trans e)

end IsFollowingSheet

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
