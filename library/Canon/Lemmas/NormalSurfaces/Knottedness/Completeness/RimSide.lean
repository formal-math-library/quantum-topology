/-
An untouched rim run in a trivial side of the cut gives a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetCorners
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut

/-!
# Rims in trivial sides

In the complex cut along a two-sided surface let a disc crossing the marks at most three times
have a trivial side. An untouched closed run of sides on the upper side of the surface that lies
in this side then cuts off a disc of whole curves: few of its ends are in the lakes, and it
crosses the marks at one point at most, as a mark crossed inside is a branching vertex of the
side. So it is a band disc with frontier on the run.

## Main definitions

* `PatternedComplex.Pattern.IsRimRun`: the runs.

## Main results

* `PatternedComplex.exists_other_lakePoint`: the two lake ends of a point of the surface.
* `PatternedComplex.Pattern.IsTrivialSide.exists_isBandDisc`: the band disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Pattern

variable {C : PatternedComplex}

namespace Pattern

/-- A closed run of sides on the upper side of the surface: an even number at every point away
from the lakes, and at most two ends at points in the lakes. -/
structure IsRimRun (P : C.Pattern) (s : Point P.count → Bool) (R : Finset (Point P.count)) :
    Prop where
  /-- There is a side. -/
  nonempty : R.Nonempty
  /-- The sides are in glued regions. -/
  kind_eq : ∀ p ∈ R, C.kind p.1 = .glued
  /-- The sides are seen from the upper side. -/
  sign_eq : ∀ p ∈ R, s p = false
  /-- A side is seen from both its curves. -/
  mate_mem : ∀ p ∈ R, P.gluePoint (P.arc p) ∈ R
  /-- Away from the lakes an even number meet at a point. -/
  even : ∀ p ∈ R, (∀ u, circleSetoid P.flipPoint P.gluePoint (P.arc p) u → C.kind u.1 ≠ .lake) →
    Even (Nat.card {q // q ∈ R ∧ circleSetoid P.flipPoint P.gluePoint (P.arc p) (P.arc q)})
  /-- Two ends at most are at points in the lakes. -/
  lake_le : Nat.card {q // q ∈ R ∧
    ∃ u, C.kind u.1 = .lake ∧ circleSetoid P.flipPoint P.gluePoint (P.arc q) u} ≤ 2

/-- The colour is the same at all tails at one vertex. -/
theorem IsColouring.apply_eq_of_vertexSetoid {L : C.Pattern} {col : Place L.count → Bool}
    (hc : L.IsColouring col) (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    {d e : Fin C.size} (hd : C.kind d = .lake) (he : C.kind e ≠ .glued)
    (h : C.vertexSetoid d e) : col ⟨e, 0⟩ = col ⟨d, 0⟩ :=
  (hc.colour_eq_of_sameCycle hsep hd
    ((vertexSetoid_iff_sameCycle hreg (by rw [hd]; decide) he).1 h :)).2.1

end Pattern

variable {P : C.Pattern} {s : Point P.count → Bool}

/-- **The lake ends of a point of the surface**: besides a given one there is exactly one, with
the other sign and the same mark. -/
theorem exists_other_lakePoint (hs : P.IsCoorientation s) {u : Point P.count}
    (hu : C.kind u.1 = .lake) :
    ∃ v, v ≠ u ∧ C.kind v.1 = .lake ∧ circleSetoid P.flipPoint P.gluePoint u v ∧
      s v = !s u ∧ C.mark v.1 = C.mark u.1 ∧
      ∀ w, C.kind w.1 = .lake → circleSetoid P.flipPoint P.gluePoint u w → w = u ∨ w = v := by
  have hf := P.flipPoint_flipPoint
  have hfix : P.gluePoint u = u := P.gluePoint_eq_self (by rw [hu]; decide)
  have hf' : ∀ x, P.flipPoint x ≠ x := P.flipPoint_ne
  have hg := P.gluePoint_gluePoint
  refine ⟨chainEnd P.flipPoint P.gluePoint hf hf' hg u, chainEnd_ne hf hf' hg hfix, ?_,
    circleSetoid_chainEnd hf hf' hg hfix, ?_⟩
  · cases hk : C.kind (chainEnd P.flipPoint P.gluePoint hf hf' hg u).1 with
    | glued => exact absurd ((P.fst_gluePoint _).symm.trans
        (congrArg Sigma.fst (apply_chainEnd hf hf' hg hfix))) ((C.glue_ne_iff _).2 hk)
    | lake => rfl
    | cap => exact absurd hk (P.kind_ne_cap _)
  obtain ⟨x, ⟨hsx, hmx⟩, hx⟩ := exists_apply_eq_chainEnd hf hf' hg hfix
    (P := fun x => s x = s u ∧ C.mark x.1 = C.mark u.1) ⟨rfl, rfl⟩ fun x ⟨h1, h2⟩ hne => by
      have hk : C.kind (P.flipPoint x).1 = .glued :=
        by_contra fun h => hne (P.gluePoint_eq_self h)
      exact ⟨by rw [hs.glue _ hk, hs.flip, h1, Bool.not_not],
        by rw [fst_gluePoint, C.mark_glue, fst_flipPoint, C.mark_flip, h2]⟩
  rw [← hx]
  refine ⟨by rw [hs.flip, hsx], by rw [fst_flipPoint, C.mark_flip, hmx], fun w hw hcl => ?_⟩
  rw [hx]
  exact eq_or_eq_chainEnd hf hf' hg hfix (P.gluePoint_eq_self (by rw [hw]; decide)) hcl

namespace Pattern

open scoped Classical in
/-- The sides of a frontier on a run at points in the lakes are two at most. -/
theorem IsRimRun.card_lakeFrontier_le {R : Finset (Point P.count)} (hR : P.IsRimRun s R)
    {A : Point P.count → Prop} (hfr : ∀ p, P.IsFrontier A p → p ∈ R ∨ P.arc p ∈ R) :
    (Finset.univ.filter fun p => P.IsFrontier A p ∧
      ∃ u, C.kind u.1 = .lake ∧ circleSetoid P.flipPoint P.gluePoint p u).card ≤ 2 := by
  refine le_trans ?_ hR.lake_le
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_le_card_of_injOn
    (fun p => if p ∈ R then P.gluePoint (P.arc p) else P.arc p) (fun p hp => ?_) ?_
  · obtain ⟨hf, u, hu, hcl⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only
    split_ifs with h
    · exact ⟨hR.mate_mem p h, u, hu, by
        rw [P.arc_gluePoint, P.arc_arc]
        exact Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right _ _ p)) hcl⟩
    · exact ⟨(hfr p hf).resolve_left h, u, hu, by rwa [P.arc_arc]⟩
  · intro p hp q hq e
    have hp' := (Finset.mem_filter.1 hp).2.1
    have hq' := (Finset.mem_filter.1 hq).2.1
    simp only at e
    split_ifs at e with h1 h2 h2
    · exact P.arc.injective (P.gluePoint.injective e)
    · have e' := congrArg P.arc e
      rw [P.arc_gluePoint, P.arc_arc, P.arc_arc] at e'
      exact absurd hq'.1 (e' ▸ hp'.2)
    · have e' := congrArg P.arc e
      rw [P.arc_gluePoint, P.arc_arc, P.arc_arc] at e'
      exact absurd hp'.1 (e'.symm ▸ hq'.2)
    · exact P.arc.injective e

/-- A set kept by flips and by gluing along a point holds it whole or misses it. -/
theorem mem_iff_of_circleSetoid {A : Point P.count → Prop}
    (hflip : ∀ p, A (P.flipPoint p) ↔ A p) {u : Point P.count}
    (hall : ∀ w, circleSetoid P.flipPoint P.gluePoint u w → A w → A (P.gluePoint w))
    {b : Point P.count} (hb : circleSetoid P.flipPoint P.gluePoint u b) : A u ↔ A b := by
  have key : ∀ x y, circleSetoid P.flipPoint P.gluePoint x y →
      circleSetoid P.flipPoint P.gluePoint u x → (A x ↔ A y) := by
    intro x y h
    induction h with
    | rel x y h =>
      intro hx
      rcases h with rfl | rfl
      · exact (hflip x).symm
      · exact ⟨hall x hx, fun h => by
          simpa only [P.gluePoint_gluePoint] using
            hall _ (Setoid.trans' _ hx (circleSetoid_right _ _ x)) h⟩
    | refl => exact fun _ => Iff.rfl
    | symm x y h ih => exact fun hy => (ih (Setoid.trans' _ hy (Setoid.symm' _ h))).symm
    | trans x y z h _ ih ih' => exact fun hx => (ih hx).trans (ih' (Setoid.trans' _ hx h))
  exact key u b hb (Setoid.refl' _ u)

open scoped Classical in
/-- The lake ends of a set with frontier on a run are no more than the ends of the run in the
lakes. -/
theorem IsRimRun.lakeEnds_le {R : Finset (Point P.count)} (hR : P.IsRimRun s R)
    (hs : P.IsCoorientation s) {A : Point P.count → Prop} (hflip : ∀ p, A (P.flipPoint p) ↔ A p)
    (hfr : ∀ p, P.IsFrontier A p → p ∈ R ∨ P.arc p ∈ R) : P.lakeEnds A ≤ 2 := by
  let cls : Point P.count → Quotient (circleSetoid P.flipPoint P.gluePoint) := Quotient.mk _
  let Ends : Finset (Point P.count) :=
    Finset.univ.filter fun p => A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p
  let Fr : Finset (Point P.count) := Finset.univ.filter fun p =>
    P.IsFrontier A p ∧ ∃ u, C.kind u.1 = .lake ∧ circleSetoid P.flipPoint P.gluePoint p u
  have hFr : Fr.card ≤ 2 := hR.card_lakeFrontier_le hfr
  refine le_trans ?_ hFr
  rw [lakeEnds, Nat.card_eq_fintype_card, Fintype.card_subtype]
  show Ends.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := Ends.image cls)
    fun p hp => Finset.mem_image_of_mem _ hp]
  refine le_trans (Finset.sum_le_sum fun q hq => ?_)
    ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
      (Finset.card_eq_sum_card_fiberwise (f := cls) (s := Fr)
        fun p _ => Finset.mem_univ _).ge)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨huA, huk, hur⟩ := (Finset.mem_filter.1 hu).2
  have hcl : ∀ {w}, cls w = cls u ↔ circleSetoid P.flipPoint P.gluePoint u w := fun {w} =>
    ⟨fun h => Setoid.symm' _ (Quotient.exact h), fun h => Quotient.sound (Setoid.symm' _ h)⟩
  obtain ⟨v, -, -, -, -, -, hv⟩ := exists_other_lakePoint hs huk
  -- the sides of the set at the point
  let K : Finset (Point P.count) :=
    Finset.univ.filter fun w => A w ∧ circleSetoid P.flipPoint P.gluePoint u w
  have hKeven : Even K.card := Finset.even_card_of_involution K P.flipPoint
    (fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hflip w).2 (Finset.mem_filter.1 hw).2.1,
      Setoid.trans' _ (Finset.mem_filter.1 hw).2.2 (circleSetoid_left _ _ w)⟩)
    (fun w _ => P.flipPoint_flipPoint w) fun w _ => P.flipPoint_ne w
  let G : Finset (Point P.count) :=
    K.filter fun w => C.kind w.1 = .glued ∧ A (P.gluePoint w)
  have hGeven : Even G.card := Finset.even_card_of_involution G P.gluePoint
    (fun w hw => by
      obtain ⟨hwK, hk, hg⟩ := Finset.mem_filter.1 hw
      obtain ⟨-, hwA, hwc⟩ := Finset.mem_filter.1 hwK
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hg,
        Setoid.trans' _ hwc (circleSetoid_right _ _ w)⟩, by rw [fst_gluePoint, C.kind_glue, hk],
        by rwa [P.gluePoint_gluePoint]⟩)
    (fun w _ => P.gluePoint_gluePoint w) fun w hw e =>
      (C.glue_ne_iff _).2 (Finset.mem_filter.1 hw).2.1
        ((P.fst_gluePoint w).symm.trans (congrArg Sigma.fst e))
  have hsplit : K.card = (Ends.filter fun w => cls w = cls u).card +
      (Fr.filter fun w => cls w = cls u).card + G.card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [K, G, Ends, Fr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw, hwc⟩
        by_cases hk : C.kind w.1 = .glued
        · by_cases hg : A (P.gluePoint w)
          · exact .inr ⟨⟨hw, hwc⟩, hk, hg⟩
          · exact .inl (.inr ⟨⟨⟨hw, hg⟩, u, huk, Setoid.symm' _ hwc⟩, hcl.2 hwc⟩)
        · refine .inl (.inl ⟨⟨hw, ?_, (isRim_congr hwc).1 hur⟩, hcl.2 hwc⟩)
          cases hkw : C.kind w.1 with
          | glued => exact absurd hkw hk
          | lake => rfl
          | cap => exact absurd hkw (P.kind_ne_cap w)
      · rintro ((⟨⟨hw, -⟩, hwc⟩ | ⟨⟨hw, -⟩, hwc⟩) | ⟨h, -⟩)
        · exact ⟨hw, hcl.1 hwc⟩
        · exact ⟨hw.1, hcl.1 hwc⟩
        · exact h
    · refine Finset.disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨hk, hg⟩ := (Finset.mem_filter.1 hw').2
      rcases Finset.mem_union.1 hw with h | h
      · have := (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2.2.1
        rw [hk] at this
        cases this
      · exact (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2.1.2 hg
    · refine Finset.disjoint_left.2 fun w hw hw' => ?_
      have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2.2.1
      have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hw').1).2.1.kind_eq
      rw [h1] at h2
      cases h2
  have hle : (Ends.filter fun w => cls w = cls u).card ≤ 2 := by
    refine le_trans (Finset.card_le_card fun w hw => ?_) (Finset.card_le_two (a := u) (b := v))
    obtain ⟨hw, hwc⟩ := Finset.mem_filter.1 hw
    simpa using hv w (Finset.mem_filter.1 hw).2.2.1 (hcl.1 hwc)
  have hpos : 0 < (Fr.filter fun w => cls w = cls u).card := by
    obtain ⟨b, hb, hb'⟩ := hur.2
    by_contra h0
    have hall : ∀ w, circleSetoid P.flipPoint P.gluePoint u w →
        A w → A (P.gluePoint w) := fun w hw hwA => by_contra fun hn => h0 (Finset.card_pos.2
      ⟨w, Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, ⟨hwA, hn⟩, u, huk, Setoid.symm' _ hw⟩, hcl.2 hw⟩⟩)
    exact hb' ((mem_iff_of_circleSetoid hflip hall hb).1 huA)
  rw [hsplit, Nat.even_iff] at hKeven
  rw [Nat.even_iff] at hGeven
  omega

end Pattern

open scoped Classical in
/-- Marks crossed inside are one point, if each gives a branching vertex of a colour. -/
theorem innerMarks_le_one (hs : P.IsCoorientation s) {A : Point P.count → Prop}
    (hone : ∀ u v : Point P.count, C.kind u.1 = .lake → C.kind v.1 = .lake → C.mark u.1 = true →
      C.mark v.1 = true → P.IsInner A u → P.IsInner A v → s u = true → s v = true →
      circleSetoid P.flipPoint P.gluePoint u v) : P.innerMarks A ≤ 1 := by
  let S : Finset (Point P.count) := Finset.univ.filter fun p =>
    A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p
  have hS : P.innerMarks A = S.card / 2 := by
    rw [innerMarks, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases S.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · rw [hS, h]
    simp
  obtain ⟨-, -, huk, hum, hui⟩ := Finset.mem_filter.1 hu
  obtain ⟨v, -, hvk, huv, hvs, hvm, hv⟩ := exists_other_lakePoint hs huk
  have hinner : ∀ {a b}, circleSetoid P.flipPoint P.gluePoint a b → P.IsInner A a →
      P.IsInner A b := fun h hi q hq => hi q (Setoid.trans' _ h hq)
  -- the ends with the upper sign
  have htop : ∀ w, C.kind w.1 = .lake → C.mark w.1 = true → P.IsInner A w →
      ∃ t, C.kind t.1 = .lake ∧ C.mark t.1 = true ∧ P.IsInner A t ∧ s t = true ∧
        circleSetoid P.flipPoint P.gluePoint w t := fun w hk hm hi => by
    by_cases h : s w = true
    · exact ⟨w, hk, hm, hi, h, Setoid.refl' _ _⟩
    · obtain ⟨t, -, htk, hwt, hts, htm, -⟩ := exists_other_lakePoint hs hk
      exact ⟨t, htk, htm.trans hm, hinner hwt hi, by rw [hts]; simpa using h, hwt⟩
  have hsub : S ⊆ {u, v} := fun w hw => by
    obtain ⟨-, -, hwk, hwm, hwi⟩ := Finset.mem_filter.1 hw
    obtain ⟨a, hak, ham, hai, has, hua⟩ := htop u huk hum hui
    obtain ⟨b, hbk, hbm, hbi, hbs, hwb⟩ := htop w hwk hwm hwi
    simpa using hv w hwk (Setoid.trans' _ hua
      (Setoid.trans' _ (hone a b hak hbk ham hbm hai hbi has hbs) (Setoid.symm' _ hwb)))
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

namespace Pattern

variable {L : (C.cut P).Pattern} {col : Place L.count → Bool}

/-- The rims beside the upper side of the surface are closed. -/
theorem exists_upperBeside_next_iff (hs : P.IsCoorientation s) (d : Fin (C.cut P).size) :
    (∃ p, s p = false ∧ cutEquiv P (.beside p) = (C.cut P).next d) ↔
      ∃ p, s p = false ∧ cutEquiv P (.beside p) = d := by
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  have hnext : ∀ p, (C.cut P).next (bd p) = bd (P.arc (P.flipPoint p)) := fun p => cut_next P _
  let T : Fin (C.cut P).size → Prop := fun d => ∃ p, s p = false ∧ bd p = d
  show T ((C.cut P).next d) ↔ T d
  have hfwd : ∀ d, T d → T ((C.cut P).next d) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, by rw [hs.arc, hs.flip, hp]; rfl, (hnext p).symm⟩
  refine ⟨fun h => ?_, hfwd d⟩
  have hpow : ∀ n : ℕ, T (((C.cut P).next ^ n) ((C.cut P).next d)) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact pow_succ' (C.cut P).next n ▸ hfwd _ ih
  have := hpow (orderOf (C.cut P).next - 1)
  rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one,
    Perm.one_apply] at this

open scoped Classical in
/-- Away from the marked vertices of the side an even number of rims of a run meet. -/
theorem IsRimRun.even_beside {R : Finset (Point P.count)} (hR : P.IsRimRun s R)
    (hs : P.IsCoorientation s) (hc : L.IsColouring col) (hsep : (C.cut P).HasSeparateCaps)
    (hreg : (C.cut P).HasRegularVertices)
    (hfree : ∀ p ∈ R, col ⟨cutEquiv P (.beside p), 0⟩ = true) {p : Point P.count} (hp : p ∈ R)
    (hno : ∀ d, (C.cut P).vertexSetoid (cutEquiv P (.beside p)) d → ¬ L.IsMarkedTail col d) :
    Even (Nat.card {e // e ∈ R.image (fun q => cutEquiv P (.beside q)) ∧
      (C.cut P).vertexSetoid (cutEquiv P (.beside p)) e}) := by
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  have hkind : ∀ p, (C.cut P).kind (bd p) = .lake := fun p => cut_kind P _
  have hmark : ∀ p, (C.cut P).mark (bd p) = decide (C.kind p.1 = .lake) := fun p => cut_mark P _
  have hbd : ∀ {p q}, bd p = bd q → p = q := fun e =>
    CutDart.beside.inj ((cutEquiv P).injective e)
  have hv : ∀ q, q ∈ R → ((C.cut P).vertexSetoid (bd p) (bd q) ↔
      circleSetoid P.flipPoint P.gluePoint (P.arc p) (P.arc q)) := fun q hq => by
    simp only [bd, vertexSetoid_beside_iff hs, hR.sign_eq p hp, hR.sign_eq q hq, and_true]
  refine (congrArg Even ?_).mp (hR.even p hp fun u hcl hu => ?_)
  · refine Nat.card_eq_of_bijective (fun q => ⟨bd q.1,
      Finset.mem_image_of_mem _ q.2.1, (hv q.1 q.2.1).2 q.2.2⟩)
      ⟨fun q q' e => Subtype.ext (hbd (congrArg Subtype.val e)), ?_⟩
    rintro ⟨e, he, hcl⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    exact ⟨⟨q, hq, (hv q hq).1 hcl⟩, rfl⟩
  · obtain ⟨t, htk, hut, hts⟩ : ∃ t, C.kind t.1 = .lake ∧
        circleSetoid P.flipPoint P.gluePoint u t ∧ s t = true := by
      by_cases h : s u = true
      · exact ⟨u, hu, Setoid.refl' _ _, h⟩
      · obtain ⟨v, -, hvk, huv, hvs, -⟩ := exists_other_lakePoint hs hu
        exact ⟨v, hvk, huv, by rw [hvs]; simpa using h⟩
    have hvtx : (C.cut P).vertexSetoid (bd p) (bd (P.arc t)) :=
      (vertexSetoid_beside_iff hs).2 ⟨by
        rw [P.arc_arc]; exact Setoid.trans' _ hcl hut,
        by rw [hs.arc, hts, hR.sign_eq p hp]; rfl⟩
    refine hno _ hvtx ⟨by rw [hmark, P.kind_arc, htk]; rfl, hkind _, ?_⟩
    rw [hc.apply_eq_of_vertexSetoid hsep hreg (hkind p)
      (by rw [hkind]; decide) hvtx]
    exact hfree p hp

open scoped Classical in
/-- A marked point of the surface in the lakes whose upper tail is in the side is a branching
vertex of it. -/
theorem isBranch_beside (hs : P.IsCoorientation s) (hc : L.IsColouring col)
    (hsep : (C.cut P).HasSeparateCaps) (hreg : (C.cut P).HasRegularVertices) {u : Point P.count}
    (hk : C.kind u.1 = .lake) (hm : C.mark u.1 = true) (hsu : s u = true)
    (hcol : col ⟨cutEquiv P (.beside (P.arc u)), 0⟩ = true) :
    L.IsBranch col (cutEquiv P (.beside (P.arc u))) := by
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  have hkind : ∀ p, (C.cut P).kind (bd p) = .lake := fun p => cut_kind P _
  have hmark : ∀ p, (C.cut P).mark (bd p) = decide (C.kind p.1 = .lake) := fun p => cut_mark P _
  have htail : (C.cut P).vertexSetoid (bd (P.arc u)) (cutEquiv P (.seg u.place)) := by
    refine Relation.EqvGen.rel _ _ (Or.inl ?_)
    rw [cut_rot]
    exact congrArg (cutEquiv P) (by simp only [cutFlip, cutNext, P.arc_arc])
  obtain ⟨v, hvu, hvk, huv, hvs, hvm, -⟩ := exists_other_lakePoint hs hk
  have hd : L.IsMarkedTail col (bd (P.arc u)) :=
    ⟨by rw [hmark, P.kind_arc, hk]; rfl, hkind _, hcol⟩
  have hseg := htail
  have hw : s (P.flipPoint v) = true := by rw [hs.flip, hvs, hsu]; rfl
  have hside : (C.cut P).vertexSetoid (bd (P.arc u)) (cutEquiv P (.along v)) := by
    refine Setoid.trans' _ (show (C.cut P).vertexSetoid (bd (P.arc u))
      (bd (P.arc (P.flipPoint v))) from (vertexSetoid_beside_iff hs).2 ⟨by
        rw [P.arc_arc, P.arc_arc]; exact Setoid.trans' _ huv (circleSetoid_left _ _ v),
        by rw [hs.arc, hs.arc, hsu, hw]⟩) ?_
    refine Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
      (Relation.EqvGen.rel _ _ (Or.inl ?_))
    rw [cut_rot, cut_rot]
    refine congrArg (cutEquiv P) ?_
    rw [show P.cutNext (P.cutFlip (.beside (P.arc (P.flipPoint v)))) =
        .seg (P.flipPoint v).place by simp only [cutFlip, cutNext, P.arc_arc]]
    refine (P.cutNext_seg_eq_along ?_ ?_).symm
    · simp [Point.place, C.flip_flip]
    · have := v.2.2
      simp only [Point.place, Fin.val_succ, val_flipPoint, fst_flipPoint, P.count_flip]
      omega
  have hmem : ∀ e, (C.cut P).kind e = .lake → (C.cut P).mark e = true →
      (C.cut P).vertexSetoid (bd (P.arc u)) e →
        L.IsMarkedTail col e ∧ (C.cut P).vertexSetoid (bd (P.arc u)) e := fun e hke hme hv =>
    ⟨⟨hme, hke, by
      rw [hc.apply_eq_of_vertexSetoid hsep hreg (hkind _) (by rw [hke]; decide) hv, hcol]⟩, hv⟩
  let e₀ : Fin (C.cut P).size := cutEquiv P (.seg u.place)
  let e₁ : Fin (C.cut P).size := cutEquiv P (.along v)
  refine ⟨hd, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans ?_ (Finset.card_le_card (s := {bd (P.arc u), e₀, e₁}) fun e he => ?_)
  · rw [Finset.card_eq_three.2 ⟨bd (P.arc u), e₀, e₁, ?_, ?_, ?_, rfl⟩] <;>
      exact fun e => by cases (cutEquiv P).injective e
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hd, Setoid.refl' _ _⟩
    · exact hmem _ ((cut_kind P _).trans hk) ((cut_mark P _).trans hm) hseg
    · exact hmem _ ((cut_kind P _).trans hvk)
        ((cut_mark P _).trans (decide_eq_true hvk)) hside

/-- A set of curves met in a closed family of upper rims is closed under flipping. -/
theorem flipPoint_iff_of_rims (hs : P.IsCoorientation s) {ι : Type*} {H : ι → Prop} (a : Perm ι)
    (hHa : ∀ x, H (a x) ↔ H x) {φ : ι → Point P.count} (hφval : ∀ x, H x → s (φ x) = false)
    (hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x))) {A : Point P.count → Prop}
    (harc : ∀ p, A (P.arc p) ↔ A p)
    (hAup : ∀ p, s p = false → (A p ↔ ∃ x, H x ∧ φ x = p)) (p : Point P.count) :
    A (P.flipPoint p) ↔ A p := by
  have hfwd : ∀ p, s p = false → A p → A (P.flipPoint p) := fun p hp h => by
    obtain ⟨x, hx, rfl⟩ := (hAup p hp).1 h
    refine (harc _).1 ((hAup _ (by rw [hs.arc, hs.flip, hφval x hx]; rfl)).2
      ⟨a x, (hHa x).2 hx, hφa x hx⟩)
  have hbwd : ∀ p, s p = true → A p → A (P.flipPoint p) := fun p hp h => by
    obtain ⟨x, hx, hxp⟩ := (hAup (P.arc p) (by rw [hs.arc, hp]; rfl)).1 ((harc p).2 h)
    have hx' : H (a⁻¹ x) := (hHa _).1 (by simpa using hx)
    refine (hAup _ (by rw [hs.flip, hp]; rfl)).2 ⟨_, hx', ?_⟩
    have e := hφa _ hx'
    rw [show a (a⁻¹ x) = x by simp, hxp] at e
    rw [P.arc.injective e, P.flipPoint_flipPoint]
  have hall : ∀ p, A p → A (P.flipPoint p) := fun p h => by
    cases hp : s p
    exacts [hfwd p hp h, hbwd p hp h]
  exact ⟨fun h => P.flipPoint_flipPoint p ▸ hall _ h, hall p⟩

/-- The frontier of the curves of a disc of rims is on the run. -/
theorem frontier_mem_run (hs : P.IsCoorientation s) {A : Point P.count → Prop}
    (harc : ∀ p, A (P.arc p) ↔ A p) {R : Finset (Point P.count)}
    (key : ∀ q, s q = false → C.kind q.1 = .glued → A q → ¬ A (P.gluePoint q) → q ∈ R)
    {p : Point P.count} (hp : P.IsFrontier A p) : p ∈ R ∨ P.arc p ∈ R := by
  cases hsp : s p
  · exact .inl (key p hsp hp.kind_eq hp.1 hp.2)
  · exact .inr (key _ (by rw [hs.arc, hsp]; rfl) ((P.kind_arc p).trans hp.kind_eq)
      ((harc p).2 hp.1) (by rw [← P.arc_gluePoint, harc]; exact hp.2))

open scoped Classical in
/-- **An untouched rim run in a trivial side gives a band disc** with frontier on the run. -/
theorem IsTrivialSide.exists_isBandDisc (ht : L.IsTrivialSide col) (hL : L.IsDisc)
    (hs : P.IsCoorientation s) (hsep : (C.cut P).HasSeparateCaps)
    (hreg : (C.cut P).HasRegularVertices) (hclosed : (C.cut P).HasClosedMarks)
    (hcr : L.crossings ≤ 3) {R : Finset (Point P.count)} (hR : P.IsRimRun s R)
    (hfree : ∀ p ∈ R, L.count (cutEquiv P (.beside p)) = 0 ∧
      col ⟨cutEquiv P (.beside p), 0⟩ = true)
    (hstrip : ∀ p, p ∈ R ∨ P.arc p ∈ R → P.IsStrip (P.upperGap s p))
    (hcoh : ∀ p, p ∈ R ∨ P.arc p ∈ R → ¬ P.IsInwardGap s (P.upperGap s p)) :
    ∃ A, P.IsBandDisc s A ∧ ∀ p, P.IsFrontier A p → p ∈ R ∨ P.arc p ∈ R := by
  have hc := ht.isColouring
  let bd : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.beside p)
  have hbd : ∀ {p q}, bd p = bd q → p = q := fun e =>
    CutDart.beside.inj ((cutEquiv P).injective e)
  have hkind : ∀ p, (C.cut P).kind (bd p) = .lake := fun p => cut_kind P _
  have hmark : ∀ p, (C.cut P).mark (bd p) = decide (C.kind p.1 = .lake) := fun p => cut_mark P _
  have hnext : ∀ p, (C.cut P).next (bd p) = bd (P.arc (P.flipPoint p)) := fun p => cut_next P _
  have hmate : ∀ p, C.kind p.1 = .glued →
      (C.cut P).boundaryMate (bd p) = bd (P.gluePoint (P.arc p)) := fun p hk => by
    rw [boundaryMate_beside, if_pos hk]
  have hglued : ∀ p : Point P.count, C.kind p.1 = .lake ∨ C.kind p.1 = .glued := fun p => by
    cases hk : C.kind p.1 with
    | glued => exact .inr rfl
    | lake => exact .inl rfl
    | cap => exact absurd hk (P.kind_ne_cap p)
  obtain ⟨a, b, ha, hb, hne, hconn, hplanar, hvert, hcap⟩ :=
    hL.exists_sideMap hsep hreg hc ht.isDiscSide
  let R' : Finset (Fin (C.cut P).size) := R.image bd
  let T : Fin (C.cut P).size → Prop := fun d => ∃ p, s p = false ∧ bd p = d
  have hT : ∀ d, T ((C.cut P).next d) ↔ T d := exists_upperBeside_next_iff hs
  obtain ⟨H, hHa, hjoin, ⟨y₀, hy₀⟩, hH, hHf, x₀, hx₀, hbx₀, hx₀R⟩ :=
    ht.exists_rimDisc hsep hclosed hcr ha hb hne hconn hplanar hvert hcap (R := R')
      (fun d hd => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
        exact ⟨hkind p, (hfree p hp).2, (hfree p hp).1,
          Finset.mem_image.2 ⟨_, hR.mate_mem p hp, (hmate p (hR.kind_eq p hp)).symm⟩⟩)
      (hR.nonempty.image _)
      (fun d hd => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
        rw [hmark, hR.kind_eq p hp]
        rfl)
      (fun d hd hno => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
        exact hR.even_beside hs hc hsep hreg (fun q hq => (hfree q hq).2) hp hno)
      hT (fun d hd => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
        exact ⟨p, hR.sign_eq p hp, rfl⟩)
      (by
        rintro _ - - ⟨p, hp, rfl⟩ hn
        rw [hmark, decide_eq_true_eq]
        refine (hglued p).resolve_right fun hk => hn ⟨_, ?_, (hmate p hk).symm⟩
        rw [hs.glue _ ((P.kind_arc p).trans hk), hs.arc, hp]
        rfl)
  have hHT : ∀ x, H x → ∃ p, s p = false ∧ bd p = x.1.1 := fun x hx => (hH x hx).2.2
  let φ : {x : Place L.count // (C.cut P).kind x.1 = .lake ∧ col x = true} → Point P.count :=
    fun x => if h : ∃ p, s p = false ∧ bd p = x.1.1 then h.choose else hR.nonempty.choose
  have hφval : ∀ x, H x → s (φ x) = false ∧ bd (φ x) = x.1.1 := fun x hx => by
    simp only [φ, dif_pos (hHT x hx)]
    exact (hHT x hx).choose_spec
  -- the curves
  let up : Point P.count → Point P.count := fun p => if s p then P.arc p else p
  let A : Point P.count → Prop := fun p => ∃ x, H x ∧ x.1.1 = bd (up p)
  have hAup : ∀ p, s p = false → (A p ↔ ∃ x, H x ∧ φ x = p) := fun p hp => by
    have e : up p = p := by simp [up, hp]
    simp only [A, e]
    exact exists_congr fun x => and_congr_right fun hx =>
      ⟨fun h => hbd ((hφval x hx).2.trans h), fun h => by rw [← (hφval x hx).2, h]⟩
  have harc : ∀ p, A (P.arc p) ↔ A p := fun p => by
    have e : up (P.arc p) = up p := by
      cases h : s p <;> simp [up, h, hs.arc, P.arc_arc]
    simp only [A, e]
  have hφa : ∀ x, H x → φ (a x) = P.arc (P.flipPoint (φ x)) := fun x hx => by
    obtain ⟨h0, hcnt, -⟩ := hH x hx
    refine hbd ?_
    rw [(hφval _ ((hHa x).2 hx)).2, ha, nextGap, dif_neg (by omega), ← hnext, (hφval x hx).2]
  have hflip : ∀ p, A (P.flipPoint p) ↔ A p :=
    flipPoint_iff_of_rims hs a hHa (fun x hx => (hφval x hx).1) hφa harc hAup
  have hφ : ∀ p, (A p ∧ s p = false) ↔ ∃ x, H x ∧ φ x = p := fun p =>
    ⟨fun h => (hAup p h.2).1 h.1, fun ⟨x, hx, e⟩ =>
      have hp : s p = false := e ▸ (hφval x hx).1
      ⟨(hAup p hp).2 ⟨x, hx, e⟩, hp⟩⟩
  have hinj : ∀ x y, H x → H y → φ x = φ y → x = y := fun x y hx hy e =>
    Subtype.ext (Place.ext_val ((hφval x hx).2.symm.trans (e ▸ (hφval y hy).2))
      ((hH x hx).1.trans (hH y hy).1.symm))
  have hbval : ∀ x, H x → C.kind (φ x).1 = .glued →
      (b x).1.1 = bd (P.gluePoint (P.arc (φ x))) := fun x hx hk => by
    rw [hb, fst_mateGap, ← (hφval x hx).2, hmate _ hk]
  have hφb : ∀ x, H x → H (b x) →
      C.kind (φ x).1 = .glued ∧ φ (b x) = P.gluePoint (P.arc (φ x)) := fun x hx hbx => by
    obtain hk | hk := hglued (φ x)
    · obtain ⟨p, -, hp⟩ := hHT _ hbx
      rw [hb, fst_mateGap, ← (hφval x hx).2, boundaryMate_beside,
        if_neg (by rw [hk]; decide)] at hp
      exact absurd ((cutEquiv P).injective hp) (by simp)
    · exact ⟨hk, hbd ((hφval _ hbx).2.trans (hbval x hx hk))⟩
  have hout : ∀ x, H x → ¬ H (b x) → C.kind (φ x).1 = .glued → ¬ A (P.gluePoint (φ x)) := by
    intro x hx hbx hk h
    have hs' : s (P.gluePoint (P.arc (φ x))) = false := by
      rw [hs.glue _ ((P.kind_arc _).trans hk), hs.arc, (hφval x hx).1]
      rfl
    obtain ⟨y, hy, e⟩ := (hAup _ hs').1 ((P.arc_gluePoint _ ▸ (harc _).2 h :))
    refine hbx ?_
    rwa [show b x = y from Subtype.ext (Place.ext_val
      (by rw [hbval x hx hk, ← (hφval y hy).2, e])
      (by rw [(hH y hy).1, hb, val_mateGap]; have := (hH x hx).2.1; omega))]
  have hfr : ∀ p, P.IsFrontier A p → p ∈ R ∨ P.arc p ∈ R := fun p hp => by
    have key : ∀ q, s q = false → C.kind q.1 = .glued → A q → ¬ A (P.gluePoint q) → q ∈ R := by
      intro q hq hk hA hn
      obtain ⟨x, hx, rfl⟩ := (hAup q hq).1 hA
      have hbx : ¬ H (b x) := fun h => hn <| (harc _).1 <| by
        rw [P.arc_gluePoint]
        exact ((hφ _).2 ⟨_, h, (hφb x hx h).2⟩).1
      rcases hHf x hx hbx with h | h
      · rw [← (hφval x hx).2, hmark, hk] at h
        exact absurd h (by decide)
      · obtain ⟨r, hr, e⟩ := Finset.mem_image.1 h
        rwa [← hbd (e.trans (hφval x hx).2.symm)]
    exact frontier_mem_run hs harc key hp
  -- a mark crossed inside is a branching vertex
  have hbranch : ∀ u, C.kind u.1 = .lake → C.mark u.1 = true → P.IsInner A u → s u = true →
      L.IsBranch col (bd (P.arc u)) := by
    intro u hk hm hi hsu
    obtain ⟨x, hx, hxu⟩ := (hAup _ (by rw [hs.arc, hsu]; rfl)).1
      ((harc u).2 (hi u (Setoid.refl' _ u)))
    have hcol : col ⟨bd (P.arc u), 0⟩ = true := by
      rw [show (⟨bd (P.arc u), 0⟩ : Place L.count) = x.1 from
        Place.ext_val (by rw [← hxu, (hφval x hx).2]) (hH x hx).1.symm]
      exact x.2.2
    exact isBranch_beside hs hc hsep hreg hk hm hsu hcol
  have hone : P.innerMarks A ≤ 1 := innerMarks_le_one hs fun u v hu hv hum hvm hui hvi hus hvs => by
    have h := ht.branch_unique _ _ (hbranch u hu hum hui hus) (hbranch v hv hvm hvi hvs)
    simpa only [P.arc_arc] using ((vertexSetoid_beside_iff hs).1 h).1
  have hlake := hR.lakeEnds_le hs hflip hfr
  refine ⟨A, ⟨harc, hflip, ?_, fun p q hp hq => ?_, ?_, fun p hp => hstrip p (hfr p hp),
    fun p q hp _ he => eq_of_upperGap_eq_of_isFrontier hs hflip
      (fun r hr => hcoh r (hfr r hr)) hp he, by omega⟩, hfr⟩
  · obtain ⟨r, hr, e⟩ := Finset.mem_image.1 hx₀R
    obtain rfl : r = φ x₀ := hbd (e.trans (hφval x₀ hx₀).2.symm)
    exact ⟨φ x₀, ((hφ _).2 ⟨x₀, hx₀, rfl⟩).1, hout x₀ hx₀ hbx₀ (hR.kind_eq _ hr)⟩
  · exact isPieceStep_of_faceDisc hs harc hflip hHa (fun x y hx hy => hjoin x y (iff_of_true hx hy))
      hφ hφa hφb hp hq
  · exact openEuler_of_faceDisc (fun x => Subtype.ext <| by rw [hb, hb, L.mateGap_mateGap]) hne
      hconn hplanar hs harc hflip hHa hjoin hx₀ hy₀ hφ hinj hφa hφb hout

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
