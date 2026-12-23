/-
The cells of a complex cut along a normal pattern are pieces of its cells.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutCell
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Bound

/-!
# The census of a cut cell

A cell of the complex cut along a normal pattern is the piece of an old cell left when the far
sides of its bounding curves are cut off, and its census is that of the piece.  So cutting along a
normal pattern makes no cell more complex, and keeps the complexity only beside prisms over lakes.

## Main definitions

* `PatternedComplex.Pattern.IsBoundingFamily`: each bounding curve of a cut cell once.

## Main results

* `PatternedComplex.Pattern.IsNormal.isPiece`: a cut cell is a piece.
* `PatternedComplex.Pattern.IsNormal.complexity_cut_eq`: its complexity is that of the piece.
* `PatternedComplex.Pattern.IsNormal.complexity_cut_le`: cutting makes no cell more complex.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- Two images of one set are as large if their maps identify the same elements. -/
theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α}
    {f : α → β} {g : α → γ} (h : ∀ a ∈ s, ∀ b ∈ s, (f a = f b ↔ g a = g b)) :
    (s.image f).card = (s.image g).card := by
  have h₁ : ((s.image fun a => (f a, g a)).image Prod.fst).card =
      (s.image fun a => (f a, g a)).card :=
    Finset.card_image_of_injOn fun x hx y hy e => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact Prod.ext e ((h a ha b hb).1 e)
  have h₂ : ((s.image fun a => (f a, g a)).image Prod.snd).card =
      (s.image fun a => (f a, g a)).card :=
    Finset.card_image_of_injOn fun x hx y hy e => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact Prod.ext ((h a ha b hb).2 e) e
  rw [Finset.image_image] at h₁ h₂
  exact h₁.trans h₂.symm

namespace Pattern

variable (P : C.Pattern)

/-- The points list each curve bounding the cell of `u` once, at a bounding point. -/
structure IsBoundingFamily (u : P.CutDart) {n : ℕ} (c : Fin n → Point P.count) : Prop where
  /-- The points bound. -/
  bounds : ∀ i, P.Bounds u (c i)
  /-- They are on different curves. -/
  injective : ∀ i j, P.SameCurve (c i) (c j) → i = j
  /-- Every bounding curve is listed. -/
  covers : ∀ q, P.Bounds u q → ∃ i, P.SameCurve (c i) q

/-- The bounding curves of a cell can be listed. -/
theorem exists_isBoundingFamily (u : P.CutDart) :
    ∃ (n : ℕ) (c : Fin n → Point P.count), P.IsBoundingFamily u c := by
  let S : Finset (Quotient (circleSetoid P.arc P.flipPoint)) :=
    ({q | P.Bounds u q} : Finset (Point P.count)).image (Quotient.mk _)
  have hex : ∀ i : Fin S.card, ∃ q, P.Bounds u q ∧
      Quotient.mk (circleSetoid P.arc P.flipPoint) q = (S.equivFin.symm i).1 := fun i => by
    obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 (S.equivFin.symm i).2
    exact ⟨q, (Finset.mem_filter.1 hq).2, hq'⟩
  choose c hc hc' using hex
  refine ⟨S.card, c, hc, fun i j h => ?_, fun q hq => ?_⟩
  · refine S.equivFin.symm.injective (Subtype.ext ?_)
    rw [← hc', ← hc']
    exact Quotient.sound h
  · refine ⟨S.equivFin ⟨_, Finset.mem_image.2
      ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩, rfl⟩⟩, Quotient.exact ?_⟩
    rw [hc', Equiv.symm_apply_apply]

variable {P} {u : P.CutDart}

/-- The darts with a property in a cut cell: segments, and both sides of the arcs. -/
theorem card_cutCell_filter (p : Fin (C.cut P).size → Prop) [DecidablePred p] :
    ({e ∈ cellDarts (cutEquiv P u) | p e}).card =
      ({x | P.SameCutCell u (.seg x) ∧ p (cutEquiv P (.seg x))} : Finset (Place P.count)).card +
        (({q | P.Bounds u q ∧ p (cutEquiv P (.along q))} : Finset (Point P.count)).card +
          ({q | P.Bounds u q ∧ p (cutEquiv P (.beside q))} : Finset (Point P.count)).card) := by
  rw [cellDarts, Finset.filter_filter]
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp (P.cutDartEquiv.symm.trans (cutEquiv P)), Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) rfl)
  exact if_congr (and_congr_left' ⟨fun h => SameCutCell.trans h (sameCutCell_along_beside q),
    fun h => SameCutCell.trans h (sameCutCell_along_beside q).symm⟩) rfl rfl

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical) {n : ℕ} {c : Fin n → Point P.count}
  (hc : P.IsBoundingFamily u c)
include hP hC hc

/-- **A cut cell is a piece** of its old cell. -/
theorem isPiece : IsPiece (cellDarts (P.origin u)) (fun i => P.curveDarts (c i))
    fun i => P.farSide u (c i) where
  normal i := hP.isNormalCrossing (c i)
  side i := hP.isCurveSide_farSide hC u (c i)
  subset _ := Finset.filter_subset _ _
  nonempty i := ⟨_, (hP.farSide_at_point hC (hc.bounds i)).2.2⟩
  disjoint i j hij :=
    hP.disjoint_farSide hC (hc.bounds i) (hc.bounds j) fun h => hij (hc.injective i j h)

/-- The segments of a cut cell lie on the edges of the cell left by the inner darts. -/
theorem card_seg_filter (π : Fin C.size → Prop) [DecidablePred π] :
    ({x | P.SameCutCell u (.seg x) ∧ π x.1} : Finset (Place P.count)).card +
        ∑ i, {d ∈ innerDarts (P.curveDarts (c i)) (P.farSide u (c i)) | π d}.card =
      {d ∈ cellDarts (P.origin u) | π d}.card := by
  have hdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin n))
      fun i => {d ∈ innerDarts (P.curveDarts (c i)) (P.farSide u (c i)) | π d} := fun i _ j _ hij =>
    ((hP.isPiece hC hc).disjoint hij).mono
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [← Finset.card_biUnion hdisj,
    ← Finset.card_image_of_injOn (s := ({x | P.SameCutCell u (.seg x) ∧ π x.1} :
      Finset (Place P.count))) (f := fun x => x.1)
      (fun x hx y hy e => hP.eq_of_sameCutCell_seg hC
        (SameCutCell.trans (SameCutCell.symm (Finset.mem_filter.1 hx).2.1)
          (Finset.mem_filter.1 hy).2.1) e),
    ← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card (Finset.ext fun d => ?_)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro (⟨x, ⟨hx, hπ⟩, rfl⟩ | ⟨i, hi, hπ⟩)
      · exact ⟨hx.mem_cellDarts, hπ⟩
      · exact ⟨(hP.isPiece hC hc).subset i (Finset.mem_filter.1 hi).1, hπ⟩
    · rintro ⟨hd, hπ⟩
      by_cases h : ∃ i, d ∈ innerDarts (P.curveDarts (c i)) (P.farSide u (c i))
      · exact Or.inr (h.imp fun i hi => ⟨hi, hπ⟩)
      · obtain ⟨x, rfl, hx⟩ := (hP.exists_seg_iff hC).2 ⟨hd, fun q hq hin => by
          obtain ⟨i, hi⟩ := hc.covers q hq
          exact h ⟨i, by rwa [hi.curveDarts_eq, hi.farSide_eq u]⟩⟩
        exact Or.inl ⟨x, ⟨hx, hπ⟩, rfl⟩
  · refine Finset.disjoint_left.2 fun d hd hd' => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hd'
    exact hP.notMem_innerDarts_of_seg hC (Finset.mem_filter.1 hx).2.1 _ (Finset.mem_filter.1 hi).1

/-- The arcs of the bounding lakes are the crossed darts of the far sides. -/
theorem card_bounds_filter (π : Fin C.size → Prop) [DecidablePred π] :
    ({q | P.Bounds u q ∧ π (P.arc q).1} : Finset (Point P.count)).card =
      ∑ i, {d ∈ legDarts (P.curveDarts (c i)) (P.farSide u (c i)) | π d}.card := by
  have hdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin n))
      fun i => {d ∈ legDarts (P.curveDarts (c i)) (P.farSide u (c i)) | π d} := fun i _ j _ hij =>
    ((hP.isPiece hC hc).disjoint hij).mono
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_bij (fun q _ => (P.arc q).1) (fun q hq => ?_) (fun q hq r hr e => ?_)
    fun d hd => ?_
  · obtain ⟨-, hq, hπ⟩ := Finset.mem_filter.1 hq
    obtain ⟨i, hi⟩ := hc.covers q hq
    have hs := hi.trans (P.sameCurve_arc q)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(hP.bounds_flipPoint_iff hC (hc.bounds i) hs).1 hq.flipPoint_arc,
        fst_mem_curveDarts hs⟩, hπ⟩⟩
  · have := hP.eq_of_bounds hC (Finset.mem_filter.1 hq).2.1.flipPoint_arc
      (Finset.mem_filter.1 hr).2.1.flipPoint_arc (by simp [e])
    exact P.arc.injective (P.flipPoint.injective this)
  · obtain ⟨i, -, hd⟩ := Finset.mem_biUnion.1 hd
    obtain ⟨hd, hπ⟩ := Finset.mem_filter.1 hd
    obtain ⟨hf, hX⟩ := Finset.mem_filter.1 hd
    obtain ⟨j, hj⟩ := mem_curveDarts.1 hX
    refine ⟨P.arc ⟨d, j⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, by rw [P.arc_arc]⟩
    · have := ((hP.bounds_flipPoint_iff hC (hc.bounds i) hj).2 hf).arc_flipPoint
      rwa [flipPoint_flipPoint] at this
    · rwa [P.arc_arc]

omit hc in
/-- In a lake the segments of one cut cell in one old region are in one new region. -/
theorem sameRegion_seg_of_lake {x y : Place P.count} (hx : P.SameCutCell u (.seg x))
    (hy : P.SameCutCell u (.seg y)) (hk : C.kind x.1 = .lake) (hxy : C.SameRegion x.1 y.1) :
    (C.cut P).SameRegion (cutEquiv P (.seg x)) (cutEquiv P (.seg y)) := by
  obtain ⟨k, hk'⟩ := exists_iterate_succPlace_eq hxy
  clear hxy
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact (show x = y from hk') ▸ Perm.SameCycle.refl _ _
    by_cases hlt : x.2.1 < P.count x.1
    · let q : Point P.count := ⟨x.1, ⟨x.2.1, hlt⟩⟩
      have hxq : P.gapBefore q = x := Place.ext_val rfl rfl
      have hq : P.Bounds u q :=
        SameCutCell.trans hx (hxq ▸ sameCutCell_seg_beforePlace q)
      have hd : C.SameRegion x.1 x.1 := Perm.SameCycle.refl _ _
      have ha : C.SameRegion x.1 (P.arc q).1 := P.sameRegion_arc q
      have hx0 : x = rimPlace P.count x.1 x.2.1 := by
        have h := rimPlace_offset_add (count := P.count) x.1 0 x.2.1
          (Nat.le_of_lt_succ x.2.2)
        rw [rimOffset_zero, zero_add] at h
        exact (h.trans (Place.ext_val rfl rfl)).symm
      have hposq : rimPos x.1 q = x.2.1 + 1 := by
        simp [rimPos, q, dartDist_self]
      have hlta : rimPos x.1 q < rimPos x.1 (P.arc q) := by
        refine rimPos_lt_rimPos_of_dartDist_lt hd ?_
        rw [show q.1 = x.1 from rfl, dartDist_self]
        refine Nat.pos_of_ne_zero fun e => hP.arc_fst_ne q ?_
        have := (dartDist_spec ha).2
        rw [e] at this
        exact this.symm
      have hb := rimPos_lt (count := P.count) ha
      by_cases hkm : k < rimPos x.1 (P.arc q) - x.2.1
      · -- the far places of the arc are on the other side of its curve
        exfalso
        have hy' : y = rimPlace P.count x.1 (x.2.1 + k) := by
          rw [← iterate_succPlace_rimPlace, ← hx0, hk']
        have hsame := hP.label_eq_of_sameCutCell hC q (SameCutCell.trans hx.symm hy)
        change P.placeLabel q x = P.placeLabel q y at hsame
        have hon : ∀ r : Point P.count, C.SameRegion x.1 r.1 →
            rimPos x.1 r < rimPos x.1 (P.arc q) → r ≠ q → P.onCurve q r = 0 := by
          refine fun r hr hlt' hne => onCurve_eq_zero fun hs => ?_
          rcases (hP.isNormalCrossing q).lake_once q.1 (fst_mem_curveDarts (SameCurve.refl q))
            (P.arc q).1 (fst_mem_curveDarts (P.sameCurve_arc q)) r.1 (fst_mem_curveDarts hs) hk
            ha hr with e | e | e
          · exact hP.arc_fst_ne q e.symm
          · exact hne (hP.eq_of_sameCurve hs.symm e.symm)
          · rw [← hP.eq_of_sameCurve ((P.sameCurve_arc q).symm.trans hs) e] at hlt'
            exact lt_irrefl _ hlt'
        have hsum₀ : ∑ r : Point P.count with C.SameRegion x.1 r.1 ∧ rimPos x.1 r ≤ x.2.1,
            P.onCurve q r = 0 := Finset.sum_eq_zero fun r hr => by
          obtain ⟨-, hr, hle⟩ := Finset.mem_filter.1 hr
          exact hon r hr (by omega) fun e => by rw [e] at hle; omega
        have hsum₁ : ∑ r : Point P.count with C.SameRegion x.1 r.1 ∧
            rimPos x.1 r ≤ x.2.1 + k, P.onCurve q r = 1 := by
          rw [Finset.sum_eq_single q (fun r hr hne => by
              obtain ⟨-, hr, hle⟩ := Finset.mem_filter.1 hr
              exact hon r hr (by omega) hne)
            fun hn => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ q,
              Perm.SameCycle.refl _ _, by omega⟩) hn]
          exact if_pos (SameCurve.refl q)
        rw [hy', hP.placeLabel_rimPlace hC q _ _ (by omega), hsum₁] at hsame
        rw [hx0] at hsame
        rw [hP.placeLabel_rimPlace hC q _ _ (by omega), ← hx0, hsum₀, add_zero] at hsame
        exact one_ne_zero (add_left_cancel (hsame.symm.trans (add_zero _).symm))
      · have hstep : (succPlace P.count)^[rimPos x.1 (P.arc q) - x.2.1] x = (P.arc q).place := by
          have h := iterate_succPlace_rimPlace (count := P.count) x.1 x.2.1
            (rimPos x.1 (P.arc q) - x.2.1)
          rw [← hx0, Nat.add_sub_cancel' (by omega : x.2.1 ≤ rimPos x.1 (P.arc q))] at h
          exact h.trans (rimPlace_rimPos ha)
        have hnext : P.cutNext (.seg x) = .along q := P.cutNext_seg_eq_along rfl rfl
        have hreg : (C.cut P).SameRegion (cutEquiv P (.seg x))
            (cutEquiv P (.seg (P.arc q).place)) := by
          have h₁ : (C.cut P).SameRegion (cutEquiv P (.seg x))
              ((C.cut P).next ((C.cut P).next (cutEquiv P (.seg x)))) :=
            ((Perm.SameCycle.refl _ _).apply_right).apply_right
          rwa [cut_next, hnext, cut_next] at h₁
        refine hreg.trans (ih (k - (rimPos x.1 (P.arc q) - x.2.1)) (by omega) ?_ ?_ ?_)
        · exact SameCutCell.trans hq
            ((sameCutCell_along_beside q).symm.trans (sameCutCell_cutNext (CutDart.along q)))
        · exact (C.kind_eq_of_sameRegion ha).trans hk
        · rw [← hstep, ← iterate_add_apply, Nat.sub_add_cancel (by omega), hk']
    · have := x.2.2
      have hnext : P.cutNext (.seg x) = .seg (succPlace P.count x) := by
        rw [succPlace, dif_neg hlt]
        exact P.cutNext_seg_eq_seg (by omega) rfl rfl
      have hreg : (C.cut P).SameRegion (cutEquiv P (.seg x))
          (cutEquiv P (.seg (succPlace P.count x))) := by
        rw [← hnext, ← cut_next]
        exact (Perm.SameCycle.refl _ _).apply_right
      refine hreg.trans (ih (k - 1) (by omega)
        (SameCutCell.trans hx (hnext ▸ sameCutCell_cutNext (CutDart.seg x)))
        ((C.kind_eq_of_sameRegion (sameRegion_succPlace x)).trans hk) ?_)
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, hk']

omit hc in
/-- Bounding points of one curve are on one new lake. -/
theorem sameRegion_beside {q r : Point P.count} (hq : P.Bounds u q) (hr : P.Bounds u r)
    (hs : P.SameCurve q r) :
    (C.cut P).SameRegion (cutEquiv P (.beside q)) (cutEquiv P (.beside r)) := by
  let R : Point P.count → Prop := fun r =>
    (C.cut P).SameRegion (cutEquiv P (.beside q)) (cutEquiv P (.beside r))
  have hfwd : ∀ r, R r → R (P.arc (P.flipPoint r)) := fun r h => by
    have h₁ : (C.cut P).SameRegion (cutEquiv P (.beside q))
        ((C.cut P).next (cutEquiv P (.beside r))) := Perm.SameCycle.apply_right h
    rwa [cut_next] at h₁
  have hbwd : ∀ r, R r → R (P.flipPoint (P.arc r)) := fun r h => by
    have h₁ := (Perm.SameCycle.refl (C.cut P).next
      (cutEquiv P (.beside (P.flipPoint (P.arc r))))).apply_right
    rw [cut_next] at h₁
    simp only [cutNext, flipPoint_flipPoint, P.arc_arc] at h₁
    exact Perm.SameCycle.trans h h₁.symm
  have hle : circleSetoid P.arc P.flipPoint ≤ Setoid.ker fun r => R r ∨ R (P.flipPoint r) := by
    refine circleSetoid_le (fun r => propext ?_) fun r => propext ?_
    · constructor
      · rintro (hb | hb)
        · exact Or.inr (hbwd r hb)
        · exact Or.inl (by simpa using hfwd _ hb)
      · rintro (hb | hb)
        · exact Or.inr (by simpa [P.arc_arc] using hbwd _ hb)
        · exact Or.inl (by simpa [P.arc_arc] using hfwd _ hb)
    · dsimp only
      rw [flipPoint_flipPoint]
      exact or_comm
  rcases (iff_of_eq (hle hs)).1 (Or.inl (Perm.SameCycle.refl _ _)) with h | h
  · exact h
  · exfalso
    have hb : P.Bounds u (P.flipPoint r) :=
      SameCutCell.trans hq (cellSetoid_of_sameRegion h)
    exact (hP.bounds_iff hC hq hs).1 hr ((hP.bounds_flipPoint_iff hC hq hs).1 hb)

/-- An old lake dart of the cell that is in a kept lake leads to a lake dart of the cut cell. -/
private theorem exists_lake_of_kept {d : Fin C.size} (hdK : d ∈ cellDarts (P.origin u))
    (hdk : C.kind d = .lake)
    (hkeep : ∀ i, d ∈ P.farSide u (c i) →
      ∃ x ∈ P.curveDarts (c i), C.SameRegion d x) :
    ∃ w, P.SameCutCell u w ∧ P.cutKind w = .lake ∧
      ((∃ x, w = .seg x ∧ regionKey x.1 = regionKey d) ∨
        ∃ q, w = .along q ∧ regionKey q.1 = regionKey d) := by
  by_cases h : ∃ i, d ∈ innerDarts (P.curveDarts (c i)) (P.farSide u (c i))
  · obtain ⟨i, hi⟩ := h
    obtain ⟨x, hxX, hdx⟩ := hkeep i (Finset.mem_filter.1 hi).1
    obtain ⟨j, hj⟩ := mem_curveDarts.1 hxX
    have hk : C.kind x = .lake := (C.kind_eq_of_sameRegion hdx).trans hdk
    have hkey : regionKey x = regionKey d := regionKey_eq_iff.2 hdx.symm
    rcases (hc.bounds i).or_flipPoint hj with hb | hb
    · exact ⟨.along ⟨x, j⟩, SameCutCell.trans hb (sameCutCell_along_beside _).symm, hk,
        Or.inr ⟨_, rfl, hkey⟩⟩
    · exact ⟨.seg (Point.place ⟨x, j⟩),
        SameCutCell.trans hb (sameCutCell_seg_place _).symm, hk, Or.inl ⟨_, rfl, hkey⟩⟩
  · obtain ⟨x, hxd, hx⟩ := (hP.exists_seg_iff hC).2 ⟨hdK, fun q hq hin => by
      obtain ⟨i, hi⟩ := hc.covers q hq
      exact h ⟨i, by rwa [hi.curveDarts_eq, hi.farSide_eq u]⟩⟩
    exact ⟨.seg x, hx, by rw [cutKind, hxd, hdk], Or.inl ⟨x, rfl, by rw [hxd]⟩⟩

/-- The lakes of a cut cell: the old ones that reach into it and one for each bounding curve. -/
theorem card_lakes_cut :
    (lakes (cellDarts (cutEquiv P u))).card =
      (keptLakes (cellDarts (P.origin u)) (fun i => P.curveDarts (c i))
        fun i => P.farSide u (c i)).card + n := by
  let F : P.CutDart → Quotient (circleSetoid P.arc P.flipPoint) ⊕ Fin C.size := fun w =>
    match w with
    | .beside q => .inl (Quotient.mk _ q)
    | .seg x => .inr (regionKey x.1)
    | .along q => .inr (regionKey q.1)
  have hFnext : ∀ w, F (P.cutNext w) = F w := by
    rintro (x | q | q)
    · simp only [cutNext]
      split_ifs
      · rfl
      · exact congrArg Sum.inr (regionKey_eq_iff.2 (sameRegion_iterate_next 1 x.1).symm)
    · exact congrArg Sum.inr (regionKey_eq_iff.2 (P.sameRegion_arc q).symm)
    · exact congrArg Sum.inl
        (Quotient.sound ((P.sameCurve_flipPoint q).trans (P.sameCurve_arc _)).symm)
  -- an old lake dart of the cell leads to a segment
  have hseg : ∀ w, P.SameCutCell u w → P.cutKind w = .lake → (∀ q, w ≠ .beside q) →
      ∃ x, P.SameCutCell u (.seg x) ∧ C.kind x.1 = .lake ∧ F w = .inr (regionKey x.1) ∧
        (C.cut P).SameRegion (cutEquiv P w) (cutEquiv P (.seg x)) := by
    rintro (x | q | q) hw hk hne
    · exact ⟨x, hw, hk, rfl, Perm.SameCycle.refl _ _⟩
    · refine ⟨(P.arc q).place, SameCutCell.trans hw (sameCutCell_cutNext (CutDart.along q)),
        (P.kind_arc q).trans hk, congrArg Sum.inr (regionKey_eq_iff.2 (P.sameRegion_arc q)), ?_⟩
      have h₁ := (Perm.SameCycle.refl (C.cut P).next (cutEquiv P (.along q))).apply_right
      rwa [cut_next] at h₁
    · exact absurd rfl (hne q)
  let S : Finset (Fin (C.cut P).size) :=
    {e ∈ cellDarts (cutEquiv P u) | (C.cut P).kind e = .lake}
  have hker : ∀ a ∈ S, ∀ b ∈ S, (regionKey a = regionKey b ↔
      F ((cutEquiv P).symm a) = F ((cutEquiv P).symm b)) := by
    intro a ha b hb
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective a
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, regionKey_eq_iff]
    simp only [S, Finset.mem_filter, PatternedComplex.mem_cellDarts, cut_kind] at ha hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨m, hm⟩ := SameRegion.exists_iterate h
      clear h ha hb
      induction m generalizing v with
      | zero => exact congrArg F ((cutEquiv P).injective hm)
      | succ m ih =>
        rw [iterate_succ_apply, cut_next] at hm
        exact (hFnext v).symm.trans (ih (P.cutNext v) hm)
    · by_cases hv : ∃ q, v = .beside q
      · obtain ⟨q, rfl⟩ := hv
        rcases w with x | r | r <;> try simp [F] at h
        exact hP.sameRegion_beside hC ha.1 hb.1 (Quotient.exact (by simpa [F] using h))
      · have hw : ¬ ∃ q, w = .beside q := by
          rintro ⟨q, rfl⟩
          rcases v with x | r | r <;> simp [F] at h hv
        obtain ⟨x, hx, hkx, hFx, hvx⟩ := hseg v ha.1 ha.2 (not_exists.1 hv)
        obtain ⟨y, hy, -, hFy, hwy⟩ := hseg w hb.1 hb.2 (not_exists.1 hw)
        rw [hFx, hFy] at h
        exact (hvx.trans (hP.sameRegion_seg_of_lake hC hx hy hkx
          (regionKey_eq_iff.1 (Sum.inr_injective h)))).trans hwy.symm
  have himg : S.image (fun e => F ((cutEquiv P).symm e)) =
      ((Finset.univ.image fun i => Quotient.mk (circleSetoid P.arc P.flipPoint) (c i)).disjSum
        (keptLakes (cellDarts (P.origin u)) (fun i => P.curveDarts (c i))
          fun i => P.farSide u (c i))) := by
    ext k
    simp only [S, Finset.mem_image, Finset.mem_filter, PatternedComplex.mem_cellDarts]
    constructor
    · rintro ⟨e, ⟨he, hke⟩, rfl⟩
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
      rw [cut_kind] at hke
      rw [Equiv.symm_apply_apply]
      by_cases hw : ∃ q, w = .beside q
      · obtain ⟨q, rfl⟩ := hw
        obtain ⟨i, hi⟩ := hc.covers q he
        exact Finset.inl_mem_disjSum.2
          (Finset.mem_image.2 ⟨i, Finset.mem_univ i, Quotient.sound hi⟩)
      · obtain ⟨x, hx, hkx, hFx, -⟩ := hseg w he hke (not_exists.1 hw)
        rw [hFx]
        refine Finset.inr_mem_disjSum.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2
          ⟨SameCutCell.mem_cellDarts hx, hkx, fun i hi => ?_⟩))
        by_contra hX
        exact hP.notMem_innerDarts_of_seg hC hx (c i)
          (Finset.mem_filter.2 ⟨hi, fun h => hX (crosses_of_mem h)⟩)
    · rcases k with k | k
      · intro hk
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.inl_mem_disjSum.1 hk)
        exact ⟨cutEquiv P (.beside (c i)), ⟨hc.bounds i, cut_kind P _⟩,
          by rw [Equiv.symm_apply_apply]⟩
      · intro hk
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.inr_mem_disjSum.1 hk)
        obtain ⟨hdK, hdk, hkeep⟩ := Finset.mem_filter.1 hd
        obtain ⟨w, hw, hk, hkey⟩ := hP.exists_lake_of_kept hC hc hdK hdk hkeep
        refine ⟨cutEquiv P w, ⟨hw, (cut_kind P w).trans hk⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        rcases hkey with ⟨x, rfl, hx⟩ | ⟨q, rfl, hq⟩
        exacts [congrArg Sum.inr hx, congrArg Sum.inr hq]
  rw [lakes, card_image_eq_of_iff hker, himg, Finset.card_disjSum,
    Finset.card_image_of_injective _ fun i j h => hc.injective i j (Quotient.exact h),
    Finset.card_fin, add_comm]

/-- **The darts of a cut cell**: the far sides go and each crossed edge gives three. -/
theorem card_cellDarts_cut :
    (cellDarts (cutEquiv P u)).card + ∑ i, (P.farSide u (c i)).card =
      (cellDarts (P.origin u)).card +
        3 * ∑ i, (legDarts (P.curveDarts (c i)) (P.farSide u (c i))).card := by
  have h₀ := card_cutCell_filter (u := u) fun _ => True
  have h₁ := hP.card_seg_filter hC hc fun _ => True
  have h₂ := hP.card_bounds_filter hC hc fun _ => True
  simp only [Finset.filter_true, and_true] at h₀ h₁ h₂
  have hT : ∀ i, (innerDarts (P.curveDarts (c i)) (P.farSide u (c i))).card +
      (legDarts (P.curveDarts (c i)) (P.farSide u (c i))).card = (P.farSide u (c i)).card :=
    fun i => by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not _
  rw [← Finset.sum_congr rfl fun i _ => hT i, Finset.sum_add_distrib]
  omega

/-- **The bridges of a cut cell** are those off the far sides. -/
theorem card_bridgeDarts_cut :
    (bridgeDarts (cellDarts (cutEquiv P u))).card +
      ∑ i, (bridgeDarts (innerDarts (P.curveDarts (c i)) (P.farSide u (c i)))).card =
      (bridgeDarts (cellDarts (P.origin u))).card := by
  have h₁ : ∑ i, (bridgeDarts (innerDarts (P.curveDarts (c i)) (P.farSide u (c i)))).card + _ =
      (bridgeDarts (cellDarts (P.origin u))).card :=
    (add_comm _ _).trans (hP.card_seg_filter hC hc C.IsBridge)
  rw [← h₁, add_comm, add_right_inj, bridgeDarts,
    card_cutCell_filter (u := u) (C.cut P).IsBridge]
  have ha : ({q | P.Bounds u q ∧ (C.cut P).IsBridge (cutEquiv P (.along q))} :
      Finset (Point P.count)) = ∅ :=
    Finset.filter_false_of_mem fun q _ h => by simp [IsBridge, cutFlip, cutKind] at h
  have hb : ({q | P.Bounds u q ∧ (C.cut P).IsBridge (cutEquiv P (.beside q))} :
      Finset (Point P.count)) = ∅ :=
    Finset.filter_false_of_mem fun q _ h => by simp [IsBridge, cut_kind, cutKind] at h
  rw [ha, hb, Finset.card_empty, add_zero, add_zero]
  refine congrArg Finset.card (Finset.filter_congr fun x _ => and_congr_right fun _ => ?_)
  simp [IsBridge, cutFlip, cutKind]

/-- **The complexity of a cut cell** is that of the piece. -/
theorem complexity_cut_eq :
    complexity (cellDarts (cutEquiv P u)) =
      pieceComplexity (cellDarts (P.origin u)) (fun i => P.curveDarts (c i))
        fun i => P.farSide u (c i) := by
  have hpiece := hP.isPiece hC hc
  have halong : ∀ q : Point P.count,
      (C.cut P).kind (cutEquiv P (.along q)) = C.kind (P.arc q).1 := fun q => by
    rw [cut_kind, cutKind, P.kind_arc]
  have hflipalong : ∀ q : Point P.count,
      (C.cut P).kind ((C.cut P).flip (cutEquiv P (.along q))) = .lake := fun q => by
    rw [cut_flip, cut_kind]
    rfl
  have hbeside : ∀ q : Point P.count, (C.cut P).kind (cutEquiv P (.beside q)) = .lake :=
    fun q => cut_kind P _
  -- the darts and the bridges
  have htot := hP.card_cellDarts_cut hC hc
  have hB := hP.card_bridgeDarts_cut hC hc
  have hsT : ∑ i, (P.farSide u (c i)).card ≤ (cellDarts (P.origin u)).card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hpiece.disjoint hij)]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => hpiece.subset i)
  -- the caps
  have hCap : (capDarts (cellDarts (cutEquiv P u))).card +
      ∑ i, (capDarts (innerDarts (P.curveDarts (c i)) (P.farSide u (c i)))).card =
      (capDarts (cellDarts (P.origin u))).card := by
    have h₁ : ∑ i, (capDarts (innerDarts (P.curveDarts (c i)) (P.farSide u (c i)))).card + _ =
        (capDarts (cellDarts (P.origin u))).card :=
      (add_comm _ _).trans (hP.card_seg_filter hC hc fun d => C.kind d = .cap)
    rw [← h₁, add_comm, add_right_inj, capDarts,
      card_cutCell_filter (u := u) fun e => (C.cut P).kind e = .cap]
    have ha : ({q | P.Bounds u q ∧ (C.cut P).kind (cutEquiv P (.along q)) = .cap} :
        Finset (Point P.count)) = ∅ := Finset.filter_false_of_mem fun q _ h => by
      rw [halong] at h
      exact (hP.isNormalCrossing (P.arc q)).kind_ne_cap _
        (fst_mem_curveDarts (SameCurve.refl _)) h.2
    have hb : ({q | P.Bounds u q ∧ (C.cut P).kind (cutEquiv P (.beside q)) = .cap} :
        Finset (Point P.count)) = ∅ :=
      Finset.filter_false_of_mem fun q _ h => by simp [hbeside] at h
    rw [ha, hb, Finset.card_empty, add_zero, add_zero]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => and_congr_right fun _ => ?_)
    simp [cutKind]
  -- the rims
  have hR : (rimDarts (cellDarts (cutEquiv P u))).card +
      ∑ i, (rimDarts (innerDarts (P.curveDarts (c i)) (P.farSide u (c i)))).card =
      (rimDarts (cellDarts (P.origin u))).card +
        ∑ i, {d ∈ legDarts (P.curveDarts (c i)) (P.farSide u (c i)) | C.kind d = .glued}.card := by
    have h₁ : ∑ i, (rimDarts (innerDarts (P.curveDarts (c i)) (P.farSide u (c i)))).card + _ =
        (rimDarts (cellDarts (P.origin u))).card := (add_comm _ _).trans
      (hP.card_seg_filter hC hc fun d => C.kind d = .glued ∧ C.kind (C.flip d) ≠ .glued)
    rw [← h₁, add_comm (rimDarts (cellDarts (cutEquiv P u))).card, add_assoc, add_right_inj,
      rimDarts, card_cutCell_filter (u := u)
        fun e => (C.cut P).kind e = .glued ∧ (C.cut P).kind ((C.cut P).flip e) ≠ .glued,
      ← hP.card_bounds_filter hC hc fun d => C.kind d = .glued]
    refine congrArg₂ (· + ·)
      (congrArg Finset.card (Finset.filter_congr fun x _ => and_congr_right fun _ => ?_)) ?_
    · simp [cutFlip, cutKind]
    · have hb : ({q | P.Bounds u q ∧ (C.cut P).kind (cutEquiv P (.beside q)) = .glued ∧
          (C.cut P).kind ((C.cut P).flip (cutEquiv P (.beside q))) ≠ .glued} :
          Finset (Point P.count)) = ∅ :=
        Finset.filter_false_of_mem fun q _ h => by simp [hbeside] at h
      rw [hb, Finset.card_empty, add_zero]
      refine congrArg Finset.card (Finset.filter_congr fun q _ => and_congr_right fun _ => ?_)
      rw [halong, hflipalong]
      simp
  have hsR : ∑ i, (rimDarts (innerDarts (P.curveDarts (c i)) (P.farSide u (c i)))).card ≤
      (rimDarts (cellDarts (P.origin u))).card :=
    hpiece.sum_card_filter_le _
  rw [complexity, pieceComplexity, hP.card_lakes_cut hC hc, weight]
  congr 1 <;> omega

omit hc in
/-- **Cutting along a normal pattern makes no cell more complex**, and keeps the complexity only if
all far sides are prisms over lakes. -/
theorem complexity_cut_le (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (hw : weight (cellDarts (P.origin u)) ≤ 120) :
    complexity (cellDarts (cutEquiv P u)) ≤ complexity (cellDarts (P.origin u)) ∧
      (complexity (cellDarts (cutEquiv P u)) = complexity (cellDarts (P.origin u)) →
        ∀ q, P.Bounds u q → IsPrismSide (P.curveDarts q) (P.farSide u q)) := by
  obtain ⟨n, c, hc⟩ := P.exists_isBoundingFamily u
  have h := (hP.isPiece hC hc).complexity_le_and hV hB hw
  rw [hP.complexity_cut_eq hC hc]
  refine ⟨h.1, fun he q hq => ?_⟩
  obtain ⟨i, hi⟩ := hc.covers q hq
  exact hi.curveDarts_eq ▸ hi.farSide_eq u ▸ h.2 he i

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
