/-
The carrier of a normal pattern on spherical cells has few points.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.NormalCarrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Children
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.CutSpherical

/-!
# The size of the carrier of a normal pattern

The curves through the points of a dart are ordered along it, and the tails beyond a later one are
beyond every earlier one.  When two neighbours have the same tails beyond them, the cut cell
between them is a prism whose sides have four edges, so that their arcs join the same darts and
the curves are of one type.  Hence the types met on a dart number at most the tails of its cell.

## Main results

* `PatternedComplex.Pattern.IsNormal.curveType_eq_of_subset`: one set of tails beyond, one type.
* `PatternedComplex.Pattern.IsNormal.carrier_count_le_card_cellDarts`: the types on a dart are
  at most the darts of its cell.
* `PatternedComplex.Pattern.IsNormal.sum_carrier_count_le`: the carrier has at most quadratically
  many points.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

namespace IsNormal

variable (hP : P.IsNormal)
include hP

/-- The sides of a curve along the dart of one of its points. -/
theorem placeLabel_self (p : Point P.count) (a : Fin (P.count p.1 + 1)) :
    P.placeLabel p ⟨p.1, a⟩ =
      crossingPotential (P.curveDarts p) p.1 + if p.2.1 < a.1 then 1 else 0 := by
  refine congrArg (crossingPotential (P.curveDarts p) p.1 + ·) ?_
  rw [Finset.sum_filter, Finset.sum_eq_single p.2]
  · exact if_congr Iff.rfl (if_pos (SameCurve.refl p)) rfl
  · intro i _ hi
    rw [onCurve_eq_zero (q := ⟨p.1, i⟩) fun h => hi (hP.edge_once p.1 p.2 i h).symm, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

variable (hC : C.IsSpherical)
include hC

/-- **The tails beyond a later curve on a dart are beyond an earlier one.** -/
theorem farSide_subset_of_le {d : Fin C.size} {i j : Fin (P.count d)} (h : i ≤ j) :
    P.farSide (.seg (P.gapBefore ⟨d, j⟩)) ⟨d, j⟩ ⊆
      P.farSide (.seg (P.gapBefore ⟨d, i⟩)) ⟨d, i⟩ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact subset_rfl
  intro e he
  obtain ⟨hcell, hne⟩ := Finset.mem_filter.1 he
  have hdis := hP.disjoint_farSide_of_bounds hC
    (u := .seg (P.gapBefore ⟨d, i⟩)) (v := .seg (P.gapBefore ⟨d, j⟩))
    (q := ⟨d, i⟩) (q' := ⟨d, j⟩)
    (sameCutCell_seg_beforePlace _) (sameCutCell_seg_beforePlace _) (Setoid.refl' _ _)
    fun hs => hlt.ne (hP.edge_once d i j hs)
  have hfar : e ∈ P.farSide (.seg (P.gapBefore ⟨d, i⟩)) ⟨d, j⟩ := by
    refine Finset.mem_filter.2 ⟨hcell, ?_⟩
    have h₁ := hP.placeLabel_self (⟨d, j⟩ : Point P.count) i.castSucc
    have h₂ := hP.placeLabel_self (⟨d, j⟩ : Point P.count) j.castSucc
    rw [if_neg (by simpa using hlt.le)] at h₁
    rw [if_neg (by simp)] at h₂
    exact fun hh => hne (hh.trans (h₁.trans h₂.symm))
  have hnot := Finset.disjoint_right.1 hdis hfar
  refine Finset.mem_filter.2 ⟨hcell, fun hh => hnot (Finset.mem_filter.2 ⟨hcell, ?_⟩)⟩
  rw [hh]
  show P.placeLabel _ ⟨d, i.castSucc⟩ ≠ P.placeLabel _ ⟨d, j.castSucc⟩
  rw [hP.placeLabel_self (⟨d, i⟩ : Point P.count), hP.placeLabel_self (⟨d, i⟩ : Point P.count),
    if_neg (by simp), if_pos (by simpa using hlt), add_zero]
  exact fun hh' => one_ne_zero (add_left_cancel (hh'.symm.trans (add_zero _).symm))

/-- In a cell between two curves without old tails each arc of one curve has beside it an arc of
the other between the same darts. -/
theorem exists_arc_of_band (hS : (C.cut P).IsSpherical) {u : P.CutDart} {q₁ q₂ : Point P.count}
    (h₁ : P.Bounds u q₁) (h₂ : P.Bounds u q₂) (hne : ¬ P.SameCurve q₁ q₂)
    (hall : ∀ r, P.Bounds u r → P.SameCurve q₁ r ∨ P.SameCurve q₂ r)
    (hE : ∀ d, ¬ P.SameCutCell u (.seg ⟨d, 0⟩)) {r : Point P.count} (hr : P.SameCurve q₁ r) :
    ∃ x, P.SameCurve q₂ x ∧ x.1 = r.1 ∧ (P.arc x).1 = (P.arc r).1 := by
  have key : ∀ r, P.SameCurve q₁ r → P.Bounds u r →
      ∃ x, P.SameCurve q₂ x ∧ x.1 = r.1 ∧ (P.arc x).1 = (P.arc r).1 := by
    intro r hs hb
    obtain ⟨t, ht, -, hts⟩ := hP.exists_next_point hs hall hE hb
    have hfour := next_four_rot_of_ends hS
      (fun e he hrot => he.elim
        (fun h => hrot.elim (not_sameRegion_beside_rot h) (not_sameRegion_beside_rot h))
        fun h => hrot.elim (not_sameRegion_beside_rot h) (not_sameRegion_beside_rot h))
      (fun h => by
        obtain ⟨r', hr', hs'⟩ := exists_beside_of_sameRegion h
        exact hne (by injection hr' with hr'; rwa [hr']))
      (fun e => hP.sameRegion_crossEnd_band hC h₁ h₂ hall hE)
      (fun e => hP.sameRegion_crossEnd_band hC h₂ h₁ (fun r hr => (hall r hr).symm) hE)
      (hP.sameRegion_beside hC h₁ hb hs)
    have hinj : Injective P.cutNext := fun a b h =>
      (cutEquiv P).injective ((C.cut P).next.injective (by rw [cut_next, cut_next, h]))
    simp only [cut_rot, cut_next] at hfour
    have hfour' := (cutEquiv P).injective hfour
    change P.cutNext (P.cutNext (P.cutNext (P.cutNext (.seg (P.arc r).place)))) =
      P.cutNext (.along r) at hfour'
    rw [← ht, cutNext_seg_beforePlace] at hfour'
    have hlast : (CutDart.seg (P.arc t).place : P.CutDart) = .seg (P.gapBefore r) :=
      hinj ((hinj hfour').trans (P.cutNext_seg_beforePlace r).symm)
    injection hlast with hlast
    refine ⟨P.arc t, hts.trans (P.sameCurve_arc t),
      congrArg (fun z : Place P.count => z.1) hlast, ?_⟩
    rw [P.arc_arc]
    exact congrArg (fun z : Place P.count => z.1) ht
  rcases h₁.or_flipPoint hr with hb | hb
  · exact key r hr hb
  · have hb' := hb.arc_flipPoint
    rw [flipPoint_flipPoint] at hb'
    obtain ⟨x, hx, hx₁, hx₂⟩ := key _ (hr.trans (P.sameCurve_arc r)) hb'
    rw [P.arc_arc] at hx₂
    exact ⟨P.arc x, hx.trans (P.sameCurve_arc x), hx₂, by rw [P.arc_arc, hx₁]⟩

/-- The type of the first of two curves with no old tails between them is part of that of the
second. -/
theorem curveType_subset_of_band (hS : (C.cut P).IsSpherical) {u : P.CutDart}
    {q₁ q₂ : Point P.count} (h₁ : P.Bounds u q₁) (h₂ : P.Bounds u q₂)
    (hne : ¬ P.SameCurve q₁ q₂)
    (hall : ∀ r, P.Bounds u r → P.SameCurve q₁ r ∨ P.SameCurve q₂ r)
    (hE : ∀ d, ¬ P.SameCutCell u (.seg ⟨d, 0⟩)) : P.curveType q₁ ⊆ P.curveType q₂ := by
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨x, hx, hx₁, hx₂⟩ :=
    hP.exists_arc_of_band hC hS h₁ h₂ hne hall hE (Finset.mem_filter.1 hr).2
  exact Finset.mem_image.2
    ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, Prod.ext hx₁ hx₂⟩

/-- Neighbours on a dart with the same tails beyond them are of one type. -/
theorem curveType_eq_of_succ {d : Fin C.size} {i j : Fin (P.count d)} (h : i.1 + 1 = j.1)
    (hT : P.farSide (.seg (P.gapBefore ⟨d, i⟩)) ⟨d, i⟩ ⊆
      P.farSide (.seg (P.gapBefore ⟨d, j⟩)) ⟨d, j⟩) :
    P.curveType ⟨d, i⟩ = P.curveType ⟨d, j⟩ := by
  set p : Point P.count := ⟨d, i⟩ with hp
  set q : Point P.count := ⟨d, j⟩ with hq
  have hx : p.place = P.gapBefore q := Place.ext_val rfl (by
    simp [p, q, Point.place, gapBefore, h])
  set u : P.CutDart := .seg p.place with hu
  have h₁ : P.Bounds u (P.flipPoint p) := sameCutCell_seg_place p
  have h₂ : P.Bounds u q := by
    rw [hu, hx]
    exact sameCutCell_seg_beforePlace q
  have hne : ¬ P.SameCurve (P.flipPoint p) q := fun hs => by
    have := hP.edge_once d i j ((P.sameCurve_flipPoint p).trans hs)
    rw [this] at h
    omega
  have hunion : cellDarts (P.origin u) ⊆ P.farSide u (P.flipPoint p) ∪ P.farSide u q := by
    intro e he
    by_cases hq' : e ∈ P.farSide u q
    · exact Finset.mem_union_right _ hq'
    refine Finset.mem_union_left _ ?_
    rw [← (P.sameCurve_flipPoint p).farSide_eq]
    refine Finset.mem_filter.2 ⟨he, fun hh => ?_⟩
    have hp' : e ∈ P.farSide (.seg (P.gapBefore p)) p := by
      refine Finset.mem_filter.2 ⟨he, ?_⟩
      rw [hh]
      show P.placeLabel p ⟨d, i.succ⟩ ≠ P.placeLabel p ⟨d, i.castSucc⟩
      rw [hP.placeLabel_self p, hP.placeLabel_self p, if_pos (by simp [p]),
        if_neg (by simp [p]), add_zero]
      exact fun h' => one_ne_zero (add_left_cancel (h'.trans (add_zero _).symm))
    exact hq' (by rw [hu, hx]; exact hT hp')
  have hall := fun r hr => hP.sameCurve_or_of_complement hC h₁ h₂ hunion (r := r) hr
  have hE := hP.not_sameCutCell_seg_zero_of_complement hC hunion
  rw [curveType_eq (P.sameCurve_flipPoint p)]
  exact (hP.curveType_subset_of_band hC (IsSpherical.cut P hC) h₁ h₂ hne hall hE).antisymm
    (hP.curveType_subset_of_band hC (IsSpherical.cut P hC) h₂ h₁ (fun hs => hne hs.symm)
      (fun r hr => (hall r hr).symm) hE)

/-- **Curves through a dart with the same tails beyond them are of one type.** -/
theorem curveType_eq_of_subset {d : Fin C.size} {i j : Fin (P.count d)} (h : i ≤ j)
    (hT : P.farSide (.seg (P.gapBefore ⟨d, i⟩)) ⟨d, i⟩ ⊆
      P.farSide (.seg (P.gapBefore ⟨d, j⟩)) ⟨d, j⟩) :
    P.curveType ⟨d, i⟩ = P.curveType ⟨d, j⟩ := by
  obtain ⟨n, hn⟩ := j
  induction n with
  | zero => rw [show i = ⟨0, hn⟩ from le_antisymm h (Nat.zero_le i.1)]
  | succ n ih =>
    rcases h.eq_or_lt with rfl | hlt
    · rfl
    have hle : i ≤ (⟨n, by omega⟩ : Fin (P.count d)) := Nat.le_of_lt_succ hlt
    have hstep := hP.farSide_subset_of_le hC (d := d) (i := ⟨n, by omega⟩) (j := ⟨n + 1, hn⟩)
      (Nat.le_succ n)
    exact (ih (by omega) hle (hT.trans hstep)).trans
      (hP.curveType_eq_of_succ hC rfl ((hP.farSide_subset_of_le hC hle).trans hT))

/-- **A dart meets at most as many types as its cell has darts.** -/
theorem carrier_count_le_card_cellDarts (d : Fin C.size) :
    (carrier hP).count d ≤ (cellDarts d).card := by
  let T : Fin (P.count d) → Finset (Fin C.size) :=
    fun i => P.farSide (.seg (P.gapBefore ⟨d, i⟩)) ⟨d, i⟩
  let f : Fin ((carrier hP).count d) → ℕ :=
    fun j => (T (oldPoint P.OnChosenCurve ⟨d, j⟩).2).card
  have hlt : ∀ i, (T i).card < (cellDarts d).card := fun i =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
      ⟨d, PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ _),
        fun hd => (Finset.mem_filter.1 hd).2
          ((hP.placeLabel_self (⟨d, i⟩ : Point P.count) i.castSucc).trans (by simp)).symm⟩)
  have hinj : ∀ j k, (oldPoint P.OnChosenCurve ⟨d, j⟩).2 ≤
      (oldPoint P.OnChosenCurve ⟨d, k⟩).2 → f j = f k → j = k := fun j k hle he => by
    have heq := Finset.eq_of_subset_of_card_le (hP.farSide_subset_of_le hC hle) he.le
    have ht := hP.curveType_eq_of_subset hC hle heq.ge
    exact eq_of_heq (Sigma.ext_iff.1 (oldPoint_injective P.OnChosenCurve
      (hP.eq_of_onChosenCurve (keep_oldPoint _ ⟨d, j⟩) (keep_oldPoint _ ⟨d, k⟩) rfl ht))).2
  calc (carrier hP).count d = (Finset.univ : Finset (Fin ((carrier hP).count d))).card :=
        (Finset.card_fin _).symm
    _ ≤ (Finset.range (cellDarts d).card).card := Finset.card_le_card_of_injOn f
        (fun j _ => Finset.mem_range.2 (hlt _)) fun j _ k _ he => (le_total _ _).elim
          (fun hle => hinj j k hle he) fun hle => (hinj k j hle he.symm).symm
    _ = (cellDarts d).card := Finset.card_range _

/-- A dart meets at most as many types as there are darts. -/
theorem carrier_count_le_size (d : Fin C.size) : (carrier hP).count d ≤ C.size :=
  (hP.carrier_count_le_card_cellDarts hC d).trans
    ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)

/-- **The carrier has at most quadratically many points.** -/
theorem sum_carrier_count_le : ∑ d, (carrier hP).count d ≤ C.size ^ 2 :=
  calc ∑ d, (carrier hP).count d ≤ ∑ _d : Fin C.size, C.size :=
        Finset.sum_le_sum fun d _ => hP.carrier_count_le_size hC d
    _ = C.size ^ 2 := by simp [sq]

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
