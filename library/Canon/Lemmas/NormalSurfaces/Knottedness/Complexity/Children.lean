/-
The cells into which a normal pattern cuts one cell.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutPrism

/-!
# The children of a cell

The cells into which a cell is cut are told apart by the curves between them.  A cell beside a
prism side that is not the one it was cut from is itself a prism, and so is a cell with two far
sides that make up the old cell.  Hence a child as complex as the cell is the only one that is no
prism, and children that do not lie between two curves differ in their far sides, so that there are
boundedly many.

## Main results

* `PatternedComplex.IsPrismSide.eq_of_subset`: prism sides are least.
* `PatternedComplex.Pattern.IsNormal.isPrismCell_of_complexity_eq`: the only child that is no
  prism.
* `PatternedComplex.Pattern.IsNormal.sameCutCell_of_farSides_eq`: children that are no cells
  between two curves are given by their far sides.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- **A prism side holds no other side**: a nonempty side within it is it, and a prism side. -/
theorem IsPrismSide.eq_of_subset (hV : C.IsVertexCapped) {X X' T T' : Finset (Fin C.size)}
    (hX' : C.IsNormalCrossing X') (hS : C.IsCurveSide X T) (hS' : C.IsCurveSide X' T')
    (hp : IsPrismSide X T) (hsub : T' ⊆ T) (hne : T'.Nonempty) :
    T' = T ∧ IsPrismSide X' T := by
  obtain ⟨u, huT, hk, hu, htail⟩ := hp
  have hmem : ∀ {d a : Fin C.size}, AtTail d a → ∀ {U : Finset (Fin C.size)},
      (∀ e, C.rot e ∈ U ↔ e ∈ U) → (a ∈ U ↔ d ∈ U) := by
    rintro d a (rfl | rfl | rfl) U h
    · rfl
    · exact h d
    · rw [h, h]
  -- the legs of the side are crossed by the other curve
  have hlegs : ∀ a ∈ T', C.rot a ∈ X → C.rot a ∈ X' := fun a ha hX => by
    have haT := hS.rot_mem a (hsub ha)
    by_contra hX'a
    exact (hS.flip_mem_iff _ haT).1 (hsub ((hS'.flip_mem_iff _ (hS'.rot_mem a ha)).2 hX'a)) hX
  obtain ⟨d, hd⟩ := hne
  obtain ⟨n, hn⟩ := hS'.exists_reachesIn hV hX' hd
  have hroot : ∃ e, IsRootDart X' T' e := by
    clear hd
    induction n generalizing d with
    | zero =>
      obtain ⟨a, -, ha⟩ := hn
      exact ⟨a, ha⟩
    | succ n ih =>
      obtain ⟨a, -, -, -, ha⟩ := hn
      exact ih _ ha
  obtain ⟨e, he, heX, hroot⟩ := hroot
  obtain ⟨a, hea, hau, haX⟩ := htail e (hsub he)
  have haT' : a ∈ T' := (hmem hea hS'.rot_mem_iff).2 he
  have hka : C.kind a = .lake := (C.kind_eq_of_sameRegion hau).trans hk
  have hunc : ¬ C.Crosses X' u := by
    suffices ¬ C.Crosses X' a from fun h => this (h.congr hau)
    have hlast : e = a ∨ e = C.rot a ∨ e = C.rot (C.rot a) := by
      rcases hea with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (C.rot_rot_rot e).symm)
      · exact Or.inr (Or.inl (C.rot_rot_rot e).symm)
    rcases hlast with rfl | rfl | rfl
    · exact hroot.resolve_left fun h => by simp [IsBridge, hka] at h
    · exact absurd (hlegs a haT' haX) heX
    · refine absurd ?_ (hroot.resolve_left fun h => ?_)
      · exact (crosses_of_mem (hX'.flip_mem _ (hlegs a haT' haX))).congr
          (sameRegion_flip_rot (C.rot a))
      · have := h.2
        rw [kind_flip_rot_rot, hka] at this
        cases this
  have huT' : u ∈ T' := by
    obtain ⟨m, hm⟩ := SameRegion.exists_iterate hau.symm
    exact hm ▸ hS'.iterate_next_mem haT' (fun h => hunc (h.congr hau.symm)) m
  have hall : ∀ x ∈ T, ∀ b, AtTail x b → C.SameRegion u b → b ∈ T' := fun x _ b _ hub => by
    obtain ⟨m, rfl⟩ := SameRegion.exists_iterate hub
    exact hS'.iterate_next_mem huT' hunc m
  refine ⟨hsub.antisymm fun x hx => ?_, u, huT, hk, hunc, fun x hx => ?_⟩ <;>
    obtain ⟨b, hxb, hub, hbX⟩ := htail x hx
  · exact (hmem hxb hS'.rot_mem_iff).1 (hall x hx b hxb hub)
  · exact ⟨b, hxb, hub, hlegs b (hall x hx b hxb hub) hbX⟩

namespace Pattern

variable {P : C.Pattern}

variable (P) in
/-- The far sides of the curves bounding a cell of the cut complex. -/
noncomputable def farSides (u : P.CutDart) : Finset (Finset (Fin C.size)) :=
  ({q | P.Bounds u q} : Finset (Point P.count)).image (P.farSide u)

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical)
include hP hC

/-- A curve has tails on both its sides. -/
theorem nonempty_farSide {u v : P.CutDart} {q : Point P.count} (hq : P.Bounds v q)
    (hcell : C.cellSetoid (P.origin u) (P.origin v)) : (P.farSide u q).Nonempty := by
  by_contra h
  have hq₁ : q.1 ∈ cellDarts (P.origin u) := PatternedComplex.mem_cellDarts.2
    (Setoid.trans' _ hcell (SameCutCell.cellSetoid_origin hq))
  have hq₂ : C.flip q.1 ∈ cellDarts (P.origin u) := PatternedComplex.mem_cellDarts.2
    (Setoid.trans' _ (PatternedComplex.mem_cellDarts.1 hq₁)
      (circleSetoid_right C.rot C.flip q.1))
  have heq : ∀ d ∈ cellDarts (P.origin u),
      crossingPotential (P.curveDarts q) d = P.label q u := fun d hd => by
    by_contra hne
    exact h ⟨d, Finset.mem_filter.2 ⟨hd, hne⟩⟩
  have := heq _ hq₂
  rw [(hP.isCrossingPotential hC q).2, heq _ hq₁,
    if_pos (fst_mem_curveDarts (SameCurve.refl q))] at this
  exact one_ne_zero (add_left_cancel (this.trans (add_zero _).symm))

omit hP hC in
/-- Cells on one side of a curve have one far side. -/
theorem farSide_eq_of_label_eq {u v : P.CutDart} {q : Point P.count}
    (hcell : C.cellSetoid (P.origin u) (P.origin v)) (h : P.label q v = P.label q u) :
    P.farSide v q = P.farSide u q := by
  ext d
  simp only [farSide, Finset.mem_filter, PatternedComplex.mem_cellDarts, h]
  exact and_congr_left fun _ =>
    ⟨fun h => Setoid.trans' _ hcell h, fun h => Setoid.trans' _ (Setoid.symm' _ hcell) h⟩

omit hP hC in
/-- Cells on different sides of a curve have complementary far sides. -/
theorem farSide_eq_sdiff {u v : P.CutDart} {q : Point P.count}
    (hcell : C.cellSetoid (P.origin u) (P.origin v)) (h : P.label q v ≠ P.label q u) :
    P.farSide v q = cellDarts (P.origin u) \ P.farSide u q := by
  have h2 : ∀ a b c : ZMod 2, a ≠ b → (c ≠ a ↔ c = b) := by decide
  ext d
  simp only [farSide, Finset.mem_filter, Finset.mem_sdiff, PatternedComplex.mem_cellDarts]
  constructor
  · rintro ⟨hd, hd'⟩
    exact ⟨Setoid.trans' _ hcell hd, fun hh => hh.2 ((h2 _ _ _ h).1 hd')⟩
  · rintro ⟨hd, hd'⟩
    exact ⟨Setoid.trans' _ (Setoid.symm' _ hcell) hd,
      (h2 _ _ _ h).2 (not_not.1 fun hh => hd' ⟨hd, hh⟩)⟩

/-- **A bounding curve separates** a cell of the cut complex from every other in the same old
cell. -/
theorem exists_bounds_label_ne {u v : P.CutDart} (hcell : C.cellSetoid (P.origin u) (P.origin v))
    (h : ¬ P.SameCutCell u v) : ∃ q, P.Bounds u q ∧ P.label q v ≠ P.label q u := by
  obtain ⟨⟨d, i, hi⟩, hx⟩ := exists_seg v
  suffices P.SameCutCell u (.seg ⟨d, ⟨i, hi⟩⟩) ∨
      ∃ q, P.Bounds u q ∧ P.placeLabel q ⟨d, ⟨i, hi⟩⟩ ≠ P.label q u by
    rcases this with h' | ⟨q, hq, hne⟩
    · exact absurd (SameCutCell.trans h' hx.symm) h
    · exact ⟨q, hq, by rw [hP.label_eq_of_sameCutCell hC q hx]; exact hne⟩
  have hd : d ∈ cellDarts (P.origin u) := PatternedComplex.mem_cellDarts.2
    (Setoid.trans' _ hcell (SameCutCell.cellSetoid_origin hx))
  clear hx
  induction i with
  | zero =>
    by_cases hn : ∀ q, P.Bounds u q → d ∉ P.farSide u q
    · exact Or.inl (hP.sameCutCell_seg_zero hC hd hn)
    · obtain ⟨q, hq, hf⟩ : ∃ q, P.Bounds u q ∧ d ∈ P.farSide u q := by simpa using hn
      refine Or.inr ⟨q, hq, ?_⟩
      have h0 : P.placeLabel q ⟨d, ⟨0, hi⟩⟩ = crossingPotential (P.curveDarts q) d := by
        show _ + _ = _
        rw [Finset.filter_false_of_mem (fun j _ => by simp), Finset.sum_empty, add_zero]
      rw [h0]
      exact (Finset.mem_filter.1 hf).2
  | succ i ih =>
    have hr : i < P.count d := Nat.lt_of_succ_lt_succ hi
    let r : Point P.count := ⟨d, ⟨i, hr⟩⟩
    have hstep : ∀ q, P.placeLabel q ⟨d, ⟨i + 1, hi⟩⟩ =
        P.placeLabel q (P.gapBefore r) + P.onCurve q r := fun q =>
      (congrArg (P.placeLabel q) (Place.ext_val rfl rfl)).trans (placeLabel_place q r)
    rcases ih (Nat.lt_of_succ_lt hi) with hD | ⟨q, hq, hne⟩
    · have hb : P.Bounds u r := SameCutCell.trans hD (sameCutCell_seg_beforePlace r)
      refine Or.inr ⟨r, hb, ?_⟩
      rw [hstep, show P.onCurve r r = 1 from if_pos (SameCurve.refl r),
        hP.label_eq_of_sameCutCell hC r hb]
      exact fun e => one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))
    · by_cases hs : P.SameCurve q r
      · rcases hq.or_flipPoint hs with hb | hb
        · exact absurd (hP.label_eq_of_sameCutCell hC q hb).symm hne
        · exact Or.inl (SameCutCell.trans hb (sameCutCell_seg_place r).symm)
      · refine Or.inr ⟨q, hq, ?_⟩
        rw [hstep, onCurve_eq_zero hs, add_zero]
        exact hne

/-- When two far sides make up the old cell, no third curve bounds the cut cell. -/
theorem sameCurve_or_of_complement {v : P.CutDart} {q₀ q₁ : Point P.count}
    (h₀ : P.Bounds v q₀) (h₁ : P.Bounds v q₁)
    (hunion : cellDarts (P.origin v) ⊆ P.farSide v q₀ ∪ P.farSide v q₁) {r : Point P.count}
    (hr : P.Bounds v r) : P.SameCurve q₀ r ∨ P.SameCurve q₁ r := by
  by_contra hr'
  obtain ⟨hr₀, hr₁⟩ := not_or.1 hr'
  obtain ⟨x, hx⟩ := hP.nonempty_farSide hC (u := v) hr (Setoid.refl' _ _)
  rcases Finset.mem_union.1 (hunion (Finset.mem_filter.1 hx).1) with h | h
  · exact Finset.disjoint_left.1 (hP.disjoint_farSide hC h₀ hr hr₀) h hx
  · exact Finset.disjoint_left.1 (hP.disjoint_farSide hC h₁ hr hr₁) h hx

/-- When two far sides make up the old cell, the cut cell has none of its tails. -/
theorem not_sameCutCell_seg_zero_of_complement {v : P.CutDart} {q₀ q₁ : Point P.count}
    (hunion : cellDarts (P.origin v) ⊆ P.farSide v q₀ ∪ P.farSide v q₁) (d : Fin C.size) :
    ¬ P.SameCutCell v (.seg ⟨d, 0⟩) := fun hd => by
  rcases Finset.mem_union.1 (hunion (SameCutCell.mem_cellDarts hd)) with h | h <;>
    exact hP.notMem_farSide_of_seg_zero hC hd _ h

variable (hS : (C.cut P).IsSpherical)
include hS

/-- **A cell with two far sides making up the old cell is a prism.** -/
theorem isBesidePrism_of_complement {v : P.CutDart} {q₀ q₁ : Point P.count}
    (h₀ : P.Bounds v q₀) (h₁ : P.Bounds v q₁) (hne : ¬ P.SameCurve q₀ q₁)
    (hunion : cellDarts (P.origin v) ⊆ P.farSide v q₀ ∪ P.farSide v q₁) :
    P.IsBesidePrism v :=
  hP.isBesidePrism_band hC hS h₀ h₁ hne (fun _ => hP.sameCurve_or_of_complement hC h₀ h₁ hunion)
    (hP.not_sameCutCell_seg_zero_of_complement hC hunion)

/-- **Beyond a prism side every cell is a prism.** -/
theorem isBesidePrism_of_prismSide (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    {u v : P.CutDart} (hcell : C.cellSetoid (P.origin u) (P.origin v)) {q : Point P.count}
    (hq : P.Bounds u q) (hsep : P.label q v ≠ P.label q u)
    (hp : IsPrismSide (P.curveDarts q) (P.farSide u q)) : P.IsBesidePrism v := by
  have hcell' := Setoid.symm' C.cellSetoid hcell
  have hcells : cellDarts (P.origin v) = cellDarts (P.origin u) := by
    ext d
    simp only [PatternedComplex.mem_cellDarts]
    exact ⟨fun h => Setoid.trans' _ hcell h, fun h => Setoid.trans' _ hcell' h⟩
  have hAK : P.farSide u q ⊆ cellDarts (P.origin u) := Finset.filter_subset _ _
  have hfar := farSide_eq_sdiff hcell hsep
  -- every curve beside the cell has one of two far sides
  have hnest : ∀ q', P.Bounds v q' → ¬ P.SameCurve q q' →
      P.farSide u q' = P.farSide u q ∧ IsPrismSide (P.curveDarts q') (P.farSide u q) := by
    intro q' hq' hne
    have hd := hP.disjoint_farSide_of_bounds hC hq hq' hcell hne
    refine hp.eq_of_subset hV (hP.isNormalCrossing q') (hP.isCurveSide_farSide hC u q)
      (hP.isCurveSide_farSide hC u q') (fun x hx => ?_)
      (hP.nonempty_farSide hC hq' hcell)
    by_contra hxA
    refine Finset.disjoint_left.1 hd ?_ hx
    rw [hfar]
    exact Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hx).1, hxA⟩
  obtain ⟨q₀, h₀, hsep₀⟩ := hP.exists_bounds_label_ne hC hcell' fun h => hsep
    (hP.label_eq_of_sameCutCell hC q h)
  have hp₀ : P.farSide v q₀ = cellDarts (P.origin u) \ P.farSide u q ∧
      IsPrismSide (P.curveDarts q₀) (P.farSide u q) := by
    by_cases hs : P.SameCurve q q₀
    · exact ⟨(hs.farSide_eq v).symm.trans hfar, hs.curveDarts_eq ▸ hp⟩
    · exact ⟨(farSide_eq_sdiff hcell (Ne.symm hsep₀)).trans (by rw [(hnest q₀ h₀ hs).1]),
        (hnest q₀ h₀ hs).2⟩
  by_cases hall : ∀ r, P.Bounds v r → P.SameCurve q₀ r
  · refine hP.isBesidePrism_cap_off hC hS hB h₀ hall ?_
    rw [hp₀.1, hcells, Finset.sdiff_sdiff_eq_self hAK]
    exact hp₀.2
  · obtain ⟨q₁, h₁, hne⟩ : ∃ r, P.Bounds v r ∧ ¬ P.SameCurve q₀ r := by simpa using hall
    have hd := hP.disjoint_farSide hC h₀ h₁ hne
    rw [hp₀.1] at hd
    have hA : P.farSide v q₁ = P.farSide u q := by
      have hs : ¬ P.SameCurve q q₁ := fun hs => by
        obtain ⟨x, hx⟩ := hP.nonempty_farSide hC (u := v) h₁ (Setoid.refl' _ _)
        have hx' := hx
        rw [← hs.farSide_eq v, hfar] at hx'
        exact Finset.disjoint_left.1 hd hx' hx
      by_cases hl : P.label q₁ v = P.label q₁ u
      · exact (farSide_eq_of_label_eq hcell hl).trans (hnest q₁ h₁ hs).1
      · exfalso
        obtain ⟨x, hx⟩ := hP.nonempty_farSide hC (u := v) h₁ (Setoid.refl' _ _)
        have hx' := hx
        rw [farSide_eq_sdiff hcell hl, (hnest q₁ h₁ hs).1] at hx'
        exact Finset.disjoint_left.1 hd hx' hx
    refine hP.isBesidePrism_of_complement hC hS h₀ h₁ hne ?_
    rw [hp₀.1, hA, hcells]
    intro x hx
    by_cases hxA : x ∈ P.farSide u q
    · exact Finset.mem_union_right _ hxA
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxA⟩)

/-- **A child as complex as its cell is the only one that is no prism.** -/
theorem isPrismCell_of_complexity_eq (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    {u v : P.CutDart} (hw : weight (cellDarts (P.origin u)) ≤ 120)
    (he : complexity (cellDarts (cutEquiv P u)) = complexity (cellDarts (P.origin u)))
    (hcell : C.cellSetoid (P.origin u) (P.origin v)) (h : ¬ P.SameCutCell u v) :
    IsPrismCell (cutEquiv P v) := by
  obtain ⟨q, hq, hsep⟩ := hP.exists_bounds_label_ne hC hcell h
  exact (hP.isBesidePrism_of_prismSide hC hS hV hB hcell hq hsep
    ((hP.complexity_cut_le hC hV hB hw).2 he q hq)).isPrismCell

omit hS in
/-- **Children that are no cells between two curves are given by their far sides.** -/
theorem sameCutCell_of_farSides_eq {u v : P.CutDart}
    (hcell : C.cellSetoid (P.origin u) (P.origin v))
    (hv : ∀ q₀ q₁, P.Bounds v q₀ → P.Bounds v q₁ → ¬ P.SameCurve q₀ q₁ →
      ¬ cellDarts (P.origin v) ⊆ P.farSide v q₀ ∪ P.farSide v q₁)
    (heq : P.farSides u = P.farSides v) : P.SameCutCell u v := by
  by_contra h
  have hcell' := Setoid.symm' C.cellSetoid hcell
  obtain ⟨q, hq, hsep⟩ := hP.exists_bounds_label_ne hC hcell h
  have hmem : P.farSide u q ∈ P.farSides v := heq ▸
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)
  obtain ⟨q', hq'', hA⟩ := Finset.mem_image.1 hmem
  have hq' : P.Bounds v q' := (Finset.mem_filter.1 hq'').2
  have hfar := farSide_eq_sdiff hcell hsep
  have hne : ¬ P.SameCurve q q' := fun hs => by
    rw [← hs.farSide_eq v, hfar] at hA
    obtain ⟨x, hx⟩ := hP.nonempty_farSide hC (u := u) hq (Setoid.refl' _ _)
    exact (Finset.mem_sdiff.1 (hA.symm ▸ hx)).2 hx
  obtain ⟨q₀, h₀, hsep₀⟩ := hP.exists_bounds_label_ne hC hcell' fun h' => h h'.symm
  have hfar₀ := farSide_eq_sdiff hcell' hsep₀
  -- the separating curve leaves out the side of the first
  have hsub : cellDarts (P.origin v) \ P.farSide u q ⊆ P.farSide v q₀ := by
    by_cases hs : P.SameCurve q q₀
    · rw [← hs.farSide_eq v, hfar]
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.1 hx
      exact Finset.mem_sdiff.2 ⟨PatternedComplex.mem_cellDarts.2
        (Setoid.trans' _ hcell (PatternedComplex.mem_cellDarts.1 hx₁)), hx₂⟩
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.1 hx
      by_contra hx₃
      refine absurd ?_ (Finset.disjoint_left.1 (hP.disjoint_farSide_of_bounds hC hq h₀ hcell hs)
        (?_ : x ∈ P.farSide v q))
      · rw [hfar₀]
        exact Finset.mem_sdiff.2 ⟨hx₁, hx₃⟩
      · rw [hfar]
        exact Finset.mem_sdiff.2 ⟨PatternedComplex.mem_cellDarts.2
          (Setoid.trans' _ hcell (PatternedComplex.mem_cellDarts.1 hx₁)), hx₂⟩
  refine hv q₀ q' h₀ hq' (fun hs => hsep₀ ?_) fun x hx => ?_
  · -- the curve with the same far side does not separate
    by_contra hsep'
    have := farSide_eq_sdiff hcell (q := q') fun h => hsep' <| by
      rw [← hs.label_eq] at h
      exact h.symm
    rw [hA] at this
    obtain ⟨x, hx⟩ := hP.nonempty_farSide hC (u := u) hq' hcell
    have hd := hP.disjoint_farSide_of_bounds hC hq hq' hcell hne
    refine Finset.disjoint_left.1 hd ?_ hx
    rw [hfar]
    exact Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hx).1,
      fun hh => (Finset.mem_sdiff.1 (this ▸ hh)).2 hx⟩
  · by_cases hxA : x ∈ P.farSide u q
    · exact Finset.mem_union_right _ (by rw [hA]; exact hxA)
    · exact Finset.mem_union_left _ (hsub (Finset.mem_sdiff.2 ⟨hx, hxA⟩))

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
