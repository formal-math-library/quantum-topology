/-
The cells of a cut complex that are prisms between two lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutPiece
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PrismCell

/-!
# Prisms in a cut complex

A cell of the cut complex is a prism when it lies between two curves with none of the old tails, or
when beside one curve it keeps the tails of a prism over an uncrossed lake.  The complex cut along
the pattern is taken to have spherical cells.

## Main results

* `PatternedComplex.Pattern.IsBesidePrism`: a prism with a new lake as an end.
* `PatternedComplex.Pattern.IsNormal.isBesidePrism_band`.
* `PatternedComplex.Pattern.IsNormal.isBesidePrism_cap_off`: prism sides are cut off as prisms.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {u : P.CutDart}

variable (P) in
/-- The cell is a prism with one of the new lakes as an end. -/
def IsBesidePrism (u : P.CutDart) : Prop :=
  ∃ V q, IsPrism (cutEquiv P u) V ∧ P.Bounds u q ∧
    (C.cut P).rot (cutEquiv P (.beside q)) ∈ V

/-- A prism with a new lake as an end is a prism. -/
theorem IsBesidePrism.isPrismCell (h : P.IsBesidePrism u) : IsPrismCell (cutEquiv P u) :=
  let ⟨V, _, hV, _⟩ := h
  ⟨V, hV⟩

/-- Being a prism with a new lake as an end belongs to the cell. -/
theorem IsBesidePrism.congr {v : P.CutDart} (h : P.IsBesidePrism u) (huv : P.SameCutCell u v) :
    P.IsBesidePrism v := by
  obtain ⟨V, q, hV, hq, hqV⟩ := h
  exact ⟨V, q, ⟨hV.darts.trans (cellDarts_eq_of_mem (PatternedComplex.mem_cellDarts.2 huv)),
    hV.flip_mem, hV.rim, hV.next_next_ne, hV.next_next_mem, hV.next_not_mem, hV.kind_end⟩,
    (SameCutCell.symm huv).trans hq, hqV⟩

/-- Every cell of the cut complex has a segment. -/
theorem exists_seg (u : P.CutDart) : ∃ x, P.SameCutCell u (.seg x) := by
  rcases u with x | q | q
  · exact ⟨x, SameCutCell.refl _⟩
  · exact ⟨_, sameCutCell_cutNext (CutDart.along q)⟩
  · exact ⟨_, (sameCutCell_along_beside q).symm.trans (sameCutCell_cutNext (CutDart.along q))⟩

/-- The region of a new lake consists of the lakes beside one curve. -/
theorem exists_beside_of_sameRegion {q : Point P.count} {w : P.CutDart}
    (h : (C.cut P).SameRegion (cutEquiv P (.beside q)) (cutEquiv P w)) :
    ∃ r, w = .beside r ∧ P.SameCurve q r := by
  obtain ⟨n, hn⟩ := SameRegion.exists_iterate h
  clear h
  induction n generalizing q with
  | zero => exact ⟨q, ((cutEquiv P).injective hn).symm, SameCurve.refl q⟩
  | succ n ih =>
    rw [iterate_succ_apply, cut_next] at hn
    obtain ⟨r, hr, hs⟩ := ih (q := P.arc (P.flipPoint q)) hn
    exact ⟨r, hr, ((P.sameCurve_flipPoint q).trans (P.sameCurve_arc _)).trans hs⟩

/-- The rotation at a corner is that of the old complex. -/
theorem rot_seg_zero (d : Fin C.size) :
    (C.cut P).rot (cutEquiv P (.seg ⟨d, 0⟩)) = cutEquiv P (.seg ⟨C.rot d, 0⟩) := by
  rw [cut_rot]
  exact congrArg (cutEquiv P) (P.cutNext_seg_eq_seg (x := ⟨C.flip d, ⟨P.count d - 0,
    by rw [P.count_flip]; omega⟩⟩) (y := ⟨C.rot d, 0⟩) (by simp [P.count_flip])
    (C.next_flip d).symm rfl)

/-- At a tail on a curve there is a dart of the new lake. -/
theorem exists_atTail_beside (w : P.CutDart) :
    (∃ r, AtTail (cutEquiv P w) (cutEquiv P (.beside r)) ∧ P.SameCutCell w (.beside r)) ∨
      ∃ d, w = .seg ⟨d, 0⟩ := by
  rcases w with x | q | q
  · by_cases hx : x.2.1 = 0
    · exact Or.inr ⟨x.1, congrArg CutDart.seg (Place.ext_val rfl hx)⟩
    · obtain ⟨p, rfl⟩ : ∃ p : Point P.count, p.place = x := by
        refine ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl ?_⟩
        simp only [Point.place, Fin.val_succ]
        omega
      refine Or.inl ⟨P.arc (P.flipPoint (P.flipPoint p)), Or.inr (Or.inr ?_),
        (sameCutCell_seg_place p).trans (sameCutCell_cutNext (CutDart.beside (P.flipPoint p)))⟩
      rw [cut_rot, cutFlip_seg_place, cutNext_seg_beforePlace, cut_rot]
      rfl
  · refine Or.inl ⟨P.arc (P.flipPoint q), Or.inr (Or.inl ?_),
      (sameCutCell_along_beside q).trans (sameCutCell_cutNext (CutDart.beside q))⟩
    rw [cut_rot]
    rfl
  · exact Or.inl ⟨q, Or.inl rfl, SameCutCell.refl _⟩

/-- Beyond the segment before a point lies the new lake of that point. -/
theorem rot_rot_cutFlip_seg_beforePlace (t : Point P.count) :
    (C.cut P).rot ((C.cut P).rot (cutEquiv P (P.cutFlip (.seg (P.gapBefore t))))) =
      cutEquiv P (.beside (P.arc (P.flipPoint t))) := by
  rw [cut_rot, P.cutFlip_cutFlip, cutNext_seg_beforePlace, cut_rot]
  rfl

/-- The dart above the tail of a new lake lies at the other end of the segment after the arc. -/
theorem crossEnd_beside (r : Point P.count) :
    crossEnd (cutEquiv P (.beside r)) = (C.cut P).rot ((C.cut P).rot
      (cutEquiv P (P.cutFlip (.seg (P.arc r).place)))) := by
  rw [crossEnd, cut_rot, cut_flip]
  rfl

/-- A segment after an arc ends at the next point or at the end of its edge. -/
theorem exists_beforePlace_or_eq_count (x : Place P.count) :
    (∃ t : Point P.count, P.gapBefore t = x) ∨ x.2.1 = P.count x.1 := by
  have := x.2.2
  by_cases h : x.2.1 < P.count x.1
  · exact Or.inl ⟨⟨x.1, ⟨x.2.1, h⟩⟩, Place.ext_val rfl rfl⟩
  · exact Or.inr (by omega)

/-- The segment to the end of an edge seen from the other side starts at a corner. -/
theorem cutFlip_seg_last {x : Place P.count} (h : x.2.1 = P.count x.1) :
    P.cutFlip (.seg x) = .seg ⟨C.flip x.1, 0⟩ :=
  congrArg CutDart.seg (Place.ext_val rfl (by simp [h]))

/-- The point after the other end of an arc on its edge is of another curve. -/
theorem IsNormal.not_sameCurve_of_beforePlace (hP : P.IsNormal) {r t : Point P.count}
    (ht : P.gapBefore t = (P.arc r).place) : ¬ P.SameCurve r t := fun h => by
  have e := hP.eq_of_sameCurve ((P.sameCurve_arc r).symm.trans h)
    (congrArg Sigma.fst ht).symm
  have := congrArg (fun z : Place P.count => z.2.1) ht
  simp only [gapBefore, Fin.val_castSucc, Point.place, Fin.val_succ] at this
  rw [e] at this
  omega

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical) (hS : (C.cut P).IsSpherical)
include hP hC hS

omit hP hC hS in
/-- The dart after a new lake at its tail is in no new lake. -/
theorem not_sameRegion_beside_rot {q q' : Point P.count} {e : Fin (C.cut P).size}
    (h : (C.cut P).SameRegion (cutEquiv P (.beside q)) e) :
    ¬ (C.cut P).SameRegion (cutEquiv P (.beside q')) ((C.cut P).rot e) := fun h' => by
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
  obtain ⟨r, rfl, -⟩ := exists_beside_of_sameRegion h
  rw [cut_rot] at h'
  obtain ⟨_, h'', -⟩ := exists_beside_of_sameRegion h'
  simp [cutFlip, cutNext] at h''

omit hC hS in
/-- In a cell between two curves without old tails the segment after an arc of one curve ends at a
point of the other, bounding the cell. -/
theorem exists_next_point {q₁ q₂ r : Point P.count} (hs : P.SameCurve q₁ r)
    (hall : ∀ r, P.Bounds u r → P.SameCurve q₁ r ∨ P.SameCurve q₂ r)
    (hE : ∀ d, ¬ P.SameCutCell u (.seg ⟨d, 0⟩)) (hb : P.Bounds u r) :
    ∃ t, P.gapBefore t = (P.arc r).place ∧ P.Bounds u t ∧ P.SameCurve q₂ t := by
  have hx : P.SameCutCell u (.seg (P.arc r).place) := SameCutCell.trans hb
    ((sameCutCell_along_beside r).symm.trans (sameCutCell_cutNext (CutDart.along r)))
  rcases exists_beforePlace_or_eq_count (P := P) (P.arc r).place with ⟨t, ht⟩ | hlast
  · have htb : P.Bounds u t := SameCutCell.trans hx (ht ▸ sameCutCell_seg_beforePlace t)
    exact ⟨t, ht, htb, (hall t htb).resolve_left fun h =>
      hP.not_sameCurve_of_beforePlace ht (hs.symm.trans h)⟩
  · refine absurd (SameCutCell.trans hx (sameCutCell_cutFlip (CutDart.seg (P.arc r).place))) ?_
    rw [cutFlip_seg_last hlast]
    exact hE _

omit hS in
/-- In a cell between two curves without old tails the third edges at the tails of either new lake
lead to the other. -/
theorem sameRegion_crossEnd_band {q₁ q₂ : Point P.count} (h₁ : P.Bounds u q₁)
    (h₂ : P.Bounds u q₂) (hall : ∀ r, P.Bounds u r → P.SameCurve q₁ r ∨ P.SameCurve q₂ r)
    (hE : ∀ d, ¬ P.SameCutCell u (.seg ⟨d, 0⟩)) {e : Fin (C.cut P).size}
    (he : (C.cut P).SameRegion (cutEquiv P (.beside q₁)) e) :
    (C.cut P).SameRegion (cutEquiv P (.beside q₂)) (crossEnd e) := by
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
  obtain ⟨r, rfl, hs⟩ := exists_beside_of_sameRegion he
  obtain ⟨t, ht, htb, hts⟩ := hP.exists_next_point hs hall hE
    (SameCutCell.trans h₁ (cellSetoid_of_sameRegion he))
  rw [crossEnd_beside, ← ht, rot_rot_cutFlip_seg_beforePlace]
  exact hP.sameRegion_beside hC h₂ htb.arc_flipPoint
    (hts.trans ((P.sameCurve_flipPoint t).trans (P.sameCurve_arc _)))

/-- **A cell between two curves without old tails is a prism.** -/
theorem isBesidePrism_band {q₁ q₂ : Point P.count} (h₁ : P.Bounds u q₁) (h₂ : P.Bounds u q₂)
    (hne : ¬ P.SameCurve q₁ q₂)
    (hall : ∀ r, P.Bounds u r → P.SameCurve q₁ r ∨ P.SameCurve q₂ r)
    (hE : ∀ d, ¬ P.SameCutCell u (.seg ⟨d, 0⟩)) : P.IsBesidePrism u := by
  suffices h : ∃ V, IsPrism (cutEquiv P u) V ∧
      (C.cut P).rot (cutEquiv P (.beside q₁)) ∈ V from
    let ⟨V, hV, hqV⟩ := h; ⟨V, q₁, hV, h₁, hqV⟩
  refine exists_isPrism_of_ends hS (a := cutEquiv P (.beside q₁)) (b := cutEquiv P (.beside q₂))
    (PatternedComplex.mem_cellDarts.2 h₁) (PatternedComplex.mem_cellDarts.2 h₂) (cut_kind P _)
    (cut_kind P _) (fun h => ?_) (fun x hx => ?_) (fun e he hrot => ?_)
    (fun e => hP.sameRegion_crossEnd_band hC h₁ h₂ hall hE)
    fun e => hP.sameRegion_crossEnd_band hC h₂ h₁ (fun r hr => (hall r hr).symm) hE
  · obtain ⟨r, hr, hs⟩ := exists_beside_of_sameRegion h
    exact hne (by injection hr with hr; rwa [hr])
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective x
    have hw : P.SameCutCell u w := PatternedComplex.mem_cellDarts.1 hx
    rcases exists_atTail_beside w with ⟨r, hr, hwr⟩ | ⟨d, rfl⟩
    · have hb : P.Bounds u r := SameCutCell.trans hw hwr
      exact ⟨_, hr, (hall r hb).imp (hP.sameRegion_beside hC h₁ hb)
        (hP.sameRegion_beside hC h₂ hb)⟩
    · exact absurd hw (hE d)
  · exact he.elim (fun h => hrot.elim (not_sameRegion_beside_rot h) (not_sameRegion_beside_rot h))
      fun h => hrot.elim (not_sameRegion_beside_rot h) (not_sameRegion_beside_rot h)

omit hS in
/-- The near side of a curve is a side of it. -/
theorem isCurveSide_nearSide (u : P.CutDart) (q : Point P.count) :
    C.IsCurveSide (P.curveDarts q) (cellDarts (P.origin u) \ P.farSide u q) := by
  have hfar := hP.isCurveSide_farSide hC u q
  have hs := hP.isCrossingPotential hC q
  constructor
  · intro d hd
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_sdiff.1 hd
    exact Finset.mem_sdiff.2 ⟨PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
      (PatternedComplex.mem_cellDarts.1 hd₁) (circleSetoid_left C.rot C.flip d)),
      fun h => hd₂ ((hfar.rot_mem_iff d).1 h)⟩
  · intro d hd
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_sdiff.1 hd
    have hcell : C.flip d ∈ cellDarts (P.origin u) := PatternedComplex.mem_cellDarts.2
      (Setoid.trans' _ (PatternedComplex.mem_cellDarts.1 hd₁)
        (circleSetoid_right C.rot C.flip d))
    simp only [farSide, Finset.mem_filter, hd₁, true_and, not_not] at hd₂
    simp only [Finset.mem_sdiff, farSide, Finset.mem_filter, hcell, true_and, not_not, hs.2, hd₂]
    by_cases hX : d ∈ P.curveDarts q <;>
      simp [hX]

omit hP hC hS in
/-- Along a region without points an uncut dart leads to uncut darts only. -/
private theorem exists_seg_of_sameRegion {u₀ : Fin C.size}
    (hcount : ∀ c, C.SameRegion u₀ c → P.count c = 0) (c : Fin C.size)
    (hc : C.SameRegion u₀ c) (e : P.CutDart)
    (h : (C.cut P).SameRegion (cutEquiv P (.seg ⟨c, 0⟩)) (cutEquiv P e)) :
    ∃ c', C.SameRegion u₀ c' ∧ e = .seg ⟨c', 0⟩ := by
  obtain ⟨n, hn⟩ := SameRegion.exists_iterate h
  clear h
  induction n generalizing c with
  | zero => exact ⟨c, hc, ((cutEquiv P).injective hn).symm⟩
  | succ n ih =>
    rw [iterate_succ_apply, cut_next, P.cutNext_seg_eq_seg (y := ⟨C.next c, 0⟩)
      (by simp [hcount c hc]) rfl rfl] at hn
    exact ih (C.next c) hc.apply_right hn

omit hP hC hS in
/-- The darts of a region without points are in one new region. -/
private theorem sameRegion_seg_zero {u₀ : Fin C.size}
    (hcount : ∀ c, C.SameRegion u₀ c → P.count c = 0) (c : Fin C.size)
    (hc : C.SameRegion u₀ c) :
    (C.cut P).SameRegion (cutEquiv P (.seg ⟨u₀, 0⟩)) (cutEquiv P (.seg ⟨c, 0⟩)) := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hc
  clear hc
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [iterate_succ_apply']
    have h₁ : (C.cut P).SameRegion (cutEquiv P (.seg ⟨u₀, 0⟩))
        ((C.cut P).next (cutEquiv P (.seg ⟨C.next^[n] u₀, 0⟩))) := Perm.SameCycle.apply_right ih
    rwa [cut_next, P.cutNext_seg_eq_seg (y := ⟨C.next (C.next^[n] u₀), 0⟩)
      (by simp [hcount _ (sameRegion_iterate_next n u₀)]) rfl rfl] at h₁

omit hP hC hS in
/-- At a tail on the rim of a prism side only the leg is crossed. -/
private theorem rot_mem_of_prismSide (hB : C.IsBridgeless) {X T : Finset (Fin C.size)}
    (hX : C.IsNormalCrossing X) {u₀ : Fin C.size} (hcr : ¬ C.Crosses X u₀)
    (hrim : ∀ c, C.SameRegion u₀ c → c ∈ T)
    (htail : ∀ d ∈ T, ∃ a, AtTail d a ∧ C.SameRegion u₀ a ∧ C.rot a ∈ X) :
    (∀ a, C.SameRegion u₀ a → C.rot (C.rot a) ∉ X) ∧
      ∀ c, C.SameRegion u₀ c → C.rot c ∈ X := by
  refine ⟨fun a ha hmem => ?_, fun c hc => ?_⟩
  · refine hcr ⟨_, hX.flip_mem _ hmem, ha.trans ?_⟩
    have h₁ := (Perm.SameCycle.refl C.next (C.flip (C.rot (C.rot a)))).apply_right
    rw [next_flip_rot_rot] at h₁
    exact h₁.symm
  · obtain ⟨a, hca, ha, hmem⟩ := htail c (hrim c hc)
    rcases hca with rfl | rfl | rfl
    · exact hmem
    · exact absurd (hc.symm.trans (ha.trans (sameRegion_flip_rot c).symm)) (hB c)
    · refine absurd ((hc.symm.trans ha).symm.trans ?_) (hB (C.rot (C.rot c)))
      have h₁ := (Perm.SameCycle.refl C.next (C.flip (C.rot (C.rot c)))).apply_right
      rw [next_flip_rot_rot] at h₁
      exact h₁.symm

/-- **Beside a prism side a cell is a prism.** -/
theorem isBesidePrism_cap_off (hB : C.IsBridgeless) {q : Point P.count} (h : P.Bounds u q)
    (hall : ∀ r, P.Bounds u r → P.SameCurve q r)
    (hT : IsPrismSide (P.curveDarts q) (cellDarts (P.origin u) \ P.farSide u q)) :
    P.IsBesidePrism u := by
  suffices h' : ∃ V, IsPrism (cutEquiv P u) V ∧ (C.cut P).rot (cutEquiv P (.beside q)) ∈ V from
    let ⟨V, hV, hqV⟩ := h'; ⟨V, q, hV, h, hqV⟩
  obtain ⟨u₀, hu₀, hk, hcr, htail⟩ := hT
  have hside := hP.isCurveSide_nearSide hC u q
  have hrim : ∀ c, C.SameRegion u₀ c → c ∈ cellDarts (P.origin u) \ P.farSide u q ∧
      c ∉ P.curveDarts q := fun c hc => by
    obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hc
    exact ⟨hside.iterate_next_mem hu₀ hcr n, fun hX => hcr ⟨_, hX, hc⟩⟩
  have hzero : ∀ c ∈ cellDarts (P.origin u) \ P.farSide u q,
      P.SameCutCell u (.seg ⟨c, 0⟩) := fun c hc =>
    hP.sameCutCell_seg_zero hC (Finset.mem_sdiff.1 hc).1 fun r hr hf =>
      (Finset.mem_sdiff.1 hc).2 ((hall r hr).farSide_eq u ▸ hf)
  have hzero' : ∀ c, P.SameCutCell u (.seg ⟨c, 0⟩) →
      c ∈ cellDarts (P.origin u) \ P.farSide u q := fun c hc => Finset.mem_sdiff.2
    ⟨SameCutCell.mem_cellDarts hc, hP.notMem_farSide_of_seg_zero hC hc q⟩
  have hcount : ∀ c, C.SameRegion u₀ c → P.count c = 0 := fun c hc => by
    by_contra hne
    have hb : P.Bounds u ⟨c, ⟨0, Nat.pos_of_ne_zero hne⟩⟩ :=
      SameCutCell.trans (hzero c (hrim c hc).1) (sameCutCell_seg_beforePlace
        (⟨c, ⟨0, Nat.pos_of_ne_zero hne⟩⟩ : Point P.count))
    exact (hrim c hc).2 (fst_mem_curveDarts (hall _ hb))
  have hold := exists_seg_of_sameRegion hcount
  obtain ⟨hleg, hrotX⟩ := rot_mem_of_prismSide hB (hP.isNormalCrossing q) hcr
    (fun c hc => (hrim c hc).1) htail
  refine exists_isPrism_of_ends hS (a := cutEquiv P (.beside q)) (b := cutEquiv P (.seg ⟨u₀, 0⟩))
    (PatternedComplex.mem_cellDarts.2 h) (PatternedComplex.mem_cellDarts.2 (hzero u₀ hu₀))
    (cut_kind P _) ((cut_kind P _).trans hk) (fun hab => ?_) (fun x hx => ?_)
    (fun e he hrot => ?_) (fun e he => ?_) fun e he => ?_
  · obtain ⟨_, h', -⟩ := exists_beside_of_sameRegion hab
    simp at h'
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective x
    have hw : P.SameCutCell u w := PatternedComplex.mem_cellDarts.1 hx
    rcases exists_atTail_beside w with ⟨r, hr, hwr⟩ | ⟨d, rfl⟩
    · have hb : P.Bounds u r := SameCutCell.trans hw hwr
      exact ⟨_, hr, Or.inl (hP.sameRegion_beside hC h hb (hall r hb))⟩
    · obtain ⟨a, hda, ha, -⟩ := htail d (hzero' d hw)
      refine ⟨cutEquiv P (.seg ⟨a, 0⟩), ?_, Or.inr (sameRegion_seg_zero hcount a ha)⟩
      rcases hda with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (rot_seg_zero d).symm)
      · exact Or.inr (Or.inr (by rw [rot_seg_zero, rot_seg_zero]))
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    rcases he with he | he
    · obtain ⟨r, rfl, -⟩ := exists_beside_of_sameRegion he
      rw [cut_rot] at hrot
      rcases hrot with h' | h'
      · obtain ⟨_, h'', -⟩ := exists_beside_of_sameRegion h'
        simp [cutFlip, cutNext] at h''
      · obtain ⟨_, -, h''⟩ := hold u₀ (Perm.SameCycle.refl _ _) _ h'
        simp only [cutFlip, cutNext] at h''
        injection h'' with h''
        have := congrArg (fun z : Place P.count => z.2.1) h''
        simp [Point.place] at this
    · obtain ⟨c, hc, rfl⟩ := hold u₀ (Perm.SameCycle.refl _ _) w he
      rw [rot_seg_zero] at hrot
      rcases hrot with h' | h'
      · obtain ⟨_, h'', -⟩ := exists_beside_of_sameRegion h'
        simp at h''
      · obtain ⟨c', hc', h''⟩ := hold u₀ (Perm.SameCycle.refl _ _) _ h'
        injection h'' with h''
        obtain rfl : C.rot c = c' := congrArg (fun z : Place P.count => z.1) h''
        exact hB c (hc.symm.trans (hc'.trans (sameRegion_flip_rot c).symm))
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    obtain ⟨r, rfl, hs⟩ := exists_beside_of_sameRegion he
    have hb : P.Bounds u r := SameCutCell.trans h (cellSetoid_of_sameRegion he)
    have hx : P.SameCutCell u (.seg (P.arc r).place) := SameCutCell.trans hb
      ((sameCutCell_along_beside r).symm.trans (sameCutCell_cutNext (CutDart.along r)))
    rcases exists_beforePlace_or_eq_count (P := P) (P.arc r).place with ⟨t, ht⟩ | hlast
    · exact absurd (hs.symm.trans
        (hall t (SameCutCell.trans hx (ht ▸ sameCutCell_seg_beforePlace t))))
        (hP.not_sameCurve_of_beforePlace ht)
    · have hf := SameCutCell.trans hx (sameCutCell_cutFlip (CutDart.seg (P.arc r).place))
      rw [cutFlip_seg_last hlast] at hf
      have hmem : C.flip (P.arc r).1 ∈ P.curveDarts q := (hP.isNormalCrossing q).flip_mem _
        (fst_mem_curveDarts (hs.trans (P.sameCurve_arc r)))
      obtain ⟨a, hda, ha, -⟩ := htail _ (hzero' _ hf)
      rw [crossEnd_beside, cutFlip_seg_last hlast, rot_seg_zero, rot_seg_zero]
      rcases hda with ha' | ha' | ha'
      · exact absurd (ha' ▸ hmem : a ∈ P.curveDarts q) (hrim a ha).2
      · refine absurd ?_ (hleg a ha)
        rw [ha', C.rot_rot_rot]
        exact hmem
      · have := sameRegion_seg_zero hcount a ha
        rwa [ha'] at this
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    obtain ⟨c, hc, rfl⟩ := hold u₀ (Perm.SameCycle.refl _ _) w he
    obtain ⟨i, -⟩ := mem_curveDarts.1 (hrotX c hc)
    let t : Point P.count := ⟨C.rot c, ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩⟩
    have ht : P.gapBefore t = ⟨C.rot c, 0⟩ := Place.ext_val rfl rfl
    have hin : P.SameCutCell u (.seg ⟨C.rot c, 0⟩) :=
      hzero _ (hside.rot_mem c (hrim c hc).1)
    have hb : P.Bounds u t := SameCutCell.trans hin (ht ▸ sameCutCell_seg_beforePlace t)
    rw [crossEnd, rot_seg_zero, cut_flip, ← ht, rot_rot_cutFlip_seg_beforePlace]
    exact hP.sameRegion_beside hC h hb.arc_flipPoint
      ((hall t hb).trans ((P.sameCurve_flipPoint t).trans (P.sameCurve_arc _)))

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
