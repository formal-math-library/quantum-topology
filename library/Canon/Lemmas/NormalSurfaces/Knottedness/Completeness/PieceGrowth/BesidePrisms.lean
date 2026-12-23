/-
Prisms with a new lake as an end.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CoreChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndLakes

/-!
# Prisms beside a surface

The third edge at a tail of a new lake leads to another new lake or to the end of an old edge.  So
when a cell of the cut complex is a prism with a new lake as an end, its other end is either a new
lake as well, and the cell lies between parallel discs, or it consists of old corners, and then it
is a whole old lake to which the surface runs parallel.  When the cells over such lakes are
collapsed, no prism with a new lake as an end is kept outside the product part.

## Main results

* `Pattern.IsBesidePrism.mem_productDarts_or_exists_isEndLake`.
* `Pattern.IsBesidePrism.notMem_keptDarts`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex} {P : C.Pattern} {u : P.CutDart}

/-- The dart above the tail of a new lake is in a new lake or at an old corner. -/
theorem crossEnd_beside_cases (r : Point P.count) :
    (∃ r', crossEnd (cutEquiv P (.beside r)) = cutEquiv P (.beside r')) ∨
      ∃ d, crossEnd (cutEquiv P (.beside r)) = cutEquiv P (.seg ⟨d, 0⟩) := by
  rw [crossEnd_beside]
  rcases exists_beforePlace_or_eq_count (P := P) (P.arc r).place with ⟨t, ht⟩ | hlast
  · refine Or.inl ⟨P.arc (P.flipPoint t), ?_⟩
    rw [← ht, rot_rot_cutFlip_seg_beforePlace]
  · refine Or.inr ⟨C.rot (C.rot (C.flip (P.arc r).1)), ?_⟩
    rw [cutFlip_seg_last hlast, rot_seg_zero, rot_seg_zero]
    rfl

/-- Beside a prism over old corners, the nearest points of two following vertical edges are
joined across the rim: the side along the rim has four edges. -/
private theorem arc_eq_flipPoint_of_rim {V : Finset (Fin (C.cut P).size)}
    (hV : IsPrism (cutEquiv P u) V) {d : Fin C.size}
    (hv : (C.cut P).rot (cutEquiv P (.seg ⟨d, 0⟩)) ∈ V)
    (ha : 0 < P.count (C.rot d)) (hb : 0 < P.count (C.rot (C.next d))) :
    P.arc ⟨C.rot d, ⟨0, ha⟩⟩ = P.flipPoint ⟨C.rot (C.next d), ⟨0, hb⟩⟩ := by
  rw [rot_seg_zero] at hv
  have hrim := hV.rim _ hv
  rw [cut_next, P.cutNext_seg_eq_along (x := ⟨C.rot d, 0⟩) (q := ⟨C.rot d, ⟨0, ha⟩⟩) rfl rfl,
    cut_next, cut_next, cut_next] at hrim
  have hrim' := (cutEquiv P).injective hrim
  simp only [cutNext.eq_2] at hrim'
  generalize hg : P.arc ⟨C.rot d, ⟨0, ha⟩⟩ = g at hrim' ⊢
  rcases exists_beforePlace_or_eq_count (P := P) g.place with ⟨t, ht⟩ | hlast
  · rw [← ht, cutNext_seg_beforePlace] at hrim'
    simp only [cutNext.eq_2, CutDart.seg.injEq] at hrim'
    have := congrArg (fun z : Place P.count => z.2.1) hrim'
    simp [Point.place] at this
  rw [P.cutNext_seg_eq_seg (y := ⟨C.next g.1, 0⟩) hlast rfl rfl] at hrim'
  have hzero' : P.count (C.next g.1) = 0 := by
    by_contra hne
    rw [P.cutNext_seg_eq_along (x := ⟨C.next g.1, 0⟩)
      (q := ⟨C.next g.1, ⟨0, Nat.pos_of_ne_zero hne⟩⟩) rfl rfl] at hrim'
    simp at hrim'
  rw [P.cutNext_seg_eq_seg (y := ⟨C.next (C.next g.1), 0⟩) hzero'.symm rfl rfl,
    CutDart.seg.injEq] at hrim'
  have e₁ : C.next g.1 = C.flip d := C.next.injective
    ((congrArg (fun z : Place P.count => z.1) hrim').trans (C.next_flip d).symm)
  have e₂ : g.1 = C.flip (C.rot (C.next d)) := C.next.injective <| by
    rw [e₁, next_flip, next_apply, C.rot_rot_rot]
  refine Point.ext_val (by rw [fst_flipPoint]; exact e₂) ?_
  have hc : P.count g.1 = P.count (C.rot (C.next d)) := by rw [e₂, P.count_flip]
  have hlast' : g.2.1 + 1 = P.count g.1 := by simpa [Point.place] using hlast
  rw [val_flipPoint]
  dsimp only
  omega

/-- The two ends of a prism with a new lake as an end, that lake first. -/
private theorem exists_ends_beside (hC : C.IsSpherical) {V : Finset (Fin (C.cut P).size)}
    (hV : IsPrism (cutEquiv P u) V) {q : Point P.count}
    (hqV : (C.cut P).rot (cutEquiv P (.beside q)) ∈ V) :
    ∃ a b,
      (C.cut P).SameRegion a (cutEquiv P (.beside q)) ∧ (C.cut P).kind b = .lake ∧
      ¬ (C.cut P).SameRegion a b ∧
      (∀ e, (C.cut P).rot e ∈ V ↔ (C.cut P).SameRegion a e ∨ (C.cut P).SameRegion b e) ∧
      (∀ e, (C.cut P).SameRegion a e → (C.cut P).SameRegion b (crossEnd e)) ∧
      ∀ e, (C.cut P).SameRegion b e → (C.cut P).SameRegion a (crossEnd e) := by
  obtain ⟨a, b, -, -, -, hkb, hab, hends, hA, hB⟩ := hV.exists_ends (hC.cut P)
  rcases (hends _).1 hqV with ha | hb
  · exact ⟨a, b, ha, hkb, hab, hends, hA, hB⟩
  · exact ⟨b, a, hb, hV.kind_end_dart ((hends a).2 (Or.inl (Perm.SameCycle.refl _ _))),
      fun h => hab h.symm, fun e => (hends e).trans or_comm, hB, hA⟩

/-- **A prism with a new lake as an end lies between parallel discs or over an end lake.** -/
theorem IsBesidePrism.mem_productDarts_or_exists_isEndLake (hP : P.IsNormal) (hC : C.IsSpherical)
    (h : P.IsBesidePrism u) :
    cutEquiv P u ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∨
      ∃ e, P.IsEndLake e ∧ P.SameCutCell u (.seg ⟨e, 0⟩) := by
  obtain ⟨V, q, hV, hq, hqV⟩ := h
  obtain ⟨a, b, hqa, hkb, hab, hends, hA, hB⟩ := exists_ends_beside hC hV hqV
  have hbeside : ∀ e, (C.cut P).SameRegion b e →
      ∃ r, crossEnd e = cutEquiv P (.beside r) ∧ P.SameCurve q r := fun e he => by
    obtain ⟨w, hw⟩ := (cutEquiv P).surjective (crossEnd e)
    obtain ⟨r, rfl, hr⟩ := exists_beside_of_sameRegion (hqa.symm.trans (hw ▸ hB e he))
    exact ⟨r, hw.symm, hr⟩
  have hcases : ∀ e, (C.cut P).SameRegion b e →
      (∃ r, e = cutEquiv P (.beside r)) ∨ ∃ d, e = cutEquiv P (.seg ⟨d, 0⟩) := fun e he => by
    obtain ⟨r, hr, -⟩ := hbeside e he
    rw [← crossEnd_crossEnd e, hr]
    exact crossEnd_beside_cases r
  have hcell : ∀ e, (C.cut P).rot e ∈ V → ∀ w, e = cutEquiv P w → P.SameCutCell u w :=
    fun e he w hw => PatternedComplex.mem_cellDarts.1 (hw ▸ hV.mem_cellDarts_of_rot_mem he)
  by_cases hnew : ∃ q₂, (C.cut P).SameRegion b (cutEquiv P (.beside q₂))
  · obtain ⟨q₂, hq₂⟩ := hnew
    have h₂ : P.Bounds u q₂ := hcell _ ((hends _).2 (Or.inr hq₂)) _ rfl
    have hboth : ∀ e, (C.cut P).rot e ∈ V → ∃ r, e = cutEquiv P (.beside r) ∧
        (P.SameCurve q r ∨ P.SameCurve q₂ r) := fun e he => by
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
      rcases (hends _).1 he with ha | hb
      · obtain ⟨r, rfl, hr⟩ := exists_beside_of_sameRegion (hqa.symm.trans ha)
        exact ⟨r, rfl, Or.inl hr⟩
      · obtain ⟨r, rfl, hr⟩ := exists_beside_of_sameRegion (hq₂.symm.trans hb)
        exact ⟨r, rfl, Or.inr hr⟩
    have hne : ¬ P.SameCurve q q₂ := fun hs =>
      hab ((hqa.trans (hP.sameRegion_beside hC hq h₂ hs)).trans hq₂.symm)
    have hall : ∀ r, P.Bounds u r → P.SameCurve q r ∨ P.SameCurve q₂ r := fun r hr => by
      obtain ⟨e, hre, he⟩ := hV.exists_end_atTail (PatternedComplex.mem_cellDarts.2 hr)
      obtain ⟨r', rfl, hr'⟩ := hboth e he
      rcases hre with e' | e' | e'
      · obtain rfl : r' = r := by
          simpa using (cutEquiv P).injective e'
        exact hr'
      · rw [cut_rot] at e'
        simp [cutFlip, cutNext] at e'
      · have e'' := congrArg (C.cut P).rot e'
        rw [(C.cut P).rot_rot_rot, cut_rot] at e''
        simp [cutFlip, cutNext] at e''
    have hE : ∀ d, ¬ P.SameCutCell u (.seg ⟨d, 0⟩) := fun d hd => by
      obtain ⟨e, hde, he⟩ := hV.exists_end_atTail (PatternedComplex.mem_cellDarts.2 hd)
      obtain ⟨r', rfl, -⟩ := hboth e he
      rcases hde with e' | e' | e'
      · simp at e'
      · rw [rot_seg_zero] at e'
        simp at e'
      · rw [rot_seg_zero, rot_seg_zero] at e'
        simp at e'
    left
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply,
      mem_parallelGaps]
    exact hP.isParallelGap_band hC hq h₂ hne hall hE (sameCutCell_seg_dartGap u)
  right
  -- the other end consists of old corners
  have hold : ∀ e, (C.cut P).SameRegion b e → ∃ d, e = cutEquiv P (.seg ⟨d, 0⟩) := fun e he =>
    (hcases e he).resolve_left fun ⟨r, hr⟩ => hnew ⟨r, hr ▸ he⟩
  obtain ⟨d₀, rfl⟩ := hold b (Perm.SameCycle.refl _ _)
  have hzero : ∀ d, (C.cut P).SameRegion (cutEquiv P (.seg ⟨d₀, 0⟩)) (cutEquiv P (.seg ⟨d, 0⟩)) →
      P.count d = 0 := fun d hd => by
    by_contra hne
    obtain ⟨d', hd'⟩ := hold ((C.cut P).next (cutEquiv P (.seg ⟨d, 0⟩))) hd.apply_right
    rw [cut_next, P.cutNext_seg_eq_along (x := ⟨d, 0⟩)
      (q := ⟨d, ⟨0, Nat.pos_of_ne_zero hne⟩⟩) rfl rfl] at hd'
    simp at hd'
  have hreg : ∀ d, C.SameRegion d₀ d →
      (C.cut P).SameRegion (cutEquiv P (.seg ⟨d₀, 0⟩)) (cutEquiv P (.seg ⟨d, 0⟩)) := fun d hd => by
    obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hd
    clear hd
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [iterate_succ_apply']
      have h₁ : (C.cut P).SameRegion (cutEquiv P (.seg ⟨d₀, 0⟩))
          ((C.cut P).next (cutEquiv P (.seg ⟨C.next^[n] d₀, 0⟩))) := Perm.SameCycle.apply_right ih
      rwa [cut_next, P.cutNext_seg_eq_seg (y := ⟨C.next (C.next^[n] d₀), 0⟩)
        (by simp [hzero _ ih]) rfl rfl] at h₁
  have hpos : ∀ d, C.SameRegion d₀ d → 0 < P.count (C.rot d) := fun d hd => by
    by_contra hle
    obtain ⟨r, hr, -⟩ := hbeside _ (hreg d hd)
    rw [crossEnd, rot_seg_zero, cut_flip,
      cutFlip_seg_last (x := ⟨C.rot d, 0⟩) (by simp; omega), rot_seg_zero, rot_seg_zero] at hr
    simp at hr
  refine ⟨d₀, ⟨((cut_kind P _).symm.trans hkb : P.cutKind (.seg ⟨d₀, 0⟩) = .lake),
    fun d hd => hzero d (hreg d hd), hpos,
    fun d hd => arc_eq_flipPoint_of_rim hV ((hends _).2 (Or.inr (hreg d hd)))⟩,
    hcell _ ((hends _).2 (Or.inr (Perm.SameCycle.refl _ _))) _ rfl⟩

/-- When the cells over end lakes are in groups, no prism with a new lake as an end is kept outside
the product part. -/
theorem IsBesidePrism.notMem_keptDarts (hP : P.IsNormal) (hC : C.IsSpherical)
    {rs : List (C.cut P).CapRecord}
    (hrot : ∀ r ∈ rs, ∀ x ∈ r.node, (C.cut P).rot x ∈ r.node)
    (hflip : ∀ r ∈ rs, ∀ x ∈ r.node, (C.cut P).flip x ∈ r.node)
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
    (h : P.IsBesidePrism u)
    (hu : cutEquiv P u ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    cutEquiv P u ∉ (C.cut P).keptDarts rs := by
  obtain ⟨e, he, hue⟩ := (h.mem_productDarts_or_exists_isEndLake hP hC).resolve_left hu
  have hue' : (C.cut P).cellSetoid (cutEquiv P (.seg ⟨e, 0⟩)) (cutEquiv P u) :=
    Setoid.symm' _ hue
  have hout := hend e he
  simp only [keptDarts, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
    at hout ⊢
  obtain ⟨r, hr, hmem⟩ := hout
  refine ⟨r, hr, ?_⟩
  have hback : ∀ x, (C.cut P).rot x ∈ r.node → x ∈ r.node := fun x hx =>
    (C.cut P).rot_rot_rot x ▸ hrot r hr _ (hrot r hr _ hx)
  suffices key : ∀ x y, (C.cut P).cellSetoid x y → (x ∈ r.node ↔ y ∈ r.node) from
    (key _ _ hue').1 hmem
  intro x y hxy
  induction hxy with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact ⟨hrot r hr x, hback x⟩
    · exact ⟨hflip r hr x, fun h => (C.cut P).flip_flip x ▸ hflip r hr _ h⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
