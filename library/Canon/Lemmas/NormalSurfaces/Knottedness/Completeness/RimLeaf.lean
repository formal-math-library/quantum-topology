/-
Band discs on the rims of kept classes of the bundle face the core.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafMarks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimSide

/-!
# Rims of the classes left

A parallel gap has curves of one type on its two sides. So where a band disc lies beside parallel
sheets all over it is over a leaf of the bundle, which is collapsed. An untouched rim of a class
that is left therefore lies in a trivial side only together with a band disc that has curves
without a parallel sheet above them.

## Main results

* `PatternedComplex.Pattern.hasParallelAbove_of_isParallelGap`.
* `PatternedComplex.Pattern.IsLeafList.exists_not_hasParallelAbove`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- **The two curves at a parallel gap are of one type.** -/
theorem curveType_eq_of_isParallelGap {p q : Point P.count} (h : P.IsParallelGap p.place)
    (hq : P.gapBefore q = p.place) : P.curveType p = P.curveType q := by
  classical
  let Rel : Point P.count → Point P.count → Prop := fun a b =>
    ∃ z, P.IsParallelGap z ∧ ((a.place = z ∧ P.gapBefore b = z) ∨
      (b.place = z ∧ P.gapBefore a = z))
  have harcRel : ∀ a b, Rel a b → (P.arc b).1 = (P.arc a).1 ∧ Rel (P.arc a) (P.arc b) := by
    rintro a b ⟨z, hz, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    all_goals
      obtain ⟨a', b', ha', hb', hd, hn⟩ := hz.isStrip
    · obtain rfl := place_injective (ha'.trans ha.symm)
      obtain rfl : b' = b := Point.ext_val
        ((P.gapBefore_eq_iff.1 hb').1.trans (P.gapBefore_eq_iff.1 hb).1.symm)
        ((P.gapBefore_eq_iff.1 hb').2.trans (P.gapBefore_eq_iff.1 hb).2.symm)
      refine ⟨hd, _, hz.stripMate, .inr ⟨(stripMate_eq hb).symm, ?_⟩⟩
      rw [stripMate_eq hb]
      refine (P.gapBefore_eq_iff).2 ⟨hd.symm, ?_⟩
      simp only [Point.place, Fin.val_succ]
      omega
    · obtain rfl := place_injective (ha'.trans hb.symm)
      obtain rfl : b' = a := Point.ext_val
        ((P.gapBefore_eq_iff.1 hb').1.trans (P.gapBefore_eq_iff.1 ha).1.symm)
        ((P.gapBefore_eq_iff.1 hb').2.trans (P.gapBefore_eq_iff.1 ha).2.symm)
      refine ⟨hd.symm, _, hz.stripMate, .inl ⟨(stripMate_eq ha).symm, ?_⟩⟩
      rw [stripMate_eq ha]
      refine (P.gapBefore_eq_iff).2 ⟨hd.symm, ?_⟩
      simp only [Point.place, Fin.val_succ]
      omega
  have hflipRel : ∀ a b, Rel a b → Rel (P.flipPoint a) (P.flipPoint b) := by
    rintro a b ⟨z, hz, h⟩
    refine ⟨_, hz.flipGap, ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · refine .inr ⟨?_, by rw [← ha, flipGap_place]⟩
      rw [← hb, ← P.flipGap_flipGap (P.flipPoint b).place, flipGap_place, P.flipPoint_flipPoint]
    · refine .inl ⟨?_, by rw [← hb, flipGap_place]⟩
      rw [← ha, ← P.flipGap_flipGap (P.flipPoint a).place, flipGap_place, P.flipPoint_flipPoint]
  -- each arc of one curve has one of the other beside it
  have key : ∀ a b, Rel a b → P.curveType a ⊆ P.curveType b := by
    intro a b hab z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
    have hstep : ∀ u v, P.SameCurve u v →
        ((∃ w, P.SameCurve b w ∧ Rel u w) ↔ ∃ w, P.SameCurve b w ∧ Rel v w) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · refine ⟨fun ⟨w, hw, h⟩ => ⟨_, hw.trans (P.sameCurve_arc w), (harcRel u w h).2⟩,
            fun ⟨w, hw, h⟩ => ⟨P.arc w, hw.trans (P.sameCurve_arc w), ?_⟩⟩
          simpa only [P.arc_arc] using (harcRel _ w h).2
        · refine ⟨fun ⟨w, hw, h⟩ => ⟨_, hw.trans (P.sameCurve_flipPoint w), hflipRel u w h⟩,
            fun ⟨w, hw, h⟩ => ⟨P.flipPoint w, hw.trans (P.sameCurve_flipPoint w), ?_⟩⟩
          simpa only [P.flipPoint_flipPoint] using hflipRel _ w h
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    obtain ⟨w, hw, h⟩ :=
      (hstep a r (Finset.mem_filter.1 hr).2).1 ⟨b, SameCurve.refl b, hab⟩
    refine Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩,
      Prod.ext ?_ (harcRel r w h).1⟩
    obtain ⟨y, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · exact congrArg (fun z : Place P.count => z.1) (h2.trans h1.symm)
    · exact congrArg (fun z : Place P.count => z.1) (h1.trans h2.symm)
  exact (key p q ⟨_, h, .inl ⟨rfl, hq⟩⟩).antisymm (key q p ⟨_, h, .inr ⟨rfl, hq⟩⟩)

/-- **A parallel gap above a point is a parallel sheet above it.** -/
theorem hasParallelAbove_of_isParallelGap {p : Point P.count}
    (h : P.IsParallelGap (P.upperGap s p)) : P.HasParallelAbove s p := by
  obtain ⟨a, b, ha, hb, -, -⟩ := id h.isStrip
  have hne : a ≠ b := fun e => by
    subst e
    have := congrArg (fun x : Place P.count => (x.2 : ℕ)) (ha.trans hb.symm)
    simp [Point.place, gapBefore] at this
  have ht := curveType_eq_of_isParallelGap (ha.symm ▸ h) (hb.trans ha.symm)
  cases hs' : s p
  · rw [upperGap_of_down hs'] at h ha hb
    obtain rfl : b = p := Point.ext_val (P.gapBefore_eq_iff.1 hb).1 (P.gapBefore_eq_iff.1 hb).2
    exact ⟨a, hne, .inl (ha.trans (upperGap_of_down hs').symm), ht⟩
  · rw [upperGap_of_up hs'] at h ha hb
    obtain rfl := place_injective ha
    exact ⟨b, hne.symm, .inr (hb.trans (upperGap_of_up hs').symm), ht.symm⟩

open scoped Classical in
/-- **An untouched rim of a class left in a trivial side faces the core.** A disc crossing the
marks at most three times has no trivial side holding such a rim untouched, unless a band disc
with frontier on it has a curve without a parallel sheet above, when no group is collapsed into
the class. -/
theorem IsLeafList.exists_not_hasParallelAbove
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (h : IsLeafList hV es rs) (hN : P.IsNormal)
    (hs : P.IsCoorientation s) (hsteady : C.HasSteadyBridges)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) (hsep : (C.cut P).HasSeparateCaps)
    (hreg : (C.cut P).HasRegularVertices) (hclosed : (C.cut P).HasClosedMarks)
    {L : (C.cut P).Pattern} {col : Place L.count → Bool} (ht : L.IsTrivialSide col)
    (hL : L.IsDisc) (hcr : L.crossings ≤ 3) {R : Finset (Point P.count)} (hR : P.IsRimRun s R)
    (hfree : ∀ p ∈ R, L.count (cutEquiv P (.beside p)) = 0 ∧
      col ⟨cutEquiv P (.beside p), 0⟩ = true)
    (hband : ∀ p, p ∈ R ∨ P.arc p ∈ R → P.IsStrip (P.upperGap s p) ∧
      ¬ P.IsInwardGap s (P.upperGap s p) ∧
      ¬ (P.IsParallelGap (P.upperGap s p) ∧ P.IsParallelGap (P.upperGap s (P.gluePoint p))) ∧
      (P.IsParallelGap (P.upperGap s p) →
        cutEquiv P (.seg (P.upperGap s p)) ∈ (C.cut P).keptDarts rs))
    (hrec : ∀ p, p ∈ R ∨ P.arc p ∈ R → P.IsParallelGap (P.upperGap s p) → ∀ r ∈ rs, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals
        (Finset.univ.filter fun y => P.bundleSetoid (P.upperGap s p) y))) :
    ∃ A, P.IsBandDisc s A ∧ (∀ p, P.IsFrontier A p → p ∈ R ∨ P.arc p ∈ R) ∧
      ∃ p, A p ∧ ¬ P.HasParallelAbove s p := by
  obtain ⟨A, hA, hfr⟩ := ht.exists_isBandDisc hL hs hsep hreg hclosed hcr hR hfree
    (fun p hp => (hband p hp).1) fun p hp => (hband p hp).2.1
  refine ⟨A, hA, hfr, ?_⟩
  by_contra hno
  have hpar : ∀ p, A p → P.HasParallelAbove s p := fun p hp =>
    by_contra fun hn => hno ⟨p, hp, hn⟩
  obtain ⟨p, hp⟩ := hA.exists_frontier
  have hpg : P.IsParallelGap (P.upperGap s p) :=
    hN.isParallelGap_upperGap hs fun q hq => hpar q ((Iff.of_eq (circleSetoid_le
      (r := Setoid.ker A) (fun x => propext (hA.arc x).symm) (fun x => propext (hA.flip x).symm)
      hq)).1 hp.1)
  exact h.not_mem_keptDarts hA hN hs hsteady hseam (fun q hq => (hband q (hfr q hq)).2.1)
    (fun q hq => (hband q (hfr q hq)).2.2.1) hpar hp.1 (hrec p (hfr p hp) hpg)
    ((hband p (hfr p hp)).2.2.2 hpg)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
