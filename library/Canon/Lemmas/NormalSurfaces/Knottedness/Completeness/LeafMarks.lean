/-
Band discs on the rim of the bundle are among the collapsed leaves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgeExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# The marks of a leaf over a band disc

With the frontier of the parallelity bundle unglued, a vertical over a band disc is a marked lake
segment either because it was one, or because a lake meets the frontier at it. The latter happens
only over lake ends of the rim, once on each of the two sides of the edge. So the class over a band
disc on the rim has fewer than eight of them: it does not pass the test of the purge, and the
groups collapsed hold it.

## Main results

* `Pattern.IsBandDisc.verticalMarks_lt`: the bound.
* `Pattern.IsLeafList.not_mem_keptDarts`: such a class is collapsed.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- **The segments over a band disc have fewer than eight marks with the frontier unglued.** -/
theorem IsBandDisc.verticalMarks_lt (hA : P.IsBandDisc s A) (hs : P.IsCoorientation s)
    (hsteady : C.HasSteadyBridges) (hseam : ∀ d, C.mark d = true → C.kind d = .lake)
    (hpg : ∀ p, A p → P.IsParallelGap (P.upperGap s p))
    (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps))
    {c : Finset (Place P.count)} (hc : ∀ x ∈ c, ∃ p, A p ∧ P.upperGap s p = x) :
    ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks (P.bundleVerticals c) < 8 := by
  classical
  have hW := hV.isUngluable_frontier
  set W := (C.cut P).frontier (P.bundleVerticals P.parallelGaps) with hWdef
  have hfst : ∀ p, (P.upperGap s p).1 = p.1 := fun p => by
    cases h : s p
    · rw [upperGap_of_down h]
      rfl
    · rw [upperGap_of_up h]
      rfl
  let f : Point P.count → Fin (C.cut P).size := fun p => cutEquiv P (.seg (P.upperGap s p))
  have hkind : ∀ p, (C.cut P).kind (f p) = C.kind p.1 := fun p => by
    rw [cut_kind, cutKind, hfst]
  have hmark : ∀ p, (C.cut P).mark (f p) = C.mark p.1 := fun p => by
    rw [cut_mark, cutMark, hfst]
  have hflip : ∀ p, (C.cut P).flip (f p) = f (P.flipPoint p) := fun p => by
    rw [cut_flip_seg, ← upperGap_flipPoint hs]
  have hfrontier : ∀ p, A p → f p ∈ W → P.IsFrontier A p := by
    intro p hp hpW
    obtain ⟨hk, hne⟩ := mem_frontier.1 hpW
    rw [hkind] at hk
    refine ⟨hp, fun hg => hne (iff_of_true ?_ ?_)⟩
    · exact mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2
        ⟨_, mem_parallelGaps.2 (hpg p hp), rfl⟩))
    · refine mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2
        ⟨_, mem_parallelGaps.2 (hpg _ hg), ?_⟩))
      rw [upperGap_gluePoint hs hk, cut_glue, cutGlue, if_pos (by rwa [hfst])]
      rfl
  let I : Finset (Point P.count) :=
    univ.filter fun p => A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p
  let R : Finset (Point P.count) :=
    univ.filter fun p => A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p
  have hsub : (P.bundleVerticals c).filter (fun d =>
      ((C.cut P).unglue hW).kind d = .lake ∧ ((C.cut P).unglue hW).mark d = true) ⊆
      ((I ∪ R).image f) ∪ R.image fun p => f (P.flipPoint p) := by
    intro d hd
    obtain ⟨hd, hlake, hm⟩ := mem_filter.1 hd
    obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 hd
    obtain ⟨p, hp, rfl⟩ := hc x hx
    change ((C.cut P).unglue hW).mark (f p) = true at hm
    change ((C.cut P).unglue hW).kind (f p) = .lake at hlake
    rw [mark_unglue, hW.isUnglueMarked_iff (hsteady.cut P), hflip] at hm
    have hrim : ∀ q, A q → f q ∈ W → C.kind (P.flipPoint q).1 = .lake →
        P.flipPoint q ∈ R := fun q hq hqW hk => mem_filter.2 ⟨mem_univ _, (hA.flip q).2 hq, hk,
      (isRim_congr (circleSetoid_left _ _ q)).1 (hfrontier q hq hqW).isRim⟩
    by_cases hpW : f p ∈ W
    · refine mem_union_right _ (mem_image.2 ⟨P.flipPoint p, ?_, by rw [P.flipPoint_flipPoint]⟩)
      have hk : C.kind p.1 = .glued := hkind p ▸ hW.kind _ hpW
      refine hrim p hp hpW ?_
      rcases hm with h | ⟨-, h⟩ | ⟨-, h⟩
      · rw [hmark] at h
        simp [hseam _ h] at hk
      · rwa [hkind] at h
      · simp [hkind, hk] at h
    · rw [kind_unglue_of_not_mem hW hpW, hkind] at hlake
      refine mem_union_left _ (mem_image.2 ⟨p, ?_, rfl⟩)
      rcases hm with h | ⟨h, -⟩ | ⟨h, -⟩
      · rcases isInner_or_isRim (P := P) hp with h' | h'
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hp, hlake, hmark p ▸ h, h'⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hp, hlake, h'⟩)
      · exact absurd h hpW
      · refine mem_union_right _ ?_
        have := hrim (P.flipPoint p) ((hA.flip p).2 hp) h (by rwa [P.flipPoint_flipPoint])
        rwa [P.flipPoint_flipPoint] at this
  have hI : P.innerMarks A = I.card / 2 := by
    rw [innerMarks, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hR : P.lakeEnds A = R.card := by
    rw [lakeEnds, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : ((C.cut P).unglue hW).verticalMarks (P.bundleVerticals c) ≤ I.card + R.card + R.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (card_union_le I R)) card_image_le))
  have h2 := hA.crossings_le
  omega

open scoped Classical in
/-- **A band disc on the rim of the bundle is over a leaf, which is collapsed when no group is
collapsed into it.** -/
theorem IsLeafList.not_mem_keptDarts
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (h : IsLeafList hV es rs) (hA : P.IsBandDisc s A)
    (hN : P.IsNormal) (hs : P.IsCoorientation s) (hsteady : C.HasSteadyBridges)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake)
    (hcoh : ∀ p, P.IsFrontier A p → ¬ P.IsInwardGap s (P.upperGap s p))
    (hrim : ∀ p, P.IsFrontier A p → ¬ (P.IsParallelGap (P.upperGap s p) ∧
      P.IsParallelGap (P.upperGap s (P.gluePoint p))))
    (hpar : ∀ p, A p → P.HasParallelAbove s p) {p : Point P.count} (hp : A p)
    (hfree : ∀ r ∈ rs, ∀ o ∈ r.out, (C.cut P).glue o ∉ (C.cut P).productDarts
      (P.bundleVerticals
        (Finset.univ.filter fun y => P.bundleSetoid (P.upperGap s p) y))) :
    cutEquiv P (.seg (P.upperGap s p)) ∉ (C.cut P).keptDarts rs := by
  classical
  have hcurve : ∀ p q, P.SameCurve p q → (A p ↔ A q) := fun p q h =>
    Iff.of_eq (circleSetoid_le (r := Setoid.ker A) (fun x => propext (hA.arc x).symm)
      (fun x => propext (hA.flip x).symm) h)
  have hpg : ∀ p, A p → P.IsParallelGap (P.upperGap s p) := fun p hp =>
    hN.isParallelGap_upperGap hs fun q hq => hpar q ((hcurve p q hq).1 hp)
  obtain ⟨c, hc, hmem, -, hχ, -⟩ := hA.exists_leaf hN hs hcoh hrim hpar
  have hcls : (univ.filter fun y => P.bundleSetoid (P.upperGap s p) y) = c := by
    have hxc := (hmem _).2 ⟨p, hp, rfl⟩
    obtain ⟨x₀, -, rfl⟩ := mem_image.1 hc
    have hx₀ := (mem_filter.1 hxc).2
    ext z
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hz => Setoid.trans' _ hx₀ hz,
      fun hz => Setoid.trans' _ (Setoid.symm' _ hx₀) hz⟩
  intro hkept
  have hlt := hA.verticalMarks_lt hs hsteady hseam hpg hV fun x hx => (hmem x).1 hx
  rcases h.rest _ (hpg p hp) hkept hfree with h0 | ⟨-, h8⟩
  · rw [hcls, hχ] at h0
    omega
  · rw [hcls] at h8
    omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
