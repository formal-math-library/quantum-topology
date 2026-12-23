/-
The groups at the ports of a component of the bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableProduct
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.RestTable

/-!
# The groups at the ports of one component

In a product part that has all cells between parallel discs, a cell between parallel discs is glued
to no other cell of the part.  So a connected piece of the part inside the bundle is one component
of the bundle, and the group that the purge computes from some of its ports consists of exactly
this component and lists exactly its ports.

## Main results

* `Pattern.isParallelGap_glue`: across the gluing the product part stays in the bundle.
* `Pattern.IsBundleClosed.glue_mem_productDarts`: gluing within the bundle keeps a component.
* `IsCompressedBy.groupGaps_portGroup`, `IsCompressedBy.mem_portGroup_iff`: the group at ports
  of one component.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

/-- Across the gluing the region of a dart runs backwards. -/
theorem glue_mem_productDarts_iff_next (h : C.IsProductSet V) {d : Fin C.size}
    (hd : C.kind d = .glued) :
    C.glue (C.next d) ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V := by
  rw [← h.next_mem_productDarts_iff (C.glue (C.next d))]
  exact iff_of_eq (congrArg (· ∈ C.productDarts V) (C.next_glue_next d hd))

namespace Pattern

variable {P : C.Pattern} {V : Finset (Fin (C.cut P).size)}

/-- A glued dart of a parallel cell is a segment or followed by one. -/
theorem exists_seg_or_next_seg {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .glued)
    (hp : P.IsParallelGap (dartGap ((cutEquiv P).symm d))) :
    ∃ x, P.IsParallelGap x ∧
      (d = cutEquiv P (.seg x) ∨ (C.cut P).next d = cutEquiv P (.seg x)) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [Equiv.symm_apply_apply] at hp
  rcases u with x | p | p
  · exact ⟨x, hp, .inl rfl⟩
  · exact ⟨_, hp, .inr (cut_next P _)⟩
  · simp [cut_kind, cutKind] at hk

/-- **Across the gluing the product part stays in the bundle**: a dart glued into the part from a
parallel cell is in a parallel cell. -/
theorem isParallelGap_glue (hV : (C.cut P).IsProductSet V)
    (hbundle : P.bundleVerticals P.parallelGaps ⊆ V) {d : Fin (C.cut P).size}
    (hp : P.IsParallelGap (dartGap ((cutEquiv P).symm d)))
    (hg : (C.cut P).glue d ∈ (C.cut P).productDarts V) :
    P.IsParallelGap (dartGap ((cutEquiv P).symm ((C.cut P).glue d))) := by
  by_cases hk : (C.cut P).kind d = .glued
  swap
  · rwa [(C.cut P).glue_eq_self hk]
  have hseg : ∀ x, P.IsParallelGap x → (C.cut P).kind (cutEquiv P (.seg x)) = .glued →
      (C.cut P).glue (cutEquiv P (.seg x)) ∈ (C.cut P).productDarts V →
      P.IsParallelGap (dartGap ((cutEquiv P).symm ((C.cut P).glue (cutEquiv P (.seg x))))) := by
    intro x hx hkx hgx
    have hgV := hV.glue_mem _ (hbundle (mem_bundleVerticals.2 ⟨x, mem_parallelGaps.2 hx, rfl⟩)) hgx
    rw [cut_kind, cutKind] at hkx
    rw [cut_glue, cutGlue, if_pos hkx] at hgV ⊢
    rw [Equiv.symm_apply_apply]
    obtain ⟨p, q, hp, hq, -, -⟩ := hx.isStrip
    have hq' := P.gapBefore_eq_iff.1 hq
    have hp' := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
    simp only [Point.place, Fin.val_succ] at hp'
    have := q.2.2
    have : P.count q.1 = P.count x.1 := by rw [hq'.1]
    have := P.count_glue x.1
    refine isParallelGap_of_seg_mem hV hgV ?_ ?_ <;> simp only [dartGap] <;> omega
  obtain ⟨x, hx, rfl | e⟩ := exists_seg_or_next_seg hk hp
  · exact hseg x hx hk hg
  · have hpar := hseg x hx (by rw [← e, next_apply, (C.cut P).kind_next, hk])
      (e ▸ (glue_mem_productDarts_iff_next hV hk).2 hg)
    rw [← show (C.cut P).next ((C.cut P).glue ((C.cut P).next d)) = (C.cut P).glue d from
      (C.cut P).next_glue_next d hk, e]
    obtain ⟨u, hu⟩ := (cutEquiv P).surjective ((C.cut P).glue (cutEquiv P (.seg x)))
    rw [← hu, Equiv.symm_apply_apply] at hpar
    rw [← hu, cut_next, Equiv.symm_apply_apply]
    exact isParallelGap_dartGap_next hpar

/-- **Gluing within the bundle keeps a closed set of gaps.** -/
theorem IsBundleClosed.glue_mem_productDarts {s : Finset (Place P.count)}
    (hs : P.IsBundleClosed s)
    (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    {d : Fin (C.cut P).size} (hd : d ∈ (C.cut P).productDarts (P.bundleVerticals s))
    (hp : P.IsParallelGap (dartGap ((cutEquiv P).symm ((C.cut P).glue d)))) :
    (C.cut P).glue d ∈ (C.cut P).productDarts (P.bundleVerticals s) := by
  by_cases hk : (C.cut P).kind d = .glued
  swap
  · rwa [(C.cut P).glue_eq_self hk]
  have hseg : ∀ x, x ∈ s → (C.cut P).kind (cutEquiv P (.seg x)) = .glued →
      P.IsParallelGap (dartGap ((cutEquiv P).symm ((C.cut P).glue (cutEquiv P (.seg x))))) →
      (C.cut P).glue (cutEquiv P (.seg x)) ∈ (C.cut P).productDarts (P.bundleVerticals s) := by
    intro x hx hkx hgx
    rw [cut_kind, cutKind] at hkx
    rw [cut_glue, cutGlue, if_pos hkx] at hgx ⊢
    rw [Equiv.symm_apply_apply] at hgx
    rw [hs.mem_productDarts_iff, Equiv.symm_apply_apply]
    exact hs.step x hx _ ⟨hs.parallel x hx, hgx, .inr (.inr ⟨hkx, rfl⟩)⟩
  have hpd : P.IsParallelGap (dartGap ((cutEquiv P).symm d)) :=
    hs.parallel _ ((hs.mem_productDarts_iff d).1 hd)
  obtain ⟨x, hx, rfl | e⟩ := exists_seg_or_next_seg hk hpd
  · refine hseg x ?_ hk hp
    simpa [hs.mem_productDarts_iff, dartGap] using hd
  · have hV := hs.isProductSet hedge
    have hall := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
    rw [← glue_mem_productDarts_iff_next hV hk, e]
    refine hseg x ?_ (by rw [← e, next_apply, (C.cut P).kind_next, hk]) ?_
    · have := (hV.next_mem_productDarts_iff d).2 hd
      simpa [e, hs.mem_productDarts_iff, dartGap] using this
    · rw [← mem_parallelGaps, ← isBundleClosed_parallelGaps.mem_productDarts_iff, ← e,
        glue_mem_productDarts_iff_next hall hk, isBundleClosed_parallelGaps.mem_productDarts_iff,
        mem_parallelGaps]
      exact hp

namespace IsCompressedBy

variable {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

variable {seeds : List ℕ} {x₀ : Place P.count} (hne : seeds ≠ [])
  (hseeds : ∀ j ∈ seeds, ∃ y, P.bundleSetoid x₀ y ∧ m.portGaps[j]? = some (gapPair y))
include hne hseeds

/-- **The group at ports of one component lists exactly the ports of the component.** -/
theorem mem_portGroup_iff (k : ℕ) : k ∈ m.portGroup seeds ↔
    ∃ z, P.bundleSetoid x₀ z ∧ m.portGaps[k]? = some (gapPair z) := by
  constructor
  · intro hk
    obtain ⟨a, ha, hr⟩ := isReached_of_mem_iterate hk
    clear hk
    induction hr with
    | refl => exact hseeds a ha
    | @tail b c _ hstep ih =>
      obtain ⟨z, hz, hb⟩ := ih
      simp only [List.mem_flatten, List.mem_filter, List.mem_map] at hstep
      obtain ⟨l, ⟨⟨e, he, rfl⟩, hbe⟩, hce⟩ := hstep
      obtain ⟨hc, -⟩ := List.mem_filter.1 hce
      obtain ⟨w, -, hcw⟩ : ∃ w, gapPair w = m.portGaps[c]'(List.mem_range.1 hc) ∧
          m.portGaps[c]? = some (gapPair w) := by
        obtain ⟨w, hw, -⟩ := h.exists_of_mem_portGaps hedge
          (List.getElem_mem (List.mem_range.1 hc))
        exact ⟨w, hw, by rw [List.getElem?_eq_getElem (List.mem_range.1 hc), hw]⟩
      exact ⟨w, P.bundleSetoid.trans' hz ((h.exists_mem_entryPorts_iff hedge hb hcw).1
        ⟨e, he, by simpa using hbe, hce⟩), hcw⟩
  · rintro ⟨z, hz, hk⟩
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨y, hy, hjy⟩ := hseeds j hj
    refine h.mem_portGroup_of_bundleSetoid hedge (fun s hs => ?_) hjy hk
      (P.bundleSetoid.trans' (P.bundleSetoid.symm' hy) hz) ?_
    · obtain ⟨w, -, hw⟩ := hseeds s hs
      exact (List.getElem?_eq_some_iff.1 hw).1.le
    · exact subset_iterate_growList _ _ hj

/-- **The group at ports of one component consists of the component.** -/
theorem groupGaps_portGroup {s : Finset (Place P.count)} (hs : ∀ z, z ∈ s ↔ P.bundleSetoid x₀ z) :
    P.groupGaps m (m.portGroup seeds) = s := by
  classical
  ext z
  rw [hs, groupGaps, mem_filter]
  constructor
  · rintro ⟨-, y, hyz, -, j, hj, hjy⟩
    obtain ⟨w, hw, hjw⟩ := (h.mem_portGroup_iff hedge hne hseeds j).1 hj
    obtain rfl := gapPair_injective (Option.some.inj (hjw.symm.trans hjy))
    exact P.bundleSetoid.trans' hw hyz
  · intro hz
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨y, hy, hjy⟩ := hseeds j hj
    obtain ⟨y', e, hpar⟩ := h.exists_of_mem_portGaps hedge (List.mem_of_getElem? hjy)
    obtain rfl := gapPair_injective e
    exact ⟨mem_univ _, y', P.bundleSetoid.trans' (P.bundleSetoid.symm' hy) hz, hpar, j,
      (h.mem_portGroup_iff hedge hne hseeds j).2 ⟨y', hy, hjy⟩, hjy⟩

end IsCompressedBy

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
