/-
The components of the parallelity bundle at the ports of a purge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundlePorts
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCodes

/-!
# What the entries at the ports of a purge list

The entries of `CompressedPattern.portEntries` list for the components of the parallelity bundle
the bits of their ports, their marks and the Euler characteristic of their bases. Every port is a
parallel gap, so it lies in one component and one entry has its bit.

## Main definitions

* `CompressedPattern.expandEntries`: the values with their multiplicities.

## Main results

* `IsCompressedBy.exists_of_mem_portGaps`: the ports are parallel gaps.
* `IsCompressedBy.expandEntries_portEntries`: the entries list the numbers of the components.
* `IsCompressedBy.mem_portGaps_iff`, `IsCompressedBy.exists_mem_entryPorts_iff`: the ports and
  when two of them are listed together.
-/

namespace NormalSurfaces.Knottedness

open Finset

namespace CompressedPattern

/-- The multiset of values that entries with three numbers describe. -/
def expandEntries (L : List (ℕ × ℕ × ℕ × ℤ)) : Multiset (ℕ × ℕ × ℤ) :=
  (L.map fun e => Multiset.replicate e.1 e.2).sum

/-- A listed value of positive multiplicity is among the described ones. -/
theorem mem_expandEntries {L : List (ℕ × ℕ × ℕ × ℤ)} {v : ℕ × ℕ × ℤ} :
    v ∈ expandEntries L ↔ ∃ e ∈ L, 0 < e.1 ∧ e.2 = v := by
  induction L with
  | nil => simp [expandEntries]
  | cons e L ih =>
    simp only [expandEntries, List.map_cons, List.sum_cons, Multiset.mem_add,
      Multiset.mem_replicate, List.exists_mem_cons_iff] at ih ⊢
    rw [ih, ← Nat.pos_iff_ne_zero, eq_comm (a := e.2)]

/-- The entries have positive multiplicity. -/
theorem pos_of_mem_portEntries (m : CompressedPattern) {e : ℕ × ℕ × ℕ × ℤ}
    (he : e ∈ m.portEntries) : 0 < e.1 := by
  simp only [portEntries, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨a, ⟨-, ha⟩, rfl⟩ := he
  exact ha

end CompressedPattern

namespace PatternedComplex.Pattern.IsCompressedBy

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- **A port is a parallel gap.** -/
theorem exists_of_mem_portGaps {g : ℕ × ℕ} (hg : g ∈ m.portGaps) :
    ∃ x : Place P.count, gapPair x = g ∧ P.IsParallelGap x := by
  simp only [CompressedPattern.portGaps, List.mem_dedup, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
  obtain ⟨a, ⟨ha, ⟨hs, -⟩, hout⟩, rfl⟩ := hg
  obtain ⟨d, rfl⟩ := h.exists_cutCode_of_inCore hedge
    (show m.inCore a = true from decide_eq_true ha)
  rw [h.glueCode_cutCode] at hout ⊢
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rcases u with x | p | p
  · rw [cut_glue, cutGlue] at hout ⊢
    split_ifs at hout ⊢
    all_goals
      rw [cutCode_cutEquiv]
      refine ⟨_, rfl, ?_⟩
      by_contra hp
      refine Bool.false_ne_true (hout.symm.trans ((h.inCore_cutCode_iff hedge _).2 ?_))
      rw [Equiv.symm_apply_apply]
      exact hp
  all_goals simp [code] at hs

/-- **The ports are the parallel gaps glued to gaps that are not parallel.** -/
theorem mem_portGaps_iff (x : Place P.count) : gapPair x ∈ m.portGaps ↔
    P.IsParallelGap x ∧ C.kind x.1 = .glued ∧ ¬ P.IsParallelGap (P.glueGap x) := by
  have hin : ∀ y : Place P.count, m.inCore (P.code (.seg y)) = true ↔ ¬ P.IsParallelGap y := by
    intro y
    rw [← cutCode_cutEquiv, h.inCore_cutCode_iff hedge, Equiv.symm_apply_apply]
    rfl
  constructor
  · intro hg
    simp only [CompressedPattern.portGaps, List.mem_dedup, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
    obtain ⟨a, ⟨ha, ⟨hs, hk⟩, hout⟩, e⟩ := hg
    obtain ⟨d, rfl⟩ := h.exists_cutCode_of_inCore hedge
      (show m.inCore a = true from decide_eq_true ha)
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rcases u with y | p | p
    · have hkey := (hin y).1 (by rw [← cutCode_cutEquiv]; exact decide_eq_true ha)
      have hky : C.kind y.1 = .glued := by
        rw [cutCode_cutEquiv, h.kindCode_code] at hk
        cases hc : C.kind y.1 <;> simp_all [cutKind, RegionKind.code]
      rw [h.glueCode_cutCode, cut_glue, cutGlue, if_pos hky, cutCode_cutEquiv] at e hout
      obtain rfl : P.glueGap y = x := gapPair_injective e
      refine ⟨by_contra fun hp => Bool.false_ne_true (hout.symm.trans ((hin _).2 hp)),
        (C.kind_glue _).trans hky, ?_⟩
      rwa [P.glueGap_glueGap]
    all_goals simp [code] at hs
  · rintro ⟨hx, hk, hy⟩
    simp only [CompressedPattern.portGaps, List.mem_dedup, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    have hky : C.kind (P.glueGap x).1 = .glued := (C.kind_glue _).trans hk
    have hglue : m.glueCode (P.code (.seg (P.glueGap x))) = P.code (.seg x) := by
      rw [← cutCode_cutEquiv, h.glueCode_cutCode, cut_glue, cutGlue, if_pos hky,
        cutCode_cutEquiv]
      show P.code (.seg (P.glueGap (P.glueGap x))) = _
      rw [P.glueGap_glueGap]
    refine ⟨_, ⟨of_decide_eq_true ((hin _).2 hy), ⟨rfl, ?_⟩, ?_⟩, ?_⟩
    · rw [h.kindCode_code]
      simp [cutKind, C.kind_glue, hk, RegionKind.code]
    · rw [hglue]
      exact Bool.eq_false_iff.2 fun e => (hin x).1 e hx
    · rw [hglue]
      rfl

open scoped Classical in
/-- **The entries list the components of the bundle**, and zeros for the gaps that are not
parallel. -/
theorem expandEntries_portEntries :
    CompressedPattern.expandEntries m.portEntries =
      P.bundleClasses.val.map (fun c => (∑ x ∈ c, portBits m.portGaps (gapPair x),
          {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card, P.baseEuler c)) +
        Multiset.replicate (univ.filter fun x => ¬ P.IsParallelGap x).card (0, 0, 0) := by
  let g : ℤ → ℕ × ℕ × ℤ := fun v => (CompressedPattern.portMask m.portGaps v,
    m.portMarks m.portGaps v, m.portEuler m.portGaps v)
  have key := congrArg (Multiset.map g)
    (h.expandSums_portCensus (h.isExclusion_bundleExclusion hedge) hedge m.portGaps)
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate] at key
  have hL : ∀ L : List (ℕ × ℤ), CompressedPattern.expandEntries
      ((L.filter fun e => decide (0 < e.1)).map fun e => (e.1, g e.2)) =
      (expandSums L).map g := by
    intro L
    induction L with
    | nil => simp [CompressedPattern.expandEntries, expandSums]
    | cons e L ih =>
      simp only [CompressedPattern.expandEntries, expandSums, List.map_cons, List.sum_cons,
        Multiset.map_add, Multiset.map_replicate] at ih ⊢
      rcases Nat.eq_zero_or_pos e.1 with he | he
      · rw [List.filter_cons_of_neg (by simp [he]), ih, he, Multiset.replicate_zero, zero_add]
      · rw [List.filter_cons_of_pos (by simp [he]), List.map_cons, List.map_cons, List.sum_cons,
          ih]
  rw [CompressedPattern.portEntries]
  refine (hL _).trans (key.trans ?_)
  refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun c _ => ?_) ?_
  · obtain ⟨h₁, h₂, h₃⟩ := h.port_read m.portGaps c
    simp only [Function.comp_apply, g, h₁, h₂, h₃]
  · simp [g, CompressedPattern.portMask, CompressedPattern.portMarks,
      CompressedPattern.portEuler, unpackLow, unpackHigh]

set_option linter.constructorNameAsVariable false in
open scoped Classical in
/-- **Two ports are listed in one entry exactly when their gaps are in one component.** -/
theorem exists_mem_entryPorts_iff {x y : Place P.count} {j k : ℕ}
    (hj : m.portGaps[j]? = some (gapPair x)) (hk : m.portGaps[k]? = some (gapPair y)) :
    (∃ e ∈ m.portEntries, j ∈ m.entryPorts e ∧ k ∈ m.entryPorts e) ↔ P.bundleSetoid x y := by
  obtain ⟨hj', -⟩ := List.getElem?_eq_some_iff.1 hj
  obtain ⟨hk', -⟩ := List.getElem?_eq_some_iff.1 hk
  have hx := ((h.mem_portGaps_iff hedge x).1 (List.mem_of_getElem? hj)).1
  have hbit : ∀ (c : Finset (Place P.count)) {i : ℕ} {z : Place P.count},
      m.portGaps[i]? = some (gapPair z) →
      ((∑ w ∈ c, portBits m.portGaps (gapPair w)).testBit i = true ↔ z ∈ c) := by
    intro c i z hz
    rw [testBit_sum_portBits gapPair_injective]
    refine ⟨?_, fun hm => ⟨z, hm, hz⟩⟩
    rintro ⟨w, hw, e⟩
    exact gapPair_injective (Option.some.inj (hz.symm.trans e)) ▸ hw
  simp only [CompressedPattern.entryPorts, List.mem_filter, List.mem_range, hj', hk', true_and]
  constructor
  · rintro ⟨e, he, hje, hke⟩
    have hv : e.2 ∈ CompressedPattern.expandEntries m.portEntries := by
      rw [CompressedPattern.mem_expandEntries]
      exact ⟨e, he, CompressedPattern.pos_of_mem_portEntries m he, rfl⟩
    rw [h.expandEntries_portEntries hedge, Multiset.mem_add, Multiset.mem_map,
      Multiset.mem_replicate] at hv
    rcases hv with ⟨c, hc, ec⟩ | ⟨-, ec⟩
    · rw [← ec] at hje hke
      obtain ⟨x₀, -, rfl⟩ := mem_image.1 hc
      exact P.bundleSetoid.trans'
        (P.bundleSetoid.symm' (mem_filter.1 ((hbit _ hj).1 hje)).2)
        (mem_filter.1 ((hbit _ hk).1 hke)).2
    · simp [ec] at hje
  · intro hxy
    let c := univ.filter fun z => P.bundleSetoid x z
    have hc : c ∈ P.bundleClasses := mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
    have hv : (∑ z ∈ c, portBits m.portGaps (gapPair z),
        {z ∈ c | C.kind z.1 = .lake ∧ C.mark z.1 = true}.card, P.baseEuler c) ∈
          CompressedPattern.expandEntries m.portEntries := by
      rw [h.expandEntries_portEntries hedge, Multiset.mem_add, Multiset.mem_map]
      exact .inl ⟨c, hc, rfl⟩
    rw [CompressedPattern.mem_expandEntries] at hv
    obtain ⟨e, he, -, ev⟩ := hv
    refine ⟨e, he, ?_, ?_⟩ <;> rw [ev]
    · exact (hbit c hj).2 (mem_filter.2 ⟨mem_univ _, P.bundleSetoid.refl' x⟩)
    · exact (hbit c hk).2 (mem_filter.2 ⟨mem_univ _, hxy⟩)

end PatternedComplex.Pattern.IsCompressedBy

end NormalSurfaces.Knottedness
