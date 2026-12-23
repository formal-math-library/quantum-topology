/-
The ports joined through the bundle and through plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.BundlePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.RestTable

/-!
# The ports joined through plates

Each receiver of a plate in the bundle is at a port. So the ports reached from one through the
census entries and through the ports of each plate are those at the gaps joined to it through the
bundle and through plates.

## Main results

* `Pattern.IsCompressedBy.mem_joinedGroup_iff`: the group on codes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressedBy

open Finset CompressedPattern

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
  {D : (C.cut P).PlateData} (hR : P.HasBundlePlates D)
include h hedge hR

/-- **A receiver in the bundle is at a port**, the one that its code gives. -/
theorem portGaps_portAt_receiver {i : Fin D.sides} {e : Fin (C.cut P).size}
    (he : D.side i = some e)
    (hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    m.portGaps[m.portAt (P.cutCode e)]? = some (gapPair (dartGap ((cutEquiv P).symm e))) := by
  obtain ⟨⟨p, rfl⟩, hout⟩ := hR.receiver he hm
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps,
    Equiv.symm_apply_apply] at hm
  have hkp : (C.cut P).kind (cutEquiv P (.along p)) = .glued := D.side_glued _ _ he
  have hn : (C.cut P).next (cutEquiv P (.along p)) = cutEquiv P (.seg (P.arc p).place) := by
    rw [cut_next]
    rfl
  have hk : C.kind (P.arc p).place.1 = .glued :=
    (PatternedComplex.kind_eq_of_sameRegion C (P.sameRegion_arc p)).trans
      ((cut_kind P (.along p)).symm.trans hkp)
  have hport : gapPair (P.arc p).place ∈ m.portGaps := by
    refine (h.mem_portGaps_iff hedge _).2 ⟨hm, hk, fun hp => hout ?_⟩
    have hg : (C.cut P).glue (cutEquiv P (.seg (P.arc p).place)) ∈
        (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
      rw [cut_glue, cutGlue, if_pos hk]
      exact PatternedComplex.mem_productDarts_iff.2
        (.inl (mem_bundleVerticals.2 ⟨_, mem_parallelGaps.2 hp, rfl⟩))
    rw [← hn] at hg
    rw [← (C.cut P).next_glue_next _ hkp]
    exact (hV.next_mem_productDarts_iff _).2 hg
  have hat : m.portAt (P.cutCode (cutEquiv P (.along p))) =
      m.portGaps.idxOf (gapPair (P.arc p).place) := by
    rw [CompressedPattern.portAt, h.next_cutCode, hn, cutCode_cutEquiv]
    rfl
  rw [hat, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hport), List.getElem_idxOf,
    Equiv.symm_apply_apply]
  rfl

omit hR in
/-- The listed ports of the plate of a side are those of its receivers in the bundle. -/
theorem exists_side_of_mem_platePorts {rows : List (Option CutCode × ℕ × Bool)}
    (hrows : rows = List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i))
    {l : List ℕ} : l ∈ m.platePorts rows → ∃ i : Fin D.sides, ∀ t, t ∈ l ↔ ∃ k e,
      D.succ.SameCycle i k ∧ D.side k = some e ∧
      e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      t = m.portAt (P.cutCode e) := by
  intro hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  have hlt : i < D.sides := by simpa [hrows] using List.mem_range.1 hi
  refine ⟨⟨i, hlt⟩, fun t => ?_⟩
  have hget : ∀ k : Fin D.sides, (rows[(k : ℕ)]?).elim none (fun r => r.1) =
      (D.side k).map P.cutCode := fun k => by simp [hrows]
  simp only [List.mem_map, List.mem_filter, List.mem_filterMap, Bool.not_eq_true',
    D.mem_plateSides_iff hrows ⟨i, hlt⟩]
  have hcore : ∀ e, m.inCore (P.cutCode e) = false ↔
      e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun e => by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps, Bool.eq_false_iff,
      ne_eq, h.inCore_cutCode_iff hedge, not_not]
  constructor
  · rintro ⟨a, ⟨⟨_, ⟨k, hk, rfl⟩, hka⟩, hout⟩, rfl⟩
    rw [hget] at hka
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hka
    exact ⟨k, e, hk, he, (hcore e).1 hout, rfl⟩
  · rintro ⟨k, e, hk, he, hm, rfl⟩
    exact ⟨_, ⟨⟨_, ⟨k, hk, rfl⟩, by rw [hget, he]; rfl⟩, (hcore e).2 hm⟩, rfl⟩

/-- **The group of a port on codes** lists the ports joined to it through the bundle and plates. -/
theorem mem_joinedGroup_iff {rows : List (Option CutCode × ℕ × Bool)}
    (hrows : rows = List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i))
    {y : Place P.count} {j : ℕ} (hj : m.portGaps[j]? = some (gapPair y)) (k : ℕ) :
    k ∈ m.joinedGroup rows j ↔
      ∃ z, P.plateSetoid D y z ∧ m.portGaps[k]? = some (gapPair z) := by
  set succs : ℕ → List ℕ := fun t => ((m.portEntries.map m.entryPorts ++ m.platePorts rows).filter
    fun l => decide (t ∈ l)).flatten with hsuccs
  have hgap : ∀ e, e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ↔
      P.IsParallelGap (dartGap ((cutEquiv P).symm e)) := fun e => by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
  constructor
  · intro hk
    obtain ⟨a, ha, hr⟩ := isReached_of_mem_iterate hk
    obtain rfl := List.mem_singleton.1 ha
    clear hk
    induction hr with
    | refl => exact ⟨y, Setoid.refl' _ y, hj⟩
    | @tail b c _ hstep ih =>
      obtain ⟨z, hz, hb⟩ := ih
      simp only [List.mem_flatten, List.mem_filter, decide_eq_true_eq,
        List.mem_append] at hstep
      obtain ⟨l, ⟨hl | hl, hbl⟩, hcl⟩ := hstep
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
        have hc := List.mem_range.1 (List.mem_filter.1 hcl).1
        obtain ⟨w, hw, -⟩ := h.exists_of_mem_portGaps hedge (List.getElem_mem hc)
        have hcw : m.portGaps[c]? = some (gapPair w) := by rw [List.getElem?_eq_getElem hc, hw]
        refine ⟨w, Setoid.trans' _ hz (Setoid.eqvGen_le (s := P.plateSetoid D)
          (fun u v huv => Relation.EqvGen.rel _ _ (.inl huv))
          ((h.exists_mem_entryPorts_iff hedge hb hcw).1 ⟨e, he, hbl, hcl⟩)), hcw⟩
      · obtain ⟨i, hi⟩ := h.exists_side_of_mem_platePorts hedge hrows hl
        obtain ⟨k₁, e₁, hk₁, he₁, hm₁, rfl⟩ := (hi b).1 hbl
        obtain ⟨k₂, e₂, hk₂, he₂, hm₂, rfl⟩ := (hi c).1 hcl
        obtain rfl := gapPair_injective (Option.some.inj
          (hb.symm.trans (h.portGaps_portAt_receiver hedge hR he₁ hm₁)))
        exact ⟨_, Setoid.trans' _ hz (.rel _ _ (.inr ⟨(hgap _).1 hm₁, (hgap _).1 hm₂,
          k₁, k₂, e₁, e₂, hk₁.symm.trans hk₂, he₁, he₂, rfl, rfl⟩)),
          h.portGaps_portAt_receiver hedge hR he₂ hm₂⟩
  · rintro ⟨z, hyz, hk⟩
    have hclosed : isClosedUnder succs (closeList succs (m.portGaps.length + 1) [j]) = true := by
      refine isClosedUnder_closeList fun L hL hLr => ?_
      refine (List.Nodup.subperm (l₂ := List.range (m.portGaps.length + 1)) hL
        fun b hb => ?_).length_le.trans List.length_range.le
      obtain ⟨a, ha, hr⟩ := hLr b hb
      rw [List.mem_range, Nat.lt_succ_iff]
      rcases hr.cases_tail with e | ⟨x, -, hx⟩
      · rw [e, List.mem_singleton.1 ha]
        exact (List.getElem?_eq_some_iff.1 hj).1.le
      · obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hx
        rcases List.mem_append.1 (List.mem_filter.1 hl).1 with hl' | hl'
        · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hl'
          exact (List.mem_range.1 (List.mem_filter.1 hbl).1).le
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl'
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hbl
          exact List.idxOf_le_length
    have hnext : ∀ {a b : ℕ}, a ∈ m.joinedGroup rows j → b ∈ succs a → b ∈ m.joinedGroup rows j :=
      fun ha hb => (isClosedUnder_iff.1 hclosed) _ ha _ hb
    have hbundle : ∀ {a b : ℕ} {u v : Place P.count}, a ∈ m.joinedGroup rows j →
        m.portGaps[a]? = some (gapPair u) → m.portGaps[b]? = some (gapPair v) →
        P.bundleSetoid u v → b ∈ m.joinedGroup rows j := fun ha hu hv huv => by
      obtain ⟨e, he, hae, hbe⟩ := (h.exists_mem_entryPorts_iff hedge hu hv).2 huv
      exact hnext ha (List.mem_flatten.2 ⟨_, List.mem_filter.2
        ⟨List.mem_append.2 (.inl (List.mem_map_of_mem he)), by simpa using hae⟩, hbe⟩)
    let hit : Place P.count → Prop := fun u =>
      ∃ w a, P.bundleSetoid u w ∧ m.portGaps[a]? = some (gapPair w) ∧ a ∈ m.joinedGroup rows j
    have hplate : ∀ {i k : Fin D.sides} {e e'}, D.succ.SameCycle i k → D.side i = some e →
        D.side k = some e' → P.IsParallelGap (dartGap ((cutEquiv P).symm e)) →
        P.IsParallelGap (dartGap ((cutEquiv P).symm e')) →
        hit (dartGap ((cutEquiv P).symm e)) → hit (dartGap ((cutEquiv P).symm e')) := by
      intro i k e e' hik he he' hp hp' ⟨w, a, huw, hw, ha⟩
      have he₀ := h.portGaps_portAt_receiver hedge hR he ((hgap e).2 hp)
      have hmem := hbundle ha hw he₀ (Setoid.symm' _ huw)
      refine ⟨_, _, Setoid.refl' _ _, h.portGaps_portAt_receiver hedge hR he' ((hgap e').2 hp'),
        hnext hmem (List.mem_flatten.2 ⟨_, List.mem_filter.2 ⟨List.mem_append.2 (.inr
          (List.mem_map_of_mem (List.mem_range.2 (show (i : ℕ) < rows.length by simp [hrows])))),
          ?_⟩, ?_⟩)⟩
      all_goals
        simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, List.mem_filterMap,
          D.mem_plateSides_iff hrows i, Bool.not_eq_true']
      · refine ⟨_, ⟨⟨_, ⟨i, .refl _ _, rfl⟩, by simp [hrows, he]⟩, ?_⟩, rfl⟩
        rwa [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not]
      · refine ⟨_, ⟨⟨_, ⟨k, hik, rfl⟩, by simp [hrows, he']⟩, ?_⟩, rfl⟩
        rwa [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not]
    have key : ∀ {u v}, P.plateSetoid D u v → (hit u ↔ hit v) := fun huv => by
      induction huv with
      | rel u v huv =>
        rcases huv with hb | ⟨hp, hp', i, k, e, e', hik, he, he', rfl, rfl⟩
        · exact ⟨fun ⟨w, a, hw, r⟩ => ⟨w, a, Setoid.trans' _ (.symm _ _ (.rel _ _ hb)) hw, r⟩,
            fun ⟨w, a, hw, r⟩ => ⟨w, a, Setoid.trans' _ (.rel _ _ hb) hw, r⟩⟩
        · exact ⟨hplate hik he he' hp hp', hplate hik.symm he' he hp' hp⟩
      | refl u => exact Iff.rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih ih' => exact ih.trans ih'
    obtain ⟨w, a, hzw, hw, ha⟩ := (key hyz).1
      ⟨y, j, Setoid.refl' _ y, hj, subset_iterate_growList _ _ (List.mem_singleton_self j)⟩
    exact hbundle ha hw hk (Setoid.symm' _ hzw)

/-- With a port in one component each joined component has one. -/
theorem exists_portGap_of_plateSetoid {y z : Place P.count} (hyz : P.plateSetoid D y z)
    (hy : gapPair y ∈ m.portGaps) : ∃ w, P.bundleSetoid z w ∧ gapPair w ∈ m.portGaps := by
  have key : ∀ {u v}, P.plateSetoid D u v →
      ((∃ w, P.bundleSetoid u w ∧ gapPair w ∈ m.portGaps) ↔
        ∃ w, P.bundleSetoid v w ∧ gapPair w ∈ m.portGaps) := fun huv => by
    induction huv with
    | rel u v huv =>
      rcases huv with hb | ⟨hp, hp', i, k, e, e', -, he, he', rfl, rfl⟩
      · exact ⟨fun ⟨w, hw, r⟩ => ⟨w, Setoid.trans' _ (.symm _ _ (.rel _ _ hb)) hw, r⟩,
          fun ⟨w, hw, r⟩ => ⟨w, Setoid.trans' _ (.rel _ _ hb) hw, r⟩⟩
      · have hport : ∀ {l d}, D.side l = some d →
            P.IsParallelGap (dartGap ((cutEquiv P).symm d)) →
            gapPair (dartGap ((cutEquiv P).symm d)) ∈ m.portGaps := fun hd hg =>
          List.mem_of_getElem? (h.portGaps_portAt_receiver hedge hR hd (by
            rwa [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]))
        exact iff_of_true ⟨_, Setoid.refl' _ _, hport he hp⟩ ⟨_, Setoid.refl' _ _, hport he' hp'⟩
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  exact (key hyz).1 ⟨y, Setoid.refl' _ y, hy⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressedBy
