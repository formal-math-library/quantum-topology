/-
The components of the parallelity bundle of a cut from orbit counting.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedCut
import Canon.Lemmas.NormalSurfaces.OrbitCount.Numbering

/-!
# The census of the parallelity bundle

The gaps of a compressed surface are numbered dart after dart.  Off a given list of the gaps that
are not parallel, the flips, the gluing and the strips are given by a short list of pairings of
intervals of these numbers, read from the table and the bundles of arcs.  The orbit reduction of
these pairings finds the components of the parallelity bundle, each with its total weight; the
gaps that are not parallel are left as single orbits of weight zero.

## Main definitions

* `CompressedPattern.gapStart`, `CompressedPattern.bundlePairings`: the system.
* `CompressedPattern.bundleJumps`: the jumps of a weight on gaps that changes at given places.
* `Pattern.IsExclusion`, `Pattern.gapNumber`, `Pattern.bundleClasses`.

## Main results

* `IsCompressedBy.expand_found_bundlePairings`: the orbits found are the bundle components.
* `IsCompressedBy.valueAt_bundleJumps`: the jumps give the weight at every gap.
-/

namespace NormalSurfaces.Knottedness

open OrbitCount Relation Finset

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The number of gaps on the darts before a dart. -/
def gapStart (d : ℕ) : ℕ :=
  ((List.range d).map fun e => m.countAt e + 1).sum

/-- The number of all gaps. -/
def gapTotal : ℕ :=
  m.gapStart m.table.length

/-- The places of listed gaps on one dart. -/
def placesOn (l : List (ℕ × ℕ)) (d : ℕ) : List ℕ :=
  (l.filter fun g => decide (g.1 = d)).map Prod.snd

/-- The pairings of the gaps of a dart with those of the flipped dart. -/
def flipPairings (excl : List (ℕ × ℕ)) (d : ℕ) : List Pairing :=
  reversedPairings (m.gapStart d) (m.gapStart (m.table.flipAt d)) (m.countAt d) 0 (m.countAt d + 1)
    (placesOn excl d)

/-- The pairings of the gaps of a glued dart with those of its partner, off the listed ones. -/
def gluePairings (excl : List (ℕ × ℕ)) (d : ℕ) : List Pairing :=
  if m.table.kindAt d = 0 then
    reversedPairings (m.gapStart d) (m.gapStart (m.table.glueAt d)) (m.countAt d) 0
      (m.countAt d + 1)
      (placesOn excl d ++ ((placesOn excl (m.table.glueAt d)).filter fun i =>
        decide (i ≤ m.countAt d)).map fun i => m.countAt d - i)
  else []

/-- The pairings of the gaps before the points of a bundle on a dart with those across. -/
def stripPairings (excl : List (ℕ × ℕ)) (d : ℕ) (b : ArcBundle) : List Pairing :=
  reversedPairings (m.gapStart d) (m.gapStart b.dart') (b.first + b.first' + b.width) b.first
    (min (b.first + b.width) (m.countAt d)) (placesOn excl d)

/-- All pairings of the parallelity bundle. -/
def bundlePairings (excl : List (ℕ × ℕ)) : List Pairing :=
  (List.range m.table.length).flatMap fun d => m.flipPairings excl d ++ m.gluePairings excl d ++
    (m.2.2.filter fun b => decide (b.dart = d)).flatMap (m.stripPairings excl d)

/-- The jumps of a weight on gaps that changes, on each dart, at most at the given places. -/
def bundleJumps {M : Type*} [AddCommGroup M] (cand : ℕ → List ℕ) (f : ℕ → ℕ → M) : List (ℕ × M) :=
  (List.range m.table.length).flatMap fun d =>
    changeJumps (m.gapStart d) (m.countAt d) (cand d) (f d)

/-- A place of a listed gap. -/
theorem mem_placesOn {l : List (ℕ × ℕ)} {d i : ℕ} : i ∈ placesOn l d ↔ (d, i) ∈ l := by
  simp [placesOn]

end CompressedPattern

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} (P : C.Pattern)

/-- The list holds exactly the gaps that are not parallel. -/
def IsExclusion (excl : List (ℕ × ℕ)) : Prop :=
  ∀ x : Place P.count, ((x.1 : ℕ), (x.2 : ℕ)) ∈ excl ↔ ¬ P.IsParallelGap x

/-- The numbers of the gaps, dart after dart. -/
def gapNumber : Place P.count ≃ Fin (∑ d, (P.count d + 1)) :=
  finSigmaFinEquiv

open scoped Classical in
/-- The sets of gaps of the components of the parallelity bundle. -/
noncomputable def bundleClasses : Finset (Finset (Place P.count)) :=
  (univ.filter P.IsParallelGap).image fun x => univ.filter fun y => P.bundleSetoid x y

variable {P} {m : CompressedPattern} {excl : List (ℕ × ℕ)}

/-- A gap is joined only to parallel ones, or to itself. -/
theorem bundleSetoid_eq_or {x y : Place P.count} (h : P.bundleSetoid x y) :
    x = y ∨ (P.IsParallelGap x ∧ P.IsParallelGap y) := by
  change EqvGen P.IsBundleStep x y at h
  induction h with
  | rel x y h => exact .inr ⟨h.1, h.2.1⟩
  | refl x => exact .inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm And.symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    · rcases ih₂ with rfl | h₂
      exacts [.inr h₁, .inr ⟨h₁.1, h₂.2⟩]

namespace IsCompressedBy

variable (h : P.IsCompressedBy m)
include h

/-- The table has one row for each dart. -/
theorem length_table_eq : m.table.length = C.size := by
  rw [h.table_eq, length_table]

/-- The gaps of a dart are numbered from its start on. -/
theorem gapNumber_eq (x : Place P.count) :
    (P.gapNumber x : ℕ) = m.gapStart x.1 + x.2 := by
  rw [CompressedPattern.gapStart, slotStart_eq_sum_range (fun d => P.count d + 1)
    (fun d => by rw [h.count_eq]) x.1]
  exact finSigmaFinEquiv_eq_slotStart _ x

/-- The number of all gaps. -/
theorem gapTotal_eq : m.gapTotal = ∑ d, (P.count d + 1) := by
  have e : ((List.range m.table.length).map fun e => m.countAt e + 1).sum =
      ∑ j ∈ range m.table.length, (m.countAt j + 1) := by
    simp [Finset.sum, Multiset.range]
  rw [CompressedPattern.gapTotal, CompressedPattern.gapStart, e, h.length_table_eq,
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun d _ => by rw [h.count_eq]

/-- The number of the flipped gap. -/
theorem gapNumber_flipGap (x : Place P.count) : (P.gapNumber (P.flipGap x) : ℕ) =
    m.gapStart (m.table.flipAt x.1) + (m.countAt x.1 - x.2) := by
  rw [h.gapNumber_eq, h.flipAt_eq, h.count_eq]
  rfl

/-- The glued gap read from the table. -/
theorem glueGap_eq (x : Place P.count) :
    ((P.glueGap x).1 : ℕ) = m.table.glueAt x.1 ∧
      ((P.glueGap x).2 : ℕ) = m.countAt x.1 - x.2 := by
  rw [h.glueAt_eq, h.count_eq]
  exact ⟨rfl, rfl⟩

/-- A gap of the bundle and its partner in it are outside both lists of excluded places. -/
theorem notMem_placesOn_glueGap (he : P.IsExclusion excl) {x : Place P.count}
    (hx : P.IsParallelGap x) (hy : P.IsParallelGap (P.glueGap x)) :
    (x.2 : ℕ) ∉ CompressedPattern.placesOn excl x.1 ++
      ((CompressedPattern.placesOn excl (m.table.glueAt x.1)).filter fun i =>
        decide (i ≤ m.countAt x.1)).map fun i => m.countAt x.1 - i := by
  simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq, not_or,
    CompressedPattern.mem_placesOn]
  refine ⟨fun hm => (he x).1 hm hx, ?_⟩
  rintro ⟨j, ⟨hj, hjc⟩, hjx⟩
  refine (he (P.glueGap x)).1 ?_ hy
  have hc := h.count_eq x.1
  have hlt := x.2.2
  have hval : ((P.glueGap x).2 : ℕ) = j := by
    rw [(h.glueGap_eq x).2]
    omega
  rwa [hval, (h.glueGap_eq x).1]

/-- **The pairings are the steps of the bundle.** -/
theorem exists_edge_bundlePairings_iff (he : P.IsExclusion excl) (u v : ℕ × Bool) :
    (∃ p ∈ m.bundlePairings excl, p.Edge u v) ↔ ∃ x y o, (P.IsBundleStep x y ∧ o = false) ∧
      u.1 = (P.gapNumber x : ℕ) ∧ v.1 = (P.gapNumber y : ℕ) ∧ v.2 = Bool.xor u.2 o := by
  simp only [CompressedPattern.bundlePairings, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_filter, decide_eq_true_eq, h.length_table_eq]
  constructor
  · rintro ⟨p, ⟨d, hd, hp⟩, hedge⟩
    rcases hp with (hp | hp) | ⟨b, ⟨hb, hbd⟩, hp⟩
    · obtain ⟨i, ⟨-, hi, hni⟩, hu, hv, hs⟩ := (exists_edge_reversedPairings_iff
        (le_refl _) _ u v).1 ⟨p, hp, hedge⟩
      have hc : m.countAt d = P.count ⟨d, hd⟩ := h.count_eq ⟨d, hd⟩
      let x : Place P.count := ⟨⟨d, hd⟩, ⟨i, by omega⟩⟩
      have hx : P.IsParallelGap x := by
        by_contra hx
        exact hni (CompressedPattern.mem_placesOn.2 ((he x).2 hx))
      refine ⟨x, P.flipGap x, false, ⟨⟨hx, hx.flipGap, .inl rfl⟩, rfl⟩, ?_, ?_, by simpa using hs⟩
      · rw [h.gapNumber_eq, hu]
      · rw [h.gapNumber_flipGap, hv]
    · rw [CompressedPattern.gluePairings] at hp
      split_ifs at hp with hk
      · obtain ⟨i, ⟨-, hi, hni⟩, hu, hv, hs⟩ := (exists_edge_reversedPairings_iff
          (le_refl _) _ u v).1 ⟨p, hp, hedge⟩
        have hc : m.countAt d = P.count ⟨d, hd⟩ := h.count_eq ⟨d, hd⟩
        let x : Place P.count := ⟨⟨d, hd⟩, ⟨i, by omega⟩⟩
        simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
          CompressedPattern.mem_placesOn, not_or, not_exists, not_and] at hni
        have hx : P.IsParallelGap x := by
          by_contra hx
          exact hni.1 ((he x).2 hx)
        have hkx : C.kind x.1 = .glued := (h.kindAt_eq_zero_iff x.1).1 hk
        have hy : P.IsParallelGap (P.glueGap x) := by
          by_contra hy
          have hmem := (he _).2 hy
          rw [(h.glueGap_eq x).1, (h.glueGap_eq x).2] at hmem
          exact hni.2 (m.countAt d - i) ⟨hmem, by omega⟩ (by omega)
        refine ⟨x, P.glueGap x, false, ⟨⟨hx, hy, .inr (.inr ⟨hkx, rfl⟩)⟩, rfl⟩, ?_, ?_,
          by simpa using hs⟩
        · rw [h.gapNumber_eq, hu]
        · rw [h.gapNumber_eq, hv, (h.glueGap_eq x).1, (h.glueGap_eq x).2]
      · simp at hp
    · obtain ⟨i, ⟨hi₀, hi, hni⟩, hu, hv, hs⟩ := (exists_edge_reversedPairings_iff
        (by omega) _ u v).1 ⟨p, hp, hedge⟩
      have hc : m.countAt d = P.count ⟨d, hd⟩ := h.count_eq ⟨d, hd⟩
      let q : Point P.count := ⟨⟨d, hd⟩, ⟨i, by omega⟩⟩
      have hx : P.IsParallelGap (P.gapBefore q) := by
        by_contra hx
        exact hni (CompressedPattern.mem_placesOn.2 ((he _).2 hx))
      obtain ⟨ha₁, ha₂⟩ := h.arc_eq b hb q (by
        simp only [ArcBundle.covers, Bool.and_eq_true, decide_eq_true_eq, q]
        omega)
      refine ⟨P.gapBefore q, P.stripMate (P.gapBefore q), false,
        ⟨⟨hx, hx.stripMate, .inr (.inl rfl)⟩, rfl⟩, ?_, ?_, by simpa using hs⟩
      · rw [h.gapNumber_eq, hu]
        rfl
      · rw [h.gapNumber_eq, hv, stripMate_eq rfl]
        simp only [Point.place, Fin.val_succ, ha₁, ha₂, q]
        omega
  · rintro ⟨x, y, o, ⟨⟨hx, hy, hstep⟩, rfl⟩, hu, hv, hs⟩
    rw [h.gapNumber_eq] at hu
    rw [Bool.xor_false] at hs
    have hni : (x.2 : ℕ) ∉ CompressedPattern.placesOn excl x.1 := fun hm =>
      (he x).1 (CompressedPattern.mem_placesOn.1 hm) hx
    have hc := h.count_eq x.1
    have hlt := x.2.2
    rcases hstep with rfl | rfl | ⟨hk, rfl⟩
    · obtain ⟨p, hp, hedge⟩ := (exists_edge_reversedPairings_iff
        (off := m.gapStart x.1) (off' := m.gapStart (m.table.flipAt x.1))
        (le_refl (m.countAt x.1 + 1)) _ u v).2 ⟨x.2, ⟨Nat.zero_le _, by omega, hni⟩, hu, by
          rw [hv, h.gapNumber_flipGap], hs⟩
      exact ⟨p, ⟨x.1, x.1.2, .inl (.inl hp)⟩, hedge⟩
    · obtain ⟨p₀, q, hp₀, hq, -, -⟩ := hx.isStrip
      obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq
      obtain ⟨b, hb, hcov⟩ := h.covered q
      obtain ⟨ha₁, ha₂⟩ := h.arc_eq b hb q hcov
      simp only [ArcBundle.covers, Bool.and_eq_true, decide_eq_true_eq] at hcov
      have hqlt := q.2.2
      have hcq : P.count q.1 = P.count x.1 := by rw [hq₁]
      rw [h.gapNumber_eq, stripMate_eq hq] at hv
      simp only [Point.place, Fin.val_succ, ha₁, ha₂] at hv
      obtain ⟨p, hp, hedge⟩ := (exists_edge_reversedPairings_iff
        (off := m.gapStart x.1) (off' := m.gapStart b.dart') (lo := b.first)
        (hi := min (b.first + b.width) (m.countAt x.1))
        (K := b.first + b.first' + b.width) (by omega) _ u v).2
          ⟨x.2, ⟨by omega, by omega, hni⟩, hu, by omega, hs⟩
      refine ⟨p, ⟨x.1, x.1.2, .inr ⟨b, ⟨hb, ?_⟩, hp⟩⟩, hedge⟩
      rw [hcov.1.1, hq₁]
    · have hni' := h.notMem_placesOn_glueGap he hx hy
      obtain ⟨p, hp, hedge⟩ := (exists_edge_reversedPairings_iff
        (off := m.gapStart x.1) (off' := m.gapStart (m.table.glueAt x.1))
        (le_refl (m.countAt x.1 + 1)) _ u v).2 ⟨x.2, ⟨Nat.zero_le _, by omega, hni'⟩, hu, by
          rw [hv, h.gapNumber_eq, (h.glueGap_eq x).1, (h.glueGap_eq x).2], hs⟩
      refine ⟨p, ⟨x.1, x.1.2, .inl (.inr ?_)⟩, hedge⟩
      rw [CompressedPattern.gluePairings, if_pos ((h.kindAt_eq_zero_iff _).2 hk)]
      exact hp

/-- The pairings stay within the numbers of gaps. -/
theorem bundlePairings_le (he : P.IsExclusion excl) :
    ∀ p ∈ m.bundlePairings excl, p.low + p.width ≤ m.gapTotal ∧
      p.high + p.width ≤ m.gapTotal := by
  intro p hp
  have hw : 0 < p.width := by
    simp only [CompressedPattern.bundlePairings, List.mem_flatMap, List.mem_append] at hp
    have key : ∀ {off off' K lo hi : ℕ} {pts : List ℕ},
        p ∈ reversedPairings off off' K lo hi pts → 0 < p.width := by
      intro off off' K lo hi pts hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      simpa using (List.mem_filter.1 hr).2
    obtain ⟨d, -, (hp | hp) | ⟨b, -, hp⟩⟩ := hp
    · exact key hp
    · rw [CompressedPattern.gluePairings] at hp
      split_ifs at hp
      · exact key hp
      · simp at hp
    · exact key hp
  refine Pairing.add_width_le_of_edge hw fun u v huv => ?_
  obtain ⟨x, y, o, -, hu, hv, -⟩ :=
    (h.exists_edge_bundlePairings_iff he u v).1 ⟨p, hp, huv⟩
  rw [hu, hv, h.gapTotal_eq]
  exact ⟨(P.gapNumber x).isLt, (P.gapNumber y).isLt⟩

open scoped Classical in
/-- **The orbits found are the components of the parallelity bundle** with their weights, and one
orbit of weight zero for each gap that is not parallel. -/
theorem expand_found_bundlePairings {M : Type*} [AddCommGroup M] (he : P.IsExclusion excl)
    {J : List (ℕ × M)} {w : Place P.count → M} (hJ : ∀ x, valueAt J (P.gapNumber x) = w x)
    (hw : ∀ x, ¬ P.IsParallelGap x → w x = 0) {k : ℕ}
    (hk : (State.step^[k] (State.start m.gapTotal (m.bundlePairings excl) J [])).bound = 0) :
    expand (State.step^[k] (State.start m.gapTotal (m.bundlePairings excl) J [])).found =
      P.bundleClasses.val.map (fun c => (∑ x ∈ c, w x, false)) +
        Multiset.replicate (univ.filter fun x => ¬ P.IsParallelGap x).card (0, false) := by
  rw [State.expand_found_eq_census (h.bundlePairings_le he) J
    (fun i _ => by simp [valueAt_nil]) hk]
  rw [h.gapTotal_eq]
  rw [census_of_numbering (R := fun x y o => P.IsBundleStep x y ∧ o = false) P.gapNumber
    (fun u v => by
      rw [← h.exists_edge_bundlePairings_iff he]
      simp [InitialGen, valueAt_nil]) hJ]
  have hclass : ∀ x, classOf (fun x y o => P.IsBundleStep x y ∧ o = false) x =
      univ.filter fun y => P.bundleSetoid x y := by
    intro x
    refine filter_congr fun y _ => ?_
    simp only [exists_eq_right]
    rfl
  have hpar : ∀ x, ¬ P.IsParallelGap x →
      (univ.filter fun y => P.bundleSetoid x y) = {x} := by
    intro x hx
    refine eq_singleton_iff_unique_mem.2 ⟨by simp, fun y hy => ?_⟩
    exact ((bundleSetoid_eq_or (mem_filter.1 hy).2).resolve_right fun h' => hx h'.1).symm
  have hodd : ∀ c : Finset (Place P.count), decide (∃ x ∈ c,
      EqvGen (LiftedRel fun x y o => P.IsBundleStep x y ∧ o = false) (x, false) (x, true)) =
        false := by
    intro c
    have key : ∀ u v, EqvGen (LiftedRel fun x y o => P.IsBundleStep x y ∧ o = false) u v →
        u.2 = v.2 := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨o, ⟨-, rfl⟩, hv⟩ := huv
        simpa using hv.symm
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact decide_eq_false fun ⟨x, _, hx⟩ => absurd (key _ _ hx) (by simp)
  simp only [hodd]
  have hsplit : univ.image (classOf fun x y o => P.IsBundleStep x y ∧ o = false) =
      (univ.filter P.IsParallelGap).image (fun x => univ.filter fun y => P.bundleSetoid x y) ∪
        (univ.filter fun x => ¬ P.IsParallelGap x).image
          fun x => univ.filter fun y => P.bundleSetoid x y := by
    rw [← image_union, filter_union_filter_not_eq, image_congr fun x _ => hclass x]
  rw [hsplit, ← disjUnion_eq_union, disjUnion_val, Multiset.map_add]
  · congr 1
    rw [image_congr fun x hx => hpar x (mem_filter.1 hx).2,
      image_val_of_injOn fun a _ b _ hab => singleton_injective hab, Multiset.map_map]
    refine Multiset.eq_replicate.2 ⟨Multiset.card_map _ _, fun b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
    simp [hw x (mem_filter.1 hx).2]
  · rw [disjoint_left]
    simp only [mem_image, mem_filter]
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩ ⟨y, ⟨-, hy⟩, e⟩
    rw [hpar y hy] at e
    have hyx : x ∈ ({y} : Finset (Place P.count)) := by
      rw [e]
      simp
    exact hy (mem_singleton.1 hyx ▸ hx)

/-- **The jumps give the weight at every gap.** -/
theorem valueAt_bundleJumps {M : Type*} [AddCommGroup M] (cand : ℕ → List ℕ) (f : ℕ → ℕ → M)
    (hf : ∀ (d : Fin C.size) i, 0 < i → i ≤ P.count d → i ∉ cand d → f d i = f d (i - 1))
    (x : Place P.count) :
    valueAt (m.bundleJumps cand f) (P.gapNumber x) = f x.1 x.2 := by
  have key : ∀ k ≤ C.size, valueAt ((List.range k).flatMap fun d =>
      changeJumps (m.gapStart d) (m.countAt d) (cand d) (f d)) (P.gapNumber x) =
        if (x.1 : ℕ) < k then f x.1 x.2 else 0 := by
    intro k hk
    induction k with
    | zero => simp [valueAt_nil]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, valueAt_append,
        ih (by omega), valueAt_changeJumps _ _ _ _ (fun i h₁ h₂ h₃ =>
          hf ⟨k, by omega⟩ i h₁ (h.count_eq ⟨k, by omega⟩ ▸ h₂) h₃), h.gapNumber_eq]
      have hlt := x.2.2
      rcases eq_or_ne (x.1 : ℕ) k with e | e
      · subst e
        rw [h.count_eq, if_neg (lt_irrefl _), zero_add, if_pos ⟨by omega, by omega⟩,
          if_pos (Nat.lt_succ_self _), Nat.add_sub_cancel_left]
      · rw [if_neg (c := m.gapStart k ≤ _ ∧ _)]
        · rw [add_zero]
          by_cases hx : (x.1 : ℕ) < k
          · rw [if_pos hx, if_pos (Nat.lt_succ_of_lt hx)]
          · rw [if_neg hx, if_neg (by omega)]
        · rintro ⟨h₁, h₂⟩
          have hs : slotStart (fun d => P.count d + 1) ⟨k, by omega⟩ = m.gapStart k :=
            (slotStart_eq_sum_range _ (fun d => by rw [h.count_eq]) ⟨k, by omega⟩).symm
          have hn : (finSigmaFinEquiv x : ℕ) = m.gapStart x.1 + x.2 := h.gapNumber_eq x
          exact e (congrArg Fin.val (eq_of_slotStart_le (fun d => P.count d + 1) (a := x)
            (i := ⟨k, by omega⟩) (by omega) (by
              have := h.count_eq ⟨k, by omega⟩
              dsimp only at this ⊢
              omega)))
  rw [CompressedPattern.bundleJumps, h.length_table_eq, key C.size le_rfl, if_pos x.1.2]

end IsCompressedBy

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
