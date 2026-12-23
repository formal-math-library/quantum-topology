/-
The gaps that are not parallel, listed from a compressed surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleEuler
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedProgram

/-!
# The gaps outside the parallelity bundle

Inside a bundle of arcs every gap is a strip, so a gap that is none is the first of a bundle or at
an end of a dart.  From these few gaps flips and strips reach exactly the gaps that are not
parallel, and as a cell meets a dart in one gap only, each reaches at most as many as there are
darts.  So all gaps outside the parallelity bundle make a short list, computed in polynomial time.

## Main definitions

* `CompressedPattern.bundleSeeds`, `CompressedPattern.stripSteps`.
* `CompressedPattern.bundleExclusion`: the list of the gaps that are not parallel.

## Main results

* `IsCompressedBy.isExclusion_bundleExclusion`: the list of excluded gaps is right.
* `CompressedPattern.polyTime_bundleExclusion`.
-/

namespace NormalSurfaces.Knottedness

open Relation Finset Complexity Complexity.PCode

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The gaps at the ends of the darts and at the starts of bundles that are no strips. -/
def bundleSeeds : List (ℕ × ℕ) :=
  (List.range m.table.length).flatMap fun d =>
    ((0 :: m.countAt d :: (m.2.2.filter fun b => decide (b.dart = d)).map ArcBundle.first).filter
      fun i => decide (i ≤ m.countAt d) && !m.isStripCode d i).map fun i => (d, i)

/-- The gap flipped and, from a strip, the gap across it. -/
def stripSteps (g : ℕ × ℕ) : List (ℕ × ℕ) :=
  m.flipPlace g ::
    if m.isStripCode g.1 g.2 then [((m.arcAt g.1 g.2).1, (m.arcAt g.1 g.2).2 + 1)] else []

/-- The gaps that are not parallel, as many as one gap a dart in the cell of each seed. -/
def bundleExclusion : List (ℕ × ℕ) :=
  closeList m.stripSteps (m.bundleSeeds.length * m.table.length) m.bundleSeeds

/-- The steps write no large numbers. -/
theorem isReached_stripSteps_le {S : List (ℕ × ℕ)} {g : ℕ × ℕ} {B : ℕ}
    (hB : m.writtenBound ≤ B) (hS : ∀ s ∈ S, s.1 + s.2 ≤ B) (h : IsReached m.stripSteps S g) :
    g.1 ≤ B ∧ g.2 ≤ B + 1 := by
  obtain ⟨s, hs, hr⟩ := h
  induction hr with
  | refl =>
    have := hS s hs
    omega
  | @tail a b _ hb ih =>
    simp only [stripSteps, List.mem_cons] at hb
    rcases hb with rfl | hb
    · have := m.cutSuccs_le (a := ((0 : Fin 3), a)) (b := m.flipCode (0, a)) hB ih.1 ih.2
        (fun h => absurd rfl h) (by simp [cutSuccs])
      exact ⟨this.1, this.2.1⟩
    · by_cases hstrip : m.isStripCode a.1 a.2 = true
      · rw [if_pos hstrip, List.mem_singleton] at hb
        subst hb
        have hc := (m.cutSuccs_le (a := ((0 : Fin 3), a.1, 0)) (b := m.flipCode (0, a.1, 0)) hB
          ih.1 (Nat.zero_le _) (fun h => absurd rfl h) (by simp [cutSuccs])).2.1
        simp only [flipCode, ↓reduceIte, Nat.sub_zero] at hc
        have hlt : a.2 < m.countAt a.1 := by
          simp only [isStripCode, Bool.and_eq_true, decide_eq_true_eq] at hstrip
          exact hstrip.1.1.2
        have := m.cutSuccs_le (a := ((2 : Fin 3), a)) (b := m.rotCode (2, a)) hB ih.1 ih.2
          (fun _ => by dsimp only; omega) (by simp [cutSuccs])
        simp only [rotCode, flipCode, nextCode] at this
        exact ⟨this.1, this.2.1⟩
      · rw [if_neg hstrip] at hb
        simp at hb

end CompressedPattern

namespace PatternedComplex.Pattern.IsCompressedBy

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
include h

/-- The steps on codes are the flips and the crossings of strips. -/
theorem mem_stripSteps_gapPair_iff (x : Place P.count) (g : ℕ × ℕ) :
    g ∈ m.stripSteps (gapPair x) ↔ ∃ y, gapPair y = g ∧
      (y = P.flipGap x ∨ (P.IsStrip x ∧ y = P.stripMate x)) := by
  have hflip : m.flipPlace (gapPair x) = gapPair (P.flipGap x) := by
    simp only [gapPair, CompressedPattern.flipPlace, h.flipAt_eq, h.count_eq]
    rfl
  have hmate : P.IsStrip x → ((m.arcAt x.1 x.2).1, (m.arcAt x.1 x.2).2 + 1) =
      gapPair (P.stripMate x) := by
    rintro ⟨p, q, -, hq, -, -⟩
    obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq
    have ha : m.arcAt x.1 x.2 = (((P.arc q).1 : ℕ), ((P.arc q).2 : ℕ)) := by
      rw [← hq₂, ← show (q.1 : ℕ) = x.1 from congrArg Fin.val hq₁]
      exact h.arcAt_eq q
    rw [stripMate_eq hq]
    simp [gapPair, ha, Point.place]
  simp only [CompressedPattern.stripSteps, List.mem_cons, hflip]
  simp only [gapPair] at hmate ⊢
  by_cases hs : P.IsStrip x
  · simp only [(h.isStripCode_iff x).2 hs, ↓reduceIte, List.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨_, rfl, .inl rfl⟩, ⟨_, (hmate hs).symm, .inr ⟨hs, rfl⟩⟩]
    · rintro ⟨y, rfl, rfl | ⟨-, rfl⟩⟩
      exacts [.inl rfl, .inr (hmate hs).symm]
  · simp only [mt (h.isStripCode_iff x).1 hs, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro (rfl | hg)
      · exact ⟨_, rfl, .inl rfl⟩
      · simp at hg
    · rintro ⟨y, rfl, rfl | ⟨hs', -⟩⟩
      exacts [.inl rfl, absurd hs' hs]

/-- A seed is a gap that is no strip. -/
theorem exists_of_mem_bundleSeeds {g : ℕ × ℕ} (hg : g ∈ m.bundleSeeds) :
    ∃ x, gapPair x = g ∧ ¬ P.IsStrip x := by
  simp only [CompressedPattern.bundleSeeds, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', h.length_table_eq]
    at hg
  obtain ⟨d, hd, i, ⟨-, hi, hs⟩, rfl⟩ := hg
  have hc : m.countAt d = P.count ⟨d, hd⟩ := h.count_eq ⟨d, hd⟩
  refine ⟨⟨⟨d, hd⟩, ⟨i, by omega⟩⟩, rfl, fun hx => ?_⟩
  rw [(h.isStripCode_iff _).2 hx] at hs
  exact absurd hs (by simp)

/-- A gap that is no strip is a seed. -/
theorem mem_bundleSeeds_of_not_isStrip {x : Place P.count} (hx : ¬ P.IsStrip x) :
    gapPair x ∈ m.bundleSeeds := by
  simp only [CompressedPattern.bundleSeeds, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', h.length_table_eq]
  have hx2 := x.2.2
  refine ⟨x.1, x.1.2, x.2, ⟨?_, by rw [h.count_eq]; omega,
    Bool.eq_false_iff.2 (mt (h.isStripCode_iff x).1 hx)⟩, rfl⟩
  rw [List.mem_cons, List.mem_cons, h.count_eq]
  by_cases h0 : (x.2 : ℕ) = 0
  · exact .inl h0
  by_cases hcount : (x.2 : ℕ) = P.count x.1
  · exact .inr (.inl hcount)
  refine .inr (.inr ?_)
  let p : Point P.count := ⟨x.1, ⟨x.2 - 1, by omega⟩⟩
  let q : Point P.count := ⟨x.1, ⟨x.2, by omega⟩⟩
  obtain ⟨b, hb, hcov⟩ := h.covered q
  obtain ⟨ha₁, ha₂⟩ := h.arc_eq b hb q hcov
  simp only [ArcBundle.covers, Bool.and_eq_true, decide_eq_true_eq] at hcov
  refine List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, decide_eq_true hcov.1.1⟩, ?_⟩
  by_contra hne
  have hlt : b.first < x.2 := by
    have := hcov.1.2
    dsimp only [q] at this
    omega
  obtain ⟨hp₁, hp₂⟩ := h.arc_eq b hb p (by
    simp only [ArcBundle.covers, Bool.and_eq_true, decide_eq_true_eq, p]
    obtain ⟨⟨hd, -⟩, hw⟩ := hcov
    dsimp only [q] at hd hw
    exact ⟨⟨hd, by omega⟩, by omega⟩)
  refine hx ⟨p, q, Place.ext_val rfl ?_, P.gapBefore_eq_iff.2 ⟨rfl, rfl⟩,
    Fin.ext (ha₁.trans hp₁.symm), ?_⟩
  · simp only [p, Point.place, Fin.val_succ]
    omega
  · rw [ha₂, hp₂]
    have := hcov.2
    dsimp only [p, q] at this ⊢
    omega

/-- What the steps reach from the seeds are the gaps that are not parallel. -/
theorem isReached_bundleSeeds_iff (g : ℕ × ℕ) :
    IsReached m.stripSteps m.bundleSeeds g ↔ ∃ x, gapPair x = g ∧ ¬ P.IsParallelGap x := by
  constructor
  · rintro ⟨s, hs, hr⟩
    induction hr with
    | refl =>
      obtain ⟨x, rfl, hx⟩ := h.exists_of_mem_bundleSeeds hs
      exact ⟨x, rfl, fun hp => hx hp.isStrip⟩
    | tail _ hb ih =>
      obtain ⟨x, rfl, hx⟩ := ih
      obtain ⟨y, rfl, hy⟩ := (h.mem_stripSteps_gapPair_iff x _).1 hb
      exact ⟨y, rfl, fun hp => hx (hp.of_chain
        (P.gapChainSetoid.symm' (EqvGen.rel _ _ hy)))⟩
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨y, hxy, hy⟩ : ∃ y, P.gapChainSetoid x y ∧ ¬ P.IsStrip y := by
      simpa [IsParallelGap] using hx
    let Q : Place P.count → Prop := fun z => IsReached m.stripSteps m.bundleSeeds (gapPair z)
    have step : ∀ z w, (w = P.flipGap z ∨ (P.IsStrip z ∧ w = P.stripMate z)) → Q z → Q w :=
      fun z w hzw ⟨s, hs, hr⟩ =>
        ⟨s, hs, hr.tail ((h.mem_stripSteps_gapPair_iff z _).2 ⟨w, rfl, hzw⟩)⟩
    have key : ∀ z w, P.gapChainSetoid z w → (Q z ↔ Q w) := by
      intro z w hzw
      induction hzw with
      | rel z w hzw =>
        refine ⟨step z w hzw, step w z ?_⟩
        rcases hzw with rfl | ⟨hz, rfl⟩
        exacts [.inl (P.flipGap_flipGap z).symm, .inr ⟨hz.stripMate.1, hz.stripMate.2.symm⟩]
      | refl z => exact Iff.rfl
      | symm z w _ ih => exact ih.symm
      | trans z w v _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key x y hxy).2 ⟨_, h.mem_bundleSeeds_of_not_isStrip hy, .refl⟩

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

/-- Few gaps are reached from the seeds. -/
theorem length_le_of_isReached {L : List (ℕ × ℕ)} (hL : L.Nodup)
    (hr : ∀ g ∈ L, IsReached m.stripSteps m.bundleSeeds g) :
    L.length ≤ m.bundleSeeds.length * m.table.length := by
  classical
  let cell : ℕ × ℕ → Finset (ℕ × ℕ) := fun s =>
    ((univ : Finset (Place P.count)).filter fun z =>
      ∃ y, gapPair y = s ∧ P.gapChainSetoid y z).image gapPair
  have hcell : ∀ s, (cell s).card ≤ m.table.length := by
    intro s
    rw [h.length_table_eq]
    refine card_image_le.trans (le_of_le_of_eq (card_le_card_of_injOn (t := univ) Sigma.fst
      (fun _ _ => mem_coe.2 (mem_univ _)) fun z hz w hw e => ?_) (by simp))
    obtain ⟨y, rfl, hyz⟩ := (mem_filter.1 (mem_coe.1 hz)).2
    obtain ⟨y', hy', hyw⟩ := (mem_filter.1 (mem_coe.1 hw)).2
    obtain rfl : y' = y := Place.ext_val (Fin.ext (congrArg Prod.fst hy')) (congrArg Prod.snd hy')
    exact eq_of_gapChainSetoid hedge
      (P.gapChainSetoid.trans' (P.gapChainSetoid.symm' hyz) hyw) e
  have hsub : L.toFinset ⊆ m.bundleSeeds.toFinset.biUnion cell := by
    intro g hg
    obtain ⟨x, rfl, hx⟩ := (h.isReached_bundleSeeds_iff g).1 (hr g (List.mem_toFinset.1 hg))
    obtain ⟨y, hxy, hy⟩ : ∃ y, P.gapChainSetoid x y ∧ ¬ P.IsStrip y := by
      simpa [IsParallelGap] using hx
    exact mem_biUnion.2 ⟨gapPair y, List.mem_toFinset.2 (h.mem_bundleSeeds_of_not_isStrip hy),
      mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, y, rfl, P.gapChainSetoid.symm' hxy⟩, rfl⟩⟩
  rw [← List.toFinset_card_of_nodup hL]
  exact ((card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun s _ => hcell s)).trans
    (Nat.mul_le_mul_right _ m.bundleSeeds.toFinset_card_le)

/-- **The computed list is an exclusion**: it holds exactly the gaps that are not parallel. -/
theorem isExclusion_bundleExclusion : P.IsExclusion m.bundleExclusion := by
  intro x
  show gapPair x ∈ m.bundleExclusion ↔ _
  rw [CompressedPattern.bundleExclusion,
    mem_closeList_iff (isClosedUnder_closeList fun L hL hr => h.length_le_of_isReached hedge hL hr),
    h.isReached_bundleSeeds_iff]
  refine ⟨?_, fun hx => ⟨x, rfl, hx⟩⟩
  rintro ⟨y, hy, hp⟩
  obtain rfl : y = x := Place.ext_val (Fin.ext (congrArg Prod.fst hy)) (congrArg Prod.snd hy)
  exact hp

end PatternedComplex.Pattern.IsCompressedBy

namespace CompressedPattern

variable {γ : Type} [PCode γ] {m : γ → CompressedPattern}

/-- The seeds are found in polynomial time. -/
theorem polyTime_bundleSeeds (hm : PolyTime m) : PolyTime fun c => (m c).bundleSeeds := by
  have hm₁ : PolyTime fun q : γ × ℕ => m q.1 := hm.comp PolyTime.fst'
  have hm₂ : PolyTime fun q : (γ × ℕ) × ℕ => m q.1.1 := hm₁.comp PolyTime.fst'
  have hd : PolyTime fun q : γ × ℕ => q.2 := PolyTime.snd'
  have hd₂ : PolyTime fun q : (γ × ℕ) × ℕ => q.1.2 := hd.comp PolyTime.fst'
  have hfirst : PolyTime fun q : γ × ℕ =>
      ((m q.1).2.2.filter fun b => decide (b.dart = q.2)).map ArcBundle.first :=
    PolyTime.map (g := fun (_ : γ × ℕ) (b : ArcBundle) => b.first) PolyTime.snd'.snd.fst
      (PolyTime.filter (p := fun (q : γ × ℕ) (b : ArcBundle) => decide (b.dart = q.2))
        (PolyTime.natEq PolyTime.snd'.fst (hd.comp PolyTime.fst')) hm₁.snd.snd)
  have hlist : PolyTime fun q : γ × ℕ => 0 :: (m q.1).countAt q.2 ::
      ((m q.1).2.2.filter fun b => decide (b.dart = q.2)).map ArcBundle.first :=
    (polyTime_const 0).cons ((polyTime_countAt hm₁ hd).cons hfirst)
  have hfilter : PolyTime fun q : γ × ℕ => (0 :: (m q.1).countAt q.2 ::
      ((m q.1).2.2.filter fun b => decide (b.dart = q.2)).map ArcBundle.first).filter
        fun i => decide (i ≤ (m q.1).countAt q.2) && !(m q.1).isStripCode q.2 i :=
    PolyTime.filter (p := fun (q : γ × ℕ) i =>
      decide (i ≤ (m q.1).countAt q.2) && !(m q.1).isStripCode q.2 i)
      ((PolyTime.natLE PolyTime.snd' (polyTime_countAt hm₂ hd₂)).band
        (polyTime_isStripCode hm₂ hd₂ PolyTime.snd').bnot) hlist
  exact PolyTime.flatMap (g := fun (c : γ) (d : ℕ) => ((0 :: (m c).countAt d ::
      ((m c).2.2.filter fun b => decide (b.dart = d)).map ArcBundle.first).filter
        fun i => decide (i ≤ (m c).countAt d) && !(m c).isStripCode d i).map fun i => (d, i))
    (PolyTime.map (g := fun (q : γ × ℕ) i => (q.2, i)) (hd₂.prodMk PolyTime.snd') hfilter)
    (PolyTime.listRange (polyTime_table hm).length)

/-- **The gaps outside the bundle are listed in polynomial time.** -/
theorem polyTime_bundleExclusion (hm : PolyTime m) :
    PolyTime fun c => (m c).bundleExclusion := by
  let B : γ → ℕ := fun c =>
    (m c).writtenBound + ((m c).bundleSeeds.map fun s => s.1 + s.2).sum + 1
  have hS := polyTime_bundleSeeds hm
  have hB : PolyTime B :=
    ((((polyTime_listSum (PolyTime.map (g := fun (_ : γ) (r : ℕ × ℕ × Fin 3 × ℕ × Bool) =>
        r.1 + r.2.1 + r.2.2.2.1)
        ((PolyTime.snd'.fst.add PolyTime.snd'.snd.fst).add PolyTime.snd'.snd.snd.snd.fst)
        (polyTime_table hm))).add (polyTime_listSum hm.snd.fst)).add
      (polyTime_listSum (PolyTime.map (g := fun (_ : γ) (b : ArcBundle) =>
        b.dart' + b.first' + b.width)
        ((PolyTime.snd'.snd.snd.fst.add PolyTime.snd'.snd.snd.snd.fst).add
          PolyTime.snd'.snd.snd.snd.snd) hm.snd.snd))).add
      (polyTime_listSum (PolyTime.map (g := fun (_ : γ) (s : ℕ × ℕ) => s.1 + s.2)
        (PolyTime.snd'.fst.add PolyTime.snd'.snd) hS))).add (polyTime_const 1)
  obtain ⟨qB, hqB⟩ := hB.size_le
  have hm₁ : PolyTime fun p : γ × (ℕ × ℕ) => m p.1 := hm.comp PolyTime.fst'
  have harc := polyTime_arcAt hm₁ PolyTime.snd'.fst PolyTime.snd'.snd
  have hsteps : PolyTime fun p : γ × (ℕ × ℕ) => (m p.1).stripSteps p.2 :=
    ((DartTable.polyTime_flipAt (polyTime_table hm₁) PolyTime.snd'.fst).prodMk
      ((polyTime_countAt hm₁ PolyTime.snd'.fst).natSub PolyTime.snd'.snd)).cons
      (PolyTime.ite ((polyTime_isStripCode hm₁ PolyTime.snd'.fst PolyTime.snd'.snd).congr
          fun _ => by simp)
        ((harc.fst.prodMk (harc.snd.add (polyTime_const 1))).cons (polyTime_const []))
        (polyTime_const []))
  have hbound : PolyTime fun c =>
      List.replicate ((m c).bundleSeeds.length * (m c).table.length) () :=
    (PolyTime.flatMap (g := fun c (_ : ℕ × ℕ) => (m c).table.map fun _ => ())
      (PolyTime.map (g := fun (_ : γ × (ℕ × ℕ)) (_ : ℕ × ℕ × Fin 3 × ℕ × Bool) => ())
        (polyTime_const ()) (polyTime_table hm₁)) hS).congr fun c => List.eq_replicate_iff.2
          ⟨by simp [List.length_flatMap], fun _ _ => rfl⟩
  refine polyTime_closeList polyTime_placeEq hsteps hbound hS (2 * qB) fun c g hg => ?_
  obtain ⟨h₁, h₂⟩ := (m c).isReached_stripSteps_le
    (B := (m c).writtenBound + ((m c).bundleSeeds.map fun s => s.1 + s.2).sum)
    (Nat.le_add_right _ _)
    (fun s hs => (List.single_le_sum (fun _ _ => Nat.zero_le _) (s.1 + s.2)
      (List.mem_map_of_mem (f := fun s : ℕ × ℕ => s.1 + s.2) hs)).trans (Nat.le_add_left _ _)) hg
  have hsize : ∀ a ≤ B c, size a ≤ qB.eval (size c) := fun a ha =>
    ((size_nat a).le.trans ((Nat.size_le_size ha).trans (size_nat _).ge)).trans (hqB c)
  have e₁ := hsize g.1 (h₁.trans (Nat.le_succ _))
  have e₂ := hsize g.2 h₂
  simp only [size_prod, Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

end CompressedPattern

end NormalSurfaces.Knottedness
