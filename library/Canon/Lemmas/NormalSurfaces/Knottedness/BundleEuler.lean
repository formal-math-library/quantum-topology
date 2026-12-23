/-
The Euler weight of the parallelity bundle on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleBase

/-!
# The Euler weight of the parallelity bundle on codes

The weight of a gap whose total on a component of the bundle is the Euler characteristic of its
base is read from codes. It changes only next to gaps whose segment meets one that is not
parallel.

## Main definitions

* `CompressedPattern.chiCode`, `CompressedPattern.markedCode`, `CompressedPattern.changePlaces`.

## Main results

* `IsCompressedBy.chiCode_eq`, `IsCompressedBy.chiCode_eq_pred`: the weight on codes, and where it
  changes; `IsCompressedBy.markedCode_eq`, `IsCompressedBy.markedCode_eq_pred`: the same for the
  number of marked darts of lakes.
-/

namespace NormalSurfaces.Knottedness

open Function Relation Finset StateCircles

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The gap flipped, on codes. -/
def flipPlace (g : ℕ × ℕ) : ℕ × ℕ :=
  (m.table.flipAt g.1, m.countAt g.1 - g.2)

/-- The glued gap, as long as neither is listed, on codes. -/
def glueInCode (excl : List (ℕ × ℕ)) (g : ℕ × ℕ) : ℕ × ℕ :=
  if m.table.kindAt g.1 = 0 ∧ g ∉ excl ∧
      (m.table.glueAt g.1, m.countAt g.1 - g.2) ∉ excl then
    (m.table.glueAt g.1, m.countAt g.1 - g.2)
  else g

/-- The gap across the strip of a gap that is not listed, on codes. -/
def mateInCode (excl : List (ℕ × ℕ)) (g : ℕ × ℕ) : ℕ × ℕ :=
  if g ∉ excl then ((m.arcAt g.1 g.2).1, (m.arcAt g.1 g.2).2 + 1) else g

/-- Whether the dart of a gap is least along its walk, as an integer. -/
def leastCode (a b : ℕ × ℕ → ℕ × ℕ) (g : ℕ × ℕ) : ℤ :=
  if (walkList a b m.table.length g).all (fun e => decide (g.1 ≤ e.1)) then 1 else 0

/-- The Euler weight of a gap, on codes. -/
def chiCode (excl : List (ℕ × ℕ)) (d i : ℕ) : ℤ :=
  if (d, i) ∈ excl then 0
  else m.leastCode m.flipPlace (m.glueInCode excl) (d, i) -
    m.leastCode (m.mateInCode excl) (m.glueInCode excl) (d, i) +
    m.leastCode m.flipPlace (m.mateInCode excl) (d, i)

/-- One on gaps of marked darts of lakes that are not listed, on codes. -/
def markedCode (excl : List (ℕ × ℕ)) (d i : ℕ) : ℤ :=
  if (d, i) ∉ excl ∧ m.table.kindAt d = 1 ∧ m.table.markAt d then 1 else 0

/-- The places of a dart whose segment may meet a listed gap, and their successors. -/
def changePlaces (excl : List (ℕ × ℕ)) (d : ℕ) : List ℕ :=
  excl.flatMap fun g => [g.2, g.2 + 1, m.countAt d - g.2, m.countAt d - g.2 + 1]

end CompressedPattern

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern}

/-- A gap as a pair of numbers. -/
def gapPair (x : Place P.count) : ℕ × ℕ :=
  (x.1, x.2)

/-- All gaps of the segment are parallel. -/
def HasParallelSegment (P : C.Pattern) (x : Place P.count) : Prop :=
  ∀ z, circleSetoid P.flipGap P.glueFull x z → P.IsParallelGap z

/-- Two gaps on one dart with a point between them. -/
def AreNeighbours (x y : Place P.count) : Prop :=
  x.1 = y.1 ∧ ((x.2 : ℕ) = y.2 + 1 ∨ (y.2 : ℕ) = x.2 + 1)

/-- Flipped neighbours are neighbours. -/
theorem AreNeighbours.flipGap {x y : Place P.count} (h : AreNeighbours x y) :
    AreNeighbours (P.flipGap x) (P.flipGap y) := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨by simp [h₁], ?_⟩
  have := x.2.2
  have := y.2.2
  have : P.count x.1 = P.count y.1 := by rw [h₁]
  simp only [Pattern.flipGap, reverseGap]
  omega

/-- Glued neighbours are neighbours. -/
theorem AreNeighbours.glueGap {x y : Place P.count} (h : AreNeighbours x y) :
    AreNeighbours (P.glueGap x) (P.glueGap y) := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨by simp [h₁], ?_⟩
  have := x.2.2
  have := y.2.2
  have : P.count x.1 = P.count y.1 := by rw [h₁]
  simp only [Pattern.glueGap, reverseGap]
  omega

/-- Neighbours seen from the glued region are neighbours. -/
theorem AreNeighbours.glueFull {x y : Place P.count} (h : AreNeighbours x y) :
    AreNeighbours (P.glueFull x) (P.glueFull y) := by
  by_cases hk : C.kind x.1 = .glued
  · rw [Pattern.glueFull, if_pos hk, Pattern.glueFull, if_pos (h.1 ▸ hk)]
    exact h.glueGap
  · rw [Pattern.glueFull, if_neg hk, Pattern.glueFull, if_neg (h.1 ▸ hk)]
    exact h

/-- On a parallel segment the gluing within the bundle is the gluing. -/
theorem HasParallelSegment.glueIn_eq {x : Place P.count} (h : P.HasParallelSegment x) :
    P.glueIn x = P.glueFull x := by
  have h₁ := h x ((circleSetoid _ _).refl' x)
  have h₂ := h _ (circleSetoid_right _ _ x)
  by_cases hk : C.kind x.1 = .glued
  · rw [Pattern.glueFull, if_pos hk] at h₂
    rw [glueIn, if_pos ⟨h₁, hk, h₂⟩, Pattern.glueFull, if_pos hk]
  · rw [glueIn, if_neg fun hc => hk hc.2.1, Pattern.glueFull, if_neg hk]

/-- Neighbouring strips lead to neighbours. -/
theorem AreNeighbours.stripMate {x y : Place P.count} (h : AreNeighbours x y) (hx : P.IsStrip x)
    (hy : P.IsStrip y) : AreNeighbours (P.stripMate x) (P.stripMate y) := by
  suffices key : ∀ x y : Place P.count, x.1 = y.1 → (x.2 : ℕ) = y.2 + 1 → P.IsStrip x →
      P.IsStrip y → (P.stripMate y).1 = (P.stripMate x).1 ∧
        ((P.stripMate y).2 : ℕ) = (P.stripMate x).2 + 1 by
    obtain ⟨h₁, h₂ | h₂⟩ := h
    · exact ⟨(key x y h₁ h₂ hx hy).1.symm, .inr (key x y h₁ h₂ hx hy).2⟩
    · exact ⟨(key y x h₁.symm h₂ hy hx).1, .inl (key y x h₁.symm h₂ hy hx).2⟩
  intro x y h₁ h₂ hx hy
  obtain ⟨p, q, hp, hq, hd, hn⟩ := hx
  obtain ⟨p', q', hp', hq', -, -⟩ := hy
  have hpq : q' = p := Point.ext_val
    (((P.gapBefore_eq_iff.1 hq').1.trans h₁.symm).trans (congrArg Sigma.fst hp).symm) (by
      have := congrArg (fun w : Place P.count => (w.2 : ℕ)) hp
      have := (P.gapBefore_eq_iff.1 hq').2
      simp only [Point.place, Fin.val_succ] at *
      omega)
  subst hpq
  rw [stripMate_eq hq, stripMate_eq hq']
  exact ⟨hd.symm, by simp only [Point.place, Fin.val_succ]; omega⟩

namespace IsCompressedBy

variable {m : CompressedPattern} (h : P.IsCompressedBy m) {excl : List (ℕ × ℕ)}
  (he : P.IsExclusion excl)
include h he

/-- The codes of the steps. -/
theorem gapPair_steps : (∀ x, gapPair (P.flipGap x) = m.flipPlace (gapPair x)) ∧
    (∀ x, gapPair (P.glueIn x) = m.glueInCode excl (gapPair x)) ∧
      ∀ x, gapPair (P.mateIn x) = m.mateInCode excl (gapPair x) := by
  have hmem : ∀ x, gapPair x ∈ excl ↔ ¬ P.IsParallelGap x := he
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [gapPair, CompressedPattern.flipPlace, h.flipAt_eq, h.count_eq]
    rfl
  · have hg : gapPair (P.glueGap x) = (m.table.glueAt x.1, m.countAt x.1 - x.2) := by
      simp only [gapPair, h.glueAt_eq, h.count_eq]
      rfl
    simp only [CompressedPattern.glueInCode]
    by_cases hc : P.IsParallelGap x ∧ C.kind x.1 = .glued ∧ P.IsParallelGap (P.glueGap x)
    · rw [glueIn, if_pos hc, if_pos, hg]
      · rfl
      · refine ⟨(h.kindAt_eq_zero_iff _).2 hc.2.1, fun e => (hmem x).1 e hc.1, ?_⟩
        show (m.table.glueAt x.1, m.countAt x.1 - x.2) ∉ excl
        rw [← hg]
        exact fun e => (hmem _).1 e hc.2.2
    · rw [glueIn, if_neg hc, if_neg]
      rintro ⟨h₁, h₂, h₃⟩
      change (m.table.glueAt x.1, m.countAt x.1 - x.2) ∉ excl at h₃
      rw [← hg] at h₃
      exact hc ⟨not_not.1 fun e => h₂ ((hmem x).2 e), (h.kindAt_eq_zero_iff _).1 h₁,
        not_not.1 fun e => h₃ ((hmem _).2 e)⟩
  · simp only [CompressedPattern.mateInCode, mateIn]
    by_cases hp : P.IsParallelGap x
    · rw [if_pos hp, if_pos fun e => (hmem x).1 e hp]
      obtain ⟨p, q, -, hq, -, -⟩ := hp.isStrip
      obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq
      have ha : m.arcAt x.1 x.2 = (((P.arc q).1 : ℕ), ((P.arc q).2 : ℕ)) := by
        rw [← hq₂, ← show (q.1 : ℕ) = x.1 from congrArg Fin.val hq₁]
        exact h.arcAt_eq q
      rw [stripMate_eq hq]
      simp [gapPair, ha, Point.place]
    · rw [if_neg hp, if_neg (not_not.2 ((hmem x).2 hp))]

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

/-- The least darts read on codes. -/
theorem leastCode_eq {x : Place P.count} (hx : P.IsParallelGap x) :
    m.leastCode m.flipPlace (m.glueInCode excl) (gapPair x) =
        (open scoped Classical in
          if IsLeastInClass P.flipGap P.glueIn Sigma.fst x then 1 else 0) ∧
      m.leastCode (m.mateInCode excl) (m.glueInCode excl) (gapPair x) =
        (open scoped Classical in
          if IsLeastInClass P.mateIn P.glueIn Sigma.fst x then 1 else 0) ∧
      m.leastCode m.flipPlace (m.mateInCode excl) (gapPair x) =
        (open scoped Classical in
          if IsLeastInClass P.flipGap P.mateIn Sigma.fst x then 1 else 0) := by
  classical
  obtain ⟨hf, hg, hm⟩ := h.gapPair_steps he
  have main : ∀ {a b : Place P.count → Place P.count} {a' b' : ℕ × ℕ → ℕ × ℕ},
      Involutive a → Involutive b → (∀ z, gapPair (a z) = a' (gapPair z)) →
      (∀ z, gapPair (b z) = b' (gapPair z)) →
      (∀ y z, circleSetoid a b x y → circleSetoid a b x z → y.1 = z.1 → y = z) →
      m.leastCode a' b' (gapPair x) =
        if IsLeastInClass a b Sigma.fst x then 1 else 0 := by
    intro a b a' b' ha hb ha' hb' hinj
    rw [CompressedPattern.leastCode, ← map_walkList ha' hb']
    refine if_congr ?_ rfl rfl
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, gapPair]
    refine forall_congr' fun y => imp_congr ?_ (by simp)
    exact mem_walkList_iff ha hb Sigma.fst hinj
      (by rw [h.length_table_eq, Fintype.card_fin]) y
  refine ⟨main P.flipGap_flipGap P.glueIn_glueIn hf hg fun y z hy hz e =>
      eq_of_circleSetoid_glueIn ((circleSetoid _ _).trans' ((circleSetoid _ _).symm' hy) hz) e,
    main P.mateIn_mateIn P.glueIn_glueIn hm hg fun y z hy hz e => ?_,
    main P.flipGap_flipGap P.mateIn_mateIn hf hm fun y z hy hz e => ?_⟩
  · exact eq_of_circleSetoid_mateIn_glueIn hedge
      (isParallelGap_of_circleSetoid P.isParallelGap_mateIn_iff P.isParallelGap_glueIn_iff hy hx)
      ((circleSetoid _ _).trans' ((circleSetoid _ _).symm' hy) hz) e
  · exact eq_of_circleSetoid_mateIn hedge
      ((circleSetoid _ _).trans' ((circleSetoid _ _).symm' hy) hz) e

/-- **The weight on codes.** -/
theorem chiCode_eq (x : Place P.count) : m.chiCode excl x.1 x.2 = P.chiWeight x := by
  classical
  by_cases hx : P.IsParallelGap x
  · obtain ⟨h₁, h₂, h₃⟩ := h.leastCode_eq he hedge hx
    rw [CompressedPattern.chiCode, if_neg fun e => (he x).1 e hx, chiWeight, if_pos hx,
      ← h₁, ← h₂, ← h₃]
    rfl
  · rw [CompressedPattern.chiCode, if_pos ((he x).2 hx), chiWeight, if_neg hx]

omit hedge in
/-- Off the change places the whole segment is parallel. -/
theorem hasParallelSegment_of_notMem (x : Place P.count)
    (hx : ∀ g ∈ excl, (x.2 : ℕ) ≠ g.2 ∧ (x.2 : ℕ) ≠ m.countAt x.1 - g.2) :
    P.HasParallelSegment x := by
  intro z hz
  have key : P.count z.1 = P.count x.1 ∧
      ((z.2 : ℕ) = x.2 ∨ (z.2 : ℕ) = P.count x.1 - x.2) := by
    let Q : Place P.count → Prop := fun z => P.count z.1 = P.count x.1 ∧
      ((z.2 : ℕ) = x.2 ∨ (z.2 : ℕ) = P.count x.1 - x.2)
    have hrev : ∀ (f : Equiv.Perm (Fin C.size)) (hc : ∀ d, P.count (f d) = P.count d) w,
        Q w → Q (P.reverseGap f hc w) := by
      rintro f hc w ⟨h₁, h₂⟩
      refine ⟨(hc w.1).trans h₁, ?_⟩
      have := x.2.2
      simp only [reverseGap, h₁]
      omega
    have hfull : ∀ w, Q w → Q (P.glueFull w) := fun w hw => by
      rw [glueFull]
      split_ifs
      exacts [hrev C.glue P.count_glue w hw, hw]
    exact ((circleSetoid_le (r := Setoid.ker Q)
      (fun w => propext ⟨hrev C.flip P.count_flip w, fun hw =>
        P.flipGap_flipGap w ▸ hrev C.flip P.count_flip _ hw⟩)
      (fun w => propext ⟨hfull w, fun hw => P.glueFull_glueFull w ▸ hfull _ hw⟩)) hz).mp
        ⟨rfl, .inl rfl⟩
  by_contra hp
  obtain ⟨h₁, h₂⟩ := hx _ ((he z).2 hp)
  rw [h.count_eq] at h₂
  have := x.2.2
  dsimp only at h₁ h₂
  omega

/-- **The weight changes only at the change places.** -/
theorem chiCode_eq_pred (d : Fin C.size) {i : ℕ} (h0 : 0 < i) (hi : i ≤ P.count d)
    (hni : i ∉ m.changePlaces excl d) : m.chiCode excl d i = m.chiCode excl d (i - 1) := by
  classical
  let x : Place P.count := ⟨d, ⟨i, by omega⟩⟩
  let y : Place P.count := ⟨d, ⟨i - 1, by omega⟩⟩
  simp only [CompressedPattern.changePlaces, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, not_exists, not_and, not_or] at hni
  have hX : P.HasParallelSegment x := h.hasParallelSegment_of_notMem he x fun g hg =>
    ⟨(hni g hg).1, (hni g hg).2.2.1⟩
  have hY : P.HasParallelSegment y := h.hasParallelSegment_of_notMem he y fun g hg => by
    obtain ⟨-, h₁, -, h₂⟩ := hni g hg
    dsimp only [x, y]
    omega
  show m.chiCode excl x.1 x.2 = m.chiCode excl y.1 y.2
  rw [h.chiCode_eq he hedge x, h.chiCode_eq he hedge y]
  have hxy : AreNeighbours x y := ⟨rfl, .inl (by dsimp only [x, y]; omega)⟩
  have hpx : P.IsParallelGap x := hX x ((circleSetoid _ _).refl' x)
  have hpy : P.IsParallelGap y := hY y ((circleSetoid _ _).refl' y)
  have hflip : ∀ z, P.HasParallelSegment z → P.HasParallelSegment (P.flipGap z) := fun z hz w hw =>
    hz w ((circleSetoid _ _).trans' (circleSetoid_left _ _ z) hw)
  have hfull : ∀ z, P.HasParallelSegment z → P.HasParallelSegment (P.glueFull z) :=
    fun z hz w hw => hz w ((circleSetoid _ _).trans' (circleSetoid_right _ _ z) hw)
  -- the three kinds of classes
  let RV : Place P.count → Place P.count → Prop := fun z w =>
    AreNeighbours z w ∧ P.HasParallelSegment z ∧ P.HasParallelSegment w
  let RF : Place P.count → Place P.count → Prop := fun z w =>
    AreNeighbours z w ∧ P.IsParallelGap z ∧ P.IsParallelGap w
  let RE : Place P.count → Place P.count → Prop := fun z w =>
    RF z w ∧ (C.kind z.1 = .glued → P.IsParallelGap (P.glueGap z) ∧ P.IsParallelGap (P.glueGap w))
  have hmateRF : ∀ z w, RF z w → RF (P.mateIn z) (P.mateIn w) := by
    rintro z w ⟨hzw, hz, hw⟩
    rw [mateIn, if_pos hz, mateIn, if_pos hw]
    exact ⟨hzw.stripMate hz.isStrip hw.isStrip, hz.stripMate, hw.stripMate⟩
  have eqV := map_label_walkList_eq (a := P.flipGap) (b := P.glueIn) (R := RV) Sigma.fst
    (fun z w ⟨hzw, hz, hw⟩ => ⟨hzw.flipGap, hflip z hz, hflip w hw⟩)
    (fun z w ⟨hzw, hz, hw⟩ => by
      rw [hz.glueIn_eq, hw.glueIn_eq]
      exact ⟨hzw.glueFull, hfull z hz, hfull w hw⟩)
    (fun z w h' => h'.1.1) C.size (x := x) (y := y) ⟨hxy, hX, hY⟩
  have eqF := map_label_walkList_eq (a := P.flipGap) (b := P.mateIn) (R := RF) Sigma.fst
    (fun z w ⟨hzw, hz, hw⟩ => ⟨hzw.flipGap, hz.flipGap, hw.flipGap⟩) hmateRF
    (fun z w h' => h'.1.1) C.size (x := x) (y := y) ⟨hxy, hpx, hpy⟩
  have eqE := map_label_walkList_eq (a := P.mateIn) (b := P.glueIn) (R := RE) Sigma.fst
    (fun z w ⟨hzw, hk'⟩ => by
      refine ⟨hmateRF z w hzw, ?_⟩
      obtain ⟨hn, hz, hw⟩ := hzw
      rw [mateIn, if_pos hz, mateIn, if_pos hw]
      intro hk
      obtain ⟨p, q, -, hq, -, -⟩ := hz.isStrip
      have hkz : C.kind z.1 = .glued := by
        rw [stripMate_eq hq] at hk
        rw [← (P.gapBefore_eq_iff.1 hq).1, ← P.kind_arc q]
        exact hk
      rw [hz.isStrip.glueGap_stripMate hkz, hw.isStrip.glueGap_stripMate (hn.1 ▸ hkz)]
      exact ⟨(hk' hkz).1.stripMate, (hk' hkz).2.stripMate⟩)
    (fun z w ⟨⟨hn, hz, hw⟩, hk'⟩ => by
      by_cases hk : C.kind z.1 = .glued
      · rw [glueIn, if_pos ⟨hz, hk, (hk' hk).1⟩, glueIn, if_pos ⟨hw, hn.1 ▸ hk, (hk' hk).2⟩]
        refine ⟨⟨hn.glueGap, (hk' hk).1, (hk' hk).2⟩, fun _ => ?_⟩
        rw [P.glueGap_glueGap, P.glueGap_glueGap]
        exact ⟨hz, hw⟩
      · rw [glueIn, if_neg fun hc => hk hc.2.1, glueIn, if_neg fun hc => hk (hn.1 ▸ hc.2.1)]
        exact ⟨⟨hn, hz, hw⟩, hk'⟩)
    (fun z w h' => h'.1.1.1) C.size (x := x) (y := y) ⟨⟨hxy, hpx, hpy⟩, fun hk => by
      have h₁ := hX _ (circleSetoid_right _ _ x)
      have h₂ := hY _ (circleSetoid_right _ _ y)
      rw [glueFull, if_pos hk] at h₁
      rw [glueFull, if_pos hk] at h₂
      exact ⟨h₁, h₂⟩⟩
  have least : ∀ {a b : Place P.count → Place P.count}, Involutive a → Involutive b →
      (∀ u, P.IsParallelGap u → ∀ v w, circleSetoid a b u v → circleSetoid a b u w → v.1 = w.1 →
        v = w) →
      (walkList a b C.size x).map Sigma.fst = (walkList a b C.size y).map Sigma.fst →
      (IsLeastInClass a b Sigma.fst x ↔ IsLeastInClass a b Sigma.fst y) := by
    intro a b ha hb hinj e
    have key : ∀ u, P.IsParallelGap u → (IsLeastInClass a b Sigma.fst u ↔
        ∀ v ∈ (walkList a b C.size u).map Sigma.fst, u.1 ≤ v) := by
      intro u hu
      simp only [IsLeastInClass, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact forall_congr' fun v => imp_congr
        (mem_walkList_iff ha hb Sigma.fst (hinj u hu) (Fintype.card_fin _).le v).symm Iff.rfl
    rw [key x hpx, key y hpy, e]
  have join : ∀ {a b : Place P.count → Place P.count} {u v w : Place P.count},
      circleSetoid a b u v → circleSetoid a b u w → circleSetoid a b v w := fun hv hw =>
    (circleSetoid _ _).trans' ((circleSetoid _ _).symm' hv) hw
  simp only [chiWeight, if_pos hpx, if_pos hpy,
    least P.flipGap_flipGap P.glueIn_glueIn
      (fun u _ v w hv hw e => eq_of_circleSetoid_glueIn (join hv hw) e) eqV,
    least P.mateIn_mateIn P.glueIn_glueIn (fun u hu v w hv hw e =>
      eq_of_circleSetoid_mateIn_glueIn hedge (isParallelGap_of_circleSetoid
        P.isParallelGap_mateIn_iff P.isParallelGap_glueIn_iff hv hu) (join hv hw) e) eqE,
    least P.flipGap_flipGap P.mateIn_mateIn
      (fun u _ v w hv hw e => eq_of_circleSetoid_mateIn hedge (join hv hw) e) eqF]

omit hedge in
open scoped Classical in
/-- The marked weight on codes counts the parallel gaps of marked darts of lakes. -/
theorem markedCode_eq (x : Place P.count) : m.markedCode excl x.1 x.2 =
    if P.IsParallelGap x ∧ C.kind x.1 = .lake ∧ C.mark x.1 then 1 else 0 := by
  rw [CompressedPattern.markedCode]
  refine if_congr (and_congr ?_ (and_congr (h.kindAt_eq_one_iff _) ?_)) rfl rfl
  · exact (he x).not.trans not_not
  · rw [h.table_eq, markAt_table]

omit h he hedge in
/-- The marked weight changes only at the change places. -/
theorem markedCode_eq_pred (d : ℕ) {i : ℕ} (h0 : 0 < i) (hni : i ∉ m.changePlaces excl d) :
    m.markedCode excl d i = m.markedCode excl d (i - 1) := by
  simp only [CompressedPattern.changePlaces, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, not_exists, not_and, not_or] at hni
  have h₁ : (d, i) ∉ excl := fun e => (hni _ e).1 rfl
  have h₂ : (d, i - 1) ∉ excl := fun e => (hni _ e).2.1 (by dsimp only; omega)
  simp [CompressedPattern.markedCode, h₁, h₂]

end IsCompressedBy

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
