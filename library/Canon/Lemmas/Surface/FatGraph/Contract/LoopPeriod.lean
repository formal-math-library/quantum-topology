/-
A monogon whose image runs along a monogon: the degree is one and the lifts stay in windows.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.LoopLine

/-!
# A monogon over a monogon

Let the image of the monogon `b` run along the monogon `c` with level change `D ≠ 0`.  The first
letters off `c` of the darts at the vertex of `b`, lifted to the circle of copies, repeat with
period `D`; this forces `D = -1`.  Those of the dart after `b` cut the circle into windows of one
period each, and the lifts of any two strands joined away from the vertex of `b` lie in one window.

## Main definitions

* `Surface.FatGraph.FatMap.IsLeg`: a first strand off the loop.
* `Surface.FatGraph.FatMap.legHeight`: the height of its lift.
* `Surface.FatGraph.FatMap.IsLoopOver`: a monogon over a monogon.

## Main results

* `Surface.FatGraph.FatMap.IsLoopOver.level_eq`: the level change is `-1`.
* `Surface.FatGraph.FatMap.IsLoopOver.mem_window`,
  `Surface.FatGraph.FatMap.IsLoopOver.exists_window`: the windows.
* `Surface.FatGraph.FatMap.cyclic_leg_iff`: the lifts of first strands off the loop keep the order
  of the darts.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {c : G.Dart}

/-- The pairing of two chords which follow each other. -/
theorem orderPairing_chord_succ {S : Type*} [Fintype S] (pos : S → ℕ) (a b z : S) :
    orderPairing pos (chord a b) (chord b z) = orderPairing pos (chord a b) (chord a z) := by
  simp only [orderPairing_chord_chord, orderSign_self]
  rw [orderSign_swap pos a b]
  ring

namespace FatMap

variable (g : FatMap K G)

/-- An image is no longer than there are strands. -/
theorem length_word_le_card (d : K.Dart) : (g.word d).length ≤ Fintype.card g.Strands := by
  have := Fintype.card_le_of_injective (fun i : Fin (g.word d).length => (⟨d, i⟩ : g.Strands))
    fun i j h => eq_of_heq (Sigma.mk.inj h).2
  simpa using this

/-- The change of the copy along part of an image is at most the number of strands. -/
theorem abs_runLevel_le (c : G.Dart) (d : K.Dart) (i : ℕ) :
    |g.runLevel c d i| ≤ (Fintype.card g.Strands : ℤ) := by
  have key : ∀ l : List G.Dart, |(l.map (G.loopLevel c)).sum| ≤ (l.length : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have h1 : |G.loopLevel c a| ≤ 1 := by unfold loopLevel; split_ifs <;> simp
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      exact (abs_add_le _ _).trans (by omega)
  refine (key _).trans ?_
  have := g.length_word_le_card d
  have := List.length_take_le' i (g.word d)
  exact_mod_cast (by omega : ((g.word d).take i).length ≤ Fintype.card g.Strands)

theorem runLevel_zero (c : G.Dart) (d : K.Dart) : g.runLevel c d 0 = 0 := rfl

/-- The first strand off the loop of its dart, which starts at the vertex of the loop. -/
def IsLeg (c : G.Dart) (s : g.Strands) : Prop :=
  (G.SameVertex c s.over ∧ s.over ≠ c ∧ s.over ≠ G.τ c) ∧
    ∀ k (hk : k < (s.2 : ℕ)), (g.word s.1)[k]'(hk.trans s.2.2) = c ∨
      (g.word s.1)[k]'(hk.trans s.2.2) = G.τ c

/-- The height of the lift of a first strand off the loop. -/
def legHeight (c : G.Dart) (s : g.Strands) : ℤ :=
  g.height c s (g.runLevel c s.1 s.2)

variable {g}

/-- A first strand off the loop is joined to the first strand of its dart. -/
theorem IsLeg.isLinked {N : ℕ} (hc : G.next c = c) {s : g.Strands} (h : g.IsLeg c s)
    (l : ZMod N) :
    G.SameVertex c (g.first s.1).over ∧
      g.IsLinked c (chord (g.first s.1, l) (s, l + (g.runLevel c s.1 s.2 : ZMod N))) 0 := by
  obtain ⟨h₁, h₂⟩ := g.isLinked_run (N := N) hc (d := s.1) (Nat.zero_le (s.2 : ℕ)) s.2.2
    (fun k hk _ => h.2 k hk) l
  simp only [g.runLevel_zero, Int.cast_zero, add_zero] at h₂
  refine ⟨?_, h₂⟩
  rcases h₁ with e | e
  · rw [show g.first s.1 = s from FatMap.strand_ext rfl e]
    exact h.1.1
  · exact e.1

theorem IsLeg.ext {s t : g.Strands} (hs : g.IsLeg c s) (ht : g.IsLeg c t) (h : s.1 = t.1) :
    s = t := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  simp only at h
  subst h
  refine FatMap.strand_ext rfl ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with k | k
  · exact (ht.2 _ k).elim hs.1.2.1 hs.1.2.2
  · exact (hs.2 _ k).elim ht.1.2.1 ht.1.2.2

variable (g)

/-- A dart starting at the vertex of the loop with a letter off it has a first such strand. -/
theorem exists_isLeg (hc : G.next c = c) {d : K.Dart} (hd : G.SameVertex c (g.base d))
    (h : ∃ e ∈ g.word d, e ≠ c ∧ e ≠ G.τ c) : ∃ s : g.Strands, s.1 = d ∧ g.IsLeg c s := by
  obtain ⟨e, he, hne⟩ := h
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  have hex : ∃ i, ∃ hi : i < (g.word d).length, (g.word d)[i] ≠ c ∧ (g.word d)[i] ≠ G.τ c :=
    ⟨n, hn, hne⟩
  obtain ⟨hi, hoff⟩ := Nat.find_spec hex
  have hrun : ∀ k (hk : k < Nat.find hex), 0 ≤ k →
      (g.word d)[k]'(hk.trans hi) = c ∨ (g.word d)[k]'(hk.trans hi) = G.τ c := fun k hk _ => by
    by_contra hk'
    exact Nat.find_min hex hk ⟨hk.trans hi, not_or.1 hk'⟩
  refine ⟨g.strandAt d (Nat.find hex) hi, rfl, ⟨?_, hoff.1, hoff.2⟩,
    fun k hk => hrun k hk (Nat.zero_le k)⟩
  rcases (g.isLinked_run (N := 1) hc (Nat.zero_le _) hi hrun 0).1 with e | e
  · rw [show g.strandAt d (Nat.find hex) hi = g.first d from FatMap.strand_ext rfl e.symm,
      g.over_first]
    exact hd
  · exact e.2

variable {N : ℕ} [NeZero N]

/-- The lifts of first strands off the loop keep the order of the darts. -/
theorem cyclic_leg_iff (hc : G.next c = c) (hN : 1 < N) {x y z : g.Strands} (hx : g.IsLeg c x)
    (hy : g.IsLeg c y) (hz : g.IsLeg c z) (hxy : K.SameVertex x.1 y.1)
    (hxz : K.SameVertex x.1 z.1) (hne : x ≠ y) (hne' : x ≠ z) (hne'' : y ≠ z) (l : ZMod N) :
    Cyclic (g.linePos c) (x, l + (g.runLevel c x.1 x.2 : ZMod N))
      (y, l + (g.runLevel c y.1 y.2 : ZMod N)) (z, l + (g.runLevel c z.1 z.2 : ZMod N)) ↔
      K.Btw x.1 y.1 z.1 := by
  have key : ∀ {y z : g.Strands}, g.IsLeg c y → g.IsLeg c z → K.SameVertex x.1 y.1 →
      K.SameVertex x.1 z.1 → K.Btw x.1 y.1 z.1 →
      Cyclic (g.linePos c) (x, l + (g.runLevel c x.1 x.2 : ZMod N))
        (y, l + (g.runLevel c y.1 y.2 : ZMod N)) (z, l + (g.runLevel c z.1 z.2 : ZMod N)) := by
    intro y z hy hz hxy hxz hb
    obtain ⟨vx, jx⟩ := hx.isLinked hc l
    obtain ⟨vy, jy⟩ := hy.isLinked hc l
    obtain ⟨vz, jz⟩ := hz.isLinked hc l
    have old := g.ordered (g.first x.1) (g.first y.1) (g.first z.1) rfl rfl rfl hb
    rw [g.cycBtw_iff_blockPos vx vy vz, ← g.cyclic_linePos_iff l, cyclic_iff_orderPairing] at old
    rw [cyclic_iff_orderPairing, IsLinked.orderPairing_eq g hc hN (jx.conj jy) (jx.conj jz)
      (AddSubgroup.subset_closure ⟨_, _, hx.1, hy.1, rfl⟩)
      (AddSubgroup.subset_closure ⟨_, _, hx.1, hz.1, rfl⟩)
      (AddSubgroup.subset_closure ⟨g.first x.1, g.first y.1, l, Or.inl ⟨rfl, rfl, hxy⟩, vx, rfl⟩)
      (AddSubgroup.subset_closure ⟨g.first x.1, g.first z.1, l, Or.inl ⟨rfl, rfl, hxz⟩, vx, rfl⟩)]
    exact old
  refine ⟨fun h => ?_, key hy hz hxy hxz⟩
  rcases btw_or_btw hxy hxz (fun e => hne (hx.ext hy e)) (fun e => hne' (hx.ext hz e))
    (fun e => hne'' (hy.ext hz e)) with k | k
  · exact k
  · have k' := key hz hy hxz hxy k
    simp only [Cyclic] at h k'
    omega

/-- The monogon `b` goes along the monogon `c`. -/
structure IsLoopOver (c : G.Dart) (b : K.Dart) : Prop where
  /-- The target is a monogon. -/
  next_target : G.next c = c
  /-- So is the source. -/
  next_eq : K.next b = b
  /-- There is another dart at its vertex. -/
  σ_ne : K.σ b ≠ K.τ b
  /-- The image stays on the target loop. -/
  mem_word : ∀ e ∈ g.word b, e = c ∨ e = G.τ c
  /-- The image goes round it. -/
  level_ne : g.runLevel c b (g.word b).length ≠ 0
  /-- The other darts at the vertex leave it. -/
  exists_off : ∀ a, K.SameVertex b a → a ≠ b → a ≠ K.τ b → ∃ e ∈ g.word a, e ≠ c ∧ e ≠ G.τ c

/-- The lifts of pieces which avoid the star of the first strand of `b`. -/
def piecesOff (N : ℕ) (c : G.Dart) (b : K.Dart) : Set (g.Strands × ZMod N → ℤ) :=
  {U | ∃ (x y : g.Strands) (l : ZMod N), x.SameVertex y ∧ G.SameVertex c x.over ∧
    ¬ x.SameVertex (g.first b) ∧ U = chord (x, l) (y, l)}

variable {g} {b : K.Dart}

namespace IsLoopOver

variable (H : g.IsLoopOver c b)
include H

theorem sameVertex_base : G.SameVertex c (g.base b) := by
  rw [← g.over_first]
  rcases H.mem_word _ (List.getElem_mem (g.first b).2.2) with e | e
  · rw [show (g.first b).over = c from e]
  · rw [show (g.first b).over = G.τ c from e]
    exact sameVertex_τ_of_next H.next_target

theorem sameVertex_τ : K.SameVertex b (K.τ b) :=
  sameVertex_τ_of_next H.next_eq

theorem sameVertex_base_of {a : K.Dart} (ha : K.SameVertex b a) : G.SameVertex c (g.base a) :=
  H.sameVertex_base.trans (g.toWalkMap.sameVertex_base ha)

/-- The other darts follow the loop before its reverse. -/
theorem btw_τ {a : K.Dart} (ha : K.SameVertex b a) (h₁ : a ≠ b) (h₂ : a ≠ K.τ b) :
    K.Btw b a (K.τ b) := by
  refine ⟨ha, H.sameVertex_τ, Ne.symm h₁, (K.τ_ne b).symm, ?_⟩
  have h := steps_add_steps H.sameVertex_τ (K.τ_ne b).symm
  have h' : K.steps (K.τ b) b = 1 := by
    conv_lhs => arg 3; rw [← H.next_eq]
    exact steps_σ_self _
  have := steps_lt_self ha (Ne.symm h₁)
  have hne : K.steps b a ≠ K.steps b (K.τ b) := fun e =>
    h₂ (eq_of_steps_eq ha H.sameVertex_τ e)
  omega

/-- The dart after the loop has a first strand off the target loop. -/
theorem exists_anchor : ∃ m : g.Strands, m.1 = K.σ b ∧ g.IsLeg c m := by
  refine g.exists_isLeg H.next_target (H.sameVertex_base_of (sameVertex_σ b))
    (H.exists_off _ (sameVertex_σ b) (fun e => ?_) H.σ_ne)
  exact K.τ_ne b (K.σ.injective ((show K.σ (K.τ b) = b from H.next_eq).trans e.symm))

omit [NeZero N] in
/-- The loop joins its first strand to that of its reverse, with its change of the copy. -/
theorem isLinked_loop (l : ZMod N) : g.IsLinked c (chord (g.first b, l)
    (g.first (K.τ b), l + (g.runLevel c b (g.word b).length : ZMod N))) 0 := by
  have hpos := List.length_pos_of_ne_nil (g.word_ne_nil b)
  obtain ⟨n, hn⟩ : ∃ n, (g.word b).length = n + 1 := ⟨(g.word b).length - 1, by omega⟩
  obtain ⟨-, h⟩ := g.isLinked_run (N := N) H.next_target (d := b) (Nat.zero_le n) (by omega)
    (fun k _ _ => H.mem_word _ (List.getElem_mem _)) l
  simp only [g.runLevel_zero, Int.cast_zero, add_zero] at h
  refine IsLinked.trans h ?_
  rw [show g.runLevel c b (g.word b).length = g.runLevel c b (n + 1) from congrArg _ hn,
    g.runLevel_succ (by omega)]
  have hr : (g.strandAt b n (by omega)).IsRev (g.first (K.τ b)) :=
    ⟨rfl, by simp only [strandAt, first]; omega⟩
  push_cast
  rw [← add_assoc]
  rcases H.mem_word _ (List.getElem_mem (by omega : n < (g.word b).length)) with e | e
  · have e' : G.loopLevel c (g.word b)[n] = -1 := by rw [e, loopLevel, if_pos rfl]
    rw [e', Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
    exact IsLinked.of_chord _ hr e
  · have e' : G.loopLevel c (g.word b)[n] = 1 := by
      rw [e, loopLevel, if_neg (G.τ_ne c), if_pos rfl]
    rw [e']
    refine IsLinked.symm ?_
    have ho : (g.first (K.τ b)).over = c := by
      rw [g.toWalkMap.over_of_isRev hr]
      exact (congrArg G.τ e).trans (G.τ_τ c)
    have := IsLinked.of_chord (c := c) (l + (g.runLevel c b n : ZMod N) + 1)
      (g.toWalkMap.isRev_symm hr) ho
    rw [add_sub_cancel_right] at this
    rwa [Int.cast_one]

variable {m : g.Strands} (hm : m.1 = K.σ b) (hleg : g.IsLeg c m)
include hm hleg

omit [NeZero N] hm in
/-- The period: the anchor is joined to its shift by two pieces at the vertex of the loop. -/
theorem isLinked_period (l : ZMod N) : g.IsLinked c
    (chord (m, l + (g.runLevel c m.1 m.2 : ZMod N))
      (m, l + (g.runLevel c b (g.word b).length : ZMod N) + (g.runLevel c m.1 m.2 : ZMod N)))
    (chord (g.first m.1, l) (g.first b, l) +
      chord (g.first (K.τ b), l + (g.runLevel c b (g.word b).length : ZMod N))
        (g.first m.1, l + (g.runLevel c b (g.word b).length : ZMod N))) := by
  have h₁ := (hleg.isLinked H.next_target l).2
  have h₂ := (hleg.isLinked H.next_target
    (l + (g.runLevel c b (g.word b).length : ZMod N))).2
  have key := (h₁.conj (H.isLinked_loop l)).add
    ((IsLinked.refl (chord (g.first (K.τ b), l + (g.runLevel c b (g.word b).length : ZMod N))
      (g.first m.1, l + (g.runLevel c b (g.word b).length : ZMod N)))).add h₂)
  have e : ∀ p q r : g.Strands × ZMod N, chord p q + chord q r = chord p r := chord_add_chord
  simpa only [e, add_zero, zero_add] using key

omit [NeZero N] hleg H in
theorem first_sameVertex (a : K.Dart) (ha : K.SameVertex b a) :
    (g.first m.1).SameVertex (g.first a) :=
  Or.inl ⟨rfl, rfl, hm ▸ (sameVertex_σ b).symm.trans ha⟩

omit [NeZero N] in
theorem period_mem (l : ZMod N) :
    chord (g.first m.1, l) (g.first b, l) +
      chord (g.first (K.τ b), l + (g.runLevel c b (g.word b).length : ZMod N))
        (g.first m.1, l + (g.runLevel c b (g.word b).length : ZMod N)) ∈
      AddSubgroup.closure (g.liftPieces N c) := by
  refine add_mem (AddSubgroup.subset_closure ⟨_, _, l, first_sameVertex hm b
    (SameVertex.refl K b), (hleg.isLinked (N := N) H.next_target l).1, rfl⟩)
    (AddSubgroup.subset_closure ⟨_, _, _, g.strandSameVertex_symm
      (first_sameVertex hm _ H.sameVertex_τ), ?_, rfl⟩)
  rw [g.over_first]
  exact H.sameVertex_base_of H.sameVertex_τ

/-- **A monogon goes round a monogon once, in the same direction.** -/
theorem level_eq (hN : 2 * Fintype.card g.Strands + 2 < N) :
    g.runLevel c b (g.word b).length = -1 := by
  set D := g.runLevel c b (g.word b).length with hD
  set r := g.runLevel c m.1 m.2 with hr
  have hN1 : 1 < N := by omega
  have hb : |D| ≤ (Fintype.card g.Strands : ℤ) := g.abs_runLevel_le c b _
  rw [abs_le] at hb
  have hne := H.level_ne
  rw [← hD] at hne
  have cast_ne : ∀ u v : ℤ, u ≠ v → u - v < N → v - u < N → ((u : ℤ) : ZMod N) ≠ v := by
    intro u v huv h₁ h₂ e
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u v N).1 e
    have hq1 : q < 1 := Int.lt_of_mul_lt_mul_left (a := (N : ℤ)) (by omega) (by omega)
    have hq2 : -1 < q := Int.lt_of_mul_lt_mul_left (a := (N : ℤ)) (by omega) (by omega)
    obtain rfl : q = 0 := by omega
    omega
  have kept : ∀ u v : ZMod N, chord (m, u) (m, v) ∈ AddSubgroup.closure (g.keptChords N c) :=
    fun u v => AddSubgroup.subset_closure ⟨_, _, hleg.1, hleg.1, rfl⟩
  have vm := (hleg.isLinked (N := N) H.next_target 0).1
  have vb : G.SameVertex c (g.first b).over := by rw [g.over_first]; exact H.sameVertex_base
  have vt : G.SameVertex c (g.first (K.τ b)).over := by
    rw [g.over_first]; exact H.sameVertex_base_of H.sameVertex_τ
  have smb : (g.first m.1).SameVertex (g.first b) :=
    first_sameVertex hm b (SameVertex.refl K b)
  have stm : (g.first (K.τ b)).SameVertex (g.first m.1) :=
    g.strandSameVertex_symm (first_sameVertex hm _ H.sameVertex_τ)
  have hz : ∀ {x y x' y' : g.Strands}, x.SameVertex y → x'.SameVertex y' →
      G.SameVertex c x.over → G.SameVertex c x'.over → ∀ l l' : ZMod N, l ≠ l' →
      orderPairing (g.linePos c) (chord (x, l) (y, l)) (chord (x', l') (y', l')) = 0 :=
    fun h h' k k' l l' hl => g.orderPairing_liftPiece h h' k k' l l' (Or.inl hl)
  have pairing : ∀ u v : ℤ,
      orderPairing (g.linePos c) (chord (m, ((u + r : ℤ) : ZMod N))
          (m, ((u + D + r : ℤ) : ZMod N)))
        (chord (m, ((v + r : ℤ) : ZMod N)) (m, ((v + D + r : ℤ) : ZMod N))) =
      orderPairing (g.linePos c)
        (chord (g.first m.1, (u : ZMod N)) (g.first b, (u : ZMod N)) +
          chord (g.first (K.τ b), ((u + D : ℤ) : ZMod N)) (g.first m.1, ((u + D : ℤ) : ZMod N)))
        (chord (g.first m.1, (v : ZMod N)) (g.first b, (v : ZMod N)) +
          chord (g.first (K.τ b), ((v + D : ℤ) : ZMod N))
            (g.first m.1, ((v + D : ℤ) : ZMod N))) := by
    intro u v
    push_cast
    exact IsLinked.orderPairing_eq g H.next_target hN1 (H.isLinked_period hleg _)
      (H.isLinked_period hleg _) (kept _ _) (kept _ _) (H.period_mem hm hleg _)
      (H.period_mem hm hleg _)
  have window : ∀ (A u v w : ℤ), A ≤ u ∧ u < A + N → A ≤ v ∧ v < A + N → A ≤ w ∧ w < A + N →
      (Cyclic (g.linePos c) (m, ((u + r : ℤ) : ZMod N)) (m, ((v + r : ℤ) : ZMod N))
          (m, ((w + r : ℤ) : ZMod N)) ↔
        (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v)) := by
    intro A u v w hu hv hw
    have hP : (0 : ℤ) < g.linePeriod c := by
      have := g.blockPos_lt (c := c) m
      omega
    have mono : ∀ {i j : ℤ}, i < j → g.height c m (i + r) < g.height c m (j + r) := fun {i j} h =>
      by
        have := mul_lt_mul_of_pos_right (show i + r < j + r by omega) hP
        unfold height
        omega
    have mem : ∀ i, A ≤ i ∧ i < A + N → g.height c m (A + r) ≤ g.height c m (i + r) ∧
        g.height c m (i + r) < g.height c m (A + r) + N * g.linePeriod c := fun i hi => by
      refine ⟨?_, ?_⟩
      · rcases hi.1.eq_or_lt with rfl | h
        · exact le_rfl
        · exact (mono h).le
      · have e : g.height c m (A + r) + N * g.linePeriod c = g.height c m (A + N + r) := by
          unfold height
          ring
        rw [e]
        exact mono hi.2
    rw [cyclic_iff_of_window (g.linePos_eq_height_emod m (u + r))
      (g.linePos_eq_height_emod m (v + r)) (g.linePos_eq_height_emod m (w + r))
      (mem u hu) (mem v hv) (mem w hw)]
    have lt_iff : ∀ i j, g.height c m (i + r) < g.height c m (j + r) ↔ i < j := fun i j => by
      refine ⟨fun h => ?_, mono⟩
      rcases lt_trichotomy i j with k | k | k
      · exact k
      · subst k; omega
      · have := mono k; omega
    simp only [lt_iff]
  -- the sign
  have hneg : D < 0 := by
    by_contra hpos
    have old := g.ordered (g.first b) (g.first m.1) (g.first (K.τ b)) rfl rfl rfl
      (hm ▸ H.btw_τ (sameVertex_σ b)
        (fun e => K.τ_ne b (K.σ.injective ((show K.σ (K.τ b) = b from H.next_eq).trans e.symm)))
        H.σ_ne)
    rw [g.cycBtw_iff_blockPos vb vm vt, ← g.cyclic_linePos_iff ((D : ℤ) : ZMod N)] at old
    have key := pairing 0 D
    simp only [map_add, LinearMap.add_apply] at key
    rw [hz smb smb vm vm _ _ ((cast_ne 0 D (by omega) (by omega) (by omega))),
      hz smb stm vm vt _ _ ((cast_ne 0 (D + D) (by omega) (by omega) (by omega))),
      hz stm stm vt vt _ _ ((cast_ne (0 + D) (D + D) (by omega) (by omega) (by omega)))]
      at key
    simp only [zero_add, add_zero] at key
    rw [orderPairing_chord_succ (b := (g.first m.1, ((D : ℤ) : ZMod N)))] at key
    rw [orderPairing_chord_succ] at key
    have hc1 : Cyclic (g.linePos c) (g.first (K.τ b), ((D : ℤ) : ZMod N))
        (g.first b, ((D : ℤ) : ZMod N)) (g.first m.1, ((D : ℤ) : ZMod N)) := by
      simp only [Cyclic] at old ⊢
      omega
    rw [cyclic_iff_orderPairing] at hc1
    have e1 := orderPairing_chord_comm (g.linePos c) (g.first (K.τ b), ((D : ℤ) : ZMod N))
      (g.first b, ((D : ℤ) : ZMod N)) (g.first m.1, ((D : ℤ) : ZMod N))
    have e2 := orderPairing_chord_comm (g.linePos c) (m, ((r : ℤ) : ZMod N))
      (m, ((D + r : ℤ) : ZMod N)) (m, ((D + D + r : ℤ) : ZMod N))
    have hc2 : orderPairing (g.linePos c)
        (chord (m, ((0 + r : ℤ) : ZMod N)) (m, ((D + D + r : ℤ) : ZMod N)))
        (chord (m, ((0 + r : ℤ) : ZMod N)) (m, ((0 + D + r : ℤ) : ZMod N))) = 1 := by
      simp only [zero_add] at key ⊢
      omega
    rw [← cyclic_iff_orderPairing] at hc2
    simp only [zero_add] at hc2
    have := (window 0 0 (D + D) D ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).1
      (by simpa only [zero_add] using hc2)
    omega
  -- the size
  by_contra hD1
  have hD2 : D ≤ -2 := by omega
  have key := pairing 0 1
  simp only [map_add, LinearMap.add_apply] at key
  rw [hz smb smb vm vm _ _ ((cast_ne 0 1 (by omega) (by omega) (by omega))),
    hz smb stm vm vt _ _ ((cast_ne 0 (1 + D) (by omega) (by omega) (by omega))),
    hz stm smb vt vm _ _ ((cast_ne (0 + D) 1 (by omega) (by omega) (by omega))),
    hz stm stm vt vt _ _ ((cast_ne (0 + D) (1 + D) (by omega) (by omega) (by omega)))]
    at key
  simp only [add_zero] at key
  refine not_cyclic_of_orderPairing _ key ?_ ?_
  · exact (window D 0 1 (0 + D) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩).2 (by omega)
  · exact (window D (0 + D) (1 + D) 0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩).2 (by omega)

/-- The first strands off the loop of the darts at the vertex lie in the window of the anchor. -/
theorem mem_window (hN : 2 * Fintype.card g.Strands + 2 < N) {y : g.Strands} (hy : g.IsLeg c y)
    (hyb : K.SameVertex b y.1) (h₁ : y.1 ≠ b) (h₂ : y.1 ≠ K.τ b) (hne : y ≠ m) :
    g.legHeight c m < g.legHeight c y ∧
      g.legHeight c y < g.legHeight c m + g.linePeriod c := by
  have hD := H.level_eq hm hleg hN
  set r := g.runLevel c m.1 m.2 with hr
  set r' := g.runLevel c y.1 y.2 with hr'
  have hN1 : 1 < N := by omega
  have vm := (hleg.isLinked (N := N) H.next_target 0).1
  have vy := (hy.isLinked (N := N) H.next_target 0).1
  have vt : G.SameVertex c (g.first (K.τ b)).over := by
    rw [g.over_first]; exact H.sameVertex_base_of H.sameVertex_τ
  have jy := ((hleg.isLinked (N := N) H.next_target 0).2).conj
    (hy.isLinked (N := N) H.next_target 0).2
  simp only [zero_add] at jy
  have hper := H.isLinked_period (N := N) hleg 1
  have hmem := H.period_mem (N := N) hm hleg 1
  have e₀ : (1 : ZMod N) + (g.runLevel c b (g.word b).length : ZMod N) = 0 := by
    rw [hD]; simp
  rw [e₀] at hper hmem
  simp only [zero_add] at hper
  have smy : (g.first m.1).SameVertex (g.first y.1) := first_sameVertex hm _ hyb
  have key := IsLinked.orderPairing_eq g H.next_target hN1 jy hper
    (AddSubgroup.subset_closure ⟨_, _, hleg.1, hy.1, rfl⟩)
    (AddSubgroup.subset_closure ⟨_, _, hleg.1, hleg.1, rfl⟩)
    (AddSubgroup.subset_closure ⟨_, _, _, smy, vm, rfl⟩) hmem
  have h10 : (0 : ZMod N) ≠ 1 := by
    have : Fact (1 < N) := ⟨hN1⟩
    exact zero_ne_one
  rw [map_add (orderPairing (g.linePos c) (chord (g.first m.1, (0 : ZMod N)) _)),
    g.orderPairing_liftPiece smy (first_sameVertex hm b (SameVertex.refl K b)) vm vm _ _
      (Or.inl h10), zero_add] at key
  have hbtw : K.Btw m.1 y.1 (K.τ b) := by
    have ha := H.btw_τ hyb h₁ h₂
    refine ⟨hm ▸ (sameVertex_σ b).symm.trans hyb, hm ▸ (sameVertex_σ b).symm.trans H.sameVertex_τ,
      fun e => hne (hy.ext hleg e.symm), hm ▸ H.σ_ne, ?_⟩
    have hk := ha.2.2.2.2
    have pos₁ := steps_pos hyb
    have hy1 : K.steps b y.1 ≠ 1 := fun e => hne (hy.ext hleg (by
      rw [hm, ← pow_steps hyb, e, pow_one]))
    have e₁ := steps_pow_pow (a := b) (i := 1) (j := K.steps b y.1) (by omega)
      (by have := steps_le_self hyb; omega)
    have e₂ := steps_pow_pow (a := b) (i := 1) (j := K.steps b (K.τ b)) (by omega)
      (by have := steps_le_self H.sameVertex_τ; omega)
    rw [pow_one, pow_steps hyb] at e₁
    rw [pow_one, pow_steps H.sameVertex_τ] at e₂
    rw [hm, e₁, e₂]
    omega
  have old := g.ordered (g.first m.1) (g.first y.1) (g.first (K.τ b)) rfl rfl rfl hbtw
  rw [g.cycBtw_iff_blockPos vm vy vt, ← g.cyclic_linePos_iff (0 : ZMod N),
    cyclic_iff_orderPairing] at old
  have hc2 : Cyclic (g.linePos c) (m, ((r : ℤ) : ZMod N)) (y, ((r' : ℤ) : ZMod N))
      (m, ((1 + r : ℤ) : ZMod N)) := by
    rw [cyclic_iff_orderPairing]
    rw [← neg_chord (g.first (K.τ b), (0 : ZMod N)), map_neg] at old
    rw [← neg_chord (m, ((1 + r : ℤ) : ZMod N)), map_neg]
    push_cast
    rw [← key] at old
    omega
  -- read the window
  have hP : (0 : ℤ) < g.linePeriod c := by
    have := g.blockPos_lt (c := c) m
    omega
  have bm := g.blockPos_lt (c := c) m
  have by' := g.blockPos_lt (c := c) y
  have am := g.abs_runLevel_le c m.1 m.2
  have ay := g.abs_runLevel_le c y.1 y.2
  rw [abs_le, ← hr] at am
  rw [abs_le, ← hr'] at ay
  obtain ⟨k, hk₁, hk₂⟩ : ∃ k : ℤ, g.height c m r ≤ g.height c y (r' + k * N) ∧
      g.height c y (r' + k * N) < g.height c m r + N * g.linePeriod c := by
    refine ⟨-((g.height c y r' - g.height c m r) / (N * g.linePeriod c)), ?_⟩
    have hL : (0 : ℤ) < N * g.linePeriod c := by positivity
    have e := Int.mul_ediv_add_emod (g.height c y r' - g.height c m r) (N * g.linePeriod c)
    have e₁ := Int.emod_nonneg (g.height c y r' - g.height c m r) hL.ne'
    have e₂ := Int.emod_lt_of_pos (g.height c y r' - g.height c m r) hL
    generalize (g.height c y r' - g.height c m r) / (N * g.linePeriod c) = q at e
    have : g.height c y (r' + -q * N) = g.height c y r' - N * g.linePeriod c * q := by
      unfold height
      ring
    omega
  have hcast : (((r' + k * N : ℤ)) : ZMod N) = ((r' : ℤ) : ZMod N) := by simp
  rw [← hcast, cyclic_iff_of_window (g.linePos_eq_height_emod m r)
    (g.linePos_eq_height_emod y (r' + k * N)) (g.linePos_eq_height_emod m (1 + r))
    ⟨le_rfl, by have : 0 < (N : ℤ) * g.linePeriod c := (by positivity); omega⟩ ⟨hk₁, hk₂⟩
    ⟨by unfold height; rw [add_mul]; omega, ?_⟩] at hc2
  swap
  · have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ N by omega) hP.le
    simp only [height, add_mul]
    omega
  have em : g.height c m (1 + r) = g.height c m r + g.linePeriod c := by unfold height; ring
  have hlo : g.height c m r < g.height c y (r' + k * N) := by omega
  have hhi : g.height c y (r' + k * N) < g.height c m r + g.linePeriod c := by omega
  obtain rfl : k = 0 := by
    have a1 : r - 1 < r' + k * N :=
      lt_of_mul_lt_mul_right (by simp only [height, sub_mul] at hlo ⊢; omega) hP.le
    have a2 : r' + k * N < r + 2 :=
      lt_of_mul_lt_mul_right (by simp only [height, add_mul] at hhi ⊢; omega) hP.le
    have b1 : -(1 : ℤ) < k := Int.lt_of_mul_lt_mul_right (a := (N : ℤ)) (by omega) (by omega)
    have b2 : k < 1 := Int.lt_of_mul_lt_mul_right (a := (N : ℤ)) (by omega) (by omega)
    omega
  rw [zero_mul, add_zero] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Lifts which are joined away from the vertex of the loop lie in one window. -/
theorem exists_window (hN : 2 * Fintype.card g.Strands + 2 < N) {s t : g.Strands} {k k' : ℤ}
    {P : g.Strands × ZMod N → ℤ}
    (hs : G.SameVertex c s.over ∧ s.over ≠ c ∧ s.over ≠ G.τ c)
    (ht : G.SameVertex c t.over ∧ t.over ≠ c ∧ t.over ≠ G.τ c) (hsm : s ≠ m) (htm : t ≠ m)
    (hk : k' - k + 1 < N ∧ k - k' + 1 < N)
    (hP : P ∈ AddSubgroup.closure (g.piecesOff N c b))
    (hst : g.IsLinked c (chord (s, (k : ZMod N)) (t, (k' : ZMod N))) P) :
    ∃ j : ℤ, (g.legHeight c m + j * g.linePeriod c < g.height c s k ∧
        g.height c s k < g.legHeight c m + (j + 1) * g.linePeriod c) ∧
      (g.legHeight c m + j * g.linePeriod c < g.height c t k' ∧
        g.height c t k' < g.legHeight c m + (j + 1) * g.linePeriod c) := by
  have hD := H.level_eq hm hleg hN
  set r := g.runLevel c m.1 m.2 with hr
  have hN1 : 1 < N := by omega
  have bm := g.blockPos_lt (c := c) m
  have bs := g.blockPos_lt (c := c) s
  have bt := g.blockPos_lt (c := c) t
  have hP0 : (0 : ℤ) < g.linePeriod c := by omega
  have ne : ∀ {u : g.Strands} (i j : ℤ), G.SameVertex c u.over → u ≠ m →
      g.height c u i ≠ g.legHeight c m + j * g.linePeriod c := fun {u} i j hu hum e => hum (by
    refine g.blockPos_injOn (c := c) hu hleg.1.1 ?_
    have bu := g.blockPos_lt (c := c) u
    simp only [legHeight, height, ← hr] at e
    have e1 : (i - r - j) * g.linePeriod c =
        (g.blockPos c m : ℤ) - g.blockPos c u := by linarith
    have e2 : i - r - j < 1 := Int.lt_of_mul_lt_mul_right (by omega) hP0.le
    have e3 : -1 < i - r - j := Int.lt_of_mul_lt_mul_right (by omega) hP0.le
    rw [show i - r - j = 0 by omega, zero_mul] at e1
    omega)
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : ℤ, g.legHeight c m + j * g.linePeriod c ≤ g.height c s k ∧
      g.height c s k < g.legHeight c m + (j + 1) * g.linePeriod c := by
    refine ⟨(g.height c s k - g.legHeight c m) / g.linePeriod c, ?_⟩
    have e := Int.mul_ediv_add_emod (g.height c s k - g.legHeight c m) (g.linePeriod c)
    have e₁ := Int.emod_nonneg (g.height c s k - g.legHeight c m) hP0.ne'
    have e₂ := Int.emod_lt_of_pos (g.height c s k - g.legHeight c m) hP0
    rw [add_mul, mul_comm ((g.height c s k - g.legHeight c m) / (g.linePeriod c : ℤ))]
    omega
  replace hj₁ := lt_of_le_of_ne hj₁ (ne k j hs.1 hsm).symm
  set A := g.legHeight c m + j * g.linePeriod c with hA
  have eA : A = g.height c m (r + j) := by simp only [hA, legHeight, height, ← hr]; ring
  have eA' : g.legHeight c m + (j + 1) * g.linePeriod c = g.height c m (r + j + 1) := by
    simp only [legHeight, height, ← hr]; ring
  obtain ⟨i, hi₁, hi₂⟩ : ∃ i : ℤ, A ≤ g.height c t (k' + i * N) ∧
      g.height c t (k' + i * N) < A + N * g.linePeriod c := by
    refine ⟨-((g.height c t k' - A) / (N * g.linePeriod c)), ?_⟩
    have hL : (0 : ℤ) < N * g.linePeriod c := by positivity
    have e := Int.mul_ediv_add_emod (g.height c t k' - A) (N * g.linePeriod c)
    have e₁ := Int.emod_nonneg (g.height c t k' - A) hL.ne'
    have e₂ := Int.emod_lt_of_pos (g.height c t k' - A) hL
    generalize (g.height c t k' - A) / (N * g.linePeriod c) = q at e
    have : g.height c t (k' + -q * N) = g.height c t k' - N * g.linePeriod c * q := by
      unfold height
      ring
    omega
  have hper := H.isLinked_period (N := N) hleg ((j + 1 : ℤ) : ZMod N)
  have hmem := H.period_mem (N := N) hm hleg ((j + 1 : ℤ) : ZMod N)
  have hsub : g.piecesOff N c b ⊆ g.liftPieces N c :=
    fun _ ⟨x, y, l, h, hx, _, e⟩ => ⟨x, y, l, h, hx, e⟩
  have key := IsLinked.orderPairing_eq g H.next_target hN1 hst hper
    (AddSubgroup.subset_closure ⟨(s, (k : ZMod N)), (t, (k' : ZMod N)), hs, ht, rfl⟩)
    (AddSubgroup.subset_closure ⟨_, _, hleg.1, hleg.1, rfl⟩)
    (AddSubgroup.closure_mono hsub hP) hmem
  have zero : ∀ {u v : g.Strands} (l : ZMod N), u.SameVertex v → G.SameVertex c u.over →
      u.SameVertex (g.first b) →
      orderPairing (g.linePos c) P (chord (u, l) (v, l)) = 0 := fun {u v} l huv hu hub =>
    orderPairing_eq_zero_of_mem _ (A := g.piecesOff N c b) (B := {chord (u, l) (v, l)})
      (fun _ ⟨x, y, l', hxy, hx, hxb, e⟩ _ hd => by
        obtain rfl : _ = chord (u, l) (v, l) := hd
        subst e
        exact g.orderPairing_liftPiece hxy huv hx hu l' l (Or.inr (Or.inl fun hxu =>
          hxb (g.strandSameVertex_trans hxu hub)))) hP (AddSubgroup.subset_closure rfl)
  rw [map_add (orderPairing (g.linePos c) P),
    zero _ (first_sameVertex hm b (SameVertex.refl K b))
      (hleg.isLinked (N := N) H.next_target 0).1
      (first_sameVertex hm b (SameVertex.refl K b)),
    zero _ (g.strandSameVertex_symm (first_sameVertex hm _ H.sameVertex_τ))
      (by rw [g.over_first]; exact H.sameVertex_base_of H.sameVertex_τ)
      (g.strandSameVertex_trans (g.strandSameVertex_symm (first_sameVertex hm _ H.sameVertex_τ))
        (first_sameVertex hm b (SameVertex.refl K b))), add_zero, hD] at key
  have ht' : g.height c t (k' + i * N) < g.legHeight c m + (j + 1) * g.linePeriod c := by
    by_contra hge
    have hne := ne (k' + i * N) (j + 1) ht.1 htm
    have hne0 := ne (k' + i * N) j ht.1 htm
    have hNP : g.legHeight c m + (j + 1) * g.linePeriod c < A + N * g.linePeriod c := by
      have := mul_lt_mul_of_pos_right (show (1 : ℤ) < N by omega) hP0
      rw [hA, add_mul]
      omega
    have hcast : (((k' + i * N : ℤ)) : ZMod N) = ((k' : ℤ) : ZMod N) := by simp
    have c₁ : ((j + 1 : ℤ) : ZMod N) + (r : ZMod N) = ((r + j + 1 : ℤ) : ZMod N) := by
      push_cast; ring
    have c₂ : ((j + 1 : ℤ) : ZMod N) + ((-1 : ℤ) : ZMod N) + (r : ZMod N) =
        ((r + j : ℤ) : ZMod N) := by
      push_cast; ring
    rw [c₁, c₂, ← hcast] at key
    refine not_cyclic_of_orderPairing _ key ?_ ?_
    · rw [cyclic_iff_of_window (A := A) (g.linePos_eq_height_emod s k)
        (g.linePos_eq_height_emod m (r + j + 1)) (g.linePos_eq_height_emod t (k' + i * N))
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨hi₁, hi₂⟩]
      omega
    · rw [cyclic_iff_of_window (A := A) (g.linePos_eq_height_emod t (k' + i * N))
        (g.linePos_eq_height_emod m (r + j)) (g.linePos_eq_height_emod s k)
        ⟨hi₁, hi₂⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      omega
  have hlo := lt_of_le_of_ne hi₁ (ne (k' + i * N) j ht.1 htm).symm
  obtain rfl : i = 0 := by
    rw [eA] at hlo hj₁
    rw [eA'] at ht' hj₂
    have a1 : k - 2 < k' + i * N := Int.lt_of_mul_lt_mul_right
      (by simp only [height, sub_mul, add_mul] at hlo hj₂ ⊢; omega) hP0.le
    have a2 : k' + i * N < k + 2 := Int.lt_of_mul_lt_mul_right
      (by simp only [height, add_mul] at ht' hj₁ ⊢; omega) hP0.le
    have b1 : -(1 : ℤ) < i := Int.lt_of_mul_lt_mul_right (a := (N : ℤ)) (by omega) (by omega)
    have b2 : i < 1 := Int.lt_of_mul_lt_mul_right (a := (N : ℤ)) (by omega) (by omega)
    omega
  rw [zero_mul, add_zero] at hlo ht'
  exact ⟨j, ⟨hj₁, hj₂⟩, hlo, ht'⟩

end IsLoopOver

end FatMap

end FatGraph

end Surface

end
