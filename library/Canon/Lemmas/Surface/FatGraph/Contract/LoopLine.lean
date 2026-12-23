/-
The strands of a fat map over the vertex of a monogon, unrolled along the loop.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle
import Canon.Lemmas.Surface.FatGraph.Contract.Position
import Mathlib.Data.ZMod.Basic

/-!
# Strands over the vertex of a monogon

Let the loop `c` be a boundary cycle.  The strands over its vertex are placed on a circle made of
`N` copies of the line which begins with those over `c` and ends with those over its reverse, as in
the `N`-fold cover along the loop.  A chord joins a strand over `c` to its reverse in the copy
before; then chords do not separate strands off the loop, and pieces at different vertices of the
subdivided source do not cross.

## Main definitions

* `Surface.FatGraph.loopKey`, `Surface.FatGraph.loopLevel`: the place of a dart on the line and
  the change of the copy along a dart.
* `Surface.FatGraph.FatMap.linePos`, `Surface.FatGraph.FatMap.height`: the position of a lifted
  strand, and the same without wrapping round.
* `Surface.FatGraph.FatMap.IsLinked`: two sums differ by chords over the loop and inner pieces.

## Main results

* `Surface.FatGraph.FatMap.IsLinked.orderPairing_eq`: linked sums pair alike.
* `Surface.FatGraph.FatMap.isLinked_run`: lifts along a run over the loop are joined.
* `Surface.FatGraph.cyclic_iff_of_window`: the cyclic order of numbers in one window.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

/-- Numbers in one window of length `L` keep their cyclic order modulo `L`. -/
theorem cyclic_iff_of_window {S : Type*} {f : S → ℕ} {L A : ℤ} {a b c : S} {x y z : ℤ}
    (ha : (f a : ℤ) = x % L) (hb : (f b : ℤ) = y % L) (hc : (f c : ℤ) = z % L)
    (hx : A ≤ x ∧ x < A + L) (hy : A ≤ y ∧ y < A + L) (hz : A ≤ z ∧ z < A + L) :
    Cyclic f a b c ↔ (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) := by
  have hL : 0 < L := by omega
  have key : ∀ w, A ≤ w ∧ w < A + L →
      (w < L * (A / L) + L ∧ w % L = w - L * (A / L)) ∨
        (L * (A / L) + L ≤ w ∧ w % L = w - L * (A / L) - L) := fun w hw => by
    have h₁ := Int.mul_ediv_add_emod A L
    have h₂ := Int.emod_nonneg A hL.ne'
    have h₃ := Int.emod_lt_of_pos A hL
    by_cases h : w < L * (A / L) + L
    · refine Or.inl ⟨h, ?_⟩
      rw [show w = w - L * (A / L) + L * (A / L) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      ring
    · refine Or.inr ⟨by omega, ?_⟩
      rw [show w = w - L * (A / L) - L + L * (A / L + 1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      ring
  have kx := key x hx
  have ky := key y hy
  have kz := key z hz
  simp only [Cyclic, ← Int.ofNat_lt, ha, hb, hc]
  omega

variable {G K : FatGraph} {c : G.Dart}

/-- The place of a dart of the vertex of a loop on the line from the loop to its reverse. -/
def loopKey (G : FatGraph) (c d : G.Dart) : ℕ :=
  G.steps c d % G.steps c c

/-- The change of the copy along a dart. -/
def loopLevel (G : FatGraph) (c d : G.Dart) : ℤ :=
  if d = c then -1 else if d = G.τ c then 1 else 0

theorem loopKey_lt (d : G.Dart) : G.loopKey c d < G.steps c c :=
  Nat.mod_lt _ (steps_pos (SameVertex.refl G c))

theorem loopKey_self : G.loopKey c c = 0 :=
  Nat.mod_self _

theorem sameVertex_τ_of_next (hc : G.next c = c) : G.SameVertex c (G.τ c) := by
  have h := sameVertex_τ_next c
  rw [hc] at h
  exact h.symm

theorem loopKey_τ (hc : G.next c = c) :
    G.loopKey c (G.τ c) + 1 = G.steps c c ∧ 0 < G.loopKey c (G.τ c) := by
  have h := steps_add_steps (sameVertex_τ_of_next hc) (G.τ_ne c).symm
  have h1 : G.steps (G.τ c) c = 1 := by
    conv_lhs => arg 3; rw [← hc]
    exact steps_σ_self _
  have hpos := steps_pos (sameVertex_τ_of_next hc)
  rw [loopKey, Nat.mod_eq_of_lt (by omega)]
  omega

theorem loopKey_injOn : Set.InjOn (G.loopKey c) {d | G.SameVertex c d} := by
  intro a ha b hb h
  refine eq_of_steps_eq ha hb ?_
  have := steps_le_self ha
  have := steps_le_self hb
  have := steps_pos ha
  have := steps_pos hb
  simp only [loopKey] at h
  rcases (steps_le_self ha).eq_or_lt with e | e <;> rcases (steps_le_self hb).eq_or_lt with e' | e'
  · rw [e, e']
  · rw [e, Nat.mod_self, Nat.mod_eq_of_lt e'] at h
    omega
  · rw [e', Nat.mod_self, Nat.mod_eq_of_lt e] at h
    omega
  · rwa [Nat.mod_eq_of_lt e, Nat.mod_eq_of_lt e'] at h

theorem btw_iff_loopKey {a b z : G.Dart} (ha : G.SameVertex c a) :
    G.Btw a b z ↔ G.SameVertex c b ∧ G.SameVertex c z ∧ Cyclic (G.loopKey c) a b z :=
  (sameVertex_and_btw_of_index (P := {d | G.SameVertex c d}) (idx := G.loopKey c)
    (L := G.steps c c) (fun d hd => hd.trans (sameVertex_σ d)) (fun d _ => loopKey_lt d)
    loopKey_injOn (fun d hd => by
      simp only [loopKey, steps_σ_right hd, Nat.mod_add_mod]) ha).2 b z

theorem loopKey_ne_of_ne (hc : G.next c = c) {d : G.Dart} (hd : G.SameVertex c d) (h₁ : d ≠ c)
    (h₂ : d ≠ G.τ c) : 0 < G.loopKey c d ∧ G.loopKey c d + 1 < G.steps c c := by
  have hlt := loopKey_lt (c := c) d
  obtain ⟨k, k'⟩ := loopKey_τ hc
  have e₁ : G.loopKey c d ≠ 0 := fun h =>
    h₁ (loopKey_injOn hd (SameVertex.refl G c) (h.trans loopKey_self.symm))
  have e₂ : G.loopKey c d ≠ G.loopKey c (G.τ c) := fun h =>
    h₂ (loopKey_injOn hd (sameVertex_τ_of_next hc) h)
  omega

namespace FatMap

variable (g : FatMap K G)

/-- The length of one copy of the line. -/
def linePeriod (c : G.Dart) : ℕ :=
  G.steps c c * Fintype.card g.Strands

/-- The position of a strand in one copy of the line. -/
def blockPos (c : G.Dart) (s : g.Strands) : ℕ :=
  G.loopKey c s.over * Fintype.card g.Strands + g.rank s

theorem blockPos_lt (s : g.Strands) : g.blockPos c s < g.linePeriod c := by
  have h₁ := g.rank_lt_card s
  have h₂ : (G.loopKey c s.over + 1) * Fintype.card g.Strands ≤
      G.steps c c * Fintype.card g.Strands := Nat.mul_le_mul_right _ (loopKey_lt _)
  rw [Nat.succ_mul] at h₂
  unfold blockPos linePeriod
  omega

theorem blockPos_lt_of_key_lt (s t : g.Strands)
    (h : G.loopKey c s.over < G.loopKey c t.over) : g.blockPos c s < g.blockPos c t := by
  have h1 := g.rank_lt_card s
  have h2 : (G.loopKey c s.over + 1) * Fintype.card g.Strands ≤
      G.loopKey c t.over * Fintype.card g.Strands := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at h2
  unfold blockPos
  omega

theorem lt_iff_blockPos (s t : g.Strands) (h : s.over = t.over) :
    g.lt s t ↔ g.blockPos c s < g.blockPos c t := by
  simp only [blockPos, h]
  refine ⟨fun hl => by have := g.rank_lt_rank hl; omega, fun hl => ?_⟩
  refine (g.lt_total s t h fun e => by simp [e] at hl).resolve_right fun hl' => ?_
  have := g.rank_lt_rank hl'
  omega

theorem blockPos_injOn : Set.InjOn (g.blockPos c) {s | G.SameVertex c s.over} := by
  intro s hs t ht h
  have ho : s.over = t.over := by
    refine loopKey_injOn hs ht ?_
    rcases lt_trichotomy (G.loopKey c s.over) (G.loopKey c t.over) with k | k | k
    · exact absurd h (g.blockPos_lt_of_key_lt s t k).ne
    · exact k
    · exact absurd h (g.blockPos_lt_of_key_lt t s k).ne'
  by_contra hne
  rcases g.lt_total s t ho hne with k | k
  · exact ((g.lt_iff_blockPos (c := c) s t ho).1 k).ne h
  · exact ((g.lt_iff_blockPos (c := c) t s ho.symm).1 k).ne h.symm

theorem cycBtw_iff_blockPos {x y z : g.Strands} (hx : G.SameVertex c x.over)
    (hy : G.SameVertex c y.over) (hz : G.SameVertex c z.over) :
    CycBtw g.lt x y z ↔ Cyclic (g.blockPos c) x y z :=
  cycBtw_iff_cyclic_of_key (key := G.loopKey c) (P := {d | G.SameVertex c d}) loopKey_injOn
    (g.blockPos c) (fun s t _ _ h => g.blockPos_lt_of_key_lt s t h)
    (fun s t _ h => g.lt_iff_blockPos s t h) hx hy hz (hx.symm.trans hy) (hx.symm.trans hz)
    (by rw [btw_iff_loopKey hx]; simp [hy, hz, hx.symm.trans hy, hx.symm.trans hz, Cyclic])

/-- The position of a strand in the copy with an integer number, without wrapping round. -/
def height (c : G.Dart) (s : g.Strands) (k : ℤ) : ℤ :=
  k * g.linePeriod c + g.blockPos c s

theorem blockPos_eq_height_emod (s : g.Strands) (k : ℤ) :
    (g.blockPos c s : ℤ) = g.height c s k % g.linePeriod c := by
  have := g.blockPos_lt (c := c) s
  rw [height, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt] <;> omega

variable {N : ℕ}

/-- The position of a lifted strand. -/
def linePos (c : G.Dart) (p : g.Strands × ZMod N) : ℕ :=
  p.2.val * g.linePeriod c + g.blockPos c p.1

/-- The copy and the dart of a lifted strand. -/
def blockIndex (c : G.Dart) (p : g.Strands × ZMod N) : ℕ :=
  p.2.val * G.steps c c + G.loopKey c p.1.over

theorem linePos_lt_of_blockIndex_lt {p q : g.Strands × ZMod N}
    (h : g.blockIndex c p < g.blockIndex c q) : g.linePos c p < g.linePos c q := by
  have h1 := g.rank_lt_card p.1
  have h2 : (g.blockIndex c p + 1) * Fintype.card g.Strands ≤
      g.blockIndex c q * Fintype.card g.Strands := Nat.mul_le_mul_right _ h
  simp only [blockIndex, Nat.add_mul, Nat.mul_assoc, one_mul] at h2
  unfold linePos blockPos linePeriod
  omega

theorem linePos_eq_height_emod [NeZero N] (s : g.Strands) (k : ℤ) :
    (g.linePos c (s, ((k : ℤ) : ZMod N)) : ℤ) = g.height c s k % (N * g.linePeriod c) := by
  have hb := g.blockPos_lt (c := c) s
  have hv := ZMod.val_intCast (n := N) k
  have hlt : ((k : ℤ) : ZMod N).val < N := ZMod.val_lt _
  have h2 : (((k : ℤ) : ZMod N).val + 1) * g.linePeriod c ≤ N * g.linePeriod c :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.succ_mul] at h2
  have e : g.height c s k = (g.linePos c (s, ((k : ℤ) : ZMod N)) : ℤ) +
      (N * g.linePeriod c) * (k / N) := by
    simp only [height, linePos, Nat.cast_add, Nat.cast_mul, hv]
    conv_lhs => rw [← Int.emod_add_mul_ediv k N]
    ring
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)]
  have : g.linePos c (s, ((k : ℤ) : ZMod N)) < N * g.linePeriod c := by
    simp only [linePos]
    omega
  exact_mod_cast this

variable [NeZero N]

/-- The chords over the loop: a strand over it and the reverse strand in the copy before. -/
def loopChords (N : ℕ) (c : G.Dart) : Set (g.Strands × ZMod N → ℤ) :=
  {U | ∃ (s t : g.Strands) (l : ZMod N), s.over = c ∧ s.IsRev t ∧ U = chord (s, l) (t, l - 1)}

/-- The lifts of pieces at the vertex of the loop. -/
def liftPieces (N : ℕ) (c : G.Dart) : Set (g.Strands × ZMod N → ℤ) :=
  {U | ∃ (x y : g.Strands) (l : ZMod N), x.SameVertex y ∧ G.SameVertex c x.over ∧
    U = chord (x, l) (y, l)}

/-- The lifts of pieces at interior points of edges of the source. -/
def innerLifts (N : ℕ) (c : G.Dart) : Set (g.Strands × ZMod N → ℤ) :=
  {U | ∃ (x y : g.Strands) (l : ZMod N), x.SameVertex y ∧ (x.2 : ℕ) ≠ 0 ∧
    G.SameVertex c x.over ∧ U = chord (x, l) (y, l)}

/-- The differences of lifts of strands at the vertex of the loop and off it. -/
def keptChords (N : ℕ) (c : G.Dart) : Set (g.Strands × ZMod N → ℤ) :=
  {U | ∃ p q : g.Strands × ZMod N, (G.SameVertex c p.1.over ∧ p.1.over ≠ c ∧ p.1.over ≠ G.τ c) ∧
    (G.SameVertex c q.1.over ∧ q.1.over ≠ c ∧ q.1.over ≠ G.τ c) ∧ U = chord p q}

/-- The first sum differs from the second by inner pieces and chords over the loop. -/
def IsLinked (c : G.Dart) (W P : g.Strands × ZMod N → ℤ) : Prop :=
  ∃ U ∈ AddSubgroup.closure (g.innerLifts N c), ∃ V ∈ AddSubgroup.closure (g.loopChords N c),
    P + U + V = W

variable {g}

omit [NeZero N] in
theorem IsLinked.refl (W : g.Strands × ZMod N → ℤ) : g.IsLinked c W W :=
  ⟨0, zero_mem _, 0, zero_mem _, by simp⟩

omit [NeZero N] in
theorem IsLinked.add {W W' P P' : g.Strands × ZMod N → ℤ} (h : g.IsLinked c W P)
    (h' : g.IsLinked c W' P') : g.IsLinked c (W + W') (P + P') := by
  obtain ⟨U, hU, V, hV, rfl⟩ := h
  obtain ⟨U', hU', V', hV', rfl⟩ := h'
  exact ⟨U + U', add_mem hU hU', V + V', add_mem hV hV', by abel⟩

omit [NeZero N] in
theorem IsLinked.neg {W P : g.Strands × ZMod N → ℤ} (h : g.IsLinked c W P) :
    g.IsLinked c (-W) (-P) := by
  obtain ⟨U, hU, V, hV, rfl⟩ := h
  exact ⟨-U, neg_mem hU, -V, neg_mem hV, by abel⟩

omit [NeZero N] in
theorem IsLinked.trans {p q r : g.Strands × ZMod N} (h : g.IsLinked c (chord p q) 0)
    (h' : g.IsLinked c (chord q r) 0) : g.IsLinked c (chord p r) 0 := by
  simpa [chord_add_chord] using h.add h'

omit [NeZero N] in
theorem IsLinked.symm {p q : g.Strands × ZMod N} (h : g.IsLinked c (chord p q) 0) :
    g.IsLinked c (chord q p) 0 := by
  simpa [neg_chord] using h.neg

omit [NeZero N] in
/-- Strands joined to two ends of a piece differ by it. -/
theorem IsLinked.conj {p q a b : g.Strands × ZMod N} (hpa : g.IsLinked c (chord p a) 0)
    (hqb : g.IsLinked c (chord q b) 0) : g.IsLinked c (chord a b) (chord p q) := by
  have h := (hpa.neg.add (IsLinked.refl (c := c) (chord p q))).add hqb
  simpa [neg_chord, chord_add_chord] using h

omit [NeZero N] in
theorem IsLinked.of_piece {x y : g.Strands} (l : ZMod N) (h : x.SameVertex y) (h0 : (x.2 : ℕ) ≠ 0)
    (hx : G.SameVertex c x.over) : g.IsLinked c (chord (x, l) (y, l)) 0 :=
  ⟨_, AddSubgroup.subset_closure ⟨x, y, l, h, h0, hx, rfl⟩, 0, zero_mem _, by simp⟩

omit [NeZero N] in
theorem IsLinked.of_chord {x y : g.Strands} (l : ZMod N) (h : x.IsRev y) (hx : x.over = c) :
    g.IsLinked c (chord (x, l) (y, l - 1)) 0 :=
  ⟨0, zero_mem _, _, AddSubgroup.subset_closure ⟨x, y, l, hx, h, rfl⟩, by simp⟩

variable (g)

omit [NeZero N] in
theorem orderSign_of_blockIndex {p q : g.Strands × ZMod N}
    (h : g.blockIndex c p < g.blockIndex c q) : orderSign (g.linePos c) p q = 1 :=
  orderSign_of_lt _ (g.linePos_lt_of_blockIndex_lt h)

omit [NeZero N] in
theorem orderSign_of_blockIndex_gt {p q : g.Strands × ZMod N}
    (h : g.blockIndex c q < g.blockIndex c p) : orderSign (g.linePos c) p q = -1 :=
  orderSign_of_gt _ (g.linePos_lt_of_blockIndex_lt h)

theorem blockIndex_inj {p q : g.Strands × ZMod N}
    (h : g.blockIndex c p = g.blockIndex c q) :
    p.2 = q.2 ∧ G.loopKey c p.1.over = G.loopKey c q.1.over := by
  have hn : 0 < G.steps c c := steps_pos (SameVertex.refl G c)
  have e₁ := congrArg (· % G.steps c c) h
  have e₂ := congrArg (· / G.steps c c) h
  simp only [blockIndex, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (loopKey_lt _)] at e₁
  simp only [blockIndex, mul_comm _ (G.steps c c), Nat.mul_add_div hn,
    Nat.div_eq_of_lt (loopKey_lt _), add_zero] at e₂
  exact ⟨ZMod.val_injective N e₂, e₁⟩

/-- The two blocks of a chord are next to each other on the circle of copies. -/
theorem blockIndex_chord (hc : G.next c = c) (hN : 1 < N) {s t : g.Strands} (hs : s.over = c)
    (ht : t.over = G.τ c) (l : ZMod N) :
    g.blockIndex c (t, l - 1) + 1 = g.blockIndex c (s, l) ∨
      (g.blockIndex c (s, l) = 0 ∧
        ∀ z : g.Strands × ZMod N, g.blockIndex c z ≤ g.blockIndex c (t, l - 1)) := by
  have hk := (loopKey_τ hc).1
  by_cases hl : l = 0
  · subst hl
    refine Or.inr ⟨by simp [blockIndex, hs, loopKey_self], fun z => ?_⟩
    have h1 := loopKey_lt (c := c) z.1.over
    have h2 : z.2.val * G.steps c c ≤ (N - 1) * G.steps c c :=
      Nat.mul_le_mul_right _ (by have := ZMod.val_lt z.2; omega)
    have h3 : ((0 : ZMod N) - 1).val = N - 1 := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [zero_sub, ZMod.val_neg_one]
      omega
    simp only [blockIndex, ht, h3]
    omega
  · refine Or.inl ?_
    have : Fact (1 < N) := ⟨hN⟩
    have h1 : 1 ≤ l.val := Nat.one_le_iff_ne_zero.2 fun h => hl ((ZMod.val_eq_zero l).1 h)
    have h2 : (l - 1).val = l.val - 1 := by
      rw [ZMod.val_sub (by rwa [ZMod.val_one]), ZMod.val_one]
    simp only [blockIndex, hs, ht, loopKey_self, h2]
    obtain ⟨m, hm⟩ : ∃ m, l.val = m + 1 := ⟨l.val - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, Nat.add_mul, one_mul]
    omega

/-- A chord does not separate two lifts in other blocks. -/
theorem orderPairing_chord_pair (hc : G.next c = c) (hN : 1 < N) {s t : g.Strands}
    (hs : s.over = c) (ht : t.over = G.τ c) (l : ZMod N) {p q : g.Strands × ZMod N}
    (hp : g.blockIndex c p ≠ g.blockIndex c (s, l) ∧
      g.blockIndex c p ≠ g.blockIndex c (t, l - 1))
    (hq : g.blockIndex c q ≠ g.blockIndex c (s, l) ∧
      g.blockIndex c q ≠ g.blockIndex c (t, l - 1)) :
    orderPairing (g.linePos c) (chord (s, l) (t, l - 1)) (chord p q) = 0 := by
  rw [orderPairing_chord_chord]
  rcases g.blockIndex_chord hc hN hs ht l with h | ⟨h, h'⟩
  · have side : ∀ z : g.Strands × ZMod N, g.blockIndex c z ≠ g.blockIndex c (s, l) ∧
        g.blockIndex c z ≠ g.blockIndex c (t, l - 1) →
        orderSign (g.linePos c) (t, l - 1) z = orderSign (g.linePos c) (s, l) z := by
      intro z hz
      rcases lt_or_gt_of_ne hz.1 with k | k
      · rw [g.orderSign_of_blockIndex_gt k, g.orderSign_of_blockIndex_gt (by omega)]
      · rw [g.orderSign_of_blockIndex k, g.orderSign_of_blockIndex (by omega)]
    rw [side p hp, side q hq]
    ring
  · rw [g.orderSign_of_blockIndex_gt (lt_of_le_of_ne (h' q) hq.2),
      g.orderSign_of_blockIndex_gt (lt_of_le_of_ne (h' p) hp.2),
      g.orderSign_of_blockIndex (show g.blockIndex c (s, l) < g.blockIndex c q by omega),
      g.orderSign_of_blockIndex (show g.blockIndex c (s, l) < g.blockIndex c p by omega)]
    rfl

/-- Chords do not cross. -/
theorem orderPairing_loopChord (hc : G.next c = c) (hN : 1 < N) {s t s' t' : g.Strands}
    (hs : s.over = c) (hst : s.IsRev t) (hs' : s'.over = c) (hst' : s'.IsRev t') (l l' : ZMod N) :
    orderPairing (g.linePos c) (chord (s, l) (t, l - 1)) (chord (s', l') (t', l' - 1)) = 0 := by
  have ht : t.over = G.τ c := by rw [g.toWalkMap.over_of_isRev hst, hs]
  have ht' : t'.over = G.τ c := by rw [g.toWalkMap.over_of_isRev hst', hs']
  have hk := loopKey_τ hc
  have hst_ne : ∀ a b : ZMod N, g.blockIndex c (s', a) ≠ g.blockIndex c (t, b) ∧
      g.blockIndex c (t', a) ≠ g.blockIndex c (s, b) := fun a b => by
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := (g.blockIndex_inj e).2 <;>
      simp only [hs, hs', ht, ht', loopKey_self] at this <;> omega
  by_cases hl : l = l'
  · subst hl
    have hp : g.blockIndex c (s', l) = g.blockIndex c (s, l) := by simp [blockIndex, hs, hs']
    have hq : g.blockIndex c (t', l - 1) = g.blockIndex c (t, l - 1) := by
      simp [blockIndex, ht, ht']
    have cross : orderSign (g.linePos c) (s, l) (t', l - 1) =
        -orderSign (g.linePos c) (t, l - 1) (s', l) := by
      rw [← orderSign_swap]
      rcases lt_or_gt_of_ne (hst_ne l (l - 1)).1 with k | k
      · rw [g.orderSign_of_blockIndex k, g.orderSign_of_blockIndex (by omega)]
      · rw [g.orderSign_of_blockIndex_gt k, g.orderSign_of_blockIndex_gt (by omega)]
    rw [orderPairing_chord_chord, cross]
    by_cases h : s = s'
    · subst h
      rw [g.toWalkMap.isRev_unique hst' hst, orderSign_self, orderSign_self]
      ring
    have lift : ∀ {a b : g.Strands} (m : ZMod N), a.over = b.over → g.lt a b →
        orderSign (g.linePos c) (a, m) (b, m) = 1 ∧
          orderSign (g.linePos c) (b, m) (a, m) = -1 := fun {a b} m hab hl => by
      have := (g.lt_iff_blockPos (c := c) a b hab).1 hl
      exact ⟨orderSign_of_lt _ (by simp only [linePos]; omega),
        orderSign_of_gt _ (by simp only [linePos]; omega)⟩
    rcases g.lt_total s s' (hs.trans hs'.symm) h with hl | hl
    · rw [(lift _ (hs.trans hs'.symm) hl).1,
        (lift _ (ht'.trans ht.symm) (g.lt_rev s s' t t' hst hst' hl)).2]
      ring
    · rw [(lift _ (hs'.trans hs.symm) hl).2,
        (lift _ (ht.trans ht'.symm) (g.lt_rev s' s t' t hst' hst hl)).1]
      ring
  · refine g.orderPairing_chord_pair hc hN hs ht l ⟨fun e => ?_, (hst_ne l' (l - 1)).1⟩
      ⟨(hst_ne (l' - 1) l).2, fun e => ?_⟩
    · exact hl (g.blockIndex_inj e).1.symm
    · exact hl (by have := (g.blockIndex_inj e).1; simpa using this.symm)

theorem linePos_injOn : Set.InjOn (g.linePos (N := N) c) {p | G.SameVertex c p.1.over} := by
  rintro ⟨x, l⟩ hx ⟨y, m⟩ hy h
  rcases lt_trichotomy (g.blockIndex c (x, l)) (g.blockIndex c (y, m)) with k | k | k
  · exact absurd h (g.linePos_lt_of_blockIndex_lt k).ne
  · obtain ⟨e, -⟩ := g.blockIndex_inj k
    obtain rfl : l = m := e
    simp only [linePos] at h ⊢
    have h' : g.blockPos c x = g.blockPos c y := Nat.add_left_cancel h
    exact congrArg (·, l) (g.blockPos_injOn (c := c) hx hy h')
  · exact absurd h (g.linePos_lt_of_blockIndex_lt k).ne'

omit [NeZero N] in
theorem cyclic_linePos_iff (l : ZMod N) (a b z : g.Strands) :
    Cyclic (g.linePos c) (a, l) (b, l) (z, l) ↔ Cyclic (g.blockPos c) a b z := by
  simp only [Cyclic, linePos]
  omega

/-- Pieces at different vertices or copies, and inner pieces, do not cross. -/
theorem orderPairing_liftPiece {x y x' y' : g.Strands} (hxy : x.SameVertex y)
    (hxy' : x'.SameVertex y') (hx : G.SameVertex c x.over) (hx' : G.SameVertex c x'.over)
    (l l' : ZMod N) (h : l ≠ l' ∨ ¬ x.SameVertex x' ∨ (x.2 : ℕ) ≠ 0) :
    orderPairing (g.linePos c) (chord (x, l) (y, l)) (chord (x', l') (y', l')) = 0 := by
  by_cases e₁ : x = y
  · simp [e₁, chord_self]
  by_cases e₂ : x' = y'
  · simp [e₂, chord_self]
  by_cases hl : l = l'
  · subst hl
    replace h := h.resolve_left (not_not.2 rfl)
    have hy : G.SameVertex c y.over := hx.trans (g.sameVertex_over hxy)
    have hy' : G.SameVertex c y'.over := hx'.trans (g.sameVertex_over hxy')
    by_cases hs : x.SameVertex x'
    · have h0 := h.resolve_left (not_not.2 hs)
      have two : ∀ {a b : g.Strands}, x.SameVertex a → x.SameVertex b → a ≠ x → b ≠ x → a = b := by
        intro a b ha hb hax hbx
        rcases ha with ⟨k, -⟩ | ⟨-, k | ⟨a₁, a₂⟩⟩
        · exact absurd k h0
        · exact absurd k.symm hax
        rcases hb with ⟨k, -⟩ | ⟨-, k | ⟨b₁, b₂⟩⟩
        · exact absurd k h0
        · exact absurd k.symm hbx
        · exact FatMap.strand_ext (a₁.trans b₁.symm) (by omega)
      have hs' : x.SameVertex y' := g.strandSameVertex_trans hs hxy'
      rcases eq_or_ne x' x with k | k
      · subst k
        rw [two hxy hs' (Ne.symm e₁) (Ne.symm e₂), orderPairing_chord_chord, orderSign_self,
          orderSign_self, orderSign_swap _ (x', l) (y', l)]
        omega
      · obtain rfl : x' = y := two hs hxy k (Ne.symm e₁)
        obtain rfl : y' = x := by
          by_contra k'
          exact e₂ (two hs hs' k k')
        rw [orderPairing_chord_chord, orderSign_self, orderSign_self,
          orderSign_swap _ (y', l) (x', l)]
        omega
    · have hne : ∀ {a b : g.Strands}, G.SameVertex c a.over → G.SameVertex c b.over → a ≠ b →
          g.linePos c (a, l) ≠ g.linePos c (b, l) := fun ha hb hab k =>
        hab (congrArg Prod.fst (g.linePos_injOn ha hb k))
      refine orderPairing_eq_zero_of_not_cyclic _ (hne hx hy e₁)
        (hne hx hx' fun k => hs (k ▸ g.strandSameVertex_refl x))
        (hne hy hx' fun k => hs (k ▸ hxy))
        (hne hx hy' fun k => hs (g.strandSameVertex_symm (k ▸ hxy')))
        (hne hy hy' fun k =>
          hs (g.strandSameVertex_trans hxy (g.strandSameVertex_symm (k ▸ hxy'))))
        (fun h₁ h₂ => ?_) fun h₁ h₂ => ?_
      · rw [g.cyclic_linePos_iff, ← g.cycBtw_iff_blockPos hx hx' hy] at h₁
        rw [g.cyclic_linePos_iff, ← g.cycBtw_iff_blockPos hy hy' hx] at h₂
        exact g.noncrossing x x' y y' hxy hxy' hs h₁ h₂
      · rw [g.cyclic_linePos_iff, ← g.cycBtw_iff_blockPos hx hy' hy] at h₁
        rw [g.cyclic_linePos_iff, ← g.cycBtw_iff_blockPos hy hx' hx] at h₂
        exact g.noncrossing x y' y x' hxy (g.strandSameVertex_symm hxy')
          (fun k => hs (g.strandSameVertex_trans k (g.strandSameVertex_symm hxy')))
          h₁ h₂
  · have hv : l.val ≠ l'.val := fun e => hl (ZMod.val_injective N e)
    have key : ∀ (a b : g.Strands) (i j : ZMod N), i.val < j.val →
        g.blockIndex c (a, i) < g.blockIndex c (b, j) := fun a b i j hij => by
      have h1 := loopKey_lt (c := c) a.over
      have h2 : (i.val + 1) * G.steps c c ≤ j.val * G.steps c c := Nat.mul_le_mul_right _ hij
      rw [Nat.succ_mul] at h2
      simp only [blockIndex]
      omega
    rw [orderPairing_chord_chord]
    rcases lt_or_gt_of_ne hv with k | k
    · simp only [g.orderSign_of_blockIndex (key _ _ _ _ k)]
      rfl
    · simp only [g.orderSign_of_blockIndex_gt (key _ _ _ _ k)]
      rfl

omit [NeZero N] in
theorem innerLifts_subset : g.innerLifts N c ⊆ g.liftPieces N c :=
  fun _ ⟨x, y, l, h, _, hx, e⟩ => ⟨x, y, l, h, hx, e⟩

theorem orderPairing_innerLifts {U P : g.Strands × ZMod N → ℤ}
    (hU : U ∈ AddSubgroup.closure (g.innerLifts N c))
    (hP : P ∈ AddSubgroup.closure (g.liftPieces N c)) :
    orderPairing (g.linePos c) U P = 0 :=
  orderPairing_eq_zero_of_mem _ (A := g.innerLifts N c) (B := g.liftPieces N c)
    (fun _ ⟨_, _, l, hxy, h0, hx, ha⟩ _ ⟨_, _, l', hxy', hx', hb⟩ => by
      subst ha hb
      exact g.orderPairing_liftPiece hxy hxy' hx hx' l l' (Or.inr (Or.inr h0))) hU hP

/-- Linked sums of differences off the loop pair like the sums of pieces. -/
theorem IsLinked.orderPairing_eq (hc : G.next c = c) (hN : 1 < N)
    {W W' P P' : g.Strands × ZMod N → ℤ} (h : g.IsLinked c W P) (h' : g.IsLinked c W' P')
    (hW : W ∈ AddSubgroup.closure (g.keptChords N c))
    (hW' : W' ∈ AddSubgroup.closure (g.keptChords N c))
    (hP : P ∈ AddSubgroup.closure (g.liftPieces N c))
    (hP' : P' ∈ AddSubgroup.closure (g.liftPieces N c)) :
    orderPairing (g.linePos c) W W' = orderPairing (g.linePos c) P P' := by
  have kept : ∀ {V X : g.Strands × ZMod N → ℤ}, V ∈ AddSubgroup.closure (g.loopChords N c) →
      X ∈ AddSubgroup.closure (g.keptChords N c) → orderPairing (g.linePos c) V X = 0 :=
    fun hV hX => orderPairing_eq_zero_of_mem _ (A := g.loopChords N c) (B := g.keptChords N c)
      (fun _ ⟨s, t, l, hs, hst, ha⟩ _ ⟨p, q, hp, hq, hb⟩ => by
        subst ha hb
        have ht : t.over = G.τ c := by rw [g.toWalkMap.over_of_isRev hst, hs]
        have hk := loopKey_τ hc
        have off : ∀ z : g.Strands × ZMod N,
            G.SameVertex c z.1.over ∧ z.1.over ≠ c ∧ z.1.over ≠ G.τ c →
            g.blockIndex c z ≠ g.blockIndex c (s, l) ∧
              g.blockIndex c z ≠ g.blockIndex c (t, l - 1) := fun z hz => by
          obtain ⟨k₁, k₂⟩ := loopKey_ne_of_ne hc hz.1 hz.2.1 hz.2.2
          refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := (g.blockIndex_inj e).2 <;>
            simp only [hs, ht, loopKey_self] at this <;> omega
        exact g.orderPairing_chord_pair hc hN hs ht l (off p hp) (off q hq)) hV hX
  have chords : ∀ {V V' : g.Strands × ZMod N → ℤ}, V ∈ AddSubgroup.closure (g.loopChords N c) →
      V' ∈ AddSubgroup.closure (g.loopChords N c) → orderPairing (g.linePos c) V V' = 0 :=
    fun hV hV' => orderPairing_eq_zero_of_mem _ (A := g.loopChords N c) (B := g.loopChords N c)
      (fun _ ⟨s, t, l, hs, hst, ha⟩ _ ⟨s', t', l', hs', hst', hb⟩ => by
        subst ha hb
        exact g.orderPairing_loopChord hc hN hs hst hs' hst' l l') hV hV'
  obtain ⟨U, hU, V, hV, rfl⟩ := h
  obtain ⟨U', hU', V', hV', rfl⟩ := h'
  rw [orderPairing_add_add _ (chords hV hV') (kept hV hW')
    (by rw [orderPairing_swap, kept hV' hW, neg_zero])]
  simp only [map_add, LinearMap.add_apply, g.orderPairing_innerLifts hU hP',
    g.orderPairing_innerLifts hU
      (AddSubgroup.closure_mono g.innerLifts_subset hU')]
  rw [orderPairing_swap _ U' P, g.orderPairing_innerLifts hU' hP]
  ring

/-- The change of the copy along the first letters of an image. -/
def runLevel (c : G.Dart) (d : K.Dart) (i : ℕ) : ℤ :=
  (((g.word d).take i).map (G.loopLevel c)).sum

theorem runLevel_succ {d : K.Dart} {i : ℕ} (hi : i < (g.word d).length) :
    g.runLevel c d (i + 1) = g.runLevel c d i + G.loopLevel c (g.word d)[i] := by
  simp only [runLevel, List.take_succ_eq_append_getElem hi, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

omit [NeZero N] in
/-- A strand over the loop is joined to the next strand of its dart. -/
theorem isLinked_next (hc : G.next c = c) {d : K.Dart} {i : ℕ} (hi : i + 1 < (g.word d).length)
    (h : (g.word d)[i] = c ∨ (g.word d)[i] = G.τ c) (l : ZMod N) :
    G.SameVertex c (g.strandAt d (i + 1) hi).over ∧
      g.IsLinked c (chord (g.strandAt d i (by omega), l + (g.runLevel c d i : ZMod N))
        (g.strandAt d (i + 1) hi, l + (g.runLevel c d (i + 1) : ZMod N))) 0 := by
  obtain ⟨r, hr⟩ := g.toWalkMap.exists_isRev (g.strandAt d i (by omega))
  have hsv : (g.strandAt d (i + 1) hi).SameVertex r := by
    refine Or.inr ⟨Nat.succ_ne_zero i, Or.inr ⟨hr.1, ?_⟩⟩
    have := hr.2
    simp only [strandAt] at this ⊢
    omega
  have ho : r.over = G.τ (g.word d)[i] := g.toWalkMap.over_of_isRev hr
  have hrc : G.SameVertex c r.over := by
    rcases h with h | h <;> rw [ho, h]
    · exact sameVertex_τ_of_next hc
    · rw [G.τ_τ]
  have hv := hrc.trans (g.sameVertex_over hsv).symm
  refine ⟨hv, ?_⟩
  have piece := (IsLinked.of_piece (l + (g.runLevel c d (i + 1) : ZMod N)) hsv (Nat.succ_ne_zero i)
    hv).symm
  rw [g.runLevel_succ (by omega)] at piece ⊢
  rcases h with h | h
  · refine IsLinked.trans ?_ piece
    have e : G.loopLevel c (g.word d)[i] = -1 := by rw [h, loopLevel, if_pos rfl]
    rw [e]
    push_cast
    rw [← add_assoc, ← sub_eq_add_neg]
    exact IsLinked.of_chord _ hr h
  · refine IsLinked.trans (IsLinked.symm ?_) piece
    have e : G.loopLevel c (g.word d)[i] = 1 := by
      rw [h, loopLevel, if_neg (G.τ_ne c), if_pos rfl]
    rw [e]
    have ho' : r.over = c := by rw [ho, h, G.τ_τ]
    have := IsLinked.of_chord (c := c) (l + (g.runLevel c d i : ZMod N) + 1)
      (g.toWalkMap.isRev_symm hr) ho'
    push_cast
    rw [← add_assoc]
    simpa using this

omit [NeZero N] in
/-- Along a run over the loop the lifts are joined. -/
theorem isLinked_run (hc : G.next c = c) {d : K.Dart} {i j : ℕ} (hij : i ≤ j)
    (hj : j < (g.word d).length)
    (h : ∀ k (hk : k < j), i ≤ k →
      (g.word d)[k]'(by omega) = c ∨ (g.word d)[k]'(by omega) = G.τ c) (l : ZMod N) :
    (i = j ∨ G.SameVertex c (g.strandAt d i (by omega)).over ∧
      G.SameVertex c (g.strandAt d j hj).over) ∧
      g.IsLinked c (chord (g.strandAt d i (by omega), l + (g.runLevel c d i : ZMod N))
        (g.strandAt d j hj, l + (g.runLevel c d j : ZMod N))) 0 := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨Or.inl rfl, by rw [chord_self]; exact IsLinked.refl 0⟩
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨Or.inl rfl, by rw [chord_self]; exact IsLinked.refl 0⟩
    · obtain ⟨h₁, h₂⟩ := g.isLinked_next hc hj (h j (Nat.lt_succ_self j) (by omega)) l
      obtain ⟨h₃, h₄⟩ := ih (by omega) (by omega) fun k hk hik => h k (by omega) hik
      refine ⟨Or.inr ⟨?_, h₁⟩, h₄.trans h₂⟩
      show G.SameVertex c (g.word d)[i]
      rcases h i (by omega) le_rfl with e | e <;> rw [e]
      exact sameVertex_τ_of_next hc

end FatMap

end FatGraph

end Surface

end
