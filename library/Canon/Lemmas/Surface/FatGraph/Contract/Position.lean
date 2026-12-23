/-
The strands of a fat map over the two ends of an edge, on a line.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Insert

/-!
# Strands over the two ends of an edge

The strands over the ends of an edge are placed on a line: those over the darts after the edge,
those over the edge, those over its reverse, backwards, and the others.  Chords join the strands
over the edge to their reverses, pieces join strands at one vertex of the subdivided source.

## Main definitions

* `Surface.FatGraph.FatMap.endPos`: the position of a strand.
* `Surface.FatGraph.FatMap.edgeChords`, `Surface.FatGraph.FatMap.innerPieces`: the chords over
  the edge and the pieces inside the edges of the source.
* `Surface.FatGraph.FatMap.IsJoined`: two strands differ by chords and inner pieces.

## Main results

* `Surface.FatGraph.FatMap.orderPairing_piece`: pieces at different vertices do not cross.
* `Surface.FatGraph.FatMap.IsJoined.orderPairing_eq`: sums with the same differences pair like
  their pieces.
* `Surface.FatGraph.FatMap.isJoined_run`: strands along a run over the edge are joined.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {e : G.Dart}

namespace FatMap

variable (g : FatMap K G)

instance : Fintype g.Strands := inferInstanceAs (Fintype ((d : K.Dart) × Fin (g.word d).length))

/-- The number of strands before a strand over its dart. -/
def rank (s : g.Strands) : ℕ :=
  (Finset.univ.filter fun t => g.lt t s).card

theorem rank_lt_card (s : g.Strands) : g.rank s < Fintype.card g.Strands :=
  Finset.card_lt_univ_of_notMem (x := s) (by simp [g.lt_irrefl])

theorem rank_lt_rank {s t : g.Strands} (h : g.lt s t) : g.rank s < g.rank t :=
  Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact g.lt_trans u s t hu h).2 ⟨s, by simp [h], by simp [g.lt_irrefl]⟩

/-- The position of a strand on the line of the ends of the edge `e`. -/
def endPos (e : G.Dart) (s : g.Strands) : ℕ :=
  G.endKey e s.over * Fintype.card g.Strands + g.rank s

theorem endPos_lt_of_endKey_lt (s t : g.Strands) (h : G.endKey e s.over < G.endKey e t.over) :
    g.endPos e s < g.endPos e t := by
  have h1 := g.rank_lt_card s
  have h2 : (G.endKey e s.over + 1) * Fintype.card g.Strands ≤
      G.endKey e t.over * Fintype.card g.Strands := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at h2
  unfold endPos
  omega

theorem lt_iff_endPos (s t : g.Strands) (h : s.over = t.over) :
    g.lt s t ↔ g.endPos e s < g.endPos e t := by
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · have := g.rank_lt_rank hl
    unfold endPos
    rw [h]
    omega
  · by_cases hst : s = t
    · subst hst
      exact absurd hl (_root_.lt_irrefl _)
    · refine (g.lt_total s t h hst).resolve_right fun hl' => ?_
      have := g.rank_lt_rank hl'
      unfold endPos at hl
      rw [h] at hl
      omega

variable (he : G.IsCollapsibleEdge e)

include he

theorem endPos_injOn : Set.InjOn (g.endPos e) {s | G.AtEnds e s.over} := by
  intro s hs t ht h
  have ho : s.over = t.over := by
    refine he.endKey_injOn hs ht ?_
    rcases lt_trichotomy (G.endKey e s.over) (G.endKey e t.over) with k | k | k
    · exact absurd h (g.endPos_lt_of_endKey_lt s t k).ne
    · exact k
    · exact absurd h (g.endPos_lt_of_endKey_lt t s k).ne'
  by_contra hne
  rcases g.lt_total s t ho hne with k | k
  · exact ((g.lt_iff_endPos (e := e) s t ho).1 k).ne h
  · exact ((g.lt_iff_endPos (e := e) t s ho.symm).1 k).ne h.symm

theorem cycBtw_iff_endPos {x y z : g.Strands} (hx : G.AtEnds e x.over)
    (hxy : G.SameVertex x.over y.over) (hxz : G.SameVertex x.over z.over) :
    CycBtw g.lt x y z ↔ Cyclic (g.endPos e) x y z :=
  cycBtw_iff_cyclic he (g.endPos e) (fun s t _ _ h => g.endPos_lt_of_endKey_lt s t h)
    (fun s t _ h => g.lt_iff_endPos s t h) hx hxy hxz

omit he

/-- The chords over the edge `e`. -/
def edgeChords (e : G.Dart) : Set (g.Strands → ℤ) :=
  {U | ∃ s t : g.Strands, s.over = e ∧ s.IsRev t ∧ U = chord s t}

/-- The pieces at the interior points of the edges of the source, at the ends of the edge `e`. -/
def innerPieces (e : G.Dart) : Set (g.Strands → ℤ) :=
  {U | ∃ x y : g.Strands, x.SameVertex y ∧ (x.2 : ℕ) ≠ 0 ∧ G.AtEnds e x.over ∧ U = chord x y}

/-- The difference of the strands is a sum of inner pieces and of chords over the edge. -/
def IsJoined (e : G.Dart) (x y : g.Strands) : Prop :=
  ∃ U ∈ AddSubgroup.closure (g.innerPieces e), ∃ V ∈ AddSubgroup.closure (g.edgeChords e),
    U + V = chord x y

variable {g}

theorem IsJoined.refl (x : g.Strands) : g.IsJoined e x x :=
  ⟨0, zero_mem _, 0, zero_mem _, by rw [chord_self, add_zero]⟩

theorem IsJoined.trans {x y z : g.Strands} (h : g.IsJoined e x y) (h' : g.IsJoined e y z) :
    g.IsJoined e x z := by
  obtain ⟨U, hU, V, hV, h⟩ := h
  obtain ⟨U', hU', V', hV', h'⟩ := h'
  exact ⟨U + U', add_mem hU hU', V + V', add_mem hV hV',
    by rw [← chord_add_chord x y z, ← h, ← h']; abel⟩

theorem IsJoined.symm {x y : g.Strands} (h : g.IsJoined e x y) : g.IsJoined e y x := by
  obtain ⟨U, hU, V, hV, h⟩ := h
  exact ⟨-U, neg_mem hU, -V, neg_mem hV, by rw [← neg_chord x y, ← h]; abel⟩

theorem IsJoined.of_piece {x y : g.Strands} (h : x.SameVertex y) (h0 : (x.2 : ℕ) ≠ 0)
    (hx : G.AtEnds e x.over) : g.IsJoined e x y :=
  ⟨_, AddSubgroup.subset_closure ⟨x, y, h, h0, hx, rfl⟩, 0, zero_mem _, add_zero _⟩

theorem IsJoined.of_chord {x y : g.Strands} (h : x.IsRev y) (hx : G.OnEdge e x.over) :
    g.IsJoined e x y := by
  rcases hx with hx | hx
  · exact ⟨0, zero_mem _, _, AddSubgroup.subset_closure ⟨x, y, hx, h, rfl⟩, zero_add _⟩
  · refine IsJoined.symm ⟨0, zero_mem _, _, AddSubgroup.subset_closure
      ⟨y, x, ?_, g.toWalkMap.isRev_symm h, rfl⟩, zero_add _⟩
    rw [g.toWalkMap.over_of_isRev h, hx, G.τ_τ]

variable (g)

include he

omit he in
theorem orderSign_of_endKey {x y : g.Strands} (h : G.endKey e x.over < G.endKey e y.over) :
    orderSign (g.endPos e) x y = 1 :=
  orderSign_of_lt _ (g.endPos_lt_of_endKey_lt x y h)

/-- Chords do not separate the strands off the edge. -/
theorem orderPairing_chord_single {s t x : g.Strands} (hs : s.over = e) (hst : s.IsRev t)
    (hx : G.AtEnds e x.over) (hxe : ¬ G.OnEdge e x.over) :
    orderPairing (g.endPos e) (chord s t) (point x) = 0 := by
  have ht : t.over = G.τ e := by rw [g.toWalkMap.over_of_isRev hst, hs]
  have k₁ : G.endKey e x.over ≠ G.endKey e s.over := fun h =>
    hxe (Or.inl ((he.endKey_injOn hx (atEnds_of_onEdge (Or.inl hs)) h).trans hs))
  have k₂ : G.endKey e x.over ≠ G.endKey e t.over := fun h =>
    hxe (Or.inr ((he.endKey_injOn hx (atEnds_of_onEdge (Or.inr ht)) h).trans ht))
  have hks : G.endKey e s.over = G.steps e e := by rw [hs, IsCollapsibleEdge.endKey_self]
  have hkt : G.endKey e t.over = G.steps e e + 1 := by rw [ht, IsCollapsibleEdge.endKey_τ]
  simp only [chord, map_sub, LinearMap.sub_apply, orderPairing_single]
  rcases lt_or_gt_of_ne k₁ with k | k
  · rw [orderSign_swap _ x t, orderSign_swap _ x s, g.orderSign_of_endKey (by omega),
      g.orderSign_of_endKey k, sub_self]
  · rw [g.orderSign_of_endKey (y := x) (by omega), g.orderSign_of_endKey k, sub_self]

omit he in
/-- Chords do not cross. -/
theorem orderPairing_chord_edge {s t s' t' : g.Strands} (hs : s.over = e) (hst : s.IsRev t)
    (hs' : s'.over = e) (hst' : s'.IsRev t') :
    orderPairing (g.endPos e) (chord s t) (chord s' t') = 0 := by
  have ht : t.over = G.τ e := by rw [g.toWalkMap.over_of_isRev hst, hs]
  have ht' : t'.over = G.τ e := by rw [g.toWalkMap.over_of_isRev hst', hs']
  have hlt : ∀ {a b : g.Strands}, a.over = e → b.over = G.τ e →
      g.endPos e a < g.endPos e b := fun ha hb =>
    g.endPos_lt_of_endKey_lt _ _ (by
      rw [ha, hb, IsCollapsibleEdge.endKey_self, IsCollapsibleEdge.endKey_τ]; omega)
  rw [orderPairing_chord_chord, orderSign_of_lt _ (hlt hs ht'), orderSign_of_gt _ (hlt hs' ht)]
  by_cases h : s = s'
  · subst h
    rw [g.toWalkMap.isRev_unique hst' hst, orderSign_self, orderSign_self]
    rfl
  rcases g.lt_total s s' (hs.trans hs'.symm) h with hl | hl
  · rw [orderSign_of_lt _ ((g.lt_iff_endPos s s' (hs.trans hs'.symm)).1 hl),
      orderSign_of_gt _ ((g.lt_iff_endPos t' t (ht'.trans ht.symm)).1
        (g.lt_rev s s' t t' hst hst' hl))]
    rfl
  · rw [orderSign_of_gt _ ((g.lt_iff_endPos s' s (hs'.trans hs.symm)).1 hl),
      orderSign_of_lt _ ((g.lt_iff_endPos t t' (ht.trans ht'.symm)).1
        (g.lt_rev s' s t' t hst' hst hl))]
    rfl

/-- Pieces at different vertices of the subdivided source, and inner pieces, do not cross. -/
theorem orderPairing_piece {x y x' y' : g.Strands} (hxy : x.SameVertex y)
    (hxy' : x'.SameVertex y') (hx : G.AtEnds e x.over) (hx' : G.AtEnds e x'.over)
    (h : ¬ x.SameVertex x' ∨ (x.2 : ℕ) ≠ 0) :
    orderPairing (g.endPos e) (chord x y) (chord x' y') = 0 := by
  by_cases e₁ : x = y
  · simp [e₁, chord_self]
  by_cases e₂ : x' = y'
  · simp [e₂, chord_self]
  have hy := g.sameVertex_over hxy
  have hy' := g.sameVertex_over hxy'
  by_cases hs : x.SameVertex x'
  · -- one interior point of an edge has two strands
    have h0 := h.resolve_left (not_not.2 hs)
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
        orderSign_self, orderSign_swap _ x' y']
      omega
    · obtain rfl : x' = y := two hs hxy k (Ne.symm e₁)
      obtain rfl : y' = x := by
        by_contra k'
        exact e₂ (two hs hs' k k')
      rw [orderPairing_chord_chord, orderSign_self, orderSign_self, orderSign_swap _ y' x']
      omega
  · have hyE := (atEnds_congr hy).1 hx
    have hyE' := (atEnds_congr hy').1 hx'
    by_cases hv : G.SameVertex x.over x'.over
    · have hne : ∀ {a b : g.Strands}, G.AtEnds e a.over → G.AtEnds e b.over → a ≠ b →
          g.endPos e a ≠ g.endPos e b := fun ha hb hab k =>
        hab (g.endPos_injOn he ha hb k)
      refine orderPairing_eq_zero_of_not_cyclic _ (hne hx hyE e₁)
        (hne hx hx' fun k => hs (k ▸ g.strandSameVertex_refl x))
        (hne hyE hx' fun k => hs (k ▸ hxy))
        (hne hx hyE' fun k => hs (g.strandSameVertex_symm (k ▸ hxy')))
        (hne hyE hyE' fun k =>
          hs (g.strandSameVertex_trans hxy (g.strandSameVertex_symm (k ▸ hxy'))))
        (fun h₁ h₂ => ?_) fun h₁ h₂ => ?_
      · rw [← g.cycBtw_iff_endPos he hx hv hy] at h₁
        rw [← g.cycBtw_iff_endPos he hyE (hy.symm.trans (hv.trans hy')) hy.symm] at h₂
        exact g.noncrossing x x' y y' hxy hxy' hs h₁ h₂
      · rw [← g.cycBtw_iff_endPos he hx (hv.trans hy') hy] at h₁
        rw [← g.cycBtw_iff_endPos he hyE (hy.symm.trans hv) hy.symm] at h₂
        exact g.noncrossing x y' y x' hxy (g.strandSameVertex_symm hxy')
          (fun k => hs (g.strandSameVertex_trans k (g.strandSameVertex_symm hxy')))
          h₁ h₂
    · -- the two ends of the edge
      have key : ∀ {a b : g.Strands}, G.SameVertex e a.over → G.SameVertex (G.τ e) b.over →
          orderSign (g.endPos e) a b = 1 := fun ha hb => g.orderSign_of_endKey (by
        rw [he.endKey_of_left ha, he.endKey_of_right hb]
        have := steps_le_self ha
        omega)
      rw [orderPairing_chord_chord]
      rcases hx with hl | hl <;> rcases hx' with hl' | hl'
      · exact absurd (hl.symm.trans hl') hv
      · rw [key (hl.trans hy) (hl'.trans hy'), key (hl.trans hy) hl', key hl (hl'.trans hy'),
          key hl hl']
        rfl
      · rw [orderSign_swap _ y' y, orderSign_swap _ x' y, orderSign_swap _ y' x,
          orderSign_swap _ x' x, key (hl'.trans hy') (hl.trans hy), key hl' (hl.trans hy),
          key (hl'.trans hy') hl, key hl' hl]
        rfl
      · exact absurd (hl.symm.trans hl') hv

omit he in
theorem orderPairing_edgeChords {U V : g.Strands → ℤ}
    (hU : U ∈ AddSubgroup.closure (g.edgeChords e))
    (hV : V ∈ AddSubgroup.closure (g.edgeChords e)) :
    orderPairing (g.endPos e) U V = 0 :=
  orderPairing_eq_zero_of_mem _ (A := g.edgeChords e) (B := g.edgeChords e)
    (fun _ ⟨_, _, hs, hst, ha⟩ _ ⟨_, _, hs', hst', hb⟩ => by
      subst ha hb
      exact g.orderPairing_chord_edge hs hst hs' hst') hU hV

theorem orderPairing_innerPieces {U V : g.Strands → ℤ}
    (hU : U ∈ AddSubgroup.closure (g.innerPieces e))
    (hV : V ∈ AddSubgroup.closure (g.innerPieces e)) :
    orderPairing (g.endPos e) U V = 0 :=
  orderPairing_eq_zero_of_mem _ (A := g.innerPieces e) (B := g.innerPieces e)
    (fun _ ⟨_, _, hxy, h0, hx, ha⟩ _ ⟨_, _, hxy', _, hx', hb⟩ => by
      subst ha hb
      exact g.orderPairing_piece he hxy hxy' hx hx' (Or.inr h0)) hU hV

theorem orderPairing_innerPieces_chord {U : g.Strands → ℤ}
    (hU : U ∈ AddSubgroup.closure (g.innerPieces e)) {a b : g.Strands} (hab : a.SameVertex b)
    (ha : G.AtEnds e a.over) : orderPairing (g.endPos e) U (chord a b) = 0 :=
  orderPairing_eq_zero_of_mem _ (A := g.innerPieces e) (B := {chord a b})
    (fun _ ⟨_, _, hxy, h0, hx, hc⟩ _ hd => by
    obtain rfl : _ = chord a b := hd
    subst hc
    exact g.orderPairing_piece he hxy hab hx ha (Or.inr h0)) hU
    (AddSubgroup.subset_closure rfl)

theorem orderPairing_edgeChords_chord {U : g.Strands → ℤ}
    (hU : U ∈ AddSubgroup.closure (g.edgeChords e)) {a b : g.Strands}
    (ha : G.AtEnds e a.over) (ha' : ¬ G.OnEdge e a.over)
    (hb : G.AtEnds e b.over) (hb' : ¬ G.OnEdge e b.over) :
    orderPairing (g.endPos e) U (chord a b) = 0 :=
  orderPairing_eq_zero_of_mem _ (A := g.edgeChords e) (B := {chord a b})
    (fun _ ⟨s, t, hs, hst, hc⟩ _ hd => by
    obtain rfl : _ = chord a b := hd
    subst hc
    rw [show chord a b = point b - point a from rfl, map_sub,
      g.orderPairing_chord_single he hs hst hb hb', g.orderPairing_chord_single he hs hst ha ha',
      sub_zero]) hU
    (AddSubgroup.subset_closure rfl)

/-- Differences of strands off the edge which are sums of pieces, inner pieces and chords pair
like their pieces. -/
theorem IsJoined.orderPairing_eq {x y x' y' a b a' b' : g.Strands}
    (hxy : x.SameVertex y) (hxy' : x'.SameVertex y') (hx : G.AtEnds e x.over)
    (hx' : G.AtEnds e x'.over) (ha : G.AtEnds e a.over) (ha₀ : ¬ G.OnEdge e a.over)
    (hb : G.AtEnds e b.over) (hb₀ : ¬ G.OnEdge e b.over)
    (ha' : G.AtEnds e a'.over) (ha₀' : ¬ G.OnEdge e a'.over)
    (hb' : G.AtEnds e b'.over) (hb₀' : ¬ G.OnEdge e b'.over)
    (hxa : g.IsJoined e x a) (hyb : g.IsJoined e y b) (hxa' : g.IsJoined e x' a')
    (hyb' : g.IsJoined e y' b') :
    orderPairing (g.endPos e) (chord a b) (chord a' b') =
      orderPairing (g.endPos e) (chord x y) (chord x' y') := by
  have split : ∀ {p q r s : g.Strands}, g.IsJoined e p r → g.IsJoined e q s →
      ∃ U ∈ AddSubgroup.closure (g.innerPieces e), ∃ V ∈ AddSubgroup.closure (g.edgeChords e),
        chord p q + U + V = chord r s := by
    rintro p q r s ⟨U, hU, V, hV, h⟩ ⟨U', hU', V', hV', h'⟩
    refine ⟨U' - U, sub_mem hU' hU, V' - V, sub_mem hV' hV, ?_⟩
    calc chord p q + (U' - U) + (V' - V) = chord p q + (U' + V') - (U + V) := by abel
      _ = chord r s := by rw [h, h']; unfold chord; abel
  obtain ⟨U, hU, V, hV, h⟩ := split hxa hyb
  obtain ⟨U', hU', V', hV', h'⟩ := split hxa' hyb'
  rw [← h, ← h', orderPairing_add_add _ (g.orderPairing_edgeChords hV hV')
    (by rw [h']; exact g.orderPairing_edgeChords_chord he hV ha' ha₀' hb' hb₀')
    (by rw [h, orderPairing_swap, g.orderPairing_edgeChords_chord he hV' ha ha₀ hb hb₀,
      neg_zero])]
  simp only [map_add, LinearMap.add_apply, g.orderPairing_innerPieces he hU hU',
    g.orderPairing_innerPieces_chord he hU hxy' hx']
  rw [orderPairing_swap _ U' (chord x y), g.orderPairing_innerPieces_chord he hU' hxy hx]
  omega

omit he

/-- The strand of a dart at a place. -/
def strandAt (d : K.Dart) (i : ℕ) (hi : i < (g.word d).length) : g.Strands :=
  ⟨d, ⟨i, hi⟩⟩

/-- A strand over the edge which is not the last of its dart is joined to the next. -/
theorem isJoined_next {d : K.Dart} {i : ℕ} (hi : i + 1 < (g.word d).length)
    (h : G.OnEdge e (g.word d)[i]) :
    G.AtEnds e (g.strandAt d (i + 1) hi).over ∧
      g.IsJoined e (g.strandAt d i (by omega)) (g.strandAt d (i + 1) hi) := by
  obtain ⟨r, hr⟩ := g.toWalkMap.exists_isRev (g.strandAt d i (by omega))
  have hsv : (g.strandAt d (i + 1) hi).SameVertex r := by
    refine Or.inr ⟨Nat.succ_ne_zero i, Or.inr ⟨hr.1, ?_⟩⟩
    have := hr.2
    simp only [strandAt] at this ⊢
    omega
  have hre : G.OnEdge e r.over := by
    rw [g.toWalkMap.over_of_isRev hr]
    exact OnEdge.τ h
  have hends := (atEnds_congr (g.sameVertex_over hsv)).2 (atEnds_of_onEdge hre)
  exact ⟨hends, (IsJoined.of_chord hr h).trans
    (IsJoined.of_piece hsv (Nat.succ_ne_zero i) hends).symm⟩

/-- Along a run over the edge the strands are joined. -/
theorem isJoined_run {d : K.Dart} {i j : ℕ} (hij : i ≤ j) (hj : j < (g.word d).length)
    (h : ∀ k (hk : k < j), i ≤ k → G.OnEdge e ((g.word d)[k]'(by omega))) :
    (i = j ∨ G.AtEnds e (g.strandAt d i (by omega)).over ∧
      G.AtEnds e (g.strandAt d j hj).over) ∧
      g.IsJoined e (g.strandAt d i (by omega)) (g.strandAt d j hj) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨Or.inl rfl, IsJoined.refl _⟩
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨Or.inl rfl, IsJoined.refl _⟩
    · obtain ⟨h₁, h₂⟩ := g.isJoined_next hj (h j (Nat.lt_succ_self j) (by omega))
      obtain ⟨-, h₄⟩ := ih (by omega) (by omega) fun k hk hik => h k (by omega) hik
      exact ⟨Or.inr ⟨atEnds_of_onEdge (h i (by omega) le_rfl), h₁⟩, h₄.trans h₂⟩

end FatMap

end FatGraph

end Surface

end
