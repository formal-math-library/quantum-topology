/-
The intervals of the shrunk strands and chord ends in the rectangles.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Pieces

/-!
# Positions

With invariant weights the intervals of the images of chord ends lie one after the other inside
the intervals of the chord ends, and the two ends of a chord are glued by the image of the gluing.

* `Surface.FatGraph.FatMap.IsLegal.strandPos_mem`, `Surface.FatGraph.FatMap.IsLegal.strandPos_turn`:
  inner points of images.
* `Surface.FatGraph.FatMap.IsLegal.endPos_mem`, `Surface.FatGraph.FatMap.IsLegal.endPos_mate`:
  ends of chords.
-/

noncomputable section

open Classical Finset

namespace Surface

namespace FatGraph

variable {G : FatGraph}

namespace FatMap

variable {g : FatMap G G} {v : G.Dart → ℝ} {c : ℝ}

variable (g) in
/-- The pieces over the chord ends of the turns of all images, as a finite set. -/
private def takenPieces : Finset (g.Strands × ℕ) :=
  (univ ×ˢ range (2 + ∑ a, G.keyBound a)).filter fun p => p ∈ g.pieces g.takenEnds

variable (g v c) in
/-- The weight of a piece. -/
private def pieceWeight (p : g.Strands × ℕ) : ℝ :=
  if (p.1.2 : ℕ) = 0 then g.weight v c p.1.1 p.2 else v p.1.1

private theorem IsLegal.mem_takenPieces (hg : g.IsLegal) {p : g.Strands × ℕ} :
    p ∈ g.takenPieces ↔ p ∈ g.pieces g.takenEnds := by
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, ?_⟩, h⟩⟩
  rw [mem_range]
  rcases pieces_cases h with ⟨a, r, ha, rfl⟩ | ⟨-, hp⟩
  · have : r < G.keyBound a := (hg.isChordEnd ha).2
    have := single_le_sum (f := G.keyBound) (fun b _ => Nat.zero_le _) (mem_univ a)
    show r < _
    omega
  · rw [hp]
    show 1 < _
    omega

private theorem IsLegal.imageKey_piece (hg : g.IsLegal) {p : g.Strands × ℕ}
    (hp : p ∈ g.pieces g.takenEnds) : g.unit.imageKey p ≠ 0 := by
  show (g.unit.endImage p).2 ≠ 0
  rcases pieces_cases hp with ⟨a, r, ha, rfl⟩ | ⟨h, hp⟩
  · rw [g.unit_endImage_first]
    exact (hg.imageKey_pos ha).ne'
  · rw [hp, g.unit_endImage_inner h]
    exact hg p.1 h 0

private theorem IsLegal.before_key (hg : g.IsLegal) {p p' : g.Strands × ℕ}
    (hp : p ∈ g.pieces g.takenEnds) (hp' : p' ∈ g.pieces g.takenEnds)
    (hb : g.unit.Before p p') :
    g.unit.imageKey p' ≤ g.unit.imageKey p ∧ (g.unit.imageKey p' = g.unit.imageKey p →
      g.unit.Before (g.subdivision.mate p') (g.subdivision.mate p)) :=
  g.unit.imageKey_le_of_before (isNoncrossing_pieces hg.isNoncrossing_takenEnds
      fun _ => hg.isChordEnd) (isChordEnd_pieces fun _ => hg.isChordEnd)
    (mate_mem_pieces fun _ => hg.mate_mem) hp hp' (hg.imageKey_piece hp) (hg.imageKey_piece hp') hb

private theorem before_iff {p p' : g.Strands × ℕ} :
    g.unit.Before p p' ↔ g.lt p.1 p'.1 ∨ (p.1 = p'.1 ∧ p'.2 < p.2) := by
  rw [Before, g.unit_lt_first]

private theorem before_asymm {p p' : g.Strands × ℕ} (h : g.unit.Before p p') :
    ¬ g.unit.Before p' p := by
  rw [before_iff] at h ⊢
  rintro (h' | ⟨e', h'⟩) <;> rcases h with h | ⟨e, h⟩
  · exact g.lt_asymm h h'
  · exact g.lt_irrefl _ (e ▸ h')
  · exact g.lt_irrefl _ (e' ▸ h)
  · exact _root_.lt_asymm h h'

private theorem before_total {p p' : g.Strands × ℕ} (ho : p.1.over = p'.1.over) (hne : p ≠ p') :
    g.unit.Before p p' ∨ g.unit.Before p' p := by
  simp only [before_iff]
  by_cases h : p.1 = p'.1
  · rcases lt_trichotomy p.2 p'.2 with h' | h' | h'
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact absurd (Prod.ext h h') hne
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  · exact (g.lt_total _ _ ho h).imp Or.inl Or.inl

/-- The weights of the pieces at one strand fill its width. -/
private theorem IsLegal.sum_fiber (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    (hsum : ∀ h, ∑ s ∈ univ.filter (fun s : g.Strands => s.over = h), v s.1 = c * v h)
    (t : g.Strands) :
    ∑ p ∈ g.takenPieces.filter (fun p => p.1 = t), g.pieceWeight v c p = v t.1 := by
  by_cases ht : (t.2 : ℕ) = 0
  · obtain ⟨a, rfl⟩ : ∃ a, t = g.first a := ⟨t.1, g.eq_first ht⟩
    refine Eq.trans ?_ (hg.sum_weight hv hc hsum a)
    refine sum_bij_ne_zero (fun p _ _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp _
      obtain ⟨hp, hps⟩ := mem_filter.1 hp
      rw [hg.mem_takenPieces] at hp
      rcases p with ⟨s, r⟩
      simp only at hps
      subst hps
      exact mem_range.2 (hg.isChordEnd (first_mem_pieces.1 hp)).2
    · intro p hp _ q hq _ e
      exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) e
    · intro r _ hne
      have hr : (a, r) ∈ g.takenEnds := not_not.1 fun h => hne (weight_eq_zero hv hc h)
      exact ⟨(g.first a, r), mem_filter.2 ⟨hg.mem_takenPieces.2 (first_mem_pieces.2 hr), rfl⟩,
        by simpa [pieceWeight, first] using hne, rfl⟩
    · intro p hp _
      rw [pieceWeight, (mem_filter.1 hp).2, if_pos (show ((g.first a).2 : ℕ) = 0 from rfl)]
      rfl
  · rw [show g.takenPieces.filter (fun p => p.1 = t) = {(t, 1)} from ?_, sum_singleton,
      pieceWeight, if_neg (show ((t, 1).1.2 : ℕ) ≠ 0 from ht)]
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hg.mem_takenPieces.2
      (inner_mem_pieces ht), rfl⟩, fun p hp => ?_⟩
    obtain ⟨hp, hpt⟩ := mem_filter.1 hp
    rcases pieces_cases (hg.mem_takenPieces.1 hp) with ⟨a, r, -, rfl⟩ | ⟨-, he⟩
    · exact absurd (congrArg (fun s : g.Strands => (s.2 : ℕ)) hpt.symm) ht
    · rw [he, hpt]

/-- **The weight of a chord end is the sum over the pieces which go to it.** -/
private theorem IsLegal.sum_to (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c) (h : G.Dart)
    (q : ℕ) :
    ∑ p ∈ g.takenPieces.filter (fun p => g.unit.endImage p = (h, q)), g.pieceWeight v c p =
      c * g.weight v c h q := by
  rw [hg.weight_invariant hv hc h q, ← sum_filter_add_sum_filter_not
    (g.takenPieces.filter fun p => g.unit.endImage p = (h, q)) (fun p => (p.1.2 : ℕ) ≠ 0)]
  congr 1
  · refine sum_bij' (fun p _ => p.1) (fun s _ => (s, 1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter] at hp
      rcases pieces_cases (hg.mem_takenPieces.1 hp.1.1) with ⟨a, r, -, rfl⟩ | ⟨hs, he⟩
      · exact absurd rfl hp.2
      · rw [he, g.unit_endImage_inner hs, Prod.mk.injEq] at hp
        simpa using ⟨hs, hp.1.2⟩
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact ⟨⟨hg.mem_takenPieces.2 (inner_mem_pieces hs.1),
        by rw [g.unit_endImage_inner hs.1, hs.2.1, hs.2.2]⟩, hs.1⟩
    · intro p hp
      simp only [mem_filter] at hp
      rcases pieces_cases (hg.mem_takenPieces.1 hp.1.1) with ⟨a, r, -, rfl⟩ | ⟨-, he⟩
      · exact absurd rfl hp.2
      · exact he.symm
    · exact fun s _ => rfl
    · intro p hp
      rw [pieceWeight, if_neg (mem_filter.1 hp).2]
  · rw [sum_sigma']
    refine sum_bij_ne_zero (fun p _ _ => (⟨p.1.1, p.2⟩ : (_ : G.Dart) × ℕ)) ?_ ?_ ?_ ?_
    · intro p hp _
      simp only [mem_filter, not_not] at hp
      rcases pieces_cases (hg.mem_takenPieces.1 hp.1.1) with ⟨a, r, ha, rfl⟩ | ⟨hs, -⟩
      · rw [g.unit_endImage_first, endImage, Prod.mk.injEq] at hp
        exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hp.1.2.1⟩,
          mem_filter.2 ⟨mem_range.2 (hg.isChordEnd ha).2, hp.1.2.2⟩⟩
      · exact absurd hp.2 hs
    · intro p hp _ p' hp' _ e
      simp only [mem_filter, not_not] at hp hp'
      refine Prod.ext ?_ (congrArg (fun x : (_ : G.Dart) × ℕ => x.2) e)
      rw [g.eq_first hp.2, g.eq_first hp'.2, congrArg Sigma.fst e]
    · rintro ⟨a, r⟩ hm hne
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_range] at hm
      have hr : (a, r) ∈ g.takenEnds := not_not.1 fun h' => hne (weight_eq_zero hv hc h')
      refine ⟨(g.first a, r), ?_, by simpa [pieceWeight, first] using hne, rfl⟩
      simp only [mem_filter, not_not]
      exact ⟨⟨hg.mem_takenPieces.2 (first_mem_pieces.2 hr), by
        rw [g.unit_endImage_first, endImage, hm.1, hm.2.2]⟩, rfl⟩
    · intro p hp _
      rw [pieceWeight, if_pos (not_not.1 (mem_filter.1 hp).2)]

/-- The sum of the weights before a piece, by the strands. -/
private theorem IsLegal.sum_before_eq (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    (hsum : ∀ h, ∑ s ∈ univ.filter (fun s : g.Strands => s.over = h), v s.1 = c * v h)
    {s : g.Strands} {r : ℕ} :
    ∑ p ∈ g.takenPieces.filter (fun p => g.unit.Before p (s, r)), g.pieceWeight v c p =
      c * g.strandPos v c s +
        ∑ p ∈ g.takenPieces.filter (fun p => p.1 = s ∧ r < p.2), g.pieceWeight v c p := by
  rw [← sum_filter_add_sum_filter_not (g.takenPieces.filter fun p => g.unit.Before p (s, r))
    (fun p => g.lt p.1 s), strandPos, mul_div_cancel₀ _ (one_pos.trans hc).ne']
  congr 1
  · rw [filter_filter, sum_congr rfl fun t _ => (hg.sum_fiber hv hc hsum t).symm,
      sum_fiberwise_eq_sum_filter g.takenPieces (univ.filter fun t => g.lt t s) Prod.fst]
    refine sum_congr (filter_congr fun p _ => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, before_iff]
    exact ⟨And.right, fun h => ⟨Or.inl h, h⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter, before_iff]
    constructor
    · rintro ⟨⟨hp, hb⟩, hl⟩
      exact ⟨hp, hb.resolve_left hl⟩
    · rintro ⟨hp, he, hr⟩
      exact ⟨⟨hp, Or.inr ⟨he, hr⟩⟩, fun hl => g.lt_irrefl s (he ▸ hl)⟩

/-- The weights before a piece: the larger keys, and the earlier pieces of its own chord. -/
private theorem IsLegal.sum_before_split (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    {p : g.Strands × ℕ} (hp : p ∈ g.pieces g.takenEnds) :
    ∑ q ∈ g.takenPieces.filter (fun q => g.unit.Before q p), g.pieceWeight v c q =
      c * G.sideStart (g.weight v c) (g.unit.endImage p) +
        ∑ q ∈ g.takenPieces.filter (fun q => g.unit.endImage q = g.unit.endImage p ∧
          g.unit.Before q p), g.pieceWeight v c q := by
  set h := (g.unit.endImage p).1 with hh
  set k := (g.unit.endImage p).2 with hk
  have hov : p.1.over = h := (g.over_unit_first p.1).symm
  have hbound : ∀ q ∈ g.takenPieces, g.unit.imageKey q < G.keyBound (g.unit.endImage q).1 := by
    intro q hq
    have hq' := hg.mem_takenPieces.1 hq
    exact ((g.unit.endImage_spec (isChordEnd_pieces (fun _ => hg.isChordEnd) _ hq')).2
      (hg.imageKey_piece hq')).1.2
  rw [sideStart, mul_sum, sum_congr rfl fun q _ => (hg.sum_to hv hc h q).symm]
  simp_rw [← hh, ← hk]
  have hfib : ∀ q : ℕ, g.takenPieces.filter (fun p => g.unit.endImage p = (h, q)) =
      (g.takenPieces.filter fun p => (g.unit.endImage p).1 = h).filter
        fun p => g.unit.imageKey p = q := fun q => by
    ext p
    simp only [endImage, mem_filter, Prod.mk.injEq]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨mem_filter.2 ⟨h₁, h₂⟩, h₃⟩,
      fun ⟨h₁, h₃⟩ => ⟨(mem_filter.1 h₁).1, (mem_filter.1 h₁).2, h₃⟩⟩
  simp only [hfib, sum_fiberwise_eq_sum_filter (g.takenPieces.filter fun p =>
    (g.unit.endImage p).1 = h) (Ioo k (G.keyBound h)) (fun p => g.unit.imageKey p)]
  rw [← sum_filter_add_sum_filter_not (g.takenPieces.filter fun q => g.unit.Before q p)
    (fun q => g.unit.imageKey q ≠ k)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter, mem_Ioo]
    constructor
    · rintro ⟨⟨hq, hb⟩, hne⟩
      have ho : (g.unit.endImage q).1 = h := by
        rcases hb with hb | ⟨hb, -⟩
        · exact g.unit.lt_over _ _ hb
        · exact congrArg (fun s => Strand.over (g.unit.first s)) hb
      refine ⟨⟨hq, ho⟩, lt_of_le_of_ne ((hg.before_key (hg.mem_takenPieces.1 hq) hp hb).1)
        (Ne.symm hne), ho ▸ hbound q hq⟩
    · rintro ⟨⟨hq, ho⟩, hlt, -⟩
      refine ⟨⟨hq, ?_⟩, hlt.ne'⟩
      have hne : q ≠ p := fun e => hlt.ne' (e ▸ rfl)
      refine (before_total ?_ hne).resolve_right fun hb =>
        absurd (hg.before_key hp (hg.mem_takenPieces.1 hq) hb).1 (not_le.2 hlt)
      rw [hov, ← ho]
      exact (g.over_unit_first q.1).symm
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter, not_not]
    constructor
    · rintro ⟨⟨hq, hb⟩, he⟩
      refine ⟨hq, Prod.ext ?_ he, hb⟩
      rcases hb with hb | ⟨hb, -⟩
      · exact g.unit.lt_over _ _ hb
      · exact congrArg (fun s => Strand.over (g.unit.first s)) hb
    · rintro ⟨hq, he, hb⟩
      exact ⟨⟨hq, hb⟩, congrArg Prod.snd he⟩

variable (g v c) in
/-- The height of a piece. -/
private def piecePos (p : g.Strands × ℕ) : ℝ :=
  (∑ q ∈ g.takenPieces.filter (fun q => g.unit.Before q p), g.pieceWeight v c q) / c

/-- **A piece lies inside the interval of its image.** -/
private theorem IsLegal.piecePos_mem (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    {p : g.Strands × ℕ} (hp : p ∈ g.pieces g.takenEnds) :
    G.sideStart (g.weight v c) (g.unit.endImage p) ≤ g.piecePos v c p ∧
      g.piecePos v c p + g.pieceWeight v c p / c ≤
        G.sideStart (g.weight v c) (g.unit.endImage p) +
          g.weight v c (g.unit.endImage p).1 (g.unit.endImage p).2 := by
  have h0 : 0 < c := one_pos.trans hc
  have hnn : ∀ q, 0 ≤ g.pieceWeight v c q := fun q => by
    unfold pieceWeight
    split_ifs
    exacts [weight_nonneg hv hc _ _, (hv _).le]
  rw [piecePos, hg.sum_before_split hv hc hp, add_div, mul_div_cancel_left₀ _ h0.ne']
  refine ⟨le_add_of_nonneg_right (div_nonneg (sum_nonneg fun q _ => hnn q) h0.le), ?_⟩
  rw [add_assoc, ← add_div, add_le_add_iff_left, div_le_iff₀ h0, mul_comm,
    ← hg.sum_to hv hc, add_comm, ← sum_insert (a := p) (fun h => (before_asymm
      (mem_filter.1 h).2.2 (mem_filter.1 h).2.2))]
  refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => hnn q
  rcases mem_insert.1 hq with rfl | hq
  · exact mem_filter.2 ⟨hg.mem_takenPieces.2 hp, rfl⟩
  · exact mem_filter.2 ⟨(mem_filter.1 hq).1, (mem_filter.1 hq).2.1⟩

private theorem IsLegal.pieceWeight_mate (hg : g.IsLegal) (hvτ : ∀ d, v (G.τ d) = v d)
    {p : g.Strands × ℕ} (hp : p ∈ g.pieces g.takenEnds) :
    g.pieceWeight v c (g.subdivision.mate p) = g.pieceWeight v c p := by
  rcases pieces_cases hp with ⟨a, r, ha, rfl⟩ | ⟨h, he⟩
  · rw [g.mate_first, pieceWeight, pieceWeight,
      if_pos (show ((g.first (G.mate (a, r)).1).2 : ℕ) = 0 from rfl),
      if_pos (show ((g.first a).2 : ℕ) = 0 from rfl)]
    exact hg.weight_mate hvτ (hg.isChordEnd ha)
  · rw [he, mate_inner h, pieceWeight, pieceWeight,
      if_neg (show ((g.nextStrand p.1).2 : ℕ) ≠ 0 from (g.nextStrand_spec h).2.2.1),
      if_neg (show (p.1.2 : ℕ) ≠ 0 from h), (g.nextStrand_spec h).2.2.2.1, hvτ]

/-- **The two pieces of a chord are glued by the image of the gluing.** -/
private theorem IsLegal.piecePos_mate (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    (hvτ : ∀ d, v (G.τ d) = v d) {p : g.Strands × ℕ} (hp : p ∈ g.pieces g.takenEnds) :
    g.piecePos v c p + g.piecePos v c (g.subdivision.mate p) + g.pieceWeight v c p / c =
      G.sideStart (g.weight v c) (g.unit.endImage p) +
        G.sideStart (g.weight v c) (G.mate (g.unit.endImage p)) +
        g.weight v c (g.unit.endImage p).1 (g.unit.endImage p).2 := by
  have h0 : c ≠ 0 := (one_pos.trans hc).ne'
  have hce := isChordEnd_pieces (g := g) (fun _ => hg.isChordEnd)
  have hmm := mate_mem_pieces (g := g) (fun _ => hg.mate_mem)
  have himg : ∀ q ∈ g.pieces g.takenEnds,
      g.unit.endImage (g.subdivision.mate q) = G.mate (g.unit.endImage q) := fun q hq =>
    ((g.unit.endImage_spec (hce q hq)).2 (hg.imageKey_piece hq)).2
  have hto := hg.sum_to hv hc (g.unit.endImage p).1 (g.unit.endImage p).2
  -- the earlier pieces at the other end are the later ones at this end
  have hlater : ∑ q ∈ g.takenPieces.filter (fun q =>
        g.unit.endImage q = g.unit.endImage (g.subdivision.mate p) ∧
          g.unit.Before q (g.subdivision.mate p)), g.pieceWeight v c q =
      ∑ q ∈ g.takenPieces.filter (fun q => g.unit.endImage q = g.unit.endImage p ∧
        g.unit.Before p q), g.pieceWeight v c q := by
    have key : ∀ q ∈ g.pieces g.takenEnds, g.unit.endImage q = g.unit.endImage p →
        g.unit.Before p q → g.unit.Before (g.subdivision.mate q) (g.subdivision.mate p) :=
      fun q hq he hb => (hg.before_key hp hq hb).2 (congrArg Prod.snd he)
    refine sum_bij' (fun q _ => g.subdivision.mate q) (fun q _ => g.subdivision.mate q)
      ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq, he, hb⟩ := mem_filter.1 hq
      have hq' := hg.mem_takenPieces.1 hq
      refine mem_filter.2 ⟨hg.mem_takenPieces.2 (hmm q hq'), ?_, ?_⟩
      · rw [himg q hq', he, ← himg _ (hmm p hp), mate_mate (hce p hp)]
      · have := (hg.before_key hq' (hmm p hp) hb).2 (congrArg Prod.snd he).symm
        rwa [mate_mate (hce p hp)] at this
    · intro q hq
      obtain ⟨hq, he, hb⟩ := mem_filter.1 hq
      have hq' := hg.mem_takenPieces.1 hq
      exact mem_filter.2 ⟨hg.mem_takenPieces.2 (hmm q hq'),
        by rw [himg q hq', himg p hp, he], key q hq' he hb⟩
    · exact fun q hq => mate_mate (hce q (hg.mem_takenPieces.1 (mem_filter.1 hq).1))
    · exact fun q hq => mate_mate (hce q (hg.mem_takenPieces.1 (mem_filter.1 hq).1))
    · exact fun q hq => (hg.pieceWeight_mate hvτ (hg.mem_takenPieces.1 (mem_filter.1 hq).1)).symm
  -- earlier pieces, the piece and later pieces make up the chord end
  have hall : (∑ q ∈ g.takenPieces.filter (fun q => g.unit.endImage q = g.unit.endImage p ∧
        g.unit.Before q p), g.pieceWeight v c q) +
      (∑ q ∈ g.takenPieces.filter (fun q => g.unit.endImage q = g.unit.endImage p ∧
        g.unit.Before p q), g.pieceWeight v c q) + g.pieceWeight v c p =
      c * g.weight v c (g.unit.endImage p).1 (g.unit.endImage p).2 := by
    have hmem : p ∈ g.takenPieces.filter (fun q => g.unit.endImage q = g.unit.endImage p) :=
      mem_filter.2 ⟨hg.mem_takenPieces.2 hp, rfl⟩
    rw [← hto, ← sum_erase_add _ _ hmem,
      ← sum_filter_add_sum_filter_not ((g.takenPieces.filter _).erase p)
        (fun q => g.unit.Before q p)]
    congr 2 <;>
      · refine sum_congr ?_ fun _ _ => rfl
        ext q
        simp only [mem_filter, mem_erase, ne_eq]
        constructor
        · rintro ⟨hq, he, hb⟩
          refine ⟨⟨fun e => ?_, hq, he⟩, ?_⟩
          · exact before_asymm (e ▸ hb) (e ▸ hb)
          · first
              | exact hb
              | exact before_asymm hb
        · rintro ⟨⟨hne, hq, he⟩, hb⟩
          refine ⟨hq, he, ?_⟩
          first
            | exact hb
            | exact (before_total ((g.over_unit_first q.1).symm.trans
                ((congrArg Prod.fst he).trans (g.over_unit_first p.1))) hne).resolve_left hb
  rw [piecePos, piecePos, hg.sum_before_split hv hc hp, hg.sum_before_split hv hc (hmm p hp),
    hlater, himg p hp]
  field_simp
  linarith [hall]

private theorem IsLegal.piecePos_first (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    (hsum : ∀ h, ∑ s ∈ univ.filter (fun s : g.Strands => s.over = h), v s.1 = c * v h)
    (a : G.Dart) (r : ℕ) :
    g.piecePos v c (g.first a, r) =
      g.strandPos v c (g.first a) + G.sideStart (g.weight v c) (a, r) / c := by
  rw [piecePos, hg.sum_before_eq hv hc hsum, add_div,
    mul_div_cancel_left₀ _ (one_pos.trans hc).ne']
  congr 2
  rw [sideStart]
  refine sum_bij_ne_zero (fun p _ _ => p.2) ?_ ?_ ?_ ?_
  · intro p hp _
    obtain ⟨hp, hs, hr⟩ := mem_filter.1 hp
    rcases p with ⟨s, r'⟩
    simp only at hs hr
    subst hs
    exact mem_Ioo.2 ⟨hr, (hg.isChordEnd (first_mem_pieces.1 (hg.mem_takenPieces.1 hp))).2⟩
  · intro p hp _ q hq _ e
    exact Prod.ext ((mem_filter.1 hp).2.1.trans (mem_filter.1 hq).2.1.symm) e
  · intro r' hr' hne
    have h' : (a, r') ∈ g.takenEnds := not_not.1 fun h => hne (weight_eq_zero hv hc h)
    exact ⟨(g.first a, r'), mem_filter.2 ⟨hg.mem_takenPieces.2 (first_mem_pieces.2 h'), rfl,
      (mem_Ioo.1 hr').1⟩, by simpa [pieceWeight, first] using hne, rfl⟩
  · intro p hp _
    obtain ⟨-, hs, -⟩ := mem_filter.1 hp
    rw [pieceWeight, hs, if_pos (show ((g.first a).2 : ℕ) = 0 from rfl)]
    rfl

private theorem IsLegal.piecePos_inner (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    (hsum : ∀ h, ∑ s ∈ univ.filter (fun s : g.Strands => s.over = h), v s.1 = c * v h)
    {s : g.Strands} (hs : (s.2 : ℕ) ≠ 0) :
    g.piecePos v c (s, 1) = g.strandPos v c s := by
  rw [piecePos, hg.sum_before_eq hv hc hsum, sum_eq_zero, add_zero,
    mul_div_cancel_left₀ _ (one_pos.trans hc).ne']
  intro p hp
  obtain ⟨hp, he, hr⟩ := mem_filter.1 hp
  rcases pieces_cases (hg.mem_takenPieces.1 hp) with ⟨a, r, -, rfl⟩ | ⟨-, h1⟩
  · exact absurd (congrArg (fun s : g.Strands => (s.2 : ℕ)) he.symm) hs
  · rw [h1] at hr
    exact absurd hr (_root_.lt_irrefl _)

variable (hg : g.IsLegal) (hv : G.IsLength v) (hc : 1 < c)
  (hsum : ∀ h, ∑ s ∈ univ.filter (fun s : g.Strands => s.over = h), v s.1 = c * v h)

include hg hv hc hsum

/-- A strand lies in the interval of its chord. -/
theorem IsLegal.strandPos_mem {s : g.Strands} (hs : (s.2 : ℕ) ≠ 0) :
    let e := (s.over, g.turnKey s (g.nextStrand s))
    G.sideStart (g.weight v c) e ≤ g.strandPos v c s ∧
      g.strandPos v c s + v s.1 / c ≤ G.sideStart (g.weight v c) e + g.weight v c e.1 e.2 := by
  have h := hg.piecePos_mem hv.1 hc (inner_mem_pieces (E := g.takenEnds) hs)
  rwa [hg.piecePos_inner hv.1 hc hsum hs, g.unit_endImage_inner hs, pieceWeight,
    if_neg (show ((s, 1).1.2 : ℕ) ≠ 0 from hs)] at h

/-- The two strands at an inner point are glued to each other by the chord. -/
theorem IsLegal.strandPos_turn {s : g.Strands} (hs : (s.2 : ℕ) ≠ 0) :
    let e := (s.over, g.turnKey s (g.nextStrand s))
    g.strandPos v c s + g.strandPos v c (g.nextStrand s) + v s.1 / c =
      G.sideStart (g.weight v c) e + G.sideStart (g.weight v c) (G.mate e) +
        g.weight v c e.1 e.2 := by
  have h := hg.piecePos_mate hv.1 hc hv.2 (inner_mem_pieces (E := g.takenEnds) hs)
  rwa [mate_inner hs, hg.piecePos_inner hv.1 hc hsum hs,
    hg.piecePos_inner hv.1 hc hsum (g.nextStrand_spec hs).2.2.1, g.unit_endImage_inner hs,
    pieceWeight, if_neg (show ((s, 1).1.2 : ℕ) ≠ 0 from hs)] at h

/-- The shrunk interval of a chord end lies in the interval of its image. -/
theorem IsLegal.endPos_mem {a : G.Dart} {r : ℕ} (ha : (a, r) ∈ g.takenEnds) :
    let e := g.endImage (a, r)
    let p := g.strandPos v c (g.first a) + G.sideStart (g.weight v c) (a, r) / c
    G.sideStart (g.weight v c) e ≤ p ∧
      p + g.weight v c a r / c ≤ G.sideStart (g.weight v c) e + g.weight v c e.1 e.2 := by
  have h := hg.piecePos_mem hv.1 hc (first_mem_pieces.2 ha)
  rwa [hg.piecePos_first hv.1 hc hsum, g.unit_endImage_first, pieceWeight,
    if_pos (show ((g.first a, r).1.2 : ℕ) = 0 from rfl)] at h

/-- The shrunk intervals of the two ends of a chord are glued to each other by its image. -/
theorem IsLegal.endPos_mate {a : G.Dart} {r : ℕ} (ha : (a, r) ∈ g.takenEnds) :
    let e := g.endImage (a, r)
    let b := G.mate (a, r)
    g.strandPos v c (g.first a) + G.sideStart (g.weight v c) (a, r) / c +
        (g.strandPos v c (g.first b.1) + G.sideStart (g.weight v c) b / c) +
        g.weight v c a r / c =
      G.sideStart (g.weight v c) e + G.sideStart (g.weight v c) (G.mate e) +
        g.weight v c e.1 e.2 := by
  have h := hg.piecePos_mate hv.1 hc hv.2 (first_mem_pieces.2 ha)
  rwa [g.mate_first, hg.piecePos_first hv.1 hc hsum, hg.piecePos_first hv.1 hc hsum,
    g.unit_endImage_first, pieceWeight,
    if_pos (show ((g.first a, r).1.2 : ℕ) = 0 from rfl)] at h

end FatMap

end FatGraph

end Surface

end
