/-
Images of tracks run round the monogons.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Monogon
import Canon.Lemmas.Surface.FatGraph.Efficient.Track

/-!
# Tracks round monogons

Every chord end of positive weight is followed by another one in the image of some track of one
chord, and the image of the boundary segment after a cusp runs along the segment after the image
cusp with the chords of the corners.  So high images of single chords run round every monogon.

* `Surface.FatGraph.FatMap.GluingData.exists_followed`: chord ends followed by others.
* `Surface.FatGraph.FatMap.GluingData.exists_face_infix_imageTrack`: images of segments.
* `Surface.FatGraph.FatMap.GluingData.exists_hasFace`: a chord which comes to run round a
  monogon.
-/

noncomputable section

open scoped Classical

namespace Surface

/-- A short part of a concatenation of blocks lies in two neighbouring ones. -/
theorem exists_adjacent_infix {α β : Type*} (f : α → List β) (μ : β → ℝ) (hμ : ∀ b, 0 ≤ μ b)
    (P : List β) : ∀ Q : List α, (∀ a ∈ Q, (P.map μ).sum < ((f a).map μ).sum) → Q ≠ [] →
      P <:+: Q.flatMap f →
      (∃ a ∈ Q, P <:+: f a) ∨ ∃ a b, [a, b] <:+: Q ∧ P <:+: f a ++ f b := by
  intro Q
  induction Q with
  | nil => exact fun _ h => absurd rfl h
  | cons a Q ih =>
    rintro hlt - ⟨s, t, hst⟩
    rw [List.flatMap_cons, List.append_assoc] at hst
    rcases List.append_eq_append_iff.1 hst with ⟨z, hfa, hz⟩ | ⟨z, rfl, hz⟩
    · -- the part starts in the first block
      rcases List.append_eq_append_iff.1 hz with ⟨z', hz', -⟩ | ⟨z', rfl, hz'⟩
      · exact .inl ⟨a, List.mem_cons_self, s, z', by rw [hfa, hz', List.append_assoc]⟩
      · rcases Q with - | ⟨b, Q⟩
        · rw [List.flatMap_nil] at hz'
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hz'.symm
          exact .inl ⟨a, List.mem_cons_self, s, [], by simp [hfa]⟩
        rw [List.flatMap_cons] at hz'
        rcases List.append_eq_append_iff.1 hz'.symm with ⟨y, hy, -⟩ | ⟨y, hy, -⟩
        · -- it would contain the second block
          exact .inr ⟨a, b, ⟨[], Q, rfl⟩, s, y, by rw [hfa, hy]; simp⟩
        · exfalso
          have h := hlt b (by simp)
          rw [hy, List.map_append, List.map_append, List.sum_append, List.sum_append] at h
          have h1 : (0 : ℝ) ≤ (z.map μ).sum := List.sum_nonneg (by simp [hμ])
          have h2 : (0 : ℝ) ≤ (y.map μ).sum := List.sum_nonneg (by simp [hμ])
          linarith
    · rcases eq_or_ne Q [] with rfl | hQ
      · rw [List.flatMap_nil] at hz
        simp only [List.nil_eq, List.append_eq_nil_iff] at hz
        obtain ⟨-, rfl, -⟩ := hz
        exact .inl ⟨a, List.mem_cons_self, List.nil_infix⟩
      rcases ih (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) hQ
          ⟨z, t, by rw [hz, List.append_assoc]⟩ with ⟨b, hb, h⟩ | ⟨b, b', hb, h⟩
      · exact .inl ⟨b, List.mem_cons_of_mem _ hb, h⟩
      · exact .inr ⟨b, b', hb.trans (List.suffix_cons a Q).isInfix, h⟩

namespace FatGraph

variable {G : FatGraph}

/-- The chord ends over the corners along a boundary cycle after a dart. -/
def cornerTrack (G : FatGraph) (c : G.Dart) (n : ℕ) : List (G.Dart × ℕ) :=
  (G.boundarySegment c n).map fun b => (G.τ b, 1)

theorem one_le_valence (a : G.Dart) : 1 ≤ G.valence a :=
  steps_pos (SameVertex.refl G a)

theorem mateDart_τ_one (b : G.Dart) : G.mateDart (G.τ b, 1) = G.next b := by
  rw [mateDart_of_le (one_le_valence _), pow_one]
  rfl

theorem length_boundarySegment (c : G.Dart) (n : ℕ) : (G.boundarySegment c n).length = n := by
  simp [boundarySegment]

theorem getElem_boundarySegment (c : G.Dart) (n i : ℕ) (h : i < (G.boundarySegment c n).length) :
    (G.boundarySegment c n)[i] = G.next^[i + 1] c := by
  simp [boundarySegment]

namespace FatMap

variable {g : FatMap G G}

/-- The face of `c` appears in a list of chord ends. -/
def HasFace (c : G.Dart) (n : ℕ) (T : List (G.Dart × ℕ)) : Prop :=
  ∃ r, G.cornerTrack c (n - 1) ++ [(G.τ c, r)] <:+: T

theorem HasFace.of_infix {c : G.Dart} {n : ℕ} {T T' : List (G.Dart × ℕ)} (h : HasFace c n T)
    (hT : T <:+: T') : HasFace c n T' :=
  h.imp fun _ hr => hr.trans hT

theorem map_imageTrack (T : List (G.Dart × ℕ)) :
    (g.imageTrack T).map (fun e => G.τ e.1) = T.flatMap fun e => g.word (G.τ e.1) := by
  rw [imageTrack, List.map_flatMap]
  exact List.flatMap_congr fun e _ => g.map_imageBlock e

theorem iterate_imageTrack_append (T T' : List (G.Dart × ℕ)) (k : ℕ) :
    g.imageTrack^[k] (T ++ T') = g.imageTrack^[k] T ++ g.imageTrack^[k] T' := by
  induction k generalizing T T' with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, imageTrack_append, ih]; rfl

theorem iterate_imageTrack_eq_flatMap (T : List (G.Dart × ℕ)) (k : ℕ) :
    g.imageTrack^[k] T = T.flatMap fun e => g.imageTrack^[k] [e] := by
  induction T with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; simp only [ih]; rfl
  | cons e T ih => rw [List.flatMap_cons, ← ih, ← iterate_imageTrack_append, List.singleton_append]

/-- Images keep infixes. -/
theorem isInfix_iterate_imageTrack {P T : List (G.Dart × ℕ)} (h : P <:+: T) (k : ℕ) :
    g.imageTrack^[k] P <:+: g.imageTrack^[k] T := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨g.imageTrack^[k] s, g.imageTrack^[k] t, by simp only [iterate_imageTrack_append]⟩

/-- The key of the last chord end has no effect on the other chord ends of the images. -/
theorem exists_iterate_imageTrack_eq (a : G.Dart) (r r' : ℕ) (k : ℕ) :
    ∃ S b q q', g.imageTrack^[k] [(a, r)] = S ++ [(b, q)] ∧
      g.imageTrack^[k] [(a, r')] = S ++ [(b, q')] := by
  induction k with
  | zero => exact ⟨[], a, r, r', rfl, rfl⟩
  | succ k ih =>
    obtain ⟨S, b, q, q', h, h'⟩ := ih
    refine ⟨g.imageTrack S ++ (g.imageBlock (b, q)).dropLast, (g.first b).over,
      g.imageKey (b, q), g.imageKey (b, q'), ?_, ?_⟩
    · rw [Function.iterate_succ_apply', h, imageTrack_append]
      simp [imageTrack, imageBlock, endImage]
    · rw [Function.iterate_succ_apply', h', imageTrack_append]
      simp [imageTrack, imageBlock, endImage]

variable (g)

/-- Outermost strands turn to the next dart with the key one. -/
theorem turnKey_eq_one {x y : g.Strands} (h0 : g.turnKey x y ≠ 0) (hv : G.σ x.over = y.over)
    (hx : ∀ t, ¬ g.lt x t) (hy : ∀ t, ¬ g.lt t y) : g.turnKey x y = 1 := by
  have hs : G.steps x.over y.over = 1 := by rw [← hv, steps_σ_self]
  by_cases hm : x.over ∈ G.marked
  · have hf : g.IsFree x y := by
      intro u _ hb
      rcases hb with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨he, hne, hv', -⟩ | ⟨-, -, h⟩
      · exact absurd h.2.2.2.2 (by
          have := steps_pos h.1
          omega)
      · exact hx u h
      · exact hy u h
      · -- the vertex has one dart only
        obtain ⟨i, hi⟩ := hv'.exists_nat_pow_eq
        refine hne (Eq.trans ?_ hi)
        rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (hv.trans he)]
      · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
        exacts [hx u h, hy u h, hx u h]
    rw [g.turnKey_of_isFree hm hf] at h0 ⊢
    rw [arcLen] at h0 ⊢
    split_ifs at h0 ⊢
    · exact absurd rfl h0
    · exact hs
  · rw [g.turnKey_of_notMem hm] at h0 ⊢
    split_ifs at h0 ⊢
    · exact absurd rfl h0
    · exact hs

/-- The same for the image of a chord at a marked vertex. -/
theorem arcLen_eq_one {x y : g.Strands} (h0 : g.arcLen x y ≠ 0) (hv : G.σ x.over = y.over) :
    g.arcLen x y = 1 := by
  rw [arcLen] at h0 ⊢
  split_ifs at h0 ⊢
  · exact absurd rfl h0
  · rw [← hv, steps_σ_self]

variable {g}

theorem forall_not_lt_of_isRev {s x : g.Strands} (h : x.IsRev s) (hs : ∀ t, ¬ g.lt t s) :
    ∀ t, ¬ g.lt x t := fun t ht =>
  hs (g.strandRev t) (g.lt_rev x t s (g.strandRev t) h ⟨rfl, by
    have := t.2.2
    show (t.2 : ℕ) + ((g.word t.1).length - 1 - t.2) + 1 = _
    omega⟩ ht)

theorem over_eq_of_isRev {s x : g.Strands} (h : x.IsRev s) : x.over = G.τ s.over := by
  obtain ⟨a, ⟨i, hi⟩⟩ := x
  obtain ⟨b, ⟨j, hj⟩⟩ := s
  obtain ⟨rfl, h⟩ := h
  simp only [Strand.over, g.word_τ, revWalk, Fin.getElem_fin, List.getElem_map,
    List.getElem_reverse, G.τ_τ]
  congr 1
  simp only at h
  omega

namespace GluingData

variable (D : g.GluingData) {e : G.Dart × ℕ}

include D in
/-- Two chord ends of consecutive outermost strands which follow along the boundary. -/
theorem snd_eq_one_of_outer : ∀ (L : List G.Dart) (b : G.Dart) (r : ℕ),
    (L ++ [b]).IsChain (fun u v => G.next u = v) → (∀ u ∈ L, 0 < D.x (G.τ u) 1) →
    (((L ++ [b]).flatMap g.strandList).zip
        (g.imageTrack (L.map (fun u => (G.τ u, 1)) ++ [(G.τ b, r)]))).IsChain
      fun p p' => (∀ t, ¬ g.lt t p.1) → (∀ t, ¬ g.lt t p'.1) →
        G.next p.1.over = p'.1.over → p.2.2 = 1 := by
  have block : ∀ (u : G.Dart) (q : ℕ), ((g.strandList u).zip (g.imageBlock (G.τ u, q))).IsChain
      fun p p' => (∀ t, ¬ g.lt t p.1) → (∀ t, ¬ g.lt t p'.1) →
        G.next p.1.over = p'.1.over → p.2.2 = 1 := by
    intro u q
    have hl := g.length_word_reverse u
    refine List.isChain_iff_getElem.2 fun i hi hs hs' hov => ?_
    simp only [List.length_zip, strandList, imageBlock, List.length_map, List.length_finRange,
      List.length_append, List.length_singleton] at hi
    simp only [List.getElem_zip] at hs hs' hov ⊢
    set x : g.Strands := ⟨G.τ u, ⟨(g.word (G.τ u)).length - 1 - i, by omega⟩⟩
    have hx0 : (x.2 : ℕ) ≠ 0 := by
      show (g.word (G.τ u)).length - 1 - i ≠ 0
      omega
    have hget : (g.imageBlock (G.τ u, q))[i]'(by simp [imageBlock]; omega) =
        (Strand.over x, g.turnKey x (g.nextStrand x)) := by
      simp [imageBlock, show i < (g.word (G.τ u)).length - 1 by omega, x]
    rw [hget]
    have hst : ∀ j (hj : j < (g.word u).length),
        (g.strandList u)[j]'(by simpa [strandList] using hj) = ⟨u, ⟨j, hj⟩⟩ := fun j hj => by
      simp [strandList]
    have hrev : x.IsRev ((g.strandList u)[i]'(by simp [strandList]; omega)) := by
      rw [hst i (by omega)]
      exact ⟨(G.τ_τ u).symm, by simp only [x]; omega⟩
    have hnext : g.nextStrand x = (g.strandList u)[i + 1]'(by simp [strandList]; omega) := by
      rw [show g.nextStrand x = g.strandCross x hx0 from dif_neg hx0, hst (i + 1) (by omega)]
      refine strand_ext (G.τ_τ u) ?_
      simp only [strandCross, x]
      omega
    refine g.turnKey_eq_one (fun h0 => (D.turn_mate x hx0).1.ne' (D.x_eq_zero _ _ (.inl h0)))
      ?_ (forall_not_lt_of_isRev hrev hs) (hnext ▸ hs')
    rw [hnext, ← hov, over_eq_of_isRev hrev]
    rfl
  intro L
  induction L with
  | nil =>
    intro b r _ _
    simpa [imageTrack] using block b r
  | cons u L ih =>
    intro b r hL hpos
    have hrest := ih b r hL.tail fun v hv => hpos v (List.mem_cons_of_mem _ hv)
    have hlen : (g.strandList u).length = (g.imageBlock (G.τ u, 1)).length := by
      have hn := List.length_pos_of_ne_nil (g.word_ne_nil u)
      simp [strandList, imageBlock, g.length_word_reverse]
      omega
    rw [List.cons_append, List.map_cons, List.cons_append, List.flatMap_cons, imageTrack,
      List.flatMap_cons, List.zip_append hlen]
    refine List.isChain_append.2 ⟨block u 1, hrest, fun p hp p' hp' hs hs' hov => ?_⟩
    obtain ⟨v, hv, hvh⟩ : ∃ v, G.next u = v ∧ v ∈ (L ++ [b]).head? := by
      rcases L with - | ⟨v, L⟩
      · exact ⟨b, (List.isChain_cons_cons.1 hL).1, rfl⟩
      · exact ⟨v, (List.isChain_cons_cons.1 hL).1, rfl⟩
    -- the pairs on both sides of the corner
    have hp2 : p.2 = g.endImage (G.τ u, 1) ∧ p.1.1 = u ∧
        (p.1.2 : ℕ) = (g.word p.1.1).length - 1 := by
      have hn := List.length_pos_of_ne_nil (g.word_ne_nil u)
      have hl := g.length_word_reverse u
      have hz : ((g.strandList u).zip (g.imageBlock (G.τ u, 1))).getLast? =
          some (⟨u, ⟨(g.word u).length - 1, by omega⟩⟩, g.endImage (G.τ u, 1)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by
          simp [strandList, imageBlock]; omega), List.getElem_zip]
        simp only [List.length_zip, strandList, List.length_map, List.length_finRange, imageBlock,
          List.length_append, List.length_singleton]
        refine congrArg some (Prod.ext (by simp; omega) ?_)
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rw [hz] at hp
      obtain rfl := Option.some.inj hp
      exact ⟨rfl, rfl, rfl⟩
    have hp'1 : p'.1 = g.first v := by
      have hhead : ((L ++ [b]).flatMap g.strandList).head? = some (g.first v) := by
        obtain ⟨M, hM⟩ := List.head?_eq_some_iff.1 hvh
        rw [hM, List.flatMap_cons, List.head?_append_of_ne_nil _ (by
          simp [strandList, g.word_ne_nil]), strandList, List.head?_map, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by simpa using List.length_pos_of_ne_nil (g.word_ne_nil v))]
        simp [first]
      rcases h : ((L ++ [b]).flatMap g.strandList).zip
          (List.flatMap g.imageBlock (L.map (fun u => (G.τ u, 1)) ++ [(G.τ b, r)])) with
        - | ⟨q, Z⟩
      · rw [h] at hp'
        simp at hp'
      · rw [h] at hp'
        obtain rfl : q = p' := by simpa using hp'
        have := congrArg (List.map Prod.fst) h
        rw [List.map_fst_zip] at this
        · rw [this] at hhead
          simpa using hhead
        · refine le_of_eq ?_
          have e := congrArg List.length
            (map_imageTrack (g := g) (L.map (fun u => (G.τ u, 1)) ++ [(G.τ b, r)]))
          rw [List.length_map, imageTrack] at e
          rw [e]
          simp [List.length_flatMap, List.flatMap_append, List.flatMap_map, strandList,
            G.τ_τ]
    obtain ⟨hpend, hpu, hpi⟩ := hp2
    have hrev : (g.first (G.τ u)).IsRev p.1 := by
      refine ⟨by simp [first, hpu, G.τ_τ], ?_⟩
      have hn := List.length_pos_of_ne_nil (g.word_ne_nil u)
      simp only [first, g.length_word_reverse]
      rw [hpi, hpu]
      omega
    have hmate : G.mateDart (G.τ u, 1) = v := (mateDart_τ_one u).trans hv
    have hσ : G.σ (g.first (G.τ u)).over = (g.first (G.mateDart (G.τ u, 1))).over := by
      rw [hmate, ← hp'1, ← hov, over_eq_of_isRev hrev]
      rfl
    have hk := D.imageKey_ne_zero (e := (G.τ u, 1)) (hpos u List.mem_cons_self)
    rw [hpend]
    show g.imageKey (G.τ u, 1) = 1
    by_cases hm : G.τ u ∈ G.marked
    · rw [g.imageKey_of_le (e := (G.τ u, 1)) hm (one_le_valence _)] at hk ⊢
      exact g.arcLen_eq_one hk hσ
    · rw [g.imageKey_of_notMem (e := (G.τ u, 1)) hm] at hk ⊢
      exact g.turnKey_eq_one hk hσ (forall_not_lt_of_isRev hrev hs) (by rwa [hmate, ← hp'1])

variable {D}

/-- The chord ends over the corners of a segment form a track with any last chord. -/
theorem isTrack_cornerTrack {c : G.Dart} {n : ℕ} (hpos : ∀ e ∈ G.cornerTrack c n, 0 < D.x e.1 e.2)
    {r : ℕ} (hr : 0 < D.x (G.τ (G.next^[n + 1] c)) r) :
    D.IsTrack (G.cornerTrack c n ++ [(G.τ (G.next^[n + 1] c), r)]) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact hpos e he
    · rw [List.mem_singleton.1 he]
      exact hr
  · refine List.isChain_iff_getElem.2 fun i hi => ?_
    simp only [List.length_append, cornerTrack, List.length_map, length_boundarySegment,
      List.length_singleton] at hi
    rw [List.getElem_append_left (by simp [cornerTrack, length_boundarySegment]; omega)]
    simp only [cornerTrack, List.getElem_map, getElem_boundarySegment, mateDart_τ_one]
    rw [← Function.iterate_succ_apply' G.next]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [List.getElem_append_left (by simp [length_boundarySegment]; omega)]
      simp [getElem_boundarySegment, G.τ_τ]
    · obtain rfl : i + 1 = n := by omega
      simp [length_boundarySegment, G.τ_τ]

/-- The image of the segment after a cusp runs along the segment after the image cusp. -/
theorem exists_face_infix_imageTrack {c : G.Dart} (hc : c ∈ D.cusps)
    (hper : G.next^[D.segLen c] c = c) {r : ℕ}
    (h : D.IsTrack (G.cornerTrack c (D.segLen c - 1) ++ [(G.τ c, r)])) :
    ∃ r', G.cornerTrack (D.cuspMap c) (D.segLen (D.cuspMap c) - 1) ++ [(G.τ (D.cuspMap c), r')] <:+:
      g.imageTrack (G.cornerTrack c (D.segLen c - 1) ++ [(G.τ c, r)]) := by
  set c' := D.cuspMap c
  set n := D.segLen c
  set n' := D.segLen c'
  have hn := (D.segLen_spec c hc).1
  have hn' := (D.segLen_spec c' (D.bijOn_cuspMap.mapsTo hc)).1
  have hper' : G.next^[n'] c' = c' := by
    rw [← D.cuspMap_next c hc, hper]
  have hseg : G.boundarySegment c n = G.boundarySegment c (n - 1) ++ [c] := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm] at hper ⊢
    rw [boundarySegment, List.range_succ, List.map_append, List.map_singleton, hper]
    rfl
  have hkey := D.snd_eq_one_of_outer (G.boundarySegment c (n - 1)) c r
    (by
      rw [← hseg]
      refine List.isChain_iff_getElem.2 fun i hi => ?_
      rw [getElem_boundarySegment, getElem_boundarySegment, ← Function.iterate_succ_apply' G.next])
    (fun u hu => h.1 (G.τ u, 1) (List.mem_append_left _ (List.mem_map_of_mem hu)))
  change (_ : List (g.Strands × (G.Dart × ℕ))).IsChain _ at hkey
  rw [← hseg] at hkey
  rw [show (G.boundarySegment c (n - 1)).map (fun u => (G.τ u, 1)) = G.cornerTrack c (n - 1)
    from rfl] at hkey
  set T := g.imageTrack (G.cornerTrack c (n - 1) ++ [(G.τ c, r)]) with hT
  -- the darts of the image are those under the strands of the segment
  have hmap : T.map (fun e => G.τ e.1) =
      ((G.boundarySegment c n).flatMap g.strandList).map Strand.over := by
    rw [hT, map_imageTrack, hseg, List.map_flatMap]
    simp only [map_over_strandList, cornerTrack, List.flatMap_append, List.flatMap_map, G.τ_τ,
      List.flatMap_singleton]
  rw [D.segment_eq c hc] at hkey hmap
  obtain ⟨hmin, hrest⟩ := D.rest_outer c hc
  set A := D.forth c
  set R := D.rest c
  set B := D.back (G.next^[n] c)
  have hlenR : R.length = n' := by
    have := congrArg List.length hrest
    rwa [List.length_map, length_boundarySegment] at this
  have hlenT : T.length = A.length + R.length + B.length := by
    have := congrArg List.length hmap
    simpa [List.length_append, add_assoc] using this
  have hover : ∀ i (hi : i < n'), G.τ (T[A.length + i]'(by omega)).1 = G.next^[i + 1] c' ∧
      (R[i]'(by omega)).over = G.next^[i + 1] c' := by
    intro i hi
    have h1 : (R[i]'(by omega)).over = G.next^[i + 1] c' := by
      have := List.getElem_map Strand.over (l := R) (i := i) (h := by simp; omega)
      rw [List.getElem_of_eq hrest, getElem_boundarySegment] at this
      exact this.symm
    refine ⟨?_, h1⟩
    have h2 := List.getElem_map (fun e : G.Dart × ℕ => G.τ e.1) (l := T) (i := A.length + i)
      (h := by simp; omega)
    rw [List.getElem_of_eq hmap, List.getElem_map] at h2
    rw [← h2, List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp [h1]
  refine ⟨(T[A.length + (n' - 1)]'(by omega)).2, T.take A.length, T.drop (A.length + n'), ?_⟩
  have hmid : (T.drop A.length).take n' =
      G.cornerTrack c' (n' - 1) ++ [(G.τ c', (T[A.length + (n' - 1)]'(by omega)).2)] := by
    refine List.ext_getElem (by simp [cornerTrack, length_boundarySegment]; omega) fun i h₁ h₂ => ?_
    simp only [List.length_take, List.length_drop] at h₁
    have hi : i < n' := by omega
    rw [List.getElem_take, List.getElem_drop]
    obtain ⟨ho, -⟩ := hover i hi
    have hfst : (T[A.length + i]'(by omega)).1 = G.τ (G.next^[i + 1] c') := by
      rw [← ho, G.τ_τ]
    rcases Nat.lt_or_ge i (n' - 1) with hlt | hge
    · rw [List.getElem_append_left (by simp [cornerTrack, length_boundarySegment]; omega)]
      simp only [cornerTrack, List.getElem_map, getElem_boundarySegment]
      refine Prod.ext hfst ?_
      have hch := List.isChain_iff_getElem.1 hkey (A.length + i) (by simp; omega)
      simp only [List.getElem_zip] at hch
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at hch
      simp only [add_tsub_cancel_left, add_assoc] at hch
      refine hch (hmin _ (List.getElem_mem _)) (hmin _ (List.getElem_mem _)) ?_
      rw [(hover i hi).2, (hover (i + 1) (by omega)).2, ← Function.iterate_succ_apply' G.next]
    · obtain rfl : i = n' - 1 := by omega
      rw [List.getElem_append_right (by simp [cornerTrack, length_boundarySegment])]
      simp only [List.getElem_singleton]
      refine Prod.ext ?_ rfl
      rw [hfst, show n' - 1 + 1 = n' by omega, hper']
  rw [← hmid, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-! ### Every chord end occurs inside an image -/

variable (D)

include D in
/-- Every chord end of positive weight is an iterated image of a turn. -/
theorem exists_iterate_turnEnd {a : G.Dart} {r : ℕ} (h : 0 < D.x a r) :
    ∃ (s : g.Strands) (k : ℕ), (s.2 : ℕ) ≠ 0 ∧ g.endImage^[k] (g.turnEnd s) = (a, r) := by
  let ok : G.Dart × ℕ → Prop := fun e =>
    ∃ (s : g.Strands) (k : ℕ), (s.2 : ℕ) ≠ 0 ∧ g.endImage^[k] (g.turnEnd s) = e
  let E : Finset (G.Dart × ℕ) := (Finset.univ.sigma fun a => Finset.range (G.keyBound a)).image
    fun p => (p.1, p.2)
  have hE : ∀ {e : G.Dart × ℕ}, 0 < D.x e.1 e.2 → e ∈ E := fun {e} he => by
    exact Finset.mem_image.2 ⟨⟨e.1, e.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      Finset.mem_range.2 (D.isChordEnd_of_pos he).2⟩, rfl⟩
  by_contra hne
  set bad := E.filter fun e => 0 < D.x e.1 e.2 ∧ ¬ ok e
  have hbad : (a, r) ∈ bad := Finset.mem_filter.2 ⟨hE (e := (a, r)) h, h, hne⟩
  -- the weights of the bad ends come from bad ends
  have hstep : ∀ e ∈ bad, g.growth * D.x e.1 e.2 ≤
      ∑ p ∈ bad.filter (fun p => g.endImage p = e), D.x p.1 p.2 := by
    intro e he
    obtain ⟨-, hpos, hok⟩ := Finset.mem_filter.1 he
    rw [D.x_invariant e.1 e.2 (D.isChordEnd_of_pos hpos).1, Finset.sum_eq_zero (fun s hs => ?_),
      zero_add]
    · rw [Finset.sum_sigma' (Finset.univ.filter fun a => (g.first a).over = e.1)
        (fun a => (Finset.range (G.keyBound a)).filter fun r => g.imageKey (a, r) = e.2)
        (fun a r => D.x a r)]
      rw [← Finset.sum_filter_of_ne (p := fun p : (_ : G.Dart) × ℕ => 0 < D.x p.1 p.2)
        fun p _ hp => (D.x_nonneg _ _).lt_of_ne' hp]
      refine le_of_eq_of_le (Finset.sum_image (g := fun p : (_ : G.Dart) × ℕ => (p.1, p.2))
        (f := fun p : G.Dart × ℕ => D.x p.1 p.2) (fun p _ q _ h => by
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.1 (heq_of_eq h.2))).symm
        (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => D.x_nonneg _ _)
      obtain ⟨⟨b, q⟩, hq, rfl⟩ := Finset.mem_image.1 hp
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and] at hq
      obtain ⟨⟨hover, -, hkey⟩, hq⟩ := hq
      have himg : g.endImage (b, q) = e := Prod.ext hover hkey
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hE (e := (b, q)) hq, hq, ?_⟩, himg⟩
      rintro ⟨s, k, hs, hk⟩
      exact hok ⟨s, k + 1, hs, by rw [Function.iterate_succ_apply', hk, himg]⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact absurd ⟨s, 0, hs.1, Prod.ext hs.2.1 hs.2.2⟩ hok
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum
  have hfib : ∑ e ∈ bad, ∑ p ∈ bad.filter (fun p => g.endImage p = e), D.x p.1 p.2 ≤
      ∑ p ∈ bad, D.x p.1 p.2 :=
    Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg
      (fun e _ => Finset.sum_nonneg fun p _ => D.x_nonneg _ _)
  have hpos : D.x a r ≤ ∑ p ∈ bad, D.x p.1 p.2 :=
    Finset.single_le_sum (f := fun p : G.Dart × ℕ => D.x p.1 p.2)
      (fun p _ => D.x_nonneg p.1 p.2) hbad
  nlinarith [D.one_lt_growth]

include D in
/-- **Every chord end of positive weight is followed by another one in some image.** -/
theorem exists_followed (he : 0 < D.x e.1 e.2) :
    ∃ e₀ K f, 0 < D.x e₀.1 e₀.2 ∧ [e, f] <:+: g.imageTrack^[K] [e₀] := by
  obtain ⟨s, k, hs, hk⟩ := D.exists_iterate_turnEnd he
  obtain ⟨q, hq⟩ := D.exists_pos s.1
  have hfirst : ∃ f, [g.turnEnd s, f] <:+: g.imageBlock (s.1, q) := by
    have hlt := s.2.2
    set B := g.imageBlock (s.1, q) with hB
    have hlen : B.length = (g.word s.1).length := by simp [hB, imageBlock]; omega
    set j := (g.word s.1).length - 1 - s.2
    have hj : B[j]'(by omega) = g.turnEnd s := by
      have e : (⟨s.1, ⟨(g.word s.1).length - 1 - j, by omega⟩⟩ : g.Strands) = s :=
        strand_ext rfl (by simp only [j]; omega)
      simp only [hB, imageBlock]
      rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, turnEnd, e]
    refine ⟨B[j + 1]'(by omega), B.take j, B.drop (j + 2), ?_⟩
    rw [← hj, show [B[j]'(by omega), B[j + 1]'(by omega)] = (B.drop j).take 2 from ?_,
      List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  obtain ⟨f₀, hf₀⟩ := hfirst
  suffices ∀ i, ∃ f, [g.endImage^[i] (g.turnEnd s), f] <:+: g.imageTrack^[i + 1] [(s.1, q)] by
    obtain ⟨f, hf⟩ := this k
    exact ⟨(s.1, q), k + 1, f, hq, by
      rw [show e = g.endImage^[k] (g.turnEnd s) from hk.symm]
      exact hf⟩
  intro i
  induction i with
  | zero => exact ⟨f₀, by simpa [imageTrack] using hf₀⟩
  | succ i ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨f', M, hM⟩ : ∃ f' M, g.imageBlock f = f' :: M :=
      List.exists_cons_of_ne_nil (by simp [imageBlock])
    refine ⟨f', List.IsInfix.trans ?_ (show g.imageTrack [g.endImage^[i] (g.turnEnd s), f] <:+: _ by
      rw [Function.iterate_succ_apply' g.imageTrack (i + 1)]
      simpa using isInfix_iterate_imageTrack hf 1)⟩
    refine ⟨(g.imageBlock (g.endImage^[i] (g.turnEnd s))).dropLast, M, ?_⟩
    rw [Function.iterate_succ_apply' g.endImage]
    simp only [imageTrack, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hM]
    simp [imageBlock]

/-! ### Monogons -/

include D in
/-- A corner with a single chord has the chord from the dart to the next one. -/
theorem x_one_pos_of_chain {a : G.Dart} (h : (D.chain a).length = 1) : 0 < D.x a 1 := by
  obtain ⟨⟨b, r⟩, he⟩ := List.length_eq_one_iff.1 h
  obtain ⟨rfl, hr, hmin⟩ := D.chain_head a (b, r) (by simp [he])
  obtain ⟨hσ, hlast⟩ := D.chain_last b (b, r) (by simp [he])
  have hc := D.isChordEnd_of_pos (e := (b, r)) hr
  have hN := pow_steps (SameVertex.refl G b)
  have hN1 := one_le_valence b
  rw [mate_fst] at hσ
  by_contra h1
  suffices r = 1 by subst this; exact h1 hr
  by_cases hle : r ≤ G.valence b
  · rw [mateDart_of_le hle] at hσ
    by_contra hr1
    have hr2 : 2 ≤ r := by have := hc.1; simp only at this; omega
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ', Equiv.Perm.mul_apply] at hσ
    have := steps_le (G := G) (a := b) (b := b) (show 0 < r' by omega) (G.σ.injective hσ)
    simp only [valence] at hle
    omega
  have hb : b ∈ G.marked := by
    by_contra hb
    exact hle (hc.le_valence_of_notMem hb)
  have hK := keyBound_of_mem hb
  have hr2N : r < 2 * G.valence b + 1 := hK ▸ hc.2
  rw [mateDart, if_pos ⟨hb, not_le.1 hle⟩] at hσ
  obtain ⟨m, hm⟩ : ∃ m, r - 1 = m + 1 := ⟨r - 2, by omega⟩
  simp only at hσ
  rw [hm, pow_succ', Equiv.Perm.mul_apply] at hσ
  have hfix := G.σ.injective hσ
  -- no chord can pass over the corner
  obtain ⟨b', i, r', hi, hir, hr'N, hr'⟩ := D.exists_over_corner b hb
  have hmin' : ∀ r'', r'' ≤ G.valence b → D.x b r'' = 0 := fun r'' h'' => hmin r'' (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [pow_zero, Equiv.Perm.one_apply] at hi
    subst hi
    exact absurd (hmin' r' hr'N) hr'.ne'
  have hv : G.SameVertex b' b := hi ▸ sameVertex_σ_pow b' i
  have hval : G.valence b = G.valence b' := valence_eq_of_sameVertex hv
  have hmN : m = G.valence b := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    have h1 := steps_le (G := G) (a := b) (b := b) h0 hfix
    by_contra hmne
    have h2 : (G.σ ^ (m - G.valence b)) b = b := by
      have e := hfix
      rw [show m = (m - G.valence b) + G.valence b by simp only [valence]; omega, pow_add,
        Equiv.Perm.mul_apply] at e
      simp only [valence] at e ⊢
      rwa [hN] at e
    have h3 := steps_le (G := G) (a := b) (b := b)
      (show 0 < m - G.valence b by simp only [valence] at hmne ⊢; omega) h2
    simp only [valence] at h1 hmne hr2N h3
    omega
  have hcn : G.valence b - 1 < G.keyBound b := by omega
  -- the other end of the chord
  have hmate : D.x (G.σ b) (G.valence b - 1) = D.x b r := by
    have := D.x_mate b r hr
    rw [mate_fst, mate_snd, mateDart, if_pos ⟨hb, not_le.1 hle⟩] at this
    simp only at this
    rw [hm, pow_succ', Equiv.Perm.mul_apply, hfix, hK] at this
    rw [show G.valence b - 1 = 2 * G.valence b + 1 - r by omega]
    exact this
  have hlast' : ∀ q, G.valence b - 1 < q → D.x (G.σ b) q = 0 := fun q hq =>
    hlast q (by rw [mate_snd, hK]; simp only; omega)
  have hpi : (G.σ ^ (i + 1)) b' = G.σ b := by rw [pow_succ', Equiv.Perm.mul_apply, hi]
  rcases Nat.lt_or_ge (i + 1) r' with hlt | hge
  · rcases D.noncrossing b' r' (i + 1) (G.valence b - 1) hr' (by rw [hpi, hmate]; exact hr) hr'N
      (by omega) (by omega) hlt with hx | ⟨hx, -⟩
    · exfalso
      omega
    · exact absurd (hv.mem_marked.2 hb) hx
  · obtain rfl : r' = i + 1 := by omega
    have hm' := D.x_mate b' (i + 1) hr'
    rw [mate_fst, mate_snd, mateDart_of_le hr'N, hpi, keyBound_of_mem (hv.mem_marked.2 hb),
      ← hval] at hm'
    exact absurd (hm'.symm.trans (hlast' _ (by simp only; omega))) hr'.ne'

include D in
/-- **Some image of a chord runs round a monogon.** -/
theorem exists_hasFace {c : G.Dart} (hc : c ∈ D.cusps) (hper : G.next^[D.segLen c] c = c)
    (hchain : ∀ i, 0 < i → i < D.segLen c → (D.chain (G.τ (G.next^[i] c))).length = 1) :
    ∃ e₀ K, 0 < D.x e₀.1 e₀.2 ∧ HasFace c (D.segLen c) (g.imageTrack^[K] [e₀]) := by
  have hn := (D.segLen_spec c hc).1
  set n := D.segLen c
  obtain ⟨r, hr⟩ := D.exists_pos (G.τ c)
  set Q := G.cornerTrack c (n - 1) ++ [(G.τ c, r)] with hQdef
  have hQ : D.IsTrack Q := by
    have := isTrack_cornerTrack (D := D) (c := c) (n := n - 1) (r := r) (fun e he => by
      simp only [cornerTrack, boundarySegment, List.mem_map, List.mem_range] at he
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := he
      exact D.x_one_pos_of_chain (hchain (i + 1) i.succ_pos (by omega)))
      (by rwa [show n - 1 + 1 = n by omega, hper])
    rwa [show n - 1 + 1 = n by omega, hper] at this
  have horbit : ∀ k, D.cuspMap^[k] c ∈ D.cusps ∧
      G.next^[D.segLen (D.cuspMap^[k] c)] (D.cuspMap^[k] c) = D.cuspMap^[k] c ∧
      HasFace (D.cuspMap^[k] c) (D.segLen (D.cuspMap^[k] c)) (g.imageTrack^[k] Q) := by
    intro k
    induction k with
    | zero => exact ⟨hc, hper, r, List.infix_refl _⟩
    | succ k ih =>
      obtain ⟨hk, hkper, r', hr'⟩ := ih
      have htr : D.IsTrack (G.cornerTrack (D.cuspMap^[k] c) (D.segLen (D.cuspMap^[k] c) - 1) ++
          [(G.τ (D.cuspMap^[k] c), r')]) := by
        obtain ⟨s, t, hst⟩ := hr'
        exact IsTrack.of_append_right (T := s)
          (IsTrack.of_append_left (T' := t) (hst ▸ hQ.iterate k))
      obtain ⟨r'', hr''⟩ := exists_face_infix_imageTrack hk hkper htr
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨D.bijOn_cuspMap.mapsTo hk, ?_, r'', hr''.trans ?_⟩
      · rw [← D.cuspMap_next _ hk, hkper]
      · simpa using isInfix_iterate_imageTrack (g := g) hr' 1
  obtain ⟨p, hp, hpc⟩ : ∃ p, 0 < p ∧ D.cuspMap^[p] c = c := by
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite fun k => D.cuspMap^[k] c
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    refine ⟨j - i, by omega, ((D.bijOn_cuspMap.iterate i).injOn
      ((D.bijOn_cuspMap.iterate _).mapsTo hc) hc ?_)⟩
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact hij.symm
  have hfix : ∀ m, D.cuspMap^[p * m] c = c := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hpc, ih]
  set μ : G.Dart × ℕ → ℝ := fun e => D.w (G.τ e.1)
  have hμ : ∀ e, 0 < μ e := fun e => D.isLength_w.1 _
  obtain ⟨ε, hε, hεμ⟩ : ∃ ε, 0 < ε ∧ ∀ e ∈ Q, ε ≤ μ e := by
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image Q.toFinset μ
      ⟨_, List.mem_toFinset.2 (List.mem_append_right _ List.mem_cons_self)⟩
    exact ⟨μ e, hμ e, fun e' he' => hmin e' (List.mem_toFinset.2 he')⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((Q.map μ).sum / ε) D.one_lt_growth
  set k := p * m
  have hk : (Q.map μ).sum / ε < g.growth ^ k := hm.trans_le
    (pow_le_pow_right₀ D.one_lt_growth.le (Nat.le_mul_of_pos_left m hp))
  obtain ⟨-, -, r', hr'⟩ := horbit k
  rw [hfix m] at hr'
  change G.cornerTrack c (n - 1) ++ [(G.τ c, r')] <:+: _ at hr'
  rw [iterate_imageTrack_eq_flatMap] at hr'
  have hsum : ((G.cornerTrack c (n - 1) ++ [(G.τ c, r')]).map μ).sum = (Q.map μ).sum := by
    simp [hQdef, μ]
  rcases exists_adjacent_infix (fun e => g.imageTrack^[k] [e]) μ (fun e => (hμ e).le) _ Q
      (fun e he => by
        rw [hsum, D.sum_iterate, List.map_singleton, List.sum_singleton]
        rw [div_lt_iff₀ hε] at hk
        exact hk.trans_le (mul_le_mul_of_nonneg_left (hεμ e he)
          (pow_nonneg (zero_le_one.trans D.one_lt_growth.le) k)))
      (by simp [hQdef]) hr' with ⟨e, he, hin⟩ | ⟨e, e', hee, hin⟩
  · exact ⟨e, k, hQ.1 e he, r', hin⟩
  have hee' : D.IsTrack [e, e'] := by
    obtain ⟨s, t, hst⟩ := hee
    exact IsTrack.of_append_right (T := s) (IsTrack.of_append_left (T' := t) (hst ▸ hQ))
  obtain ⟨e₀, K, f, he₀, hf⟩ := D.exists_followed (hee'.1 e List.mem_cons_self)
  have hfe : f.1 = e'.1 := by
    have hT : D.IsTrack [e, f] := by
      obtain ⟨s, t, hst⟩ := hf
      exact IsTrack.of_append_right (T := s)
        (IsTrack.of_append_left (T' := t) (hst ▸ (isTrack_singleton he₀).iterate K))
    have h1 := (List.isChain_cons_cons.1 hT.2).1
    have h2 := (List.isChain_cons_cons.1 hee'.2).1
    simpa [G.τ_τ] using congrArg G.τ (h1.symm.trans h2)
  refine ⟨e₀, k + K, he₀, HasFace.of_infix ?_ (Function.iterate_add_apply g.imageTrack k K [e₀] ▸
    isInfix_iterate_imageTrack hf k)⟩
  obtain ⟨a, q⟩ := f
  obtain ⟨a', q'⟩ := e'
  obtain rfl : a = a' := hfe
  obtain ⟨S, b, u, u', hu, hu'⟩ := exists_iterate_imageTrack_eq (g := g) a q' q k
  rw [show [e, (a, q)] = [e] ++ [(a, q)] from rfl, iterate_imageTrack_append, hu']
  rw [hu] at hin
  obtain ⟨s, t, hst⟩ := hin
  rcases List.eq_nil_or_concat t with rfl | ⟨t', z, rfl⟩
  · rw [List.append_nil, ← List.append_assoc, ← List.append_assoc] at hst
    obtain ⟨h1, h2⟩ := List.append_inj' hst rfl
    obtain ⟨hb, -⟩ := Prod.ext_iff.1 (List.singleton_inj.1 h2)
    refine ⟨u', s, [], ?_⟩
    simp only at hb
    rw [List.append_nil, ← List.append_assoc, h1, hb, List.append_assoc]
  · rw [List.concat_eq_append, ← List.append_assoc, ← List.append_assoc (g.imageTrack^[k] [e])]
      at hst
    obtain ⟨h1, -⟩ := List.append_inj' hst rfl
    exact ⟨r', s, t' ++ [(b, u')], by rw [← List.append_assoc, h1, List.append_assoc]⟩

end GluingData

end FatMap

end FatGraph

end Surface

end
