/-
Tracks of chord ends and their images under an efficient fat map.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpComp
import Canon.Lemmas.Surface.FatGraph.CycleClass
import Canon.Lemmas.Surface.FatGraph.Efficient.Data
import Canon.Lemmas.Surface.FatGraph.Efficient.Turn
import Canon.Lemmas.Surface.FatGraph.Efficient.Weights
import Canon.Lemmas.Surface.FatGraph.Faithful

/-!
# Tracks

A track is a list of chord ends, read as the edge path of the blown up graph which runs into the
dart of each chord end, along the chord and out at its other end.  With gluing data, the blow-up
of the map carries a track to the track of its image, up to backtracks and arcs at the ends, and
lengths are multiplied exactly by the growth.

* `Surface.FatGraph.chordArc`, `Surface.FatGraph.trackWord`: the edge paths.
* `Surface.FatGraph.FatMap.imageBlock`, `Surface.FatGraph.FatMap.imageTrack`: images.
* `Surface.FatGraph.FatMap.GluingData.IsTrack`: tracks along chords of positive weight.
* `Surface.FatGraph.FatMap.GluingData.IsTrack.image`: images of tracks are tracks.
* `Surface.FatGraph.FatMap.GluingData.IsTrack.pathEquiv_wordImage`: the blow-up follows them.
* `Surface.FatGraph.FatMap.GluingData.IsTrack.isReduced`: tracks do not backtrack.
-/

noncomputable section

open scoped Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The edge path round the puncture, along the free side of a chord, from its end to the other
end; nothing at an unmarked vertex. -/
def chordArc (G : FatGraph) (e : G.Dart × ℕ) : List G.blowUp.Dart :=
  if e.2 ≤ G.valence e.1 then G.circleArc e.2 e.1
  else G.blowUp.revWalk (G.circleArc (G.keyBound e.1 - e.2) (G.mateDart e))

/-- The edge path of a track. -/
def trackWord (G : FatGraph) (T : List (G.Dart × ℕ)) : List G.blowUp.Dart :=
  T.flatMap fun e => (.inl (G.τ e.1) : G.blowUp.Dart) :: G.chordArc e

theorem trackWord_append (T T' : List (G.Dart × ℕ)) :
    G.trackWord (T ++ T') = G.trackWord T ++ G.trackWord T' :=
  List.flatMap_append

theorem trackWord_cons (e : G.Dart × ℕ) (T : List (G.Dart × ℕ)) :
    G.trackWord (e :: T) = (.inl (G.τ e.1) :: G.chordArc e) ++ G.trackWord T :=
  List.flatMap_cons

theorem chordArc_of_notMem {e : G.Dart × ℕ} (he : e.1 ∉ G.marked) : G.chordArc e = [] := by
  have hb : G.mateDart e ∉ G.marked := fun h => he ((sameVertex_mateDart e).mem_marked.2 h)
  unfold chordArc
  rw [circleArc_of_notMem he, circleArc_of_notMem hb]
  split_ifs <;> simp

theorem unblow_chordArc (e : G.Dart × ℕ) : unblow (G.chordArc e) = [] := by
  unfold chordArc
  split_ifs
  · exact unblow_circleArc _ _
  · rw [unblow_revWalk, unblow_circleArc]
    rfl

theorem unblow_trackWord (T : List (G.Dart × ℕ)) :
    unblow (G.trackWord T) = T.map fun e => G.τ e.1 := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [trackWord_cons, unblow_append, unblow_cons_inl, unblow_chordArc, ih]
    rfl

/-- The arc of a chord is an edge path between its ends. -/
theorem isWalk_chordArc {e : G.Dart × ℕ} (he : G.IsChordEnd e) :
    G.blowUp.IsWalk (.inl e.1) (G.chordArc e) (.inl (G.mateDart e)) := by
  obtain ⟨a, r⟩ := e
  unfold chordArc
  split_ifs with hr
  · rw [mateDart_of_le (r := r) hr]
    exact isWalk_circleArc r a
  · have ha : a ∈ G.marked := by
      by_contra ha
      exact hr (he.le_valence_of_notMem ha)
    have hk : (G.mate (a, r)).2 ≤ G.valence (G.mate (a, r)).1 := by
      rw [show G.valence (G.mate (a, r)).1 = G.valence a from
        valence_eq_of_sameVertex (sameVertex_mateDart (a, r))]
      exact (he.mate_snd_le_iff ha).2 (not_le.1 hr)
    have hback : (G.σ ^ (G.mate (a, r)).2) (G.mate (a, r)).1 = a := by
      rw [← mateDart_of_le hk]
      exact congrArg Prod.fst (mate_mate he)
    have h := (isWalk_circleArc (G.mate (a, r)).2 (G.mate (a, r)).1).revWalk
    rw [hback] at h
    exact h

namespace FatMap

variable (g : FatMap G H) {x y : g.Strands}

/-- A junction is the arc of the chord of its turn. -/
theorem junction_eq_chordArc (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) (hne : x ≠ y)
    (h0 : g.turnKey x y ≠ 0) : g.junction x y = H.chordArc (x.over, g.turnKey x y) := by
  have hv := g.sameVertex_over hxy
  by_cases hm : x.over ∈ H.marked
  swap
  · rw [g.junction_of_notMem hxy hm, chordArc_of_notMem (by exact hm)]
  by_cases hf : g.IsFree x y
  · rw [g.turnKey_of_isFree hm hf, chordArc, if_pos (g.arcLen_le_valence hv), junction, if_neg hne,
      if_pos hf, g.forwardArc_eq]
  · have hmate := congrArg Prod.fst ((g.turnKey_mate hxy hx hne).2 h0).2
    rw [mate_fst] at hmate
    have hk := g.turnKey_of_not_isFree hm hf
    have h1 : g.arcLen y x ≠ 0 := fun h => h0 (by rw [hk, if_pos h])
    rw [if_neg h1] at hk
    have hle := g.arcLen_le_valence hv.symm
    rw [valence_eq_of_sameVertex hv] at hle
    have hM := keyBound_of_mem hm
    rw [chordArc, if_neg (show ¬ g.turnKey x y ≤ H.valence x.over by omega), hmate, junction,
      if_neg hne, if_neg hf, g.forwardArc_eq]
    congr 2
    show g.arcLen y x = H.keyBound x.over - g.turnKey x y
    omega

/-- The image of the arc of a chord, between the arcs to the chosen darts at its ends. -/
theorem pathEquiv_wordImage_chordArc {gb : WalkMap G.blowUp H.blowUp}
    (hgb : gb.word = g.blowUpWord) {e : G.Dart × ℕ} (he : G.IsChordEnd e)
    (h0 : g.imageKey e ≠ 0) :
    H.blowUp.PathEquiv (g.junction (g.first e.1) (g.first (rep G e.1)) ++
        gb.wordImage (G.chordArc e) ++
        g.junction (g.first (rep G (G.mateDart e))) (g.first (G.mateDart e)))
      (H.chordArc (g.endImage e)) := by
  obtain ⟨a, r⟩ := e
  have hsv := sameVertex_mateDart (a, r)
  by_cases ha : a ∈ G.marked
  swap
  · have hne : g.first a ≠ g.first (G.mateDart (a, r)) := by
      intro h
      have hr : r < G.valence a := keyBound_of_notMem ha ▸ he.2
      refine pow_ne_pow (a := a) (i := 0) (j := r) he.1 (by simpa [valence] using hr) ?_
      simpa using (g.first_injective h).trans (mateDart_of_le hr.le)
    rw [chordArc_of_notMem (e := (a, r)) ha, WalkMap.wordImage_nil, List.append_nil, endImage,
      g.imageKey_of_notMem (e := (a, r)) ha, ← g.junction_eq_chordArc (g.first_sameVertex hsv)
        (fun h => ha h.2) hne (by rwa [g.imageKey_of_notMem (e := (a, r)) ha] at h0)]
    show H.blowUp.PathEquiv (g.junction (g.first a) (g.first (rep G a)) ++
      g.junction (g.first (rep G (G.mateDart (a, r)))) _) _
    rw [← rep_eq_rep hsv ha]
    exact g.junction_trans (g.sameVertex_first (sameVertex_rep a).symm)
      (g.sameVertex_first ((sameVertex_rep a).trans hsv)) fun h => ha h.2
  have hb : G.mateDart (a, r) ∈ G.marked := hsv.mem_marked.1 ha
  rw [rep_of_mem ha, rep_of_mem hb, junction_self, junction_self, List.nil_append, List.append_nil]
  refine PathEquiv.of_eq ?_
  by_cases hr : r ≤ G.valence a
  · have hk := g.imageKey_of_le (e := (a, r)) ha hr
    rw [mateDart_of_le hr] at hk
    rw [chordArc, if_pos hr, IsLexComp.wordImage_circleArc hgb ha r he.1 hr, g.forwardArc_eq,
      chordArc, endImage, hk, if_pos (g.arcLen_le_valence
        (g.sameVertex_over (g.sameVertex_first (sameVertex_σ_pow a r))))]
  · have hk := (he.mate_snd_le_iff ha).2 (not_le.1 hr)
    have hk0 : 0 < (G.mate (a, r)).2 := he.mate.1
    have hval : G.valence (G.mate (a, r)).1 = G.valence a := valence_eq_of_sameVertex hsv
    have hback : (G.σ ^ (G.mate (a, r)).2) (G.mateDart (a, r)) = a := by
      rw [← mateDart_of_le (a := G.mateDart (a, r)) (r := (G.mate (a, r)).2) (hk.trans hval.ge)]
      exact congrArg Prod.fst (mate_mate he)
    have hmate := congrArg Prod.fst ((g.endImage_spec he).2 h0).2
    simp only [endImage_fst, mate_fst] at hmate
    have hki := g.imageKey_of_lt (e := (a, r)) ha (not_le.1 hr)
    have hv := g.sameVertex_over (g.sameVertex_first hsv)
    have hle := g.arcLen_le_valence hv.symm
    rw [valence_eq_of_sameVertex hv] at hle
    have h1 : g.arcLen (g.first (G.mateDart (a, r))) (g.first a) ≠ 0 := fun h => h0 (by
      rw [hki, if_pos h])
    rw [if_neg h1] at hki
    have hM := keyBound_of_mem (g.over_mem_marked (g.isMarked_first ha))
    dsimp only at hki hle hv
    rw [chordArc, if_neg hr, WalkMap.wordImage_revWalk, ← mate_snd,
      IsLexComp.wordImage_circleArc hgb hb _ hk0 (hk.trans hval.ge), hback, g.forwardArc_eq,
      chordArc, if_neg (show ¬ (g.endImage (a, r)).2 ≤ H.valence (g.endImage (a, r)).1 by
        simp only [endImage]; omega), ← hmate]
    congr 2
    simp only [endImage]
    omega

/-- The chord ends of the image of a chord end: the turns in the image of the dart running into
it, and its image. -/
def imageBlock (e : G.Dart × ℕ) : List (H.Dart × ℕ) :=
  ((List.finRange ((g.word e.1).length - 1)).map fun i : Fin ((g.word e.1).length - 1) =>
    (Strand.over (⟨e.1, ⟨(g.word e.1).length - 1 - i, by omega⟩⟩ : g.Strands),
      g.turnKey ⟨e.1, ⟨(g.word e.1).length - 1 - i, by omega⟩⟩
        (g.nextStrand ⟨e.1, ⟨(g.word e.1).length - 1 - i, by omega⟩⟩))) ++ [g.endImage e]

/-- The image of a track. -/
def imageTrack (T : List (G.Dart × ℕ)) : List (H.Dart × ℕ) :=
  T.flatMap g.imageBlock

theorem imageTrack_append (T T' : List (G.Dart × ℕ)) :
    g.imageTrack (T ++ T') = g.imageTrack T ++ g.imageTrack T' :=
  List.flatMap_append

/-- The darts over which the image of a chord end runs form the image of its dart. -/
theorem map_imageBlock (e : G.Dart × ℕ) :
    (g.imageBlock e).map (fun f => H.τ f.1) = g.word (G.τ e.1) := by
  have hl := g.length_word_reverse e.1
  have hn := List.length_pos_of_ne_nil (g.word_ne_nil e.1)
  refine List.ext_getElem (by simp [imageBlock, hl]; omega) fun i h₁ h₂ => ?_
  simp only [g.word_τ, revWalk, List.getElem_map, List.getElem_reverse]
  rcases Nat.lt_or_ge i ((g.word e.1).length - 1) with h | h
  · simp [imageBlock, h, Strand.over]
  · have hi : i = (g.word e.1).length - 1 := by omega
    subst hi
    simp [imageBlock, endImage, first, Strand.over]

namespace GluingData

variable {g : FatMap G G} (D : g.GluingData)

/-- A track: chord ends of positive weight, each chord leaving at the dart which runs into the
next one. -/
def IsTrack (T : List (G.Dart × ℕ)) : Prop :=
  (∀ e ∈ T, 0 < D.x e.1 e.2) ∧ T.IsChain fun e e' => G.mateDart e = G.τ e'.1

variable {D} {T T' : List (G.Dart × ℕ)} {e : G.Dart × ℕ}

theorem isChordEnd_of_pos (D : g.GluingData) (he : 0 < D.x e.1 e.2) : G.IsChordEnd e := by
  constructor
  · exact Nat.pos_of_ne_zero fun h => he.ne' (D.x_eq_zero _ _ (.inl h))
  · exact not_le.1 fun h => he.ne' (D.x_eq_zero _ _ (.inr h))

theorem imageKey_ne_zero (D : g.GluingData) (he : 0 < D.x e.1 e.2) : g.imageKey e ≠ 0 :=
  fun h => (D.endImage_mate e.1 e.2 he).1.ne' (D.x_eq_zero _ _ (.inl h))

theorem IsTrack.of_append_left (h : D.IsTrack (T ++ T')) : D.IsTrack T :=
  ⟨fun e he => h.1 e (List.mem_append_left _ he), (List.isChain_append.1 h.2).1⟩

theorem IsTrack.of_append_right (h : D.IsTrack (T ++ T')) : D.IsTrack T' :=
  ⟨fun e he => h.1 e (List.mem_append_right _ he), (List.isChain_append.1 h.2).2.1⟩

theorem isTrack_singleton (he : 0 < D.x e.1 e.2) : D.IsTrack [e] :=
  ⟨by simpa using he, List.IsChain.singleton _⟩

/-- Every dart has a chord end of positive weight. -/
theorem exists_pos (D : g.GluingData) (a : G.Dart) : ∃ r, 0 < D.x a r := by
  by_contra h
  have := D.sum_x a
  rw [Finset.sum_eq_zero fun r _ => le_antisymm (not_lt.1 fun h' => h ⟨r, h'⟩) (D.x_nonneg a r)]
    at this
  exact (D.isLength_v.1 a).ne this

/-- The images of a chord end of positive weight have positive weight. -/
theorem pos_of_mem_imageBlock (D : g.GluingData) (he : 0 < D.x e.1 e.2) :
    ∀ f ∈ g.imageBlock e, 0 < D.x f.1 f.2 := by
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    exact (D.turn_mate _ (by have := i.2; simp only; omega)).1
  · obtain rfl := List.mem_singleton.1 hf
    exact (D.endImage_mate e.1 e.2 he).1

theorem head?_imageBlock (e : G.Dart × ℕ) :
    ∀ f ∈ (g.imageBlock e).head?, G.τ f.1 = g.base (G.τ e.1) := by
  intro f hf
  have h := congrArg List.head? (g.map_imageBlock e)
  rw [List.head?_map, hf, List.head?_eq_some_head (g.word_ne_nil _), ← g.base_eq] at h
  exact Option.some.inj h

/-- Inside the image of a chord end the chords follow one another. -/
theorem isChain_imageBlock (D : g.GluingData) (e : G.Dart × ℕ) :
    (g.imageBlock e).IsChain fun f f' => G.mateDart f = G.τ f'.1 := by
  have hl := g.length_word_reverse e.1
  refine List.isChain_iff_getElem.2 fun i hi => ?_
  have h' : i < (g.word e.1).length - 1 := by simp [imageBlock] at hi; omega
  have h2 := List.getElem_map (fun f => G.τ f.1) (l := g.imageBlock e) (i := i + 1) (h := by
    simpa [imageBlock] using hi)
  rw [List.getElem_of_eq (g.map_imageBlock e)] at h2
  rw [← h2]
  set s : g.Strands := ⟨e.1, ⟨(g.word e.1).length - 1 - i, by omega⟩⟩
  have hs : (s.2 : ℕ) ≠ 0 := by show (g.word e.1).length - 1 - i ≠ 0; omega
  rw [show (g.imageBlock e)[i] = (Strand.over s, g.turnKey s (g.nextStrand s)) by
    simp [imageBlock, h', s]]
  have hm := congrArg Prod.fst (D.turn_mate s hs).2
  rw [mate_fst] at hm
  rw [hm]
  have hnext : g.nextStrand s = g.strandCross s hs := dif_neg hs
  rw [hnext]
  simp only [strandCross, Strand.over, Fin.getElem_fin, s]
  congr 1
  omega

/-- **The image of a track is a track.** -/
theorem IsTrack.image (h : D.IsTrack T) : D.IsTrack (g.imageTrack T) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨e, he, hf⟩ := List.mem_flatMap.1 hf
    exact D.pos_of_mem_imageBlock (h.1 e he) f hf
  induction T with
  | nil => exact List.IsChain.nil
  | cons e T ih =>
    have hT : D.IsTrack T := h.of_append_right (T := [e])
    show (g.imageBlock e ++ g.imageTrack T).IsChain _
    refine List.isChain_append.2 ⟨D.isChain_imageBlock e, ih hT, fun x hx y hy => ?_⟩
    obtain rfl : x = g.endImage e := by
      simpa [imageBlock, eq_comm] using hx
    rcases T with - | ⟨e', T⟩
    · simp [imageTrack] at hy
    have hy' : y ∈ (g.imageBlock e').head? := by
      have hne : g.imageBlock e' ≠ [] := by simp [imageBlock]
      rwa [show g.imageTrack (e' :: T) = g.imageBlock e' ++ g.imageTrack T from rfl,
        List.head?_append_of_ne_nil _ hne] at hy
    rw [head?_imageBlock e' y hy', ← (List.isChain_cons_cons.1 h.2).1, ← g.over_first]
    exact (congrArg Prod.fst (D.endImage_mate e.1 e.2 (h.1 e List.mem_cons_self)).2).symm

theorem IsTrack.iterate (h : D.IsTrack T) : ∀ n, D.IsTrack (g.imageTrack^[n] T)
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (h.iterate n).image

/-- The sum of the lengths along the image of a track. -/
theorem sum_imageTrack (D : g.GluingData) (T : List (G.Dart × ℕ)) :
    ((g.imageTrack T).map fun e => D.w (G.τ e.1)).sum =
      g.growth * (T.map fun e => D.w (G.τ e.1)).sum := by
  induction T with
  | nil => simp [imageTrack]
  | cons e T ih =>
    rw [show g.imageTrack (e :: T) = g.imageBlock e ++ g.imageTrack T from rfl, List.map_append,
      List.sum_append, ih, List.map_cons, List.sum_cons, mul_add, ← D.stretch_w, stretch,
      ← g.map_imageBlock e, List.map_map]
    rfl

theorem sum_iterate (D : g.GluingData) (T : List (G.Dart × ℕ)) :
    ∀ n, ((g.imageTrack^[n] T).map fun e => D.w (G.τ e.1)).sum =
      g.growth ^ n * (T.map fun e => D.w (G.τ e.1)).sum
  | 0 => by simp
  | n + 1 => by rw [Function.iterate_succ_apply', D.sum_imageTrack, sum_iterate D T n]; ring

/-- The path of the image of a chord end: the image of the dart, then the chord. -/
theorem trackWord_imageBlock (D : g.GluingData) (e : G.Dart × ℕ) :
    G.trackWord (g.imageBlock e) =
      g.innerWord (G.τ e.1) (g.word (G.τ e.1)).length ++ G.chordArc (g.endImage e) := by
  have hl := g.length_word_reverse e.1
  have hn := List.length_pos_of_ne_nil (g.word_ne_nil e.1)
  set n := (g.word e.1).length with hn'
  let F : Fin (n - 1) → G.Dart × ℕ := fun i =>
    (Strand.over (⟨e.1, ⟨n - 1 - i, by omega⟩⟩ : g.Strands), g.turnKey ⟨e.1, ⟨n - 1 - i, by omega⟩⟩
      (g.nextStrand ⟨e.1, ⟨n - 1 - i, by omega⟩⟩))
  have hword : ∀ i (hi : i < n), G.τ ((g.word e.1)[n - 1 - i]'(by omega)) =
      (g.word (G.τ e.1))[i]'(by omega) := fun i hi => by
    simp only [g.word_τ, revWalk, List.getElem_map, List.getElem_reverse]
    rfl
  have key : ∀ k, (hk : k ≤ n - 1) →
      G.trackWord ((List.finRange k).map fun i => F (i.castLE hk)) =
        g.innerWord (G.τ e.1) k ++ g.junctionAt (G.τ e.1) k := by
    intro k
    induction k with
    | zero => intro; simp [trackWord, innerWord]
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, List.map_append, List.map_map, trackWord_append,
        show ((fun i => F (i.castLE hk)) ∘ Fin.castSucc) =
          fun i => F (i.castLE (k.le_succ.trans hk)) from rfl, ih (by omega),
        g.innerWord_succ (d := G.τ e.1) (k := k) (by omega)]
      simp only [List.map_singleton, trackWord, List.flatMap_singleton, List.append_assoc]
      congr 2
      refine congrArg₂ List.cons (congrArg Sum.inl ?_) ?_
      · exact hword k (by omega)
      · rw [g.junctionAt_of_pos k.succ_pos (by omega)]
        set s : g.Strands := ⟨e.1, ⟨n - 1 - k, by omega⟩⟩
        have hs : (s.2 : ℕ) ≠ 0 := by show n - 1 - k ≠ 0; omega
        obtain ⟨hsv, hne, -, -, -⟩ := g.nextStrand_spec hs
        have hz : g.turnKey s (g.nextStrand s) ≠ 0 := fun h =>
          (D.turn_mate s hs).1.ne' (D.x_eq_zero _ _ (.inl h))
        show G.chordArc (Strand.over s, g.turnKey s (g.nextStrand s)) = _
        rw [← g.junction_eq_chordArc hsv (g.not_isMarked_of_ne_zero hs) hne hz,
          show g.nextStrand s = g.strandCross s hs from dif_neg hs]
        congr 1
        · refine strand_ext (G.τ_τ _).symm ?_
          simp only [strandCross, s, hl]
          omega
        · refine strand_ext rfl ?_
          simp only [strandCross, s]
          omega
  have h := key (n - 1) le_rfl
  have hblock : g.imageBlock e = ((List.finRange (n - 1)).map F) ++ [g.endImage e] := rfl
  have h' : G.trackWord ((List.finRange (n - 1)).map F) =
      g.innerWord (G.τ e.1) (n - 1) ++ g.junctionAt (G.τ e.1) (n - 1) := h
  rw [hblock, trackWord_append, h', hl,
    show n = n - 1 + 1 by omega, g.innerWord_succ (by omega)]
  simp only [trackWord, List.flatMap_singleton, List.append_assoc]
  congr 2
  refine congrArg (fun z => (Sum.inl z : G.blowUp.Dart) :: _) ?_
  show G.τ (g.first e.1).over = _
  rw [← hword (n - 1) (by omega)]
  simp [first, Strand.over]

/-- The blow-up carries a chord end to its image, between the arcs to the chosen darts. -/
theorem pathEquiv_wordImage_cons (D : g.GluingData) {gb : WalkMap G.blowUp G.blowUp}
    (hgb : gb.word = g.blowUpWord) (he : 0 < D.x e.1 e.2) :
    G.blowUp.PathEquiv (gb.wordImage (.inl (G.τ e.1) :: G.chordArc e))
      (g.junction (g.first (rep G (G.τ e.1))) (g.first (G.τ e.1)) ++
        G.trackWord (g.imageBlock e) ++
        g.junction (g.first (G.mateDart e)) (g.first (rep G (G.mateDart e)))) := by
  have hc := g.pathEquiv_wordImage_chordArc hgb (D.isChordEnd_of_pos he) (D.imageKey_ne_zero he)
  have hr : G.blowUp.PathEquiv
      (g.junction (g.first (rep G (G.mateDart e))) (g.first (G.mateDart e)) ++
        g.junction (g.first (G.mateDart e)) (g.first (rep G (G.mateDart e)))) [] := by
    rw [← g.revWalk_junction_rep]
    exact pathEquiv_self_revWalk _
  refine (PathEquiv.of_eq (WalkMap.wordImage_cons gb _ _)).trans ?_
  rw [hgb, D.trackWord_imageBlock]
  show G.blowUp.PathEquiv (g.edgeWord (G.τ e.1) ++ _) _
  rw [g.edgeWord_eq, G.τ_τ]
  simp only [List.append_assoc]
  refine (PathEquiv.refl _).append ((PathEquiv.refl _).append ?_)
  refine PathEquiv.trans ?_ (hc.append (PathEquiv.refl _))
  simp only [List.append_assoc]
  have h := (PathEquiv.refl (g.junction (g.first e.1) (g.first (rep G e.1)) ++
    gb.wordImage (G.chordArc e))).append hr
  rw [List.append_nil] at h
  simp only [List.append_assoc] at h
  exact h.symm

/-- **The blow-up follows tracks.** -/
theorem IsTrack.pathEquiv_wordImage {gb : WalkMap G.blowUp G.blowUp}
    (hgb : gb.word = g.blowUpWord) :
    ∀ {T : List (G.Dart × ℕ)}, D.IsTrack T → ∀ hne : T ≠ [],
      G.blowUp.PathEquiv (gb.wordImage (G.trackWord T))
        (g.junction (g.first (rep G (G.τ (T.head hne).1))) (g.first (G.τ (T.head hne).1)) ++
          G.trackWord (g.imageTrack T) ++
          g.junction (g.first (G.mateDart (T.getLast hne)))
            (g.first (rep G (G.mateDart (T.getLast hne)))))
  | [], _, hne => absurd rfl hne
  | [e], h, _ => by
    simpa [trackWord, imageTrack] using D.pathEquiv_wordImage_cons hgb (h.1 e (by simp))
  | e :: e' :: T, h, _ => by
    have hT : D.IsTrack (e' :: T) := h.of_append_right (T := [e])
    have ih := hT.pathEquiv_wordImage hgb (List.cons_ne_nil _ _)
    have hh := D.pathEquiv_wordImage_cons hgb (h.1 e List.mem_cons_self)
    have hr : G.blowUp.PathEquiv
        (g.junction (g.first (G.mateDart e)) (g.first (rep G (G.mateDart e))) ++
          g.junction (g.first (rep G (G.mateDart e))) (g.first (G.mateDart e))) [] := by
      rw [← g.revWalk_junction_rep]
      exact pathEquiv_revWalk_self _
    rw [trackWord_cons, WalkMap.wordImage_append,
      show g.imageTrack (e :: e' :: T) = g.imageBlock e ++ g.imageTrack (e' :: T) from rfl,
      trackWord_append]
    refine (hh.append ih).trans ?_
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil e' T)]
    rw [← (List.isChain_cons_cons.1 h.2).1]
    simp only [List.append_assoc]
    refine (PathEquiv.refl _).append ((PathEquiv.refl _).append ?_)
    have h2 := hr.append (PathEquiv.refl (G.trackWord (g.imageTrack (e' :: T)) ++
      g.junction (g.first (G.mateDart ((e' :: T).getLast (List.cons_ne_nil _ _))))
        (g.first (rep G (G.mateDart ((e' :: T).getLast (List.cons_ne_nil _ _)))))))
    simpa only [List.append_assoc, List.nil_append] using h2

/-- The path of one chord end is an edge path. -/
theorem isWalk_cons (D : g.GluingData) (he : 0 < D.x e.1 e.2) :
    G.blowUp.IsWalk (.inl (G.τ e.1)) (.inl (G.τ e.1) :: G.chordArc e) (.inl (G.mateDart e)) :=
  (isWalk_singleton (G := G.blowUp) (.inl (G.τ e.1))).append
    ((isWalk_chordArc (D.isChordEnd_of_pos he)).congr_start
      (u := G.blowUp.τ (.inl (G.τ e.1))) (by
        show G.blowUp.SameVertex (.inl (G.τ (G.τ e.1))) (.inl e.1)
        rw [G.τ_τ]
        exact SameVertex.refl _ _))

/-- The path of a track is an edge path. -/
theorem IsTrack.isWalk : ∀ {T : List (G.Dart × ℕ)}, D.IsTrack T → ∀ hne : T ≠ [],
    G.blowUp.IsWalk (.inl (G.τ (T.head hne).1)) (G.trackWord T)
      (.inl (G.mateDart (T.getLast hne)))
  | [], _, hne => absurd rfl hne
  | [e], h, _ => by
    simpa [trackWord] using D.isWalk_cons (h.1 e (by simp))
  | e :: e' :: T, h, _ => by
    have hT : D.IsTrack (e' :: T) := h.of_append_right (T := [e])
    have h1 := D.isWalk_cons (h.1 e List.mem_cons_self)
    have h2 := hT.isWalk (List.cons_ne_nil _ _)
    simp only [List.head_cons] at h2
    rw [← (List.isChain_cons_cons.1 h.2).1] at h2
    exact h1.append h2

/-- **A track does not backtrack.** -/
theorem IsTrack.isReduced (h : D.IsTrack T) : G.blowUp.IsReduced (G.trackWord T) := by
  have harc : ∀ {e : G.Dart × ℕ}, ∀ z ∈ (G.chordArc e).head?, ∃ p, z = Sum.inr p := by
    intro e z hz
    rcases z with d | p
    · have : d ∈ unblow (G.chordArc e) := by
        obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 hz
        rw [hl, unblow_cons_inl]
        exact List.mem_cons_self
      rw [unblow_chordArc] at this
      simp at this
    · exact ⟨p, rfl⟩
  have hcirc : ∀ k d, (G.circleArc k d).IsChain fun a b => b ≠ G.blowUp.τ a := by
    intro k
    induction k with
    | zero => exact fun d => List.IsChain.nil
    | succ k ih =>
      intro d
      rw [circleArc]
      split_ifs with hd
      · refine List.isChain_cons.2 ⟨fun y hy => ?_, ih _⟩
        cases k with
        | zero => simp [circleArc] at hy
        | succ k =>
          rw [circleArc] at hy
          split_ifs at hy with hd'
          · obtain rfl := Option.some.inj hy
            simp [blowUp]
          · simp at hy
      · exact List.IsChain.nil
  have hchord : ∀ e, (G.chordArc e).IsChain fun a b => b ≠ G.blowUp.τ a := fun e => by
    unfold chordArc
    split_ifs
    · exact hcirc _ _
    · exact IsReduced.revWalk (hcirc _ _)
  induction T with
  | nil => exact List.IsChain.nil
  | cons e T ih =>
    have hT : D.IsTrack T := h.of_append_right (T := [e])
    show G.blowUp.IsReduced (_ :: (G.chordArc e ++ G.trackWord T))
    refine List.isChain_cons.2 ⟨fun y hy => ?_, List.isChain_append.2 ⟨hchord e, ih hT,
      fun x hx y hy => ?_⟩⟩
    · by_cases hc : G.chordArc e = []
      · rw [hc, List.nil_append] at hy
        rcases T with - | ⟨e', T⟩
        · simp [trackWord] at hy
        obtain rfl : y = Sum.inl (G.τ e'.1) := (Option.some.inj hy).symm
        intro he
        have he' := Sum.inl.inj (he.trans (show G.blowUp.τ (Sum.inl (G.τ e.1)) =
          Sum.inl (G.τ (G.τ e.1)) from rfl))
        rw [← (List.isChain_cons_cons.1 h.2).1, G.τ_τ] at he'
        -- a chord without an arc joins two different darts
        obtain ⟨a, r⟩ := e
        have hend := D.isChordEnd_of_pos (h.1 (a, r) List.mem_cons_self)
        have ha : a ∉ G.marked := fun ha => by
          unfold chordArc at hc
          split_ifs at hc with hr
          · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hend.1; omega⟩
            simp [circleArc, ha] at hc
          · have hk := hend.mate.1
            rw [mate_snd] at hk
            obtain ⟨r', hr'⟩ : ∃ r', G.keyBound a - r = r' + 1 :=
              ⟨G.keyBound a - r - 1, by dsimp only at hk; omega⟩
            have hb : G.mateDart (a, r) ∈ G.marked := (sameVertex_mateDart (a, r)).mem_marked.1 ha
            simp [hr', circleArc, hb, revWalk] at hc
        have hr : r < G.valence a := keyBound_of_notMem ha ▸ hend.2
        rw [mateDart_of_le hr.le] at he'
        exact pow_ne_pow (a := a) (i := 0) (j := r) hend.1 (by simpa [valence] using hr)
          (by simpa using he'.symm)
      · rw [List.head?_append_of_ne_nil _ hc] at hy
        obtain ⟨p, rfl⟩ := harc y hy
        simp [blowUp]
    · rcases T with - | ⟨e', T⟩
      · simp [trackWord] at hy
      obtain rfl : y = Sum.inl (G.τ e'.1) := (Option.some.inj hy).symm
      have hx' : x ∈ G.chordArc e := List.mem_of_getLast? hx
      rcases x with d | p
      · have : d ∈ unblow (G.chordArc e) := by
          exact List.mem_filterMap.2 ⟨_, hx', rfl⟩
        rw [unblow_chordArc] at this
        simp at this
      · simp [blowUp]

end GluingData

end FatMap

end FatGraph

end Surface

end
