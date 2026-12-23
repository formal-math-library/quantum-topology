/-
The images of chord ends under a fat map.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Chord
import Canon.Lemmas.Surface.FatGraph.Junction

/-!
# Images of chord ends

* `Surface.FatGraph.FatMap.turnKey_mate`: the two keys of a turn name the ends of one chord.
* `Surface.FatGraph.FatMap.endImage_spec`: a chord goes to a chord or degenerates.
* `Surface.FatGraph.FatMap.imageKey_eq_arcLen`: a forward key counts the darts passed between the
  two images.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace FatMap

variable (g : FatMap G H) {x y : g.Strands}

/-- The strands of a dart run over its image. -/
theorem map_over_strandList (d : G.Dart) : (g.strandList d).map Strand.over = g.word d := by
  refine List.ext_getElem (by simp [strandList]) fun i h₁ h₂ => ?_
  simp [strandList, Strand.over]

theorem arcLen_le_valence (h : H.SameVertex x.over y.over) :
    g.arcLen x y ≤ H.valence x.over := by
  unfold arcLen
  split_ifs
  exacts [Nat.zero_le _, steps_le_self h]

theorem turnKey_of_notMem (hx : x.over ∉ H.marked) :
    g.turnKey x y = if x.over = y.over then 0 else H.steps x.over y.over := by
  unfold turnKey
  by_cases h : x.over = y.over
  · rw [if_pos ⟨hx, h⟩, if_pos h]
  · rw [if_neg fun h' => h h'.2, if_neg h, if_pos, g.arcLen_of_over_ne h]
    intro u hu hb
    exact hx ((g.sameVertex_over_of_cycBtw hb).1.mem_marked.2 (g.over_mem_marked hu))

theorem turnKey_of_isFree (hx : x.over ∈ H.marked) (hf : g.IsFree x y) :
    g.turnKey x y = g.arcLen x y := by
  rw [turnKey, if_neg fun h => h.1 hx, if_pos hf]

theorem turnKey_of_not_isFree (hx : x.over ∈ H.marked) (hf : ¬ g.IsFree x y) :
    g.turnKey x y =
      if g.arcLen y x = 0 then 0 else H.keyBound x.over - g.arcLen y x := by
  rw [turnKey, if_neg fun h => h.1 hx, if_neg hf]

/-- Over a marked vertex a turn is free on one side only. -/
theorem isFree_iff_not_isFree (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) (hne : x ≠ y)
    (hm : x.over ∈ H.marked) : g.IsFree x y ↔ ¬ g.IsFree y x := by
  obtain ⟨m, hmm, hmv⟩ := g.exists_isMarked_over hm
  have hy : ¬ y.IsMarked := fun h => hx ((g.isMarked_iff_of_sameVertex hxy).2 h)
  rcases g.cycBtw_or_cycBtw_of_isMarked hxy hx hne hmm hmv with h | h
  · exact iff_of_true (g.isFree_of_cycBtw hxy hx hmm h) (g.not_isFree_of_cycBtw hmm h)
  · exact iff_of_false (g.not_isFree_of_cycBtw hmm h)
      (not_not.2 (g.isFree_of_cycBtw (g.strandSameVertex_symm hxy) hy hmm h))

private theorem mate_arcLen (hv : H.SameVertex x.over y.over) :
    H.mateDart (x.over, g.arcLen x y) = y.over := by
  rw [mateDart_of_le (g.arcLen_le_valence hv), g.pow_arcLen hv]

/-- The keys of a turn at its two strands name the two ends of one chord. -/
theorem turnKey_mate (hxy : x.SameVertex y) (hx : ¬ x.IsMarked) (hne : x ≠ y) :
    (g.turnKey x y = 0 → g.turnKey y x = 0) ∧
      (g.turnKey x y ≠ 0 → H.IsChordEnd (x.over, g.turnKey x y) ∧
        H.mate (x.over, g.turnKey x y) = (y.over, g.turnKey y x)) := by
  have hv := g.sameVertex_over hxy
  have hyx := g.strandSameVertex_symm hxy
  by_cases hm : x.over ∈ H.marked
  · have hm' : y.over ∈ H.marked := hv.mem_marked.1 hm
    have hk : H.keyBound y.over = H.keyBound x.over := keyBound_eq_of_sameVertex hv
    have hM := keyBound_of_mem hm
    have hiff := g.isFree_iff_not_isFree hxy hx hne hm
    by_cases hf : g.IsFree x y
    · rw [g.turnKey_of_isFree hm hf, g.turnKey_of_not_isFree hm' (hiff.1 hf), hk]
      have hle := g.arcLen_le_valence hv
      refine ⟨fun h => if_pos h,
        fun h => ⟨⟨Nat.pos_of_ne_zero h, by simp only; omega⟩, Prod.ext ?_ ?_⟩⟩
      · exact g.mate_arcLen hv
      · simp only [mate_snd, if_neg h]
    · have hf' : g.IsFree y x := by
        by_contra h
        exact hf (hiff.2 h)
      rw [g.turnKey_of_isFree hm' hf', g.turnKey_of_not_isFree hm hf]
      have hle := g.arcLen_le_valence hv.symm
      rw [valence_eq_of_sameVertex hv] at hle
      by_cases h0 : g.arcLen y x = 0
      · simp [h0]
      rw [if_neg h0]
      refine ⟨fun h => absurd h (by omega), fun _ =>
        ⟨⟨by omega, (show H.keyBound x.over - g.arcLen y x < H.keyBound x.over by omega)⟩, ?_⟩⟩
      have he : H.IsChordEnd (y.over, g.arcLen y x) :=
        ⟨Nat.pos_of_ne_zero h0, by simp only; omega⟩
      have h := mate_mate he
      rw [show H.mate (y.over, g.arcLen y x) = (x.over, H.keyBound x.over - g.arcLen y x) from
        Prod.ext (g.mate_arcLen hv.symm) (by simp only [mate_snd, hk])] at h
      exact h
  · have hm' : y.over ∉ H.marked := fun h => hm (hv.mem_marked.2 h)
    rw [g.turnKey_of_notMem hm, g.turnKey_of_notMem hm']
    by_cases ho : x.over = y.over
    · simp [ho]
    rw [if_neg ho, if_neg (Ne.symm ho)]
    have hlt : H.steps x.over y.over < H.valence x.over := steps_lt_self hv ho
    have hadd : H.steps x.over y.over + H.steps y.over x.over = H.valence x.over :=
      steps_add_steps hv ho
    have hM := keyBound_of_notMem hm
    refine ⟨fun h => absurd h (steps_pos hv).ne', fun _ =>
      ⟨⟨steps_pos hv, by simp only; omega⟩, Prod.ext ?_ ?_⟩⟩
    · rw [mate_fst, mateDart_of_le hlt.le, pow_steps hv]
    · simp only [mate_snd]
      omega

/-- A key up to the valence is the number of darts passed. -/
theorem turnKey_eq_arcLen (hxy : x.SameVertex y) (h0 : g.turnKey x y ≠ 0)
    (hle : g.turnKey x y ≤ H.valence x.over) :
    g.turnKey x y = g.arcLen x y ∧ g.IsFree x y := by
  have hv := g.sameVertex_over hxy
  by_cases hm : x.over ∈ H.marked
  · by_cases hf : g.IsFree x y
    · exact ⟨g.turnKey_of_isFree hm hf, hf⟩
    · exfalso
      rw [g.turnKey_of_not_isFree hm hf] at h0 hle
      have hM := keyBound_of_mem hm
      have h := g.arcLen_le_valence hv.symm
      rw [valence_eq_of_sameVertex hv] at h
      split_ifs at h0 hle with h1
      · exact h0 rfl
      · omega
  · have hf : g.IsFree x y := fun u hu hb =>
      hm ((g.sameVertex_over_of_cycBtw hb).1.mem_marked.2 (g.over_mem_marked hu))
    rw [g.turnKey_of_notMem hm] at h0 ⊢
    split_ifs at h0 ⊢ with ho
    · exact absurd rfl h0
    · exact ⟨(g.arcLen_of_over_ne ho).symm, hf⟩

/-! ### Images of chord ends -/

theorem first_sameVertex {a b : G.Dart} (h : G.SameVertex a b) :
    (g.first a).SameVertex (g.first b) :=
  Or.inl ⟨rfl, rfl, h⟩

variable {e : G.Dart × ℕ}

theorem endImage_fst : (g.endImage e).1 = (g.first e.1).over := rfl

theorem imageKey_of_notMem (he : e.1 ∉ G.marked) :
    g.imageKey e = g.turnKey (g.first e.1) (g.first (G.mateDart e)) :=
  if_neg he

theorem imageKey_of_le (he : e.1 ∈ G.marked) (hr : e.2 ≤ G.valence e.1) :
    g.imageKey e = g.arcLen (g.first e.1) (g.first (G.mateDart e)) := by
  rw [imageKey, if_pos he, if_pos hr]

theorem imageKey_of_lt (he : e.1 ∈ G.marked) (hr : G.valence e.1 < e.2) :
    g.imageKey e = if g.arcLen (g.first (G.mateDart e)) (g.first e.1) = 0 then 0
      else H.keyBound (g.first e.1).over -
        g.arcLen (g.first (G.mateDart e)) (g.first e.1) := by
  rw [imageKey, if_pos he, if_neg (not_le.2 hr)]

/-- A chord goes to a chord, or both of its ends degenerate. -/
theorem endImage_spec (he : G.IsChordEnd e) :
    (g.imageKey e = 0 → g.imageKey (G.mate e) = 0) ∧
      (g.imageKey e ≠ 0 → H.IsChordEnd (g.endImage e) ∧
        g.endImage (G.mate e) = H.mate (g.endImage e)) := by
  obtain ⟨a, r⟩ := e
  have hsv := sameVertex_mateDart (a, r)
  have hb : G.mateDart (G.mate (a, r)) = a := congrArg Prod.fst (mate_mate he)
  by_cases ha : a ∈ G.marked
  · have hb' : (G.mate (a, r)).1 ∈ G.marked := hsv.mem_marked.1 ha
    have hval : G.valence (G.mate (a, r)).1 = G.valence a := valence_eq_of_sameVertex hsv
    have hiff : (G.mate (a, r)).2 ≤ G.valence a ↔ G.valence a < r := he.mate_snd_le_iff ha
    have hv : H.SameVertex (g.first a).over (g.first (G.mate (a, r)).1).over :=
      g.sameVertex_over (g.first_sameVertex hsv)
    have hk : H.keyBound (g.first (G.mate (a, r)).1).over = H.keyBound (g.first a).over :=
      keyBound_eq_of_sameVertex hv
    have hm : (g.first a).over ∈ H.marked := g.over_mem_marked (g.isMarked_first ha)
    have hm' : (g.first (G.mate (a, r)).1).over ∈ H.marked :=
      g.over_mem_marked (g.isMarked_first hb')
    have hM := keyBound_of_mem hm
    by_cases hr : r ≤ G.valence a
    · have h₂ : g.imageKey (G.mate (a, r)) =
          if g.arcLen (g.first a) (g.first (G.mate (a, r)).1) = 0 then 0
          else H.keyBound (g.first a).over - g.arcLen (g.first a) (g.first (G.mate (a, r)).1) := by
        rw [g.imageKey_of_lt hb' (by omega), hb, hk]
      rw [g.imageKey_of_le (e := (a, r)) ha hr, h₂]
      have hle := g.arcLen_le_valence hv
      refine ⟨fun h => if_pos h, fun h => ⟨⟨?_, ?_⟩, ?_⟩⟩
      · show 0 < g.imageKey (a, r)
        rw [g.imageKey_of_le (e := (a, r)) ha hr]
        exact Nat.pos_of_ne_zero h
      · show g.imageKey (a, r) < H.keyBound (g.first a).over
        rw [g.imageKey_of_le (e := (a, r)) ha hr]
        simp only [mate_fst] at hle ⊢
        omega
      · refine Prod.ext ?_ ?_
        · show (g.first (G.mate (a, r)).1).over =
            H.mateDart ((g.first a).over, g.imageKey (a, r))
          rw [g.imageKey_of_le (e := (a, r)) ha hr]
          exact (g.mate_arcLen hv).symm
        · show g.imageKey (G.mate (a, r)) = H.keyBound (g.first a).over - g.imageKey (a, r)
          rw [h₂, g.imageKey_of_le (e := (a, r)) ha hr]
          exact if_neg h
    · have hr' : (G.mate (a, r)).2 ≤ G.valence (G.mate (a, r)).1 := by omega
      have h₂ : g.imageKey (G.mate (a, r)) =
          g.arcLen (g.first (G.mate (a, r)).1) (g.first a) := by
        rw [g.imageKey_of_le hb' hr', hb]
      rw [g.imageKey_of_lt (e := (a, r)) ha (by simp only; omega), h₂, ← mate_fst]
      have hle := g.arcLen_le_valence hv.symm
      rw [valence_eq_of_sameVertex hv] at hle
      by_cases h0 : g.arcLen (g.first (G.mate (a, r)).1) (g.first a) = 0
      · simp [h0]
      rw [if_neg h0]
      refine ⟨fun h => absurd h (by dsimp only at h0 ⊢; omega), fun _ => ?_⟩
      have hc : H.IsChordEnd (g.endImage (G.mate (a, r))) := by
        show 0 < g.imageKey _ ∧ g.imageKey _ < H.keyBound (g.first (G.mate (a, r)).1).over
        rw [h₂, hk]
        exact ⟨Nat.pos_of_ne_zero h0, by omega⟩
      have hmate : H.mate (g.endImage (G.mate (a, r))) = g.endImage (a, r) := by
        refine Prod.ext ?_ ?_
        · show H.mateDart ((g.first (G.mate (a, r)).1).over, g.imageKey (G.mate (a, r))) =
            (g.first a).over
          rw [h₂]
          exact g.mate_arcLen hv.symm
        · show H.keyBound (g.first (G.mate (a, r)).1).over - g.imageKey (G.mate (a, r)) =
            g.imageKey (a, r)
          rw [h₂, hk, g.imageKey_of_lt (e := (a, r)) ha (by simp only; omega), ← mate_fst,
            if_neg h0]
      exact ⟨hmate ▸ hc.mate, by rw [← hmate, mate_mate hc]⟩
  · have hb' : (G.mate (a, r)).1 ∉ G.marked := fun h => ha (hsv.mem_marked.2 h)
    have hne : g.first a ≠ g.first (G.mate (a, r)).1 := by
      intro h
      have hr : r < G.valence a := keyBound_of_notMem ha ▸ he.2
      have e0 : a = (G.σ ^ r) a := (g.first_injective h).trans (mateDart_of_le hr.le)
      have hn : (G.σ ^ 0) a ≠ (G.σ ^ r) a := by
        refine pow_ne_pow he.1 ?_
        rw [Nat.zero_add]
        exact hr
      exact hn (by simpa using e0)
    have key := g.turnKey_mate (g.first_sameVertex hsv) (fun h => ha h.2) hne
    have h₂ : g.imageKey (G.mate (a, r)) =
        g.turnKey (g.first (G.mate (a, r)).1) (g.first a) := by
      rw [g.imageKey_of_notMem hb', hb]
    rw [endImage, endImage, g.imageKey_of_notMem (e := (a, r)) ha, h₂]
    exact ⟨key.1, fun h => ⟨(key.2 h).1, (key.2 h).2.symm⟩⟩

/-- A forward key counts the darts passed between the two images. -/
theorem imageKey_eq_arcLen (h0 : g.imageKey e ≠ 0)
    (hle : g.imageKey e ≤ H.valence (g.first e.1).over) :
    g.imageKey e = g.arcLen (g.first e.1) (g.first (G.mateDart e)) ∧
      (e.1 ∈ G.marked → e.2 ≤ G.valence e.1) ∧
      (e.1 ∉ G.marked → g.IsFree (g.first e.1) (g.first (G.mateDart e))) := by
  by_cases ha : e.1 ∈ G.marked
  · have hr : e.2 ≤ G.valence e.1 := by
      by_contra hr
      rw [g.imageKey_of_lt ha (not_le.1 hr)] at h0 hle
      have hv := g.sameVertex_over (g.first_sameVertex (sameVertex_mateDart e))
      have h := g.arcLen_le_valence hv.symm
      rw [valence_eq_of_sameVertex hv] at h
      have hM := keyBound_of_mem (g.over_mem_marked (g.isMarked_first ha))
      split_ifs at h0 hle with h1
      · exact h0 rfl
      · omega
    exact ⟨g.imageKey_of_le ha hr, fun _ => hr, fun h => absurd ha h⟩
  · rw [g.imageKey_of_notMem ha] at h0 hle ⊢
    have h := g.turnKey_eq_arcLen (g.first_sameVertex (sameVertex_mateDart e)) h0 hle
    exact ⟨h.1, fun h' => absurd h' ha, fun _ => h.2⟩

/-- Over a marked vertex the keys of a marked vertex keep the side of the free arc. -/
theorem imageKey_le_valence_iff (ha : e.1 ∈ G.marked)
    (h0 : g.imageKey e ≠ 0) :
    g.imageKey e ≤ H.valence (g.first e.1).over ↔ e.2 ≤ G.valence e.1 := by
  refine ⟨fun h => (g.imageKey_eq_arcLen h0 h).2.1 ha, fun h => ?_⟩
  rw [g.imageKey_of_le ha h]
  exact g.arcLen_le_valence (g.sameVertex_over (g.first_sameVertex (sameVertex_mateDart e)))

end FatMap

end FatGraph

end Surface

end
