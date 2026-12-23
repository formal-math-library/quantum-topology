import Canon.Lemmas.WFoam.ChordRel.Renumber
import Canon.Lemmas.WFoam.SKTG.Isotopy.Unzip

/-!
# Renumbering the vertices of plane diagrams

The vertices of a plane diagram are numbered so that an operation can name an edge by one of its
ends. The numbers serve for nothing else: renumbering the vertices gives a plane diagram, respects
isotopy, and commutes with the operations when the edges are named by the new numbers.

## Main definitions

* `WFoamB.SKTG.exchangeVertices`: a diagram with the numbers of two consecutive vertices exchanged.

## Main results

* `WFoamB.SKTG.IsDiagram.renumberVertices`, `WFoamB.SKTG.Isotopic.renumberVertices`.
* `WFoamB.SKTG.exists_gaussUnary_exchangeVertices`: the orientation switches and the unzips.
* `WFoamB.SKTG.exists_glue_exchangeVertices_left`,
  `WFoamB.SKTG.exists_glue_exchangeVertices_right`: the operations with two inputs.

-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel Function

variable {σ : Type} {g : ℕ → ℕ} {d d' : Diagram Bool} {v v' : ℕ}

theorem follows_renumber {α : Type*} {ι : α → α} {F : Mark → Bool → α} {E₀ E₁ : End → α}
    {d : Diagram σ} : Follows ι F E₀ E₁ (d.renumber g id) ↔
      Follows ι F (fun e => E₀ (End.map id g id e)) (fun e => E₁ (End.map id g id e)) d :=
  and_congr List.forall_mem_map Iff.rfl

/-- Renumbering the vertices keeps the plane diagrams. -/
theorem IsDiagram.renumberVertices (h : IsDiagram d) (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) : IsDiagram (d.renumber g id) := by
  have hn : (d.renumber g id).vertices.length = d.vertices.length := length_renumberTypes _ _
  have hp : IsPlain (d.renumber g id) :=
    ⟨h.1.renumber hg hlt (fun _ => rfl) fun _ => id, h.2.1, fun hw => h.2.2.1 (by
      have e : (d.renumber g id).marks = d.marks := congrArg List.flatten (words_mapEnds _ d)
      rwa [e] at hw), h.2.2.2.1⟩
  refine hp.isDiagram ((planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends).2
    fun F E hF => ?_)
  have hff : ∀ e, End.map id g id (End.map id g id e) = e := by
    rintro (i | ⟨v, l⟩ | c)
    exacts [rfl, congrArg (End.leg · l) (hg v), rfl]
  obtain ⟨G, K, hL⟩ := (planar_iff_exists_isLift h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 h.2.2.2.2 F
    (fun e => E (End.map id g id e))
    ⟨follows_renumber.1 hF.follows, hF.crossing, fun v hv => hF.vertex (g v) (hn ▸ hlt v hv)⟩
  refine ⟨G, fun e => K (End.map id g id e), ⟨⟨follows_renumber.2 ?_, hL.crossing,
    fun v hv => hL.vertex (g v) (hlt v (hn ▸ hv))⟩, hL.mark, fun v hv l => ?_, hL.tangle,
    hL.ends⟩⟩
  · simp only [hff]
    exact hL.follows
  · have := hL.leg (g v) (hlt v (hn ▸ hv)) l
    rwa [show End.map id g id (End.leg (g v) l) = End.leg v l from hff (End.leg v l)] at this

/-- The fourth move at a renumbered vertex. -/
theorem slide_renumber (hg : ∀ k, g (g k) = k) (up : Bool) (v : ℕ) (l : Leg) (c : ℕ) :
    slide up (g v) l c (d.renumber g id) = (slide up v l c d).renumber g id := by
  have hf := map_injective_of_involutive hg
  have hA : ∀ l, ((d.renumber g id).strandFrom (End.leg (g v) l)).isSome =
      (d.strandFrom (End.leg v l)).isSome := fun l =>
    (congrArg Option.isSome (strandFrom_renumber hf (End.leg v l) d)).trans (Option.isSome_map ..)
  have hI : ∀ (l : Leg) (x : Mark) (y : Diagram Bool),
      insertAt (End.leg (g v) l) x (y.mapEnds (End.map id g id)) =
        (insertAt (End.leg v l) x y).mapEnds (End.map id g id) := fun l x y =>
    insertAt_mapEnds hf (End.leg v l) x y
  have hB : ∀ (φ : Mark → List Mark), (d.renumber g id).bindMarks φ =
      ((d.bindMarks φ).mapEnds (End.map id g id)).setVertices (renumberTypes g d.vertices) :=
    bindMarks_renumber
  have hI' : ∀ (ε : End) (x : Mark) (y : Diagram Bool) (vs : List Bool),
      insertAt ε x (y.setVertices vs) = (insertAt ε x y).setVertices vs := fun _ _ _ _ => rfl
  unfold slide
  simp only [hA, hB, hI', hI]
  rfl

/-- Renumbering the vertices respects the moves. -/
theorem Move.renumberVertices (h : Move d d') (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) :
    Move (d.renumber g id) (d'.renumber g id) := by
  have hv := h.shape.1
  refine ⟨h.1.renumberVertices hg hlt, h.2.1.renumberVertices hg (by rwa [hv]), ?_⟩
  have e : d'.renumber g id =
      (d'.mapEnds (End.map id g id)).setVertices (renumberTypes g d.vertices) := by
    rw [← hv]
    rfl
  obtain ⟨-, -, h | h | h | h | h | h⟩ := h
  · exact Or.inl ⟨h.1, congrArg (renumberTypes g) h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1.map _, h.2.2.2.2.2⟩
  · exact Or.inr (Or.inl (e ▸ (h.mapEnds _).setVertices _))
  · exact Or.inr (Or.inr (Or.inl (e ▸ (h.mapEnds _).setVertices _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (e ▸ (h.mapEnds _).setVertices _))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e ▸ (h.mapEnds _).setVertices _)))))
  · obtain ⟨up, v, hv', l, c, hc, hn, rfl⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨up, g v, List.mem_range.2 ?_, l, c, hc, ?_,
      (slide_renumber hg up v l c).symm⟩))))
    · exact (length_renumberTypes g d.vertices).symm ▸ hlt v (List.mem_range.1 hv')
    · exact (nextTo_mapEnds (map_injective_of_involutive hg) _ (End.leg v l) d).2 hn

/-- Isotopic diagrams have the same vertices. -/
theorem Isotopic.vertices_eq (h : Isotopic d d') : d'.vertices = d.vertices := by
  induction h with
  | rel _ _ h => exact h.shape.1
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h'.trans h

/-- **Renumbering the vertices respects isotopy.** -/
theorem Isotopic.renumberVertices (h : Isotopic d d') (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) :
    Isotopic (d.renumber g id) (d'.renumber g id) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.renumberVertices hg hlt)
  | refl => exact .refl _
  | symm _ _ h ih => exact (ih (by rwa [Isotopic.vertices_eq h] at hlt)).symm
  | trans _ _ _ h _ ih ih' => exact (ih hlt).trans _ _ _ (ih' (by rwa [Isotopic.vertices_eq h]))

/-! ### Operations with one input -/

/-- The unzip of the edge that starts at a vertex of a diagram with renumbered vertices: the
vertices that remain are numbered in the order of their old numbers. -/
theorem unzipFrom_renumber (h : IsDiagram d) (hg : IsAdjacentSwap d.vertices.length g) (v : ℕ) :
    ∃ g', IsAdjacentSwap (unzipFrom v d).vertices.length g' ∧
      unzipFrom (g v) (d.renumber g id) = (unzipFrom v d).renumber g' id := by
  have hd := h.1.1
  have hgg := hg.involutive
  have hlt : ∀ k < d.vertices.length, g k < d.vertices.length := fun k hk => hg.lt hk
  have hf := map_injective_of_involutive hg.involutive
  by_cases hu : ∃ v', UnzipAt v v' d
  · obtain ⟨v', hu⟩ := hu
    obtain ⟨w, hs, hew⟩ := hu.exists_word hd
    have hm := List.mem_of_find?_eq_some hs
    have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds
      (hd.mem_iff.1 (mem_strandEnds_of_mem_starts (List.mem_map_of_mem hm)))
    have hv' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds
      (hd.mem_iff.1 (mem_strandEnds_of_mem_stops (List.mem_map_of_mem hm)))
    obtain ⟨g', ha, -, hE, hT⟩ := hg.exists_pair hv hv' hu.1.1
    refine ⟨g', ?_, ?_⟩
    · have hl : (unzipFrom v d).vertices.length = d.vertices.length - 2 := by
        have := hu.1.1
        rw [unzipFrom_eq hu hd]
        change (unzipped v v' d).vertices.length = _
        rw [(ends_vertices_unzipped hu).2, List.length_eraseIdx, List.length_eraseIdx]
        split_ifs <;> omega
      rwa [hl]
    · have hew' : edgeWord (g v) (d.renumber g id) = edgeWord v d := by
        unfold edgeWord
        rw [show (d.renumber g id).strandFrom (End.leg (g v) 0) = _ from
          strandFrom_renumber hf (End.leg v 0) d]
        cases d.strandFrom (End.leg v 0) <;> rfl
      rw [unzipFrom_eq hu hd, unzipFrom_eq ((unzipAt_renumber hgg hlt v v').2 hu)
        (h.renumberVertices hgg hlt).1.1, ← compact_renumber]
      unfold unzipped
      rw [hew', show (d.renumber g id).vertices.getD (g v) true = _ from
        getD_renumberTypes hgg hlt v, bindMarks_renumber]
      refine congrArg compact (unzipWith_renumber (d := (d.bindMarks (doubleMark d.chords
        (d.vertices.getD v true) (edgeWord v d) false)).setChords
          (d.chords ++ d.chords ++ d.chords ++ d.chords)) ?_ (unzipAt_reword hu _ _) ?_ hf _ _ hE
            hT)
      · exact hasSkeleton_bindMarks hd _
      · intro hm'
        have hm' : Mark.wen ∈ edgeWord v (d.bindMarks (doubleMark d.chords
          (d.vertices.getD v true) (edgeWord v d) false)) := hm'
        rw [edgeWord_bindMarks, hew] at hm'
        have hm' : Mark.wen ∈ wens _ := List.mem_filter.2 ⟨hm', decide_eq_true rfl⟩
        rw [wens_flatMap_doubleMark] at hm'
        exact h.2.2.1 (mem_marks.2 (Or.inl ⟨_, hm, List.mem_of_mem_filter hm'⟩))
  · refine ⟨g, ?_, ?_⟩
    · rwa [unzipFrom_of_forall_not fun v' h => hu ⟨v', h⟩]
    · rw [unzipFrom_of_forall_not fun v' h => hu ⟨v', h⟩, unzipFrom_of_forall_not fun v' h => ?_]
      rw [← hgg v'] at h
      exact hu ⟨_, (unzipAt_renumber hgg hlt v _).1 h⟩

/-- **Renumbering the vertices and the unzip.** The unzip of an edge of a diagram with renumbered
vertices is the unzip of the edge of the diagram with renumbered vertices. -/
theorem unzip_renumber (h : IsDiagram d) (hg : IsAdjacentSwap d.vertices.length g)
    (ε : End) : ∃ g', IsAdjacentSwap (unzip ε d).vertices.length g' ∧
      unzip (End.map id g id ε) (d.renumber g id) = (unzip ε d).renumber g' id := by
  have hf := map_injective_of_involutive hg.involutive
  rcases ε with i | ⟨v, l⟩ | c
  · exact ⟨g, hg, rfl⟩
  · have h1 := strandFrom_renumber hf (End.leg v 0) d
    have h2 := strandInto_renumber hf (End.leg v 0) d
    change ∃ g', IsAdjacentSwap (unzip (End.leg v l) d).vertices.length g' ∧
      unzip (End.leg (g v) l) (d.renumber g id) = (unzip (End.leg v l) d).renumber g' id
    change (d.renumber g id).strandFrom (End.leg (g v) 0) = _ at h1
    change (d.renumber g id).strandInto (End.leg (g v) 0) = _ at h2
    simp only [unzip]
    by_cases hl : l = 0
    · rw [if_pos hl, if_pos hl, h1, h2]
      rcases d.strandFrom (End.leg v 0) with _ | s
      · rcases d.strandInto (End.leg v 0) with _ | ⟨i | ⟨v', l'⟩ | c, w, b⟩
        · exact ⟨g, hg, rfl⟩
        · exact ⟨g, hg, rfl⟩
        · change ∃ g', IsAdjacentSwap (if l' = 0 then unzipFrom v' d else d).vertices.length g' ∧
            (if l' = 0 then unzipFrom (g v') (d.renumber g id) else _) =
              (if l' = 0 then unzipFrom v' d else d).renumber g' id
          split_ifs
          exacts [unzipFrom_renumber h hg v', ⟨g, hg, rfl⟩]
        · exact ⟨g, hg, rfl⟩
      · exact unzipFrom_renumber h hg v
    · rw [if_neg hl, if_neg hl]
      exact ⟨g, hg, rfl⟩
  · exact ⟨g, hg, rfl⟩

/-- **Renumbering the vertices and the operations with one input.** The operation on a diagram with
renumbered vertices is the operation on the diagram, with renumbered vertices. -/
theorem gaussUnary_renumber (h : IsDiagram d) (hg : IsAdjacentSwap d.vertices.length g)
    (i : Op₁) : ∃ g', IsAdjacentSwap (gaussUnary i d).vertices.length g' ∧
      gaussUnary (Sum.map (Sum.map (End.map id g id) id) (End.map id g id) i) (d.renumber g id) =
        (gaussUnary i d).renumber g' id := by
  rcases i with (ε | k) | ε
  · refine ⟨g, ?_, switchWith_renumber hg.involutive (fun k hk => hg.lt hk) not ε⟩
    have : (switch ε d).vertices.length = d.vertices.length := by
      unfold switch switchWith
      split
      exacts [rfl, (length_flipAt _ _).trans (length_flipAt _ _)]
    exact this ▸ hg
  · refine ⟨g, ?_, switchLoop_renumber not k⟩
    have : (switchLoop not k d).vertices = d.vertices := by
      unfold switchLoop
      split <;> rfl
    exact (congrArg List.length this).symm ▸ hg
  · exact unzip_renumber h hg ε

/-! ### Exchanging the numbers of two vertices -/

/-- Renumbering the vertices twice by an involution changes nothing. -/
theorem renumber_renumber {d : Diagram σ} (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) :
    (d.renumber g id).renumber g id = d := by
  have hv : renumberTypes g (renumberTypes g d.vertices) = d.vertices :=
    List.ext_getElem (by simp [length_renumberTypes]) fun i h1 h2 => by
      simp [renumberTypes, List.getD_eq_getElem?_getD, hlt i h2, hg, h2]
  have hs : (d.strands.map fun s => (End.map id g id s.1, s.2.1, End.map id g id s.2.2)).map
      (fun s => (End.map id g id s.1, s.2.1, End.map id g id s.2.2)) = d.strands := by
    have hf : ∀ e, End.map id g id (End.map id g id e) = e := by
      rintro (i | ⟨v, l⟩ | c)
      exacts [rfl, congrArg (End.leg · l) (hg v), rfl]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id d.strands]
    exact List.map_congr_left fun s _ => Prod.ext (hf s.1) (Prod.ext rfl (hf s.2.2))
  change Diagram.mk d.ends (renumberTypes g (renumberTypes g d.vertices)) d.caps
    ((d.strands.map _).map _) d.loops d.chords = d
  rw [hv, hs]
  rfl

/-- The diagram with the numbers of its vertices `i` and `i + 1` exchanged. A diagram without a
vertex number `i + 1` is returned unchanged. -/
def exchangeVertices (i : ℕ) (d : Diagram σ) : Diagram σ :=
  if i + 1 < d.vertices.length then d.renumber (Equiv.swap i (i + 1)) id else d

theorem exchangeVertices_of_lt {i : ℕ} {d : Diagram σ} (h : i + 1 < d.vertices.length) :
    exchangeVertices i d = d.renumber (Equiv.swap i (i + 1)) id := if_pos h

/-- Exchanging the numbers of two vertices twice changes nothing. -/
@[simp] theorem exchangeVertices_exchangeVertices (i : ℕ) (d : Diagram σ) :
    exchangeVertices i (exchangeVertices i d) = d := by
  by_cases h : i + 1 < d.vertices.length
  · have hg : IsAdjacentSwap d.vertices.length (Equiv.swap i (i + 1)) := Or.inr ⟨i, h, rfl⟩
    rw [exchangeVertices_of_lt h, exchangeVertices_of_lt (lt_of_lt_of_eq h
      (length_renumberTypes _ _).symm), renumber_renumber hg.involutive fun k hk => hg.lt hk]
  · have : exchangeVertices i d = d := if_neg h
    rw [this, this]

/-- A renumbering that exchanges two consecutive vertices, or none. -/
theorem exists_renumber_eq_exchangeVertices {d : Diagram σ}
    (hg : IsAdjacentSwap d.vertices.length g) : ∃ i, d.renumber g id = exchangeVertices i d := by
  rcases hg with rfl | ⟨i, hi, rfl⟩
  · exact ⟨d.vertices.length, (renumber_id d).trans (if_neg (by omega)).symm⟩
  · exact ⟨i, (exchangeVertices_of_lt hi).symm⟩

/-- Exchanging the numbers of two vertices keeps the plane diagrams. -/
theorem IsDiagram.exchangeVertices (h : IsDiagram d) (i : ℕ) :
    IsDiagram (exchangeVertices i d) := by
  unfold SKTG.exchangeVertices
  split_ifs with hi
  · have hg : IsAdjacentSwap d.vertices.length (Equiv.swap i (i + 1)) := Or.inr ⟨i, hi, rfl⟩
    exact h.renumberVertices hg.involutive fun k hk => hg.lt hk
  · exact h

/-- Exchanging the numbers of two vertices respects isotopy. -/
theorem Isotopic.exchangeVertices (h : Isotopic d d') (i : ℕ) :
    Isotopic (exchangeVertices i d) (SKTG.exchangeVertices i d') := by
  unfold SKTG.exchangeVertices
  rw [h.vertices_eq]
  split_ifs with hi
  · have hg : IsAdjacentSwap d.vertices.length (Equiv.swap i (i + 1)) := Or.inr ⟨i, hi, rfl⟩
    exact h.renumberVertices hg.involutive fun k hk => hg.lt hk
  · exact h

/-- The new name of an end of an edge when the numbers of the vertices `i` and `i + 1` are
exchanged. -/
def exchangeEnd (i : ℕ) : End → End :=
  End.map id (Equiv.swap i (i + 1)) id

/-- **The orientation switches and the unzips do not depend on the numbers of the vertices.** -/
theorem exists_gaussUnary_exchangeVertices (h : IsDiagram d) {i : ℕ}
    (hi : i + 1 < d.vertices.length) (j : Op₁) :
    ∃ i', gaussUnary (Sum.map (Sum.map (exchangeEnd i) id) (exchangeEnd i) j)
      (exchangeVertices i d) = exchangeVertices i' (gaussUnary j d) := by
  obtain ⟨g', hg', e⟩ := gaussUnary_renumber h (Or.inr ⟨i, hi, rfl⟩) j
  obtain ⟨i', e'⟩ := exists_renumber_eq_exchangeVertices hg'
  exact ⟨i', by rw [exchangeVertices_of_lt hi, ← e', ← e]; rfl⟩

/-- **The operations with two inputs do not depend on the numbers of the vertices** of their first
input. -/
theorem exists_glue_exchangeVertices_left {a b : Diagram σ} (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) {i : ℕ} (hi : i + 1 < a.vertices.length) (j : Op₂) :
    ∃ i', glue (Sum.map (Sum.map (exchangeEnd i) id)
      (Sum.map id (Prod.map (Sum.map (exchangeEnd i) id) id)) j) (exchangeVertices i a) b =
        exchangeVertices i' (glue j a b) := by
  obtain ⟨hg', e⟩ := glue_renumber_left ha hb (Or.inr ⟨i, hi, rfl⟩) j
  obtain ⟨i', e'⟩ := exists_renumber_eq_exchangeVertices hg'
  exact ⟨i', by rw [exchangeVertices_of_lt hi, ← e', ← e]; rfl⟩

/-- **The operations with two inputs do not depend on the numbers of the vertices** of their second
input. -/
theorem exists_glue_exchangeVertices_right {a b : Diagram σ} (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) (i : ℕ) (j : Op₂) :
    ∃ i', glue j a (exchangeVertices i b) = exchangeVertices i' (glue j a b) := by
  unfold exchangeVertices
  split_ifs with hi
  · obtain ⟨g', hg', e⟩ := glue_renumber_right ha hb (Or.inr ⟨i, hi, rfl⟩) j
    obtain ⟨i', e'⟩ := exists_renumber_eq_exchangeVertices hg'
    exact ⟨i', e.trans e'⟩
  · exact ⟨(glue j a b).vertices.length, (if_neg (by omega)).symm⟩

end WFoamB.SKTG
