import Canon.Lemmas.Tangle.Coloured.Tensor

/-!
# Coloured words of a tangle with coloured arcs, and isotopy

* `TangleB.colWord T col top`: the coloured word of a face for colours `col` of the arcs.
* `TangleB.admits_iff_exists_colWord`: the admitted colours are the colours read off colourings
  of the arcs.
* `TangleB.colWord_injective`: colours of the arcs are determined by the coloured words.
* `TangleB.EndsMatch.faceEnds_eq`, `TangleB.EndsMatch.colWord_eq`: a matching of the end points
  of two tangles carries the end points of a face, and the coloured words, to each other.
* `TangleB.FreeEndIsotopic.admits_iff`: tangles that are isotopic with free ends admit the same
  colours.
-/

open Set

namespace TangleB

variable {a c : ℕ} {S : Type*}

/-! ### Colours of the arcs -/

/-- The coloured word of a face of the box for colours `col` of the arcs: the colours of the
arcs that end on the face, with the signs of the end points, from left to right. -/
noncomputable def colWord (T : TangleB a c) (col : Fin a → S) (top : Bool) : List (S × Bool) :=
  (T.faceEnds top).map fun e => (col e.1, T.endSign e)

/-- The signs of the coloured word of a face form the word of the face. -/
theorem colWord_map_snd (T : TangleB a c) (col : Fin a → S) (top : Bool) :
    (T.colWord col top).map Prod.snd = T.faceWord top := by
  rw [T.faceWord_eq_map top (T.mem_faceEnds top) (T.pairwise_faceEnds top), colWord,
    List.map_map]
  rfl

/-- The coloured word of a face for colours composed with a map of colours. -/
theorem colWord_comp {S' : Type*} (T : TangleB a c) (col : Fin a → S) (f : S → S')
    (top : Bool) : T.colWord (f ∘ col) top = (T.colWord col top).map (Prod.map f id) := by
  unfold colWord
  rw [List.map_map]
  rfl

/-- The coloured word of a face for the colouring of space given by colours of the arcs. -/
theorem ptWord_ptCol (T : TangleB a c) (col : Fin a → S) (d : S) (top : Bool) :
    T.ptWord (T.ptCol col d) top = T.colWord col top := by
  unfold ptWord colWord
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨i, b⟩ := e
  have hb : (if b = true then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  show (T.ptCol col d (T.arc i (if b = true then 1 else 0)), _) = _
  rw [T.ptCol_arc col d i hb]

/-- The coloured word of a face for a colouring is the coloured word for the colours of the
initial points of the arcs. -/
theorem IsColouring.ptWord_eq_colWord {T : TangleB a c} {κ : ℝ × ℝ × ℝ → S}
    (h : T.IsColouring κ) (top : Bool) :
    T.ptWord κ top = T.colWord (fun i => κ (T.arc i 0)) top := by
  unfold ptWord colWord
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨i, b⟩ := e
  have hb : (if b = true then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  show (κ (T.arc i (if b = true then 1 else 0)), _) = _
  rw [h.1 i _ hb]

/-- The colours read off colours of the arcs are admitted. -/
theorem admits_colWord [Nonempty S] (T : TangleB a c) (col : Fin a → S) :
    T.Admits ((T.colWord col false).map Prod.fst) ((T.colWord col true).map Prod.fst) := by
  obtain ⟨d⟩ := ‹Nonempty S›
  exact ⟨T.ptCol col d, T.isColouring_ptCol col d, by rw [T.ptWord_ptCol],
    by rw [T.ptWord_ptCol]⟩

/-- Admitted colours are read off colours of the arcs. -/
theorem Admits.exists_colWord {T : TangleB a c} {α β : List S} (h : T.Admits α β) :
    ∃ col : Fin a → S, (T.colWord col false).map Prod.fst = α ∧
      (T.colWord col true).map Prod.fst = β := by
  obtain ⟨κ, hκ, rfl, rfl⟩ := h
  exact ⟨fun i => κ (T.arc i 0), by rw [hκ.ptWord_eq_colWord], by rw [hκ.ptWord_eq_colWord]⟩

/-- The admitted colours are the colours read off colours of the arcs. -/
theorem admits_iff_exists_colWord [Nonempty S] (T : TangleB a c) {α β : List S} :
    T.Admits α β ↔ ∃ col : Fin a → S, (T.colWord col false).map Prod.fst = α ∧
      (T.colWord col true).map Prod.fst = β := by
  refine ⟨fun h => h.exists_colWord, ?_⟩
  rintro ⟨col, rfl, rfl⟩
  exact T.admits_colWord col

/-- Colours of the arcs are determined by the colours along the two lines. -/
theorem colWord_injective (T : TangleB a c) {col col' : Fin a → S}
    (h : ∀ top, (T.colWord col top).map Prod.fst = (T.colWord col' top).map Prod.fst) :
    col = col' := by
  classical
  funext i
  have h1 := h (decide (T.IsTopEnd (i, false)))
  unfold colWord at h1
  rw [List.map_map, List.map_map] at h1
  exact List.map_inj_left.1 h1 (i, false) (T.mem_faceEnds_decide (i, false))

/-! ### Matching end points -/

/-- A matching of the end points of two tangles carries the list of the end points of a face
to the list of the end points of that face. -/
theorem EndsMatch.faceEnds_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) (top : Bool) :
    T'.faceEnds top = (T.faceEnds top).map fun e => (σ e.1, e.2) := by
  have hinj : Function.Injective fun e : Fin a × Bool => (σ e.1, e.2) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  have hmem' : ∀ e', e' ∈ (T.faceEnds top).map (fun e : Fin a × Bool => (σ e.1, e.2)) ↔
      (T'.IsTopEnd e' ↔ top = true) := by
    intro e'
    have he : e' = (fun e : Fin a × Bool => (σ e.1, e.2)) (σ.symm e'.1, e'.2) := by
      simp
    rw [he, List.mem_map_of_injective hinj, mem_faceEnds]
    exact iff_congr (h.1 _).symm Iff.rfl
  have hs' : ((T.faceEnds top).map fun e : Fin a × Bool => (σ e.1, e.2)).Pairwise
      fun e e' => (T'.endPoint e).1 < (T'.endPoint e').1 := by
    rw [List.pairwise_map]
    refine (T.pairwise_faceEnds top).imp_of_mem ?_
    intro e e' he he' hlt
    refine h.2 e e' ?_ hlt
    rw [(T.mem_faceEnds top e).1 he, (T.mem_faceEnds top e').1 he']
  exact (T'.eq_faceEnds top hmem' hs').symm

/-- A matching of the end points of two tangles carries the coloured words to each other. -/
theorem EndsMatch.colWord_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) (col' : Fin a → S) (top : Bool) :
    T'.colWord col' top = T.colWord (col' ∘ σ) top := by
  unfold colWord
  rw [h.faceEnds_eq top, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  show (col' (σ e.1), T'.endSign (σ e.1, e.2)) = (col' (σ e.1), T.endSign e)
  rw [h.endSign_eq e]

/-- Tangles with matching end points admit the same colours. -/
theorem EndsMatch.admits {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)} (h : T.EndsMatch T' σ)
    {α β : List S} (hT : T.Admits α β) : T'.Admits α β := by
  obtain ⟨κ, hκ, rfl, rfl⟩ := hT
  refine ⟨T'.ptCol ((fun i => κ (T.arc i 0)) ∘ σ.symm) (κ 0), T'.isColouring_ptCol _ _, ?_, ?_⟩
  · rw [T'.ptWord_ptCol, h.colWord_eq, hκ.ptWord_eq_colWord]
    congr 2
    funext i
    simp
  · rw [T'.ptWord_ptCol, h.colWord_eq, hκ.ptWord_eq_colWord]
    congr 2
    funext i
    simp

/-- Tangles that are isotopic with free ends admit the same colours. -/
theorem FreeEndIsotopic.admits_iff {T T' : TangleB a c} (h : T.FreeEndIsotopic T')
    {α β : List S} : T.Admits α β ↔ T'.Admits α β := by
  obtain ⟨σ, hσ⟩ := h.exists_endsMatch
  exact ⟨hσ.admits, hσ.symm.admits⟩

end TangleB
