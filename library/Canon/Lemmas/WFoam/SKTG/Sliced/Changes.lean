/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Heights
import Canon.Lemmas.WFoam.SKTG.Sliced.Whisker

/-!
# Slices that are replaced by others with the same pieces

When some slices of a diagram are replaced by others that have the same pieces, up to a renaming of
the marks, its Gauss diagram changes by this renaming.

## Main definitions

* `WFoamB.SKTG.Sliced.Changes`: slices with the same pieces, up to a renaming of the marks.

## Main result

* `WFoamB.SKTG.Sliced.Marked.change`: the effect on the Gauss diagram.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

/-- The places of a diagram whose marks are renamed. -/
def portMark (ρ : Mark → Mark) : Port → Port :=
  Sum.map (Prod.map ρ id) id

theorem portMark_inl (ρ : Mark → Mark) (x : Mark) (i : Bool) :
    portMark ρ (.inl (x, i)) = .inl (ρ x, i) :=
  rfl

/-- The pieces along a word whose marks are renamed. -/
theorem wordLinks_map (ρ : Mark → Mark) (a b : Port) (w : List Mark) :
    wordLinks (portMark ρ a) (w.map ρ) (portMark ρ b) =
      (wordLinks a w b).map (Prod.map (portMark ρ) (portMark ρ)) := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih => exact congrArg (_ :: ·) (ih (.inl (x, true)))

/-- The pieces of a diagram whose marks are renamed. -/
theorem links_mapMarks {σ : Type} (ρ : Mark → Mark) (D : Diagram σ) :
    links (D.mapMarks ρ) = (links D).map (Prod.map (portMark ρ) (portMark ρ)) := by
  unfold links
  rw [List.map_append, List.map_flatMap, List.map_flatMap]
  simp only [mapMarks, setStrands, setLoops, strands_mk, loops_mk, List.flatMap_map]
  congr 1
  · exact List.flatMap_congr fun s _ => wordLinks_map ρ (.inr s.1) (.inr s.2.2) s.2.1
  · refine List.flatMap_congr fun w _ => ?_
    rcases w with - | ⟨x, w⟩
    exacts [rfl, wordLinks_map ρ (.inl (x, true)) (.inl (x, false)) w]

namespace Sliced

open Published3 _root_.Diagram.Layered

variable {I : Type*}

theorem finish_map {φ : Port → Port} (hφ : ∀ e, φ (.inr e) = .inr e) (n : ℕ) (L : List Foot) :
    finish n (L.map (Prod.map φ id)) = (finish n L).map (Prod.map φ φ) := by
  simp only [finish, List.zipIdx_map, List.map_map, Function.comp_def, map_piece, hφ]
  rfl

/-- The slices `M`, above the row of ends `u`, and `M'` have the same pieces up to the renaming `ρ`
of their marks. -/
structure Changes (ρ : Mark → Mark) (u : List (TangleEnd I))
    (M M' : List (SimpleTangle I ℕ × ℕ)) : Prop where
  pieces : ∀ X Q : List Foot, X.map Prod.snd = u.map Prod.snd →
    (X ++ Q).map (Prod.map (portMark ρ) id) = X ++ Q →
      row (X ++ Q) M' = (row (X ++ Q) M).map (Prod.map (portMark ρ) id) ∧
        (pieces (X ++ Q) M').Perm ((pieces (X ++ Q) M).map
          (Prod.map (portMark ρ) (portMark ρ)))
  eq_self : ∀ x : Mark, (∀ j ∈ M.map Prod.snd, x.chord ≠ some j) → ρ x = x
  coloured : (M'.flatMap coloured).Perm ((M.flatMap coloured).map (Prod.map ρ id))
  names : (M'.map Prod.snd).Perm (M.map Prod.snd)
  minima : (minima M').Perm (minima M)
  signs : (signs M').Perm (signs M)

theorem Changes.symm {ρ : Mark → Mark} {u : List (TangleEnd I)} {M M' : List (SimpleTangle I ℕ × ℕ)}
    (h : Changes ρ u M M') (hρ : ∀ x, ρ (ρ x) = x) : Changes ρ u M' M := by
  have h1 : ∀ p, portMark ρ (portMark ρ p) = p := by
    rintro (⟨x, i⟩ | e)
    exacts [congrArg (fun x => Sum.inl (x, i)) (hρ x), rfl]
  refine ⟨fun X Q hX hQ => ?_, fun x hx => h.eq_self x fun j hj =>
    hx j (h.names.symm.subset hj), ?_, h.names.symm, h.minima.symm, h.signs.symm⟩
  · obtain ⟨h3, h4⟩ := h.pieces X Q hX hQ
    have := h4.symm.map (Prod.map (portMark ρ) (portMark ρ))
    rw [List.map_involutive_iff.2 fun a => Prod.ext (h1 _) (h1 _)] at this
    exact ⟨by rw [h3, List.map_involutive_iff.2 fun a => Prod.ext (h1 _) rfl], this⟩
  · have := h.coloured.symm.map (Prod.map ρ id)
    rwa [List.map_involutive_iff.2 fun a => Prod.ext (hρ _) rfl] at this

variable {n : ℕ} {vs : List Bool} {c : List I} {s : List (TangleEnd I)} {σ : ℕ → Bool}
  {D : Diagram Bool}

/-- **The Gauss diagram after some slices are replaced** by others with the same pieces. -/
theorem Marked.change {ρ : Mark → Mark} {p q u : List (TangleEnd I)}
    {B C M M' : List (SimpleTangle I ℕ × ℕ)} (h : Marked n vs c s σ (B ++ (whisk p q M ++ C)) D)
    (hF : Fits (start s) (B ++ (whisk p q M ++ C)))
    (hL : (row (start s) B).map Prod.snd = (p ++ (u ++ q)).map Prod.snd)
    (hM : Changes ρ u M M') :
    Marked n vs c s σ (B ++ (whisk p q M' ++ C)) (D.mapMarks ρ) := by
  set φ := portMark ρ with hφ
  have hn := h.nodup
  rw [List.map_append, List.map_append, names_whisk] at hn
  have hch : ∀ {V : List (SimpleTangle I ℕ × ℕ)} {x : Mark}, x ∈ (V.flatMap coloured).map Prod.fst →
      ∃ j ∈ V.map Prod.snd, x.chord = some j := fun hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l, hl, ha⟩ := List.mem_flatMap.1 ha
    exact ⟨_, List.mem_map_of_mem hl, chord_of_mem_coloured ha⟩
  have hne₁ : ∀ x ∈ (B.flatMap coloured).map Prod.fst, ρ x = x := fun x hx =>
    hM.eq_self x fun j hj e => by
      obtain ⟨k, hk, e'⟩ := hch hx
      cases e.symm.trans e'
      exact (List.nodup_append.1 hn).2.2 _ hk _ (List.mem_append_left _ hj) rfl
  have hne₂ : ∀ x ∈ (C.flatMap coloured).map Prod.fst, ρ x = x := fun x hx =>
    hM.eq_self x fun j hj e => by
      obtain ⟨k, hk, e'⟩ := hch hx
      cases e.symm.trans e'
      exact (List.nodup_append.1 (List.nodup_append.1 hn).2.1).2.2 _ hj _ hk rfl
  obtain ⟨P, R, hR, hP, hXQ⟩ := List.map_eq_append_iff.1 (hL.trans List.map_append)
  obtain ⟨X, Q, rfl, hX, hQ⟩ := List.map_eq_append_iff.1 (hXQ.trans List.map_append)
  have hP' := length_eq_of_map hP
  have hB : ∀ p, p ∈ places (pieces (start s) B) ∨ p ∈ (row (start s) B).map Prod.fst → φ p = p :=
    fun p hp => by
      rcases mem_or_made hF.left hp with h | h
      · rw [map_fst_start] at h
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
        rfl
      · rcases p with ⟨x, i⟩ | e
        · exact congrArg (fun x => Sum.inl (x, i)) (hne₁ x h)
        · rfl
  have hB₂ : ∀ a ∈ row (start s) B, Prod.map φ id a = a := fun a ha =>
    Prod.ext (hB _ (Or.inr (List.mem_map_of_mem ha))) rfl
  have hXQ' : (X ++ Q).map (Prod.map φ id) = X ++ Q :=
    map_eq_self fun a ha => hB₂ a (hR ▸ List.mem_append_right _ ha)
  obtain ⟨h1, h2⟩ := hM.pieces X Q hX hXQ'
  obtain ⟨h3, h4⟩ := row_whisk hP' (X ++ Q) q M
  obtain ⟨h5, h6⟩ := row_whisk hP' (X ++ Q) q M'
  have hrow : row (row (start s) B) (whisk p q M') =
      (row (row (start s) B) (whisk p q M)).map (Prod.map φ id) := by
    rw [hR, h5, h3, h1, List.map_append,
      map_eq_self fun a ha => hB₂ a (hR ▸ List.mem_append_left _ ha)]
  obtain ⟨h7, h8⟩ := pieces_map (φ := φ) hF.append.append (fun _ => rfl) fun a ha b =>
    congrArg (fun x => Sum.inl (x, b)) (hne₂ _ (List.mem_map_of_mem ha))
  refine ⟨h.ends, h.vertices, h.caps, ?_, ?_, ?_, ?_⟩
  · rw [links_mapMarks]
    refine (h.links.map _).trans ?_
    rw [pieces_append, pieces_append, row_append, row_append, pieces_append, pieces_append,
      row_append, row_append, hrow, h7, h8, finish_map fun _ => rfl]
    simp only [List.map_append]
    refine ((List.Perm.of_eq ?_).append (List.Perm.append ?_ (.refl _))).append (.refl _)
    · refine map_eq_self fun l hl => Prod.ext ?_ ?_
      exacts [hB _ (Or.inl (mem_places.2 ⟨l, hl, Or.inl rfl⟩)),
        hB _ (Or.inl (mem_places.2 ⟨l, hl, Or.inr rfl⟩))]
    · rw [hR, h4, h6]
      exact h2.symm
  · refine List.forall₂_map_left_iff.2 (h.loops.imp fun w i hw => ?_)
    obtain ⟨x, hx, hi⟩ := hw
    refine ⟨ρ x, List.mem_map_of_mem hx, ?_⟩
    rw [List.flatMap_append, List.flatMap_append, coloured_whisk] at hi ⊢
    rcases List.mem_append.1 hi with hi | hi
    · rw [hne₁ x (List.mem_map_of_mem hi)]
      exact List.mem_append_left _ hi
    rcases List.mem_append.1 hi with hi | hi
    · exact List.mem_append_right _ (List.mem_append_left _
        (hM.coloured.symm.subset (List.mem_map_of_mem hi)))
    · rw [hne₂ x (List.mem_map_of_mem hi)]
      exact List.mem_append_right _ (List.mem_append_right _ hi)
  · rw [List.map_append, List.map_append, names_whisk]
    exact ((hM.names.append_right _).append_left _).nodup_iff.2 hn
  · have hσ := h.sign
    rw [signs_append, signs_append, signs_whisk, List.forall_mem_append,
      List.forall_mem_append] at hσ ⊢
    exact ⟨hσ.1, fun a ha => hσ.2.1 a (hM.signs.subset ha), hσ.2.2⟩

end Sliced

end WFoamB.SKTG
