/-
Every oriented link diagram is drawn by directed layers.
-/
import Canon.Lemmas.FoamCategories.Sl2.SlicedDiagram
import Canon.Lemmas.RefinedNotions.Satellite.CableCode
import Canon.Lemmas.RefinedNotions.Satellite.SlicedCode

/-!
# Link diagrams as directed layers

A planar code is cut into slices with one minimum, maximum or crossing each.  An orientation of the
code directs the strands between the slices, so that these are the layers of a directed diagram.

## Main results

* `RefinedNotions.exists_directedLayers`: **every code is drawn by directed layers**.
-/

open FoamCat Diagram Diagram.Layered Diagram.Sliced

namespace RefinedNotions

/-- A further piece of a word is a row on top. -/
theorem slicedWord_concat : ∀ (n : ℕ) (w : List PlanarPiece) (p : PlanarPiece),
    slicedWord n (w ++ [p]) = pieceRow (wordAfter n w) p :: slicedWord n w
  | _, [], _ => rfl
  | n, q :: w, p => by
    rw [List.cons_append, slicedWord, slicedWord_concat (q.after n) w p]
    rfl

/-- A further layer of a directed diagram is a row on top. -/
theorem exists_concat_layer {ls : List (TangleLayer 0)} {S S' : List (TangleStrand 0)}
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls S) (l : TangleLayer 0)
    (hl : S = l.dom TangleStrand.reverse PEmpty.elim)
    (hl' : l.cod TangleStrand.reverse PEmpty.elim = S') {row : List Elementary}
    (hrow : pieceRow S.length (.ofLayer l) = row) :
    ∃ ls', IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls' S' ∧
      slicedWord 0 (ls'.map PlanarPiece.ofLayer) =
        row :: slicedWord 0 (ls.map PlanarPiece.ofLayer) := by
  refine ⟨ls ++ [l], isPath_append_layers h ⟨hl, hl'⟩, ?_⟩
  rw [List.map_append, List.map_singleton, slicedWord_concat, ← hrow, ← (fits_of_isPath h).2]
  rfl

/-- **A slice of an oriented code is drawn by directed layers.** -/
theorem exists_layers_of_slice {P : PD} (o : P.Orientation) {w : List (List Elementary)}
    {cs : List P.Crossing} {L : List (P.Dart × Bool)} (h : Slice P.edge P.isOver w cs L) :
    ∃ ls : List (TangleLayer 0),
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls
        (L.map fun x => (none, !o.out x.1)) ∧
      Slice P.edge P.isOver (slicedWord 0 (ls.map PlanarPiece.ofLayer)) cs L := by
  have opp : ∀ c i, o.out (P.edge (c, i + 2)) = o.out (c, i) := fun c i => by
    have h := o.out_opp (c, i)
    rw [o.out_edge, ← Bool.not_not (o.out (c, i)), ← h]
    rfl
  let f : List (P.Dart × Bool) → List (TangleStrand 0) := List.map fun x => (none, !o.out x.1)
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | strands _ ih => exact ih
  | @birth w cs L₁ L₂ p _ ih =>
    obtain ⟨ls, h, hs⟩ := ih
    obtain ⟨ls', h', e⟩ := exists_concat_layer h (f L₁, .cup (none, !o.out p), f L₂)
      (S' := f (L₁ ++ (p, false) :: (P.edge p, false) :: L₂))
      (row := sliceRow L₁.length .min L₂.length)
      (by simp [f, Layer.dom, Piece.dom, Piece.cup])
      (by simp [f, Layer.cod, Piece.cod, Piece.cup, TangleStrand.reverse, o.out_edge])
      (by simp [f, pieceRow, pad, sliceRow, PlanarPiece.ofLayer, Piece.cup])
    exact ⟨ls', h', e ▸ hs.birth p⟩
  | @death w cs L₁ L₂ p b _ ih =>
    obtain ⟨ls, h, hs⟩ := ih
    obtain ⟨ls', h', e⟩ := exists_concat_layer h (f L₁, .cap (none, o.out p), f L₂)
      (S' := f (L₁ ++ L₂)) (row := sliceRow L₁.length .max L₂.length)
      (by simp [f, Layer.dom, Piece.dom, Piece.cap, TangleStrand.reverse, o.out_edge])
      (by simp [f, Layer.cod, Piece.cod, Piece.cap])
      (by simp [f, pieceRow, pad, sliceRow, PlanarPiece.ofLayer, Piece.cap])
    exact ⟨ls', h', e ▸ hs.death p b⟩
  | @crossing w cs L₁ L₂ c i b b' _ ih =>
    obtain ⟨ls, h, hs⟩ := ih
    obtain ⟨ls', h', e⟩ := exists_concat_layer h
      (f L₁, .cross (none, !o.out (c, i)) (none, !o.out (c, i + 1)) (P.isOver (c, i)), f L₂)
      (S' := f (L₁ ++ (P.edge (c, i + 3), true) :: (P.edge (c, i + 2), true) :: L₂))
      (row := sliceRow L₁.length (crossPiece (P.isOver (c, i))) L₂.length)
      (by simp [f, Layer.dom, Piece.dom, Piece.cross])
      (by
        have h₃ := opp c (i + 1)
        rw [add_assoc, show (1 : ZMod 4) + 2 = 3 from rfl] at h₃
        simp [f, Layer.cod, Piece.cod, Piece.cross, opp, h₃])
      (by simp [f, pieceRow, pad, sliceRow, PlanarPiece.ofLayer, Piece.cross, crossPiece])
    exact ⟨ls', h', e ▸ hs.crossing c i b b'⟩

/-- Circles on top of a directed diagram. -/
theorem exists_layers_circleWord {ls : List (TangleLayer 0)}
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls []) : ∀ k : ℕ,
    ∃ ls' : List (TangleLayer 0), IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls' [] ∧
      slicedWord 0 (ls'.map PlanarPiece.ofLayer) =
        circleWord^[k] (slicedWord 0 (ls.map PlanarPiece.ofLayer))
  | 0 => ⟨ls, h, rfl⟩
  | k + 1 => by
    obtain ⟨ls₀, h₀, e₀⟩ := exists_layers_circleWord h k
    obtain ⟨ls₁, h₁, e₁⟩ := exists_concat_layer h₀ ([], .cup (none, true), []) rfl rfl rfl
    obtain ⟨ls₂, h₂, e₂⟩ := exists_concat_layer h₁ ([], .cap (none, false), []) rfl rfl rfl
    refine ⟨ls₂, h₂, ?_⟩
    rw [e₂, e₁, e₀, Function.iterate_succ_apply']
    rfl

/-- **Every code is drawn by directed layers**: the code read off the rows of the layers is the
given one, up to the numbering of the crossings. -/
theorem exists_directedLayers (P : PD) (o : P.Orientation) :
    ∃ ls : List (TangleLayer 0), IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls [] ∧
      (toPD (slicedWord 0 (ls.map PlanarPiece.ofLayer))).Iso P := by
  obtain ⟨w, cs, hnd, hall, hs⟩ := exists_slice P
  obtain ⟨ls, h, hs⟩ := exists_layers_of_slice o hs
  obtain ⟨ls', h', e⟩ := exists_layers_circleWord h P.loops
  obtain ⟨hw, ks, val, rfl, hl⟩ := hs.exists_isLabelling P.edge_edge
  have key : ∀ k, IsSliced (circleWord^[k] (slicedWord 0 (ls.map PlanarPiece.ofLayer))) 0 0 ∧
      (∃ val, IsLabelling P.edge P.isOver
        (circleWord^[k] (slicedWord 0 (ls.map PlanarPiece.ofLayer))) [] ks val) ∧
      (freeLeaders (circleWord^[k] (slicedWord 0 (ls.map PlanarPiece.ofLayer)))).length = k := by
    intro k
    induction k with
    | zero =>
      exact ⟨hw, ⟨val, hl⟩, by rw [Function.iterate_zero, id, hs.freeLeaders_eq_nil hw]; rfl⟩
    | succ k ih =>
      obtain ⟨hw', ⟨val', hl'⟩, hk⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨isSliced_circle hw', hl'.circle, by rw [length_freeLeaders_circle hw', hk]⟩
  obtain ⟨hw', ⟨val', hl'⟩, hk⟩ := key P.loops
  rw [← e] at hw' hl' hk
  exact ⟨ls', h', hl'.iso_toPD hw' hnd hall hk⟩

end RefinedNotions
