/-
The zigzags of nested cups and caps are straightened by isotopy.
-/
import Canon.Lemmas.Links3.Tangle.CurlPair
import Canon.Published3.Tangle.NestedArcs

/-!
# Zigzags of nested arcs

The nested cups and the nested caps of a row of ends are the duality morphisms of the row: the two
zigzags made of them are isotopic to vertical strands.

## Main results

* `wordEquivalent_zigzag_left`, `wordEquivalent_zigzag_right`: the two zigzags of a row.
-/

universe u v

namespace Published3

open Diagram.Layered Piece SlicedWord SlicedTangle

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The zigzag of a row with the nested cups on the left of vertical strands and the nested caps on
their right. -/
theorem wordEquivalent_zigzag_left (s : List (TangleEnd I)) :
    WordEquivalent (FramedMove bot top) bot top s
      ((cupsWord s).map (Layer.whisker [] s) ++ (capsWord s).map (Layer.whisker s [])) [] s := by
  induction s with
  | nil => exact .refl rfl
  | cons a s ih =>
    have hcap : IsPath TangleEnd.flip bot top [a.flip, a] [([], cap a, [])] [] := ⟨rfl, rfl⟩
    have h1 := (WordEquivalent.interchange (R := FramedMove bot top) FramedMove.interchange
      (isPath_cupsWord s) hcap).whisker [a] s
    have h2 : IsPath TangleEnd.flip bot top (a :: s) [([], cup a, a :: s)]
        (a :: a.flip :: a :: s) := ⟨rfl, rfl⟩
    have h3 := isPath_whisker (a :: s) [] (isPath_capsWord (bot := bot) (top := top) s)
    have h4 : WordEquivalent (FramedMove bot top) bot top (a :: s)
        [([], cup a, a :: s), ([a], cap a, s)] [] (a :: s) :=
      .replace (.zigzag_right a) [] [] [] s (by simp [Layer.whisker]) (by simp) ⟨rfl, rfl, rfl⟩ rfl
    have h5 := ih.whisker [a] []
    simp only [List.append_nil, List.cons_append, List.nil_append, List.map_append,
      List.append_assoc, map_whisker_map_whisker, List.map_nil, List.map_cons] at h1 h3 h5
    have k1 := (WordEquivalent.refl h2).append (h1.append (.refl h3))
    have k2 := h4.append h5
    rw [cupsWord, capsWord]
    simp only [Layer.whisker, List.append_nil, List.cons_append, List.nil_append,
      List.append_assoc, map_whisker_map_whisker, List.map_cons] at k1 k2 ⊢
    exact k1.trans k2

/-- The zigzag of a row with the nested cups on the right of vertical strands and the nested caps on
their left. -/
theorem wordEquivalent_zigzag_right (s : List (TangleEnd I)) :
    WordEquivalent (FramedMove bot top) bot top (dualEnds s)
      ((cupsWord s).map (Layer.whisker (dualEnds s) []) ++
        (capsWord s).map (Layer.whisker [] (dualEnds s))) [] (dualEnds s) := by
  induction s with
  | nil => exact .refl rfl
  | cons a s ih =>
    have hcap : IsPath TangleEnd.flip bot top [a.flip, a] [([], cap a, [])] [] := ⟨rfl, rfl⟩
    have h1 := (WordEquivalent.interchange (R := FramedMove bot top) FramedMove.interchange
      hcap (isPath_cupsWord s)).symm.whisker (dualEnds s) [a.flip]
    have h2 : IsPath TangleEnd.flip bot top (dualEnds s ++ [a.flip])
        [(dualEnds s ++ [a.flip], cup a, [])] (dualEnds s ++ [a.flip, a, a.flip]) := by
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup]
    have h3 := isPath_whisker [] (dualEnds s ++ [a.flip])
      (isPath_capsWord (bot := bot) (top := top) s)
    have h4 : WordEquivalent (FramedMove bot top) bot top (dualEnds s ++ [a.flip])
        [(dualEnds s ++ [a.flip], cup a, []), (dualEnds s, cap a, [a.flip])] []
        (dualEnds s ++ [a.flip]) :=
      .replace (.zigzag_left a) [] [] (dualEnds s) [] (by simp [Layer.whisker]) (by simp)
        (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]) rfl
    have h5 := ih.whisker [] [a.flip]
    simp only [List.append_nil, List.cons_append, List.nil_append, List.map_append,
      List.append_assoc, map_whisker_map_whisker, List.map_nil, List.map_cons] at h1 h3 h5
    have k1 := (WordEquivalent.refl h2).append (h1.append (.refl h3))
    have k2 := h4.append h5
    rw [cupsWord, capsWord, dualEnds_cons]
    simp only [Layer.whisker, List.append_nil, List.cons_append, List.nil_append,
      List.append_assoc, map_whisker_map_whisker, List.map_cons] at k1 k2 ⊢
    exact k1.trans k2

end Published3
