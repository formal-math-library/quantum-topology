import Canon.Lemmas.Links3.Tangle.BundleCrossing

/-!
# A strand next to a coupon

A strand that crosses one of the strands below a coupon and then turns back is moved across the
coupon: it crosses the other strands instead.

## Main results

* `Published3.wordEquivalent_coupon`.
-/

universe u v

namespace Published3

open Diagram.Layered Piece SlicedWord SlicedTangle

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- A strand crosses one of the strands below a coupon, or all others. -/
theorem wordEquivalent_coupon (z x : TangleEnd I) (o : Bool) (A B : List (TangleEnd I)) {k : K}
    (hb : bot k = A ++ x :: B) (ht : top k = []) :
    WordEquivalent (IsotopyMove bot top) bot top (A ++ z :: x :: z.flip :: B)
      [(A, cross z x o, z.flip :: B), (A ++ [x], cap z.flip, B), ([], node k, [])]
      ((crossingWord (!o) A [z]).map (Layer.whisker [] (x :: z.flip :: B)) ++
        ((Layer.pass z.flip o [] B).map (Layer.whisker (z :: A ++ [x]) []) ++
          [([z], node k, [z.flip]), ([], cap z.flip, [])])) [] := by
  have hI : ∀ (g h : ElementaryTangle I K) (m : List (TangleEnd I)), IsotopyMove bot top
      [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
      [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] := .interchange
  have hc : IsPath TangleEnd.flip bot top [z, z.flip] [([], cap z.flip, [])] [] := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap]
  have h1 := (wordEquivalent_crossingWord_inverse (bot := bot) (top := top) (!o) A [z]).whisker []
    (x :: z.flip :: B)
  have h2 := (wordEquivalent_crossingWord_left (bot := bot) (top := top) o B hc).whisker
    (A ++ [x]) []
  have h3 := WordEquivalent.interchange hI (isPath_pass (bot := bot) (top := top) z o [] (A ++ [x]))
    (isPath_pass z.flip o [] B)
  have h4 : WordEquivalent (IsotopyMove bot top) bot top (A ++ x :: (B ++ [z, z.flip]))
      [([], node k, [z, z.flip]), ([], cap z.flip, [])]
      [(A ++ x :: B, cap z.flip, []), ([], node k, [])] [] :=
    .of_rel (by simpa [ElementaryTangle.bottom, ElementaryTangle.top, Piece.dom, Piece.cod, node,
      cap, hb, ht] using hI (node k) (cap z.flip) [])
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node, cap, hb, ht])
      (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node, cap, hb, ht])
  have h5 := (wordEquivalent_pass_piece (bot := bot) (top := top) z o (node k)).whisker [] [z.flip]
  have hN : IsPath TangleEnd.flip bot top (A ++ z :: x :: z.flip :: B)
      [(A, cross z x o, z.flip :: B), (A ++ [x], cap z.flip, B), ([], node k, [])] [] := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node, cap, cross, hb, ht]
  have hA := isPath_whisker [] (x :: z.flip :: B)
    (isPath_crossingWord (bot := bot) (top := top) (!o) A [z])
  have hA' := isPath_whisker [] (x :: z.flip :: B) (isPath_pass (bot := bot) (top := top) z o [] A)
  have hX : IsPath TangleEnd.flip bot top (A ++ z :: x :: z.flip :: B)
    [(A, cross z x o, z.flip :: B)] (A ++ x :: z :: z.flip :: B) := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]
  have hk : IsPath TangleEnd.flip bot top (A ++ x :: B) [([], node k, [])] [] := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, node, hb, ht]
  have hB := isPath_whisker (z :: A ++ [x]) [] (isPath_pass (bot := bot) (top := top) z.flip o [] B)
  have hB' := isPath_whisker (A ++ [x]) [z.flip] (isPath_pass (bot := bot) (top := top) z o [] B)
  simp only [crossingWord, List.nil_append, List.map_append, map_whisker_map_whisker,
    List.append_nil, Bool.not_not, List.map_nil, List.append_assoc, List.cons_append, pass_append,
    Layer.pass, ElementaryTangle.bottom, ElementaryTangle.top, Piece.dom, Piece.cod, node, hb, ht,
    List.map_cons, Layer.whisker, pass_eq_map z o (A ++ [x]) B]
    at h1 h2 h3 h4 h5 hN hA hA' hX hk hB hB' ⊢
  have k0 := h1.symm.append (.refl hN)
  have k1 := (WordEquivalent.refl hA).append ((WordEquivalent.refl hA').append
    ((WordEquivalent.refl hX).append (h2.append (.refl hk))))
  have k2 := (WordEquivalent.refl hA).append (h3.append ((WordEquivalent.refl hB').append h4.symm))
  have k3 := (WordEquivalent.refl hA).append
    ((WordEquivalent.refl hB).append (h5.symm.append (.refl hc)))
  simp only [List.nil_append, List.append_assoc, List.cons_append] at k0 k1 k2 k3
  exact ((k0.trans k1).trans k2).trans k3

end Published3
