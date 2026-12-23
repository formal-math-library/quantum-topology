/-
Two opposite curls on one side of a strand cancel under the framed moves.
-/
import Canon.Lemmas.Links3.Tangle.WordEquivalence

/-!
# Pairs of opposite curls

Under the moves of Turaev for framed tangles a curl of a strand and the curl with the other crossing
on the same side of the strand cancel.  The proof is the trick of Whitney, with the moves written
out.

## Main results

* `FramedMove.interchange`, …, `FramedMove.curl`: the framed moves one by one.
* `wordEquivalent_curl_curl`: two opposite curls cancel.
-/

universe u v

namespace Published3

open Diagram.Layered Piece

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

namespace FramedMove

/-- (T0) Two elementary tangles side by side are met in either order. -/
theorem interchange (g h : ElementaryTangle I K) (m : List (TangleEnd I)) :
    FramedMove bot top
      [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
      [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] :=
  Or.inl ⟨Or.inl ⟨g, h, m, rfl, rfl⟩, by rintro ⟨z, k, over, h, -⟩; simp at h⟩

/-- (T4) A cup followed by a cap on its right leg and the strand on its right. -/
theorem zigzag_right (a : TangleEnd I) :
    FramedMove bot top [([], cup a, [a]), ([a], cap a, [])] [] :=
  Or.inl ⟨Or.inr (Or.inl ⟨a, rfl, rfl⟩), by rintro ⟨z, k, over, h, -⟩; simp at h⟩

/-- (T4) A cup followed by a cap on its left leg and the strand on its left. -/
theorem zigzag_left (a : TangleEnd I) :
    FramedMove bot top [([a.flip], cup a, []), ([], cap a, [a.flip])] [] :=
  Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨a, rfl, rfl⟩)), by
    rintro ⟨z, k, over, h, -⟩; simp [cup, node] at h⟩

/-- (T5) A strand crosses one leg of a cap or the other. -/
theorem slide_cap (z a : TangleEnd I) (over : Bool) :
    FramedMove bot top [([a.flip], cross z a over, []), ([], cap a, [z])]
      [([], cross a.flip z (!over), [a]), ([z], cap a, [])] :=
  Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨z, a, over, rfl, rfl⟩))), by
    rintro ⟨z, k, over, h, -⟩; simp [cross, node] at h⟩

/-- (T5) A strand crosses one leg of a cup or the other. -/
theorem slide_cup (z a : TangleEnd I) (over : Bool) :
    FramedMove bot top [([z], cup a, []), ([], cross z a over, [a.flip])]
      [([], cup a, [z]), ([a], cross a.flip z (!over), [])] :=
  Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, a, over, rfl, rfl⟩)))), by
    rintro ⟨z, k, over, h, -⟩; simp [cup, node] at h⟩

/-- (T2) A crossing and the crossing back cancel. -/
theorem cancel (a b : TangleEnd I) (over : Bool) :
    FramedMove bot top [([], cross a b over, []), ([], cross b a (!over), [])] [] :=
  Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, over, rfl, rfl⟩))))), by
    rintro ⟨z, k, over, h, -⟩; simp at h⟩

/-- (T3) A strand is moved across a crossing. -/
theorem triangle (a b c : TangleEnd I) (over : Bool) :
    FramedMove bot top
      [([], cross a b over, [c]), ([b], cross a c over, []), ([], cross b c over, [a])]
      [([a], cross b c over, []), ([], cross a c over, [b]), ([c], cross a b over, [])] :=
  Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, over, rfl, rfl⟩)))))), by
    rintro ⟨z, k, over, h, -⟩; simp at h⟩

/-- (T1) The two curls with the same crossing on the two sides of a strand. -/
theorem curl (a : TangleEnd I) (over : Bool) :
    FramedMove bot top
      [([a], cup a, []), ([], cross a a over, [a.flip]), ([a], cap a.flip, [])]
      [([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([], cap a, [a])] :=
  Or.inr ⟨a, over, rfl, rfl⟩

end FramedMove

/-- (T3) for a first strand `a` that passes over both other strands or under both, which cross in
the other way. -/
theorem wordEquivalent_triangle_first (a b c : TangleEnd I) (over : Bool) :
    WordEquivalent (FramedMove bot top) bot top [a, b, c]
      [([], cross a b over, [c]), ([b], cross a c over, []), ([], cross b c (!over), [a])]
      [([a], cross b c (!over), []), ([], cross a c over, [b]), ([c], cross a b over, [])]
      [c, b, a] := by
  have h1 : WordEquivalent (FramedMove bot top) bot top [a, b, c]
      [([a], cross b c (!over), []), ([a], cross c b over, []), ([], cross a b over, [c]),
        ([b], cross a c over, []), ([], cross b c (!over), [a])]
      [([], cross a b over, [c]), ([b], cross a c over, []), ([], cross b c (!over), [a])]
      [c, b, a] :=
    .replace (.cancel b c (!over)) [] _ [a] [] (by simp [Layer.whisker]) rfl
      (by repeat' constructor) (by repeat' constructor)
  have h2 : WordEquivalent (FramedMove bot top) bot top [a, b, c]
      [([a], cross b c (!over), []), ([], cross a c over, [b]), ([c], cross a b over, []),
        ([], cross c b over, [a]), ([], cross b c (!over), [a])]
      [([a], cross b c (!over), []), ([a], cross c b over, []), ([], cross a b over, [c]),
        ([b], cross a c over, []), ([], cross b c (!over), [a])] [c, b, a] :=
    .replace (.triangle a c b over) [([a], cross b c (!over), [])]
      [([], cross b c (!over), [a])] [] [] rfl rfl
      (by repeat' constructor) (by repeat' constructor)
  have h3 : WordEquivalent (FramedMove bot top) bot top [a, b, c]
      [([a], cross b c (!over), []), ([], cross a c over, [b]), ([c], cross a b over, []),
        ([], cross c b over, [a]), ([], cross b c (!over), [a])]
      [([a], cross b c (!over), []), ([], cross a c over, [b]), ([c], cross a b over, [])]
      [c, b, a] :=
    .replace (.cancel c b over) [([a], cross b c (!over), []), ([], cross a c over, [b]),
      ([c], cross a b over, [])] [] [] [a] rfl rfl
      (by repeat' constructor) (by repeat' constructor)
  exact h1.symm.trans (h2.symm.trans h3)

/-- (T3) for a last strand `c` that passes over both other strands or under both, which cross in
the other way. -/
theorem wordEquivalent_triangle_last (a b c : TangleEnd I) (over : Bool) :
    WordEquivalent (FramedMove bot top) bot top [a, b, c]
      [([], cross a b (!over), [c]), ([b], cross a c over, []), ([], cross b c over, [a])]
      [([a], cross b c over, []), ([], cross a c over, [b]), ([c], cross a b (!over), [])]
      [c, b, a] := by
  have h1 : WordEquivalent (FramedMove bot top) bot top [a, b, c]
      [([], cross a b (!over), [c]), ([b], cross a c over, []), ([], cross b c over, [a]),
        ([c], cross b a over, []), ([c], cross a b (!over), [])]
      [([], cross a b (!over), [c]), ([b], cross a c over, []), ([], cross b c over, [a])]
      [c, b, a] :=
    .replace (.cancel b a over) [([], cross a b (!over), [c]), ([b], cross a c over, []),
      ([], cross b c over, [a])] [] [c] [] rfl rfl
      (by repeat' constructor) (by repeat' constructor)
  have h2 : WordEquivalent (FramedMove bot top) bot top [a, b, c]
      [([], cross a b (!over), [c]), ([], cross b a over, [c]), ([a], cross b c over, []),
        ([], cross a c over, [b]), ([c], cross a b (!over), [])]
      [([], cross a b (!over), [c]), ([b], cross a c over, []), ([], cross b c over, [a]),
        ([c], cross b a over, []), ([c], cross a b (!over), [])] [c, b, a] :=
    .replace (.triangle b a c over) [([], cross a b (!over), [c])]
      [([c], cross a b (!over), [])] [] [] rfl rfl
      (by repeat' constructor) (by repeat' constructor)
  have h3 : WordEquivalent (FramedMove bot top) bot top [a, b, c]
      [([], cross a b (!over), [c]), ([], cross b a over, [c]), ([a], cross b c over, []),
        ([], cross a c over, [b]), ([c], cross a b (!over), [])]
      [([a], cross b c over, []), ([], cross a c over, [b]), ([c], cross a b (!over), [])]
      [c, b, a] :=
    .replace (.cancel a b (!over)) [] _ [] [c] (by simp [Layer.whisker]) rfl
      (by repeat' constructor) (by repeat' constructor)
  exact h1.symm.trans (h2.symm.trans h3)

attribute [local simp] IsPath Layer.dom Layer.cod Piece.dom Piece.cod Layer.whisker cup cap cross

/-- The trick of Whitney: a curl on the right of a strand and the curl on its left with the other
crossing cancel, without the framed move (T1). -/
theorem wordEquivalent_curl_curl_other_side (a : TangleEnd I) (over : Bool) :
    WordEquivalent (FramedMove bot top) bot top [a]
      [([a], cup a, []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, []),
        ([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([], cap a, [a])]
      [] [a] := by
  -- both curls as a cup or a cap whose legs cross
  have h1 : WordEquivalent (FramedMove bot top) bot top [a]
      [([a], cup a, []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, []),
        ([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([], cap a, [a])]
      [([], cup a, [a]), ([a], cross a.flip a over, []), ([a], cap a.flip, []),
        ([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([], cap a, [a])] [a] :=
    .replace (.slide_cup a a (!over)) [] [([a], cap a.flip, []), ([], cup a.flip, [a]),
        ([a.flip], cross a a over, []), ([], cap a, [a])] [] [] (by simp) (by simp) (by simp)
      (by simp)
  have h2 : WordEquivalent (FramedMove bot top) bot top [a]
      [([], cup a, [a]), ([a], cross a.flip a over, []), ([a], cap a.flip, []),
        ([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([], cap a, [a])]
      [([], cup a, [a]), ([a], cross a.flip a over, []), ([a], cap a.flip, []),
        ([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a], cap a, [])] [a] :=
    .replace (.slide_cap a a over) [([], cup a, [a]), ([a], cross a.flip a over, []),
        ([a], cap a.flip, []), ([], cup a.flip, [a])] [] [] [] (by simp) (by simp) (by simp)
      (by simp)
  -- the second curl begins first, on the left of the first one
  have h3 : WordEquivalent (FramedMove bot top) bot top [a]
      [([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a, a.flip], cup a, [a]),
        ([a, a.flip, a], cross a.flip a over, []), ([a, a.flip, a], cap a.flip, []),
        ([a], cap a, [])]
      [([], cup a, [a]), ([a], cross a.flip a over, []), ([a], cap a.flip, []),
        ([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a], cap a, [])] [a] :=
    (WordEquivalent.interchange (bot := bot) (top := top) FramedMove.interchange (s := [])
      (t := [a, a.flip]) (s' := [a]) (t' := [a])
      (w := [([], cup a.flip, []), ([], cross a.flip a (!over), [])])
      (w' := [([], cup a, [a]), ([a], cross a.flip a over, []), ([a], cap a.flip, [])])
      (by simp) (by simp)).context [] [([a], cap a, [])] [] [] (by simp) (by simp) (by simp)
      (by simp)
  have h4 : WordEquivalent (FramedMove bot top) bot top [a]
      [([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a, a.flip], cup a, [a]),
        ([a], cap a, [a.flip, a]), ([a], cross a.flip a over, []), ([a], cap a.flip, [])]
      [([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a, a.flip], cup a, [a]),
        ([a, a.flip, a], cross a.flip a over, []), ([a, a.flip, a], cap a.flip, []),
        ([a], cap a, [])] [a] :=
    (WordEquivalent.interchange (bot := bot) (top := top) FramedMove.interchange
      (s := [a.flip, a]) (t := []) (s' := [a.flip, a]) (t' := [])
      (w := [([], cap a, [])])
      (w' := [([], cross a.flip a over, []), ([], cap a.flip, [])])
      (by simp) (by simp)).context
      [([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a, a.flip], cup a, [a])] []
      [a] [] (by simp) (by simp) (by simp) (by simp)
  have h5 : WordEquivalent (FramedMove bot top) bot top [a]
      [([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a, a.flip], cup a, [a]),
        ([a], cap a, [a.flip, a]), ([a], cross a.flip a over, []), ([a], cap a.flip, [])]
      [([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a], cross a.flip a over, []),
        ([a], cap a.flip, [])] [a] :=
    .replace (.zigzag_left a) [([], cup a.flip, [a]), ([], cross a.flip a (!over), [a])]
      [([a], cross a.flip a over, []), ([a], cap a.flip, [])] [a] [a] (by simp) (by simp)
      (by simp) (by simp)
  -- the strand is moved across the crossing
  have h6 : WordEquivalent (FramedMove bot top) bot top [a]
      [([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([a.flip], cross a a (!over), []),
        ([], cross a.flip a (!over), [a]), ([a], cross a.flip a over, []), ([a], cap a.flip, [])]
      [([], cup a.flip, [a]), ([], cross a.flip a (!over), [a]), ([a], cross a.flip a over, []),
        ([a], cap a.flip, [])] [a] :=
    .replace (.cancel a a over) [([], cup a.flip, [a])] [([], cross a.flip a (!over), [a]),
      ([a], cross a.flip a over, []), ([a], cap a.flip, [])] [a.flip] [] (by simp) (by simp)
      (by simp) (by simp)
  have h7 : WordEquivalent (FramedMove bot top) bot top [a]
      [([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([], cross a.flip a over, [a]),
        ([a], cross a.flip a (!over), []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, [])]
      [([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([a.flip], cross a a (!over), []),
        ([], cross a.flip a (!over), [a]), ([a], cross a.flip a over, []), ([a], cap a.flip, [])]
      [a] :=
    (wordEquivalent_triangle_last a.flip a a (!over)).context
      [([], cup a.flip, [a]), ([a.flip], cross a a over, [])] [([a], cap a.flip, [])] [] []
      (by simp) (by simp) (by simp) (by simp)
  -- the crossings cancel
  have h8 : WordEquivalent (FramedMove bot top) bot top [a]
      [([a], cup a.flip, []), ([], cross a a.flip (!over), [a]), ([], cross a.flip a over, [a]),
        ([a], cross a.flip a (!over), []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, [])]
      [([], cup a.flip, [a]), ([a.flip], cross a a over, []), ([], cross a.flip a over, [a]),
        ([a], cross a.flip a (!over), []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, [])]
      [a] :=
    .replace (.slide_cup a a.flip (!over)) [] [([], cross a.flip a over, [a]),
      ([a], cross a.flip a (!over), []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, [])]
      [] [] (by simp) (by simp) (by simp) (by simp)
  have h9 : WordEquivalent (FramedMove bot top) bot top [a]
      [([a], cup a.flip, []), ([], cross a a.flip (!over), [a]), ([], cross a.flip a over, [a]),
        ([a], cross a.flip a (!over), []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, [])]
      [([a], cup a.flip, []), ([a], cross a.flip a (!over), []), ([], cross a a (!over), [a.flip]),
        ([a], cap a.flip, [])] [a] :=
    .replace (.cancel a a.flip (!over)) [([a], cup a.flip, [])]
      [([a], cross a.flip a (!over), []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, [])]
      [] [a] (by simp) (by simp) (by simp) (by simp)
  have h10 : WordEquivalent (FramedMove bot top) bot top [a]
      [([a], cup a.flip, []), ([a], cross a.flip a (!over), []), ([a], cross a a.flip over, []),
        ([], cap a.flip, [a])]
      [([a], cup a.flip, []), ([a], cross a.flip a (!over), []), ([], cross a a (!over), [a.flip]),
        ([a], cap a.flip, [])] [a] :=
    .replace (.slide_cap a a.flip over) [([a], cup a.flip, []), ([a], cross a.flip a (!over), [])]
      [] [] [] (by simp) (by simp) (by simp) (by simp)
  have h11 : WordEquivalent (FramedMove bot top) bot top [a]
      [([a], cup a.flip, []), ([a], cross a.flip a (!over), []), ([a], cross a a.flip over, []),
        ([], cap a.flip, [a])]
      [([a], cup a.flip, []), ([], cap a.flip, [a])] [a] :=
    .replace (.cancel a.flip a (!over)) [([a], cup a.flip, [])] [([], cap a.flip, [a])] [a] []
      (by simp) (by simp) (by simp) (by simp)
  have h12 : WordEquivalent (FramedMove bot top) bot top [a]
      [([a], cup a.flip, []), ([], cap a.flip, [a])] [] [a] :=
    .replace (.zigzag_left a.flip) [] [] [] [] (by simp) (by simp) (by simp) (by simp)
  exact ((((((((((h1.trans h2).trans h3.symm).trans h4.symm).trans h5).trans h6.symm).trans
    h7.symm).trans h8.symm).trans h9).trans h10.symm).trans h11).trans h12

/-- The framed first move of Reidemeister in its other form: two opposite curls on one side of a
strand, one after the other, cancel. -/
theorem wordEquivalent_curl_curl (a : TangleEnd I) (over : Bool) :
    WordEquivalent (FramedMove bot top) bot top [a]
      [([a], cup a, []), ([], cross a a over, [a.flip]), ([a], cap a.flip, []),
        ([a], cup a, []), ([], cross a a (!over), [a.flip]), ([a], cap a.flip, [])]
      [] [a] := by
  have h := wordEquivalent_curl_curl_other_side (bot := bot) (top := top) a (!over)
  rw [Bool.not_not] at h
  refine .trans ?_ h
  exact .replace (.curl a (!over)) [([a], cup a, []), ([], cross a a over, [a.flip]),
    ([a], cap a.flip, [])] [] [] [] (by simp) (by simp) (by simp) (by simp)

end Published3
