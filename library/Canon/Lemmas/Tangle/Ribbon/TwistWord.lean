/-
The twist of a word of the presented ribbon category as a word of slabs: the first strand runs
once round the others, is curled once, and the others are twisted.
-/
import Canon.Lemmas.Tangle.Ribbon.StrandPass
import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# The twist of a word, one strand at a time

* `TangleB.RibbonCat.ofWord_strandPass_true`, `TangleB.RibbonCat.ofWord_blockPass_true`: the
  words in which a strand passes in front of a block from left to right, and behind it from
  right to left, are the two braidings of the strand with the block.
* `TangleB.RibbonCat.ofWord_twist_cons`: the twist of the word `s :: w` is the composite of
  these two words, of one curl on the strand `s`, and of the twist of `w` beside the strand.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-- The word in which a strand passes in front of a block, from its left to its right, is the
braiding of the strand with the block. -/
theorem ofWord_strandPass_true (s : Bool) (w : List Bool)
    (h : IsPath (s :: w) (strandPass true s [] w []) (w ++ [s])) :
    ofWord _ h = (show ofList (s :: w) ⟶ ofList (w ++ [s]) from braid (pt s) (ofList w)) :=
  ofWord_congr ((strandPass_true s [] w []).trans (braidSlabs_singleton [] s w []).symm) h _

/-- The word in which a strand passes behind a block, from its right to its left, is the
braiding of the block with the strand. -/
theorem ofWord_blockPass_true (s : Bool) (w : List Bool)
    (h : IsPath (w ++ [s]) (blockPass true s [] w []) (s :: w)) :
    ofWord _ h = (show ofList (w ++ [s]) ⟶ ofList (s :: w) from braid (ofList w) (pt s)) :=
  ofWord_congr (blockPass_true s [] w []) h _

/-- **The twist of a word, one strand at a time.** The twist of the word `s :: w`: the strand
`s` passes in front of the strands of `w` to their right, comes back behind them, is curled
once, and the strands of `w` are twisted. -/
theorem ofWord_twist_cons (s : Bool) (w : List Bool)
    (h₁ : IsPath (s :: w) (strandPass true s [] w []) (w ++ [s]))
    (h₂ : IsPath (w ++ [s]) (blockPass true s [] w []) (s :: w))
    (h₃ : IsPath (s :: w) (twistSlabs 1 s [] w) (s :: w)) :
    ofWord _ h₁ ≫ ofWord _ h₂ ≫ ofWord _ h₃ ≫
        (show ofList (s :: w) ⟶ ofList (s :: w) from pt s ◁ twistHom w) =
      twistHom (s :: w) := by
  rw [ofWord_strandPass_true, ofWord_blockPass_true, twistHom_cons]
  have e₃ : ofWord _ h₃ = (show ofList (s :: w) ⟶ ofList (s :: w) from
      (twistPt s).hom ▷ ofList w) := by
    have h := ofWord_twistSlabs_eq 1 s [] w h₃
    rw [zpow_one] at h
    refine h.trans ?_
    rw [← leftUnitor_conj (v := pt s ⊗ ofList w) ((twistPt s).hom ▷ ofList w)]
    exact id_whiskerLeft ((twistPt s).hom ▷ ofList w)
  rw [e₃]
  show braid (pt s) (ofList w) ≫ braid (ofList w) (pt s) ≫ (twistPt s).hom ▷ ofList w ≫
    pt s ◁ twistHom w = Pivotal.monodromy (pt s) (ofList w) ≫ ((twistPt s).hom ⊗ₘ twistHom w)
  rw [Pivotal.monodromy, braiding_hom, braiding_hom, tensorHom_def, Category.assoc]

end RibbonCat

end TangleB
