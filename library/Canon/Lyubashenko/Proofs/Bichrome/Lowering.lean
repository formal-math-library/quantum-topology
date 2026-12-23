import Canon.Lyubashenko.Proofs.Contraction.LinkValue
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CupsSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn

/-!
# Coupons pulled down to the bottom line

A generator is replaced by a block of ends at the right of the line below it: the block is
created by a word from no points, carried to the place of the generator and joined to its ends by
nested maxima.

## Main definitions

* `Lyubashenko.Bichrome.block`, `Lyubashenko.Bichrome.blockWord`: the ends and their word.
* `Lyubashenko.Bichrome.carryWord`: the word that carries the block to its place.

## Main results

* `Lyubashenko.Bichrome.wordIsotopic_lowered`: the lowered generator is isotopic to it.
-/

open Canon Canon.SlicedTangle

noncomputable section

namespace Lyubashenko.Bichrome

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The ends of a lowered generator: the duals of its lower ends, then its upper ends. -/
def block (g : Generator κ Coupon) : List (TangleEnd κ) := dualEnds g.src ++ g.tgt

/-- The word that creates the ends of a lowered generator. -/
def blockWord (g : Generator κ Coupon) : List (Slice κ Coupon) :=
  cupsWord (dualEnds g.src) ++ [⟨dualEnds g.src, g, []⟩]

theorem isPath_blockWord (g : Generator κ Coupon) : IsPath [] (blockWord g) (block g) := by
  refine IsPath.append (isPath_cupsWord (dualEnds g.src)) ?_
  simp [IsPath, Slice.src, Slice.tgt, dualEnds_dualEnds, block]

/-- The word that carries a block on the right of a line to the place after `l` and `s`, and
closes it with the ends `s`. -/
def carryWord (l s r b t : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (braidWord true r b).map (Slice.whisker · (l ++ s) []) ++
    (capsWord s).map (Slice.whisker · l (t ++ r))

theorem isPath_carryWord (l s r t : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) (l ++ (s ++ (r ++ (dualEnds s ++ t))))
      (carryWord l s r (dualEnds s ++ t) t) (l ++ (t ++ r)) := by
  refine IsPath.append (t := l ++ (s ++ ((dualEnds s ++ t) ++ r))) ?_ ?_
  · simpa using (isPath_braidWord (Coupon := Coupon) true r (dualEnds s ++ t)).whisker (l ++ s) []
  · simpa using (isPath_capsWord (Coupon := Coupon) s).whisker l (t ++ r)

/-- A generator pulled down to the right of the line and carried back is the generator. -/
theorem wordIsotopic_lowered (g : Generator κ Coupon) (l r : List (TangleEnd κ)) :
    WordIsotopic (l ++ (g.src ++ r)) (l ++ (g.tgt ++ r))
      ((blockWord g).map (Slice.whisker · (l ++ (g.src ++ r)) []) ++
        carryWord l g.src r (block g) g.tgt)
      [⟨l, g, r⟩] := by
  have hb := isPath_blockWord g
  have hc : IsPath (Coupon := Coupon) (g.src ++ (block g ++ r))
      ((capsWord g.src).map (Slice.whisker · [] (g.tgt ++ r))) (g.tgt ++ r) := by
    simpa [block] using (isPath_capsWord (Coupon := Coupon) g.src).whisker [] (g.tgt ++ r)
  -- the block passes the strands on its left
  have h₁ : WordIsotopic r (block g ++ r)
      ((blockWord g).map (Slice.whisker · r []) ++ braidWord true r (block g))
      ((blockWord g).map (Slice.whisker · [] r)) := by
    simpa [braidWord_nil_right] using (wordIsotopic_braidWord_natural_right true r hb).cast
      (List.append_nil r) rfl
  -- the maxima pass the generator and straighten the minima
  have hg : IsPath g.src [(⟨[], g, []⟩ : Slice κ Coupon)] g.tgt := by
    simp [IsPath, Slice.src, Slice.tgt]
  have p₁ : IsPath (g.src ++ r) ((cupsWord (Coupon := Coupon) (dualEnds g.src)).map
      (Slice.whisker · g.src r))
      ((g.src ++ dualEnds g.src) ++ (g.src ++ r)) := by
    simpa [dualEnds_dualEnds] using
      (isPath_cupsWord (Coupon := Coupon) (dualEnds g.src)).whisker g.src r
  have h₂ := ((wordIsotopic_comm (isPath_capsWord (Coupon := Coupon) g.src) hg []).symm.whisker [] r
    |>.cast (s' := (g.src ++ dualEnds g.src) ++ (g.src ++ r)) (t' := g.tgt ++ r) (by simp)
      (by simp)).appendLeft p₁
  have h₃ := (((wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds g.src)).cast
    (s' := g.src) (t' := g.src) (dualEnds_dualEnds _) (dualEnds_dualEnds _)).whisker [] r
      |>.cast (s' := g.src ++ r) (t' := g.src ++ r) (by simp) (by simp)).appendRight
    (v := [⟨[], g, r⟩]) (u := g.tgt ++ r) (by simp [IsPath, Slice.src, Slice.tgt])
  have h₄ := ((h₁.whisker g.src []).cast (s' := g.src ++ r) (t' := g.src ++ (block g ++ r))
    (by simp) (by simp)).appendRight hc
  simp only [blockWord, block, dualEnds_dualEnds, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, Slice.whisker, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append] at h₂ h₃ h₄ ⊢
  have h := ((h₄.trans (h₂.trans h₃)).whisker l []).cast
    (s' := l ++ (g.src ++ r)) (t' := l ++ (g.tgt ++ r)) (by simp) (by simp)
  simpa [carryWord, Function.comp_def, Slice.whisker, List.append_assoc] using h

end Lyubashenko.Bichrome
