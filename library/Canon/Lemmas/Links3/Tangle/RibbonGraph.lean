/-
Equal morphisms in the category of coloured ribbon graphs from equivalent words.
-/
import Canon.Published3.Tangle.RibbonGraphCat

/-!
# Morphisms of ribbon graphs and words of simple tangles

Two sliced diagrams present the same morphism when their words of simple tangles are equivalent
under isotopy, also when the rows of ends are written in another way.
-/

universe u v

namespace Published3.RibbonGraphCat

open CategoryTheory

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)} {X Y : RibbonGraphCat bot top}

/-- Diagrams with equivalent words of simple tangles present the same morphism. -/
theorem homMk_eq_of_wordEquivalent {T T' : SlicedTangle bot top X.ends Y.ends}
    {s t : List (TangleEnd I)} (h : WordEquivalent (IsotopyMove bot top) bot top s T.1 T'.1 t)
    (hs : s = X.ends) (ht : t = Y.ends) : homMk T = homMk T' := by
  subst hs ht
  exact homMk_eq h.2.2

end Published3.RibbonGraphCat
