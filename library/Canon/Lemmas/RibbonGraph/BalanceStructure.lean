/-
The twist of the category of coloured ribbon diagrams over the square is a balancing of the
braided structure of crossings (Cooke, Excision of skein categories and factorisation homology,
Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.BalanceHom
import Canon.Lemmas.RibbonGraph.BalancePaths
import Canon.Lemmas.RibbonGraph.BraidedStructure
import Canon.TensorCat.Ribbon

/-!
# The twist of ribbon diagrams over the square is a balancing

The twist of a tensor product of two objects of the category of coloured ribbon diagrams over
the square is the double braiding followed by the juxtaposition of the twists: the full turn of
the square, followed on its two halves, is homotopic to the two halves crossing twice followed
by a full turn inside each half (`RibbonGraphB.Block.fullTurn_tensor_homotopic`).

## Main results

* `RibbonGraphB.RibbonCat.twistHom_tensor`: the twist of a tensor product.
* `RibbonGraphB.RibbonCat.isTwist_twistIso`: the twist is a twist (a balancing) of the braided
  structure of crossings, in the sense of `TensorCat.IsTwist`.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace RibbonGraphB

namespace RibbonCat

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- **The twist of a tensor product** is the double braiding followed by the juxtaposition of
the twists. -/
theorem twistHom_tensor (A B : Boundary C) :
    twistHom k (A.tensor B) = stackHom k (braidHom k A B)
      (stackHom k (braidHom k B A) (tensorHom k (twistHom k A) (twistHom k B))) :=
  twistHom_tensor_of_homotopic k A B Block.fullTurn_tensor_homotopic

variable (C) in
/-- **The twist is a balancing**: the twist of the category of coloured ribbon diagrams over
the square is a twist of the braided structure of crossings on the monoidal structure of
juxtaposition. -/
theorem isTwist_twistIso :
    @TensorCat.IsTwist (RibbonCat k C) _ (monoidalCategory k C) (braidedCategory k C)
      (twistIso k C) :=
  fun A B => twistHom_tensor k A B

end RibbonCat

end RibbonGraphB

end
