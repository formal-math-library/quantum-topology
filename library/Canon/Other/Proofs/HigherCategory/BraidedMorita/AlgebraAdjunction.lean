import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraCoherence
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HorizontalComposition

/-!
# Adjunctions of central algebras

In the 2-category with braided tensor categories as objects, central algebras as 1-morphisms and
equivalence classes of centred bimodules as 2-morphisms, an adjunction consists of a unit and a
counit whose whiskerings compose to the identities.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}

/-- The first triangle for a unit `U` and a counit `V`: on a triple composite `T` of `C`, `D` and
`C`, the whiskering of `U` by `C` followed by the whiskering of `V` by `C` is the identity bimodule
of `C`.


-/
def IsAlgebraTriangleLeft {C : CentralAlgebra A B} {D : CentralAlgebra B A}
    {P : CentralAlgebra A A} {Q : CentralAlgebra B B} (γP : CentralAlgebraComposition C D P)
    (γQ : CentralAlgebraComposition D C Q) (U : CenteredBimodule (CentralAlgebra.id A) P)
    (V : CenteredBimodule Q (CentralAlgebra.id B)) : Prop :=
  ∃ (T : CentralAlgebra A B) (γT : CentralAlgebraComposition P C T)
    (γT' : CentralAlgebraComposition C Q T)
    (l : CentralAlgebraComposition (CentralAlgebra.id A) C C)
    (r : CentralAlgebraComposition C (CentralAlgebra.id B) C)
    (UC : CenteredBimodule C T) (CV : CenteredBimodule T C),
    CentralAlgebraComposition.AreAssociated γP γT γQ γT' ∧ l.IsLeftUnitor ∧ r.IsRightUnitor ∧
      Nonempty (HorizontalComposition l γT U C.identityBimodule UC) ∧
      Nonempty (HorizontalComposition γT' r C.identityBimodule V CV) ∧
      UC.IsComposite CV C.identityBimodule

/-- The second triangle for a unit `U` and a counit `V`: on a triple composite `T` of `D`, `C` and
`D`, the whiskering of `U` by `D` followed by the whiskering of `V` by `D` is the identity bimodule
of `D`.


-/
def IsAlgebraTriangleRight {C : CentralAlgebra A B} {D : CentralAlgebra B A}
    {P : CentralAlgebra A A} {Q : CentralAlgebra B B} (γP : CentralAlgebraComposition C D P)
    (γQ : CentralAlgebraComposition D C Q) (U : CenteredBimodule (CentralAlgebra.id A) P)
    (V : CenteredBimodule Q (CentralAlgebra.id B)) : Prop :=
  ∃ (T : CentralAlgebra B A) (γT : CentralAlgebraComposition Q D T)
    (γT' : CentralAlgebraComposition D P T)
    (l : CentralAlgebraComposition (CentralAlgebra.id B) D D)
    (r : CentralAlgebraComposition D (CentralAlgebra.id A) D)
    (DU : CenteredBimodule D T) (VD : CenteredBimodule T D),
    CentralAlgebraComposition.AreAssociated γQ γT γP γT' ∧ l.IsLeftUnitor ∧ r.IsRightUnitor ∧
      Nonempty (HorizontalComposition r γT' D.identityBimodule U DU) ∧
      Nonempty (HorizontalComposition γT l V D.identityBimodule VD) ∧
      DU.IsComposite VD D.identityBimodule

/-- An adjunction of central algebras, for `C : A ⟶ B` and `D : B ⟶ A`: composites of the two in
both orders, a unit from the identity of `A` to the composite at `A`, a counit from the composite
at `B` to the identity of `B`, and the two triangles.


-/
structure CentralAlgebraAdjunction (C : CentralAlgebra A B) (D : CentralAlgebra B A) where
  /-- The composite at `A`. -/
  unitTarget : CentralAlgebra A A
  /-- The composite at `B`. -/
  counitSource : CentralAlgebra B B
  /-- The composite at `A` is one. -/
  unitComposition : CentralAlgebraComposition C D unitTarget
  /-- The composite at `B` is one. -/
  counitComposition : CentralAlgebraComposition D C counitSource
  /-- The unit. -/
  unit : CenteredBimodule (CentralAlgebra.id A) unitTarget
  /-- The counit. -/
  counit : CenteredBimodule counitSource (CentralAlgebra.id B)
  left_triangle : IsAlgebraTriangleLeft unitComposition counitComposition unit counit
  right_triangle : IsAlgebraTriangleRight unitComposition counitComposition unit counit

/-- A central algebra has a left adjoint and a right adjoint.

-/
def CentralAlgebra.HasAdjoints (C : CentralAlgebra A B) : Prop :=
  (∃ D, Nonempty (CentralAlgebraAdjunction C D)) ∧ ∃ D, Nonempty (CentralAlgebraAdjunction D C)

end Canon
