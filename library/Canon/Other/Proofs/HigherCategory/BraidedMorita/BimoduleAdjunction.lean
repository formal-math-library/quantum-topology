import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.HigherCategory.TensorMorita.Zigzag

/-!
# Adjunctions of centred bimodules

In the 2-category of central algebras between two braided tensor categories, with centred
bimodules as 1-morphisms and centred bimodule functors up to isomorphism as 2-morphisms, an
adjunction consists of vertical composites in both orders, a unit out of an identity bimodule, a
counit into one, and the two zigzags up to isomorphism of bimodule functors.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}

/-- An adjunction of centred bimodules, for `M : C ⟶ D` and `N : D ⟶ C`: vertical composites of
the two in both orders, a unit from the identity bimodule of `C` to the composite at `C`, a counit
from the composite at `D` to the identity bimodule of `D`, both functors of centred bimodules, and
the two zigzags isomorphic to identities.


-/
structure CenteredBimoduleAdjunction (M : CenteredBimodule C D) (N : CenteredBimodule D C) where
  /-- The composite at `C`. -/
  unitTarget : CenteredBimodule C C
  /-- The composite at `D`. -/
  counitSource : CenteredBimodule D D
  /-- The functor exhibiting the composite at `C`. -/
  unitBalanced : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier
    unitTarget.carrier
  /-- It is a balanced Deligne–Kelly product. -/
  unitBalanced_universal : unitBalanced.toBalancedFunctor.IsBalancedDeligneKellyProduct
  unitBalanced_left :
    unitBalanced.CarriesCentering M.centeredLeft N.centeredLeft unitTarget.centeredLeft
  unitBalanced_right :
    unitBalanced.CarriesCentering M.centeredRight N.centeredRight unitTarget.centeredRight
  /-- The functor exhibiting the composite at `D`. -/
  counitBalanced : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier
    counitSource.carrier
  /-- It is a balanced Deligne–Kelly product. -/
  counitBalanced_universal : counitBalanced.toBalancedFunctor.IsBalancedDeligneKellyProduct
  counitBalanced_left :
    counitBalanced.CarriesCentering N.centeredLeft M.centeredLeft counitSource.centeredLeft
  counitBalanced_right :
    counitBalanced.CarriesCentering N.centeredRight M.centeredRight counitSource.centeredRight
  /-- The unit. -/
  unit : CenteredBimodule.Hom C.identityBimodule unitTarget
  /-- The counit. -/
  counit : CenteredBimodule.Hom counitSource D.identityBimodule
  /-- The zigzag at `M` is isomorphic to the identity. -/
  left_triangle : ∃ z : BimoduleZigzagLeftData unitBalanced counitBalanced unit.functor counit.functor,
    IsCocontinuousBilinear k z.1.toFunctor
  /-- The zigzag at `N` is isomorphic to the identity. -/
  right_triangle :
    ∃ z : BimoduleZigzagRightData unitBalanced counitBalanced unit.functor counit.functor,
      IsCocontinuousBilinear k z.1.toFunctor

/-- A centred bimodule has a left adjoint and a right adjoint.

-/
def CenteredBimodule.HasAdjoints (M : CenteredBimodule C D) : Prop :=
  (∃ N, Nonempty (CenteredBimoduleAdjunction M N)) ∧
    ∃ N, Nonempty (CenteredBimoduleAdjunction N M)

end Canon
