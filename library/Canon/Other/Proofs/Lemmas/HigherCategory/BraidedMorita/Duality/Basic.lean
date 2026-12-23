import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Evaluation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.RightUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Left

/-!
# The braiding reverse is a dual

A braided tensor category `A` has its braiding reverse as a dual as soon as products of the two
exist: evaluation and coevaluation are `A` moved along the products, and both zigzags are the
unit law for the composite of `A` with itself.
-/

namespace Canon

universe w

variable {k : Type w} [Field k] {A P Q : BraidedTensorCat.{w, w, w + 1} k}

/-- The braiding reverse as a dual, evaluation and coevaluation being `A` moved along the two
products, and the zigzags the unit law. -/
noncomputable def BraidedDuality.ofRev
    (π : BraidedTensorCatProduct A A.rev P) (ρ : BraidedTensorCatProduct A.rev A Q)
    (ev : CentralAlgebra P (BraidedTensorCat.vect k))
    (hev : IsCentralFlip π.box (CentralAlgebra.id A).pairFunctor ev.central.left)
    (coev : CentralAlgebra (BraidedTensorCat.vect k) Q)
    (hcoev : IsCentralFlip ρ.box (CentralAlgebra.id A).pairFunctor coev.central.right) :
    BraidedDuality A where
  dual := A.rev
  evSource := P
  evSourceProduct := π
  coevTarget := Q
  coevTargetProduct := ρ
  ev := ev
  coev := coev
  evFactors := CentralAlgebra.id A
  coevFactors := CentralAlgebra.id A
  evFlip := hev
  coevFlip := hcoev
  zigzagComposite := CentralAlgebra.id A
  zigzagComposition := CentralAlgebraComposition.leftUnit (CentralAlgebra.id A)
  zigzag := ⟨_, _, CenteredBimodule.isComposite_identityBimodule _,
    CenteredBimodule.isComposite_identityBimodule _⟩
  zigzagDualComposite := CentralAlgebra.id A
  zigzagDualComposition := CentralAlgebraComposition.leftUnit (CentralAlgebra.id A)
  zigzagDual := ⟨_, _, CenteredBimodule.isComposite_identityBimodule _,
    CenteredBimodule.isComposite_identityBimodule _⟩

/-- A braided tensor category with products with its braiding reverse has a dual. -/
theorem BraidedTensorCat.hasDual_of_products
    (π : BraidedTensorCatProduct A A.rev P) (ρ : BraidedTensorCatProduct A.rev A Q) :
    A.HasDual :=
  let I : CentralAlgebra A A.rev.rev := CentralAlgebra.id A
  let J : CentralAlgebra A.rev.rev A := CentralAlgebra.id A
  let ⟨ev, hev, _⟩ := π.exists_evaluation I
  let ⟨coev, hcoev, _⟩ := ρ.exists_coevaluation J
  ⟨.ofRev π ρ ev hev coev hcoev⟩

end Canon
