import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.Mop
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.AssociatedComposite

/-!
# The opposites of a central algebra are its adjoints

A pairing of a central algebra `C` with `D` by an equivalence makes `D` right adjoint to `C`.
Applied to the opposite and to the inverse opposite of `C`, it gives both adjoints of `C`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon.CentralAlgebra

universe w

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}

/-- A pairing by an equivalence gives an adjunction whose unit and counit are the algebra. -/
theorem MopPairing.exists_adjunction_of_isEquivalence {C : CentralAlgebra A B}
    {D : CentralAlgebra B A} (h : MopPairing C D) [h.functor.IsEquivalence] :
    ∃ a : CentralAlgebraAdjunction C D,
      a.unit.toPresentableLinearCategory = C.toPresentableLinearCategory ∧
        a.counit.toPresentableLinearCategory = C.toPresentableLinearCategory := by
  obtain ⟨P, ⟨γP⟩⟩ := CentralAlgebraComposition.exists_composition C D
  obtain ⟨Q, ⟨γQ⟩⟩ := CentralAlgebraComposition.exists_composition D C
  obtain ⟨T, ⟨γT⟩⟩ := CentralAlgebraComposition.exists_composition P C
  obtain ⟨S, ⟨γS⟩⟩ := CentralAlgebraComposition.exists_composition Q D
  obtain ⟨γT', hT⟩ := CentralAlgebraComposition.exists_areAssociated γP γT γQ
  obtain ⟨γS', hS⟩ := CentralAlgebraComposition.exists_areAssociated γQ γS γP
  obtain ⟨G, _, α, _, hG, hmid⟩ := h.exists_rightExtension γP
  obtain ⟨G', _, α', _, hG', hmid'⟩ := h.exists_leftExtension γQ
  exact h.exists_adjunction G α hG G' α' hG' hT hS
    (fun _ _ nU nV ↦ h.isComposite_leftWhiskerings G α hG G' α' hG' hmid hmid' hT
      (CentralAlgebraComposition.isLeftUnitor_leftUnit C)
      (CentralAlgebraComposition.isRightUnitor_rightUnit C) nU nV)
    (fun _ _ nU nV ↦ h.isComposite_rightWhiskerings G α hG G' α' hG' hmid hmid' hS
      (CentralAlgebraComposition.isRightUnitor_rightUnit D)
      (CentralAlgebraComposition.isLeftUnitor_leftUnit D) nU nV)

/-- Every central algebra has both adjoints. -/
theorem hasAdjoints (C : CentralAlgebra A B) : C.HasAdjoints :=
  have := C.isEquivalence_mopPairing
  have := C.isEquivalence_mopInvPairing
  ⟨⟨_, C.mopPairing.exists_adjunction_of_isEquivalence.elim fun a _ ↦ ⟨a⟩⟩,
    ⟨_, C.mopInvPairing.exists_adjunction_of_isEquivalence.elim fun a _ ↦ ⟨a⟩⟩⟩

end Canon.CentralAlgebra
