import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.OppositeMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Existence

/-!
# Adjoints of 1-morphisms in the braided fusion collection

In characteristic zero the two opposites of a multifusion central algebra between braided fusion
categories are its adjoints by cells of the braided fusion collection.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

namespace Canon.BraidedMoritaCells

universe w

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}

/-- The opposites of a multifusion central algebra are adjoints of it by braided fusion cells. -/
theorem exists_algebra_adjoints (hA : A.IsBraidedFusion) (hB : B.IsBraidedFusion)
    (C : CentralAlgebra A B) (hC : C.IsMultifusion) :
    (∃ (D : CentralAlgebra B A) (a : CentralAlgebraAdjunction D C),
        D.IsMultifusion ∧ (braidedFusion k).ContainsAlgebraAdjunction a) ∧
      ∃ (D : CentralAlgebra B A) (a : CentralAlgebraAdjunction C D),
        D.IsMultifusion ∧ (braidedFusion k).ContainsAlgebraAdjunction a := by
  have := C.isEquivalence_mopPairing
  have := C.isEquivalence_mopInvPairing
  obtain ⟨a, hu, hv⟩ := C.mopPairing.exists_adjunction_of_isEquivalence
  obtain ⟨b, hu', hv'⟩ := C.mopInvPairing.exists_adjunction_of_isEquivalence
  obtain ⟨hc, hC'⟩ := hC.mopInv
  exact ⟨⟨C.mopInv, b, hC.mopInv, b.containsAlgebraAdjunction_braidedFusion hB hA hC.mopInv hC
      ⟨hc, hC'.toIsIndFiniteSemisimple⟩ hu' hv'⟩,
    ⟨C.mop, a, hC.mop, a.containsAlgebraAdjunction_braidedFusion hA hB hC hC.mop
      ⟨hC.1, hC.2.toIsIndFiniteSemisimple⟩ hu hv⟩⟩

end Canon.BraidedMoritaCells
