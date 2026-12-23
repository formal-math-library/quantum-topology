import Canon.Other.Proofs.HigherCategory.BraidedMorita.FullyDualizable
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.FullyDualizable
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Proof: adjoints of centred bimodule functors between braided fusion data
-/

namespace Canon

universe w

/-- In characteristic zero every 1-morphism between finite semisimple centred bimodules over
multifusion central algebras has both adjoints in their 2-category, and the collection of braided
fusion categories is fully dualizable.

Route: Theorem 5.21 of Brochier, Jordan and Snyder: the functor and its adjoints on compact objects
are `IsIndFiniteSemisimple.exists_adjoints`, and their centred bimodule structures, Corollary 4.3,
are `exists_bicategoryAdjunction_left` and `exists_bicategoryAdjunction_right`. Full dualizability
then follows from `BraidedMoritaCells.braidedFusion_isFullyDualizable`, which adds Theorem
5.16: duals of objects by `BraidedMoritaCells.IsClosed.exists_braidedFusion_dual`, adjoints
of 1-morphisms, the opposite algebras, by `BraidedMoritaCells.exists_algebra_adjoints`, and
adjoints of 2-morphisms by `BraidedMoritaCells.exists_bimodule_adjoints`. -/
theorem centeredBimoduleFunctor_adjoints_proved (k : Type w) [Field k] [CharZero k] :
    (∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, A.IsBraidedFusion → B.IsBraidedFusion →
      ∀ {C D : CentralAlgebra A B}, C.IsMultifusion → D.IsMultifusion →
        ∀ {M N : FiniteSemisimpleBimodule C D} (S : M ⟶ N),
          ∃ T T' : N ⟶ M, Nonempty (CategoryTheory.Bicategory.Adjunction T S) ∧
            Nonempty (CategoryTheory.Bicategory.Adjunction S T')) ∧
      (BraidedMoritaCells.braidedFusion k).IsFullyDualizable :=
  ⟨fun _ _ _ _ hC hD _ _ S => exists_bicategoryAdjunctions (S := S) hC hD,
    BraidedMoritaCells.braidedFusion_isFullyDualizable k⟩

end Canon
