import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.AlgebraAdjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.BimoduleAdjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.IsClosed
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.IsFullyDualizable

/-!
# The braided fusion collection is fully dualizable

In characteristic zero, objects of the braided fusion collection have duals and its 1-, 2- and
3-morphisms have both adjoints by cells of the collection.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

namespace Canon.BraidedMoritaCells

universe w

/-- In characteristic zero the braided fusion collection is fully dualizable. -/
theorem braidedFusion_isFullyDualizable (k : Type w) [Field k] [CharZero k] :
    (braidedFusion k).IsFullyDualizable :=
  isFullyDualizable_braidedFusion_of_adjoints (braidedFusion_isClosed k)
    (fun hA hB C hC => exists_algebra_adjoints hA hB C hC)
    (fun hA hB _ _ hC hD M hM => exists_bimodule_adjoints hA hB hC hD M hM)

end Canon.BraidedMoritaCells
