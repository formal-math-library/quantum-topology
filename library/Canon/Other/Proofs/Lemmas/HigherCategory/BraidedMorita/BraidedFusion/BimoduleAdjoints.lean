import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Adjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Fusion

/-!
# Adjoints of finite semisimple bimodules

In characteristic zero the 2-morphisms between multifusion central algebras given by finite
semisimple centred bimodules have left and right adjoints by finite semisimple data.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19.
-/

namespace Canon.BraidedMoritaCells

universe w

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B}

/-- In characteristic zero every finite semisimple bimodule between multifusion algebras over
braided fusion categories has both adjoints by finite semisimple data. -/
theorem exists_bimodule_adjoints (hA : (braidedFusion k).object A)
    (hB : (braidedFusion k).object B) (hC : (braidedFusion k).algebra C)
    (hD : (braidedFusion k).algebra D) (M : CenteredBimodule C D)
    (hM : (braidedFusion k).bimodule M) :
    (∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction N M),
        (braidedFusion k).bimodule N ∧ (braidedFusion k).ContainsBimoduleAdjunction h) ∧
      ∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction M N),
        (braidedFusion k).bimodule N ∧ (braidedFusion k).ContainsBimoduleAdjunction h :=
  bimodule_adjoints_of_left
    (fun _ _ _ _ hC hD M hM ↦
      CenteredBimodule.IsFiniteSemisimple.exists_left_adjoint (M := M) hM hC hD)
    hA hB hC hD M hM

end Canon.BraidedMoritaCells
