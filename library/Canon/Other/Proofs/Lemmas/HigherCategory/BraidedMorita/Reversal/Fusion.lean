import Canon.Other.Proofs.HigherCategory.BraidedMorita.FullyDualizable
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Adjunction

/-!
# Adjoints by finite semisimple data under reversal

In the collection of braided fusion categories and their finite semisimple cells, a bimodule has a
right adjoint when its reversal has a left adjoint, all by cells of the collection.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.19.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.BraidedMoritaCells

universe w

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B}

/-- A left adjoint of the reversed bimodule by finite semisimple data gives a right adjoint of the
bimodule by such data. -/
theorem exists_right_adjoint_of_mop (M : CenteredBimodule C D)
    (h : ∃ (N : CenteredBimodule C.mop D.mop) (h : CenteredBimoduleAdjunction N M.mop),
      (braidedFusion k).bimodule N ∧ (braidedFusion k).ContainsBimoduleAdjunction h) :
    ∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction M N),
      (braidedFusion k).bimodule N ∧ (braidedFusion k).ContainsBimoduleAdjunction h := by
  obtain ⟨N, h, hN, hP, hQ, hη, hε⟩ := h
  exact ⟨N.unmop, h.unmop, CenteredBimodule.IsFiniteSemisimple.unmop hN,
    CenteredBimodule.IsFiniteSemisimple.unmop hP, CenteredBimodule.IsFiniteSemisimple.unmop hQ,
    CenteredBimodule.Hom.isCompactPreserving_ofOppositeUnit (P := h.unitTarget.unmop) h.unit hη,
    CenteredBimodule.Hom.isCompactPreserving_ofOppositeCounit (P := h.counitSource.unmop)
      h.counit hε⟩

/-- If every finite semisimple bimodule between multifusion algebras has a left adjoint by finite
semisimple data, it has a right one as well. -/
theorem bimodule_adjoints_of_left
    (hleft : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, (braidedFusion k).object A →
      (braidedFusion k).object B → ∀ {C D : CentralAlgebra A B}, (braidedFusion k).algebra C →
        (braidedFusion k).algebra D → ∀ M : CenteredBimodule C D, (braidedFusion k).bimodule M →
          ∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction N M),
            (braidedFusion k).bimodule N ∧ (braidedFusion k).ContainsBimoduleAdjunction h)
    (hA : (braidedFusion k).object A) (hB : (braidedFusion k).object B)
    (hC : (braidedFusion k).algebra C) (hD : (braidedFusion k).algebra D)
    (M : CenteredBimodule C D) (hM : (braidedFusion k).bimodule M) :
    (∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction N M),
        (braidedFusion k).bimodule N ∧ (braidedFusion k).ContainsBimoduleAdjunction h) ∧
      ∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction M N),
        (braidedFusion k).bimodule N ∧ (braidedFusion k).ContainsBimoduleAdjunction h :=
  ⟨hleft hA hB hC hD M hM, exists_right_adjoint_of_mop M <|
    hleft hB hA (CentralAlgebra.IsMultifusion.mop hD) (CentralAlgebra.IsMultifusion.mop hC)
      M.mop (CenteredBimodule.IsFiniteSemisimple.mop hM)⟩

end Canon.BraidedMoritaCells
