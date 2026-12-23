import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Fusion

/-!
# Duals and adjoints by cells of the braided fusion collection

Once braided fusion categories, multifusion central algebras, finite semisimple centred bimodules
and compact-preserving functors form a sub-4-category, their objects have duals by cells of the
collection. Their 3-morphisms always have adjoints, so full dualizability reduces to adjoints of
1-morphisms and 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

namespace Canon.BraidedMoritaCells

universe w

variable {k : Type w} [Field k]

/-- If the braided fusion collection is closed, each of its objects has a dual by its cells. -/
theorem IsClosed.exists_braidedFusion_dual (h : (braidedFusion k).IsClosed)
    {A : BraidedTensorCat.{w, w, w + 1} k} (hA : (braidedFusion k).object A) :
    ∃ D : BraidedDuality A, (braidedFusion k).ContainsDuality D := by
  obtain ⟨⟨P, ⟨π⟩, hP⟩, -⟩ := h.product A A.rev hA hA.rev
  obtain ⟨⟨Q, ⟨ρ⟩, hQ⟩, -⟩ := h.product A.rev A hA.rev hA
  exact A.exists_fusionDuality hA π hP ρ hQ

/-- A closed braided fusion collection is fully dualizable as soon as its 1-morphisms and its
2-morphisms have adjoints by its cells. -/
theorem isFullyDualizable_braidedFusion_of_adjoints (h : (braidedFusion k).IsClosed)
    (h₁ : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, A.IsBraidedFusion → B.IsBraidedFusion →
      ∀ C : CentralAlgebra A B, C.IsMultifusion →
        (∃ (D : CentralAlgebra B A) (a : CentralAlgebraAdjunction D C),
          D.IsMultifusion ∧ (braidedFusion k).ContainsAlgebraAdjunction a) ∧
        ∃ (D : CentralAlgebra B A) (a : CentralAlgebraAdjunction C D),
          D.IsMultifusion ∧ (braidedFusion k).ContainsAlgebraAdjunction a)
    (h₂ : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, A.IsBraidedFusion → B.IsBraidedFusion →
      ∀ {C D : CentralAlgebra A B}, C.IsMultifusion → D.IsMultifusion →
        ∀ M : CenteredBimodule C D, M.IsFiniteSemisimple →
          (∃ (N : CenteredBimodule D C) (a : CenteredBimoduleAdjunction N M),
            N.IsFiniteSemisimple ∧ (braidedFusion k).ContainsBimoduleAdjunction a) ∧
          ∃ (N : CenteredBimodule D C) (a : CenteredBimoduleAdjunction M N),
            N.IsFiniteSemisimple ∧ (braidedFusion k).ContainsBimoduleAdjunction a) :
    (braidedFusion k).IsFullyDualizable where
  dual _ hA := h.exists_braidedFusion_dual hA
  algebra_adjoints hA hB C hC := h₁ hA hB C hC
  bimodule_adjoints hA hB _ _ hC hD M hM := h₂ hA hB hC hD M hM
  functor_adjoints _ _ _ _ hC hD _ _ hM hN F hF :=
    exists_bimoduleFunctorAdjunctions hC hD hM hN F hF

end Canon.BraidedMoritaCells
