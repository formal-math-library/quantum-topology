import Canon.Other.Proofs.HigherCategory.BraidedMorita.Subcategory
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Fusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.VerticalCompact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.HorizontalCompact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductFunctor.Compact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.FusionProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Bimodule
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.ModuleCat

/-!
# Braided fusion categories form a sub-4-category

In characteristic zero, braided fusion categories, multifusion central algebras, finite semisimple
centred bimodules and compact-preserving functors contain the unit and the identities and are
closed under products and under every composition of the Morita 4-category of braided tensor
categories.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

variable (k : Type w) [Field k] [CharZero k]

/-- In characteristic zero the braided fusion collection is closed. -/
theorem BraidedMoritaCells.braidedFusion_isClosed :
    (BraidedMoritaCells.braidedFusion k).IsClosed where
  unit := ⟨{ toIsNormalMonoCategory := inferInstanceAs (IsNormalMonoCategory (ModuleCat.{w} k))
             toIsNormalEpiCategory := inferInstanceAs (IsNormalEpiCategory (ModuleCat.{w} k))
             hasFiniteProducts := inferInstanceAs (HasFiniteProducts (ModuleCat.{w} k))
             hasKernels := inferInstanceAs (HasKernels (ModuleCat.{w} k))
             hasCokernels := inferInstanceAs (HasCokernels (ModuleCat.{w} k)) },
    inferInstanceAs (IsIndFusionCategory k (ModuleCat.{w} k))⟩
  id_algebra _ hA := hA.id_isMultifusion
  id_bimodule _ _ _ hC := hC.identityBimodule
  id_functor := fun {A B} _ _ {C D} _ _ M _ ↦
    ⟨{ functor := BimoduleFunctor.id k C.carrier D.carrier M.carrier
       preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{w, w} (𝟭 M.carrier))
       centered_left := BimoduleFunctor.IsCentered.id M.centeredLeft
       centered_right := BimoduleFunctor.IsCentered.id M.centeredRight }, rfl, fun _ h ↦ h⟩
  product A B hA hB := hA.exists_product hB
  algebra_comp _ hB _ C D hC hD := by
    obtain ⟨T, ⟨γ⟩⟩ := CentralAlgebraComposition.exists_composition C D
    exact ⟨⟨T, ⟨γ⟩, γ.isMultifusion hB hC hD⟩, fun _ ⟨γ⟩ ↦ γ.isMultifusion hB hC hD⟩
  algebra_product _ _ _ _ πA πB C D hC hD := hC.exists_product πA πB hD
  bimodule_comp _ _ _ _ _ _ hD _ M N hM hN :=
    ⟨CenteredBimodule.exists_isComposite_isFiniteSemisimple hD hM hN,
      fun _ hP ↦ .of_isComposite hD hM hN hP⟩
  bimodule_hcomp _ hA _ _ _ _ _ _ _ γ γ' _ _ _ _ M N hM hN :=
    CenteredBimodule.exists_isFiniteSemisimple_horizontalComposition γ γ' hA hM hN
  bimodule_product _ _ _ _ _ _ _ _ _ _ _ _ π π₁ _ _ _ _ M N hM hN := by
    obtain ⟨P, box, h⟩ :=
      M.toPresentableLinearCategory.exists_deligneKellyProduct N.toPresentableLinearCategory
    obtain ⟨Z, -, ⟨b⟩⟩ := h.exists_centeredBimoduleProduct π π₁ M N
    exact ⟨⟨Z, ⟨b⟩, .of_product b hM hN⟩, fun _ ⟨b⟩ ↦ .of_product b hM hN⟩
  functor_comp _ _ _ _ _ _ _ _ _ _ _ _ F G hF hG := F.exists_comp_isCompactPreserving G hF hG
  functor_vcomp _ _ _ _ _ _ hD _ _ _ _ _ _ _ T T' hT hTl hTr hT' hTl' hTr' hM hN hM' hN' F G hF
      hG :=
    ⟨exists_isVerticallyInduced_isCompactPreserving hD hT hTl hTr hT' hTl' hTr' hM hN hM' hN'
      hF hG, fun _ h ↦ h.isCompactPreserving hD hT hTl hTr hT' hM hN hM' hN' hF hG⟩
  functor_hcomp _ hA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' hM hN hM' hN' F G hF hG :=
    ⟨exists_isHorizontallyInduced_isCompactPreserving hA hM hN hM' hN' hF hG,
      fun _ hH ↦ hH.isCompactPreserving hA hM hN hM' hN' hF hG⟩
  functor_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b b' hM hN hM' hN' F G hF hG :=
    ⟨exists_isProductFunctor_isCompactPreserving b b' hM hN hM' hN' hF hG,
      fun _ hH ↦ hH.isCompactPreserving hM hN hM' hN' hF hG⟩

end Canon
