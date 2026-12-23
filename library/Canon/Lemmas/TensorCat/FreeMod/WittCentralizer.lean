/-
Witt equivalence from the centralizer of a condensable algebra in the centre of its modules.
-/
import Canon.Lemmas.DeligneProduct.LinearLift
import Canon.Lemmas.DeligneProduct.LinearProductMap
import Canon.Lemmas.DrinfeldCenter.FactorizationPremodular
import Canon.Lemmas.TensorCat.BraidedEnvelope
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FreeMod.CentralFactorization
import Canon.TensorCat.Witt

/-!
# The reverse of the centralizer of a condensable algebra is Witt equivalent to the category

Let `C` be a braided fusion category over `ℂ` with trivial Müger centre and a ribbon structure
of positive dimensions, and let `A` be a condensable algebra of `C` on which the twist is the
identity. Write `R` for the fusion category of `A`-modules (`TensorCat.ProjMod A`) and `N` for
the full subcategory of the Drinfeld centre `Z(R)` on the objects that centralize the image of
the central functor `C ⥤ Z(R)`. Two factorizations are available:

* `Z(R)` is the Deligne product of `C` and `N`
  (`TensorCat.ProjMod.isDeligneProduct_central_prod_centralizer`);
* `Z(N)` is the Deligne product of `N` with the reversed braiding and `N`
  (`TensorCat.DrinfeldCenter.isDeligneProduct_revTensor`).

Hence the reverse `Nʳᵉᵛ` of `N` and `C` are Witt equivalent: `Nʳᵉᵛ ⊠ Z(R)` and `C ⊠ Z(N)` are
both completions under finite direct sums of the linear product of `Nʳᵉᵛ`, `C` and `N`, so
they are braided equivalent.

* `TensorCat.ProjMod.isWittEquivalent_of_isBraidedEquivalent_revCentralizer`: the statement,
  for a category `E` braided equivalent to `Nʳᵉᵛ` and a category `P` braided equivalent
  to `C`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u₁ u₂

namespace TensorCat

namespace ProjMod

attribute [local instance] matCompletionLinear

open DeligneProduct

/-- **The reverse of the centralizer is Witt equivalent to the category.**  Let `θ` be a ribbon
structure of positive dimensions on a braided fusion category `C` over `ℂ` with trivial Müger
centre, and `A` a condensable algebra of `C` with `θ_A = 𝟙`.  Let `E` be braided equivalent to
the reverse of the full subcategory `N` of the Drinfeld centre of the category `R` of
`A`-modules on the objects that centralize the image of `C`, and let `P` be braided equivalent
to `C`.  Then `E` and `P` are Witt equivalent: the constructed products `E ⊠ Z(R)` and
`P ⊠ Z(N)` are braided equivalent, because `Z(R)` is a Deligne product of `C` and `N` and
`Z(N)` one of the reverse of `N` and `N`, so that both are completions under finite direct
sums of the linear product of the reverse of `N`, `C` and `N`.  The duals of `C` in the
hypotheses are arbitrary. -/
theorem isWittEquivalent_of_isBraidedEquivalent_revCentralizer
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A]
    [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C} [RightRigidCategory C]
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable ℂ A) (hA' : θ.hom.app A = 𝟙 A)
    {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
    [BraidedCategory E]
    (hE : IsBraidedEquivalent ℂ E
      (RevBraided (centralizer (central A).essImage).FullSubcategory))
    {P : Type u₂} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P]
    (hP : IsBraidedEquivalent ℂ C P) : IsWittEquivalent ℂ E P := by
  have hFC : IsFusion ℂ C := hθ.1.1
  have hFR : IsFusion ℂ (ProjMod A) := isFusion ℂ hA
  obtain ⟨hFN, hMN, rN, θ', hθ', -⟩ := exists_isPositiveTwist_centralizer_central hθ hM hA hA'
  obtain ⟨hTF, hbF⟩ := isDeligneProduct_central_prod_centralizer hθ hM hA hA'
  have hFE : IsFusion ℂ E := hE.isTensorEquivalent.isFusion_iff.2 inferInstance
  have hFP : IsFusion ℂ P := hP.isTensorEquivalent.isFusion_iff.1 hFC
  have hMPE := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have hMLE := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  have hMPP := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
  have hMLP := IsMultitensor.monoidalLinear (k := ℂ) (C := P)
  have hMPR := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := ProjMod A)
  have hMLR := IsMultitensor.monoidalLinear (k := ℂ) (C := ProjMod A)
  have hMPN := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    (C := (centralizer (central A).essImage).FullSubcategory)
  have hMLN := IsMultitensor.monoidalLinear (k := ℂ)
    (C := (centralizer (central A).essImage).FullSubcategory)
  have hTZ := DrinfeldCenter.isDeligneProduct_revTensor hθ'.1 hMN
  have hbZ := DrinfeldCenter.isProdBraided_revTensor
    (centralizer (central A).essImage).FullSubcategory
  obtain ⟨F, hFB, hFT, hFEq⟩ := hE.symm
  obtain ⟨G, hGB, hGT, hGEq⟩ := hP
  have := hFT.additive
  have := hFT.linear
  have := hGT.additive
  have := hGT.linear
  have hT₁ := isDeligneProduct_box ℂ E (DrinfeldCenter (ProjMod A))
  have hb₁ := isProdBraided_box ℂ E (DrinfeldCenter (ProjMod A))
  have hT₂ := isDeligneProduct_box ℂ P
    (DrinfeldCenter (centralizer (central A).essImage).FullSubcategory)
  have hb₂ := isProdBraided_box ℂ P
    (DrinfeldCenter (centralizer (central A).essImage).FullSubcategory)
  have hML₁ : MonoidalLinear ℂ (DeligneProduct ℂ E (DrinfeldCenter (ProjMod A))) :=
    hT₁.monoidalLinear
  have hML₂ : MonoidalLinear ℂ (DeligneProduct ℂ P
      (DrinfeldCenter (centralizer (central A).essImage).FullSubcategory)) :=
    hT₂.monoidalLinear
  refine ⟨hFE, hFP,
    DeligneProduct ℂ E (DrinfeldCenter (ProjMod A)), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hML₁, inferInstance,
    DeligneProduct ℂ P (DrinfeldCenter (centralizer (central A).essImage).FullSubcategory),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hML₂,
    inferInstance, ?_, ?_, ?_⟩
  · exact ⟨ProjMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hFR, inferInstance, inferInstance, DrinfeldCenter.isInherited ℂ _,
      box ℂ E (DrinfeldCenter (ProjMod A)), inferInstance, hT₁, hb₁⟩
  · exact ⟨(centralizer (central A).essImage).FullSubcategory, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, hFN, inferInstance,
      inferInstance, DrinfeldCenter.isInherited ℂ _,
      box ℂ P (DrinfeldCenter (centralizer (central A).essImage).FullSubcategory),
      inferInstance, hT₂, hb₂⟩
  · let _ := hTF.linearLiftBraided hbF
    let _ := hTZ.linearLiftBraided hbZ
    have := Mat_.embedding_linear (C := LinearProduct ℂ E (DrinfeldCenter (ProjMod A))) ℂ
    have := Mat_.embedding_linear (C := LinearProduct ℂ P
      (DrinfeldCenter (centralizer (central A).essImage).FullSubcategory)) ℂ
    let _ := Mat_.embeddingBraided (C := LinearProduct ℂ E (DrinfeldCenter (ProjMod A)))
    let _ := Mat_.embeddingBraided (C := LinearProduct ℂ P
      (DrinfeldCenter (centralizer (central A).essImage).FullSubcategory))
    refine isBraidedEquivalent_of_fullyFaithful_of_biproduct ℂ
      (LinearProduct.map ℂ F hTF.linearLift ⋙ Mat_.embedding _)
      (LinearProduct.shuffle ℂ _ _ _ ⋙ LinearProduct.map ℂ G hTZ.linearLift ⋙ Mat_.embedding _)
      (fun Z => LinearProduct.exists_bicone_map_comp_embedding F hTF.linearLift
        hTF.exists_bicone_linearLift Z) fun Z => ?_
    obtain ⟨n, a, b, hb, hZ⟩ := LinearProduct.exists_bicone_map_comp_embedding G hTZ.linearLift
      hTZ.exists_bicone_linearLift Z
    exact ⟨n, fun j => ((a j).2.1, ((a j).1, (a j).2.2)), b, hb, hZ⟩

end ProjMod

end TensorCat
