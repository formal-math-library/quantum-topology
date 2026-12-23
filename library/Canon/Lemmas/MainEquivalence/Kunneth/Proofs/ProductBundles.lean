import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductStack
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionPairing
import Canon.Lemmas.MainEquivalence.Groups.ProductRoots
import Canon.Lemmas.MainEquivalence.Isogeny.DeterminantLines
import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.MainEquivalence.Lines.Transformations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.Tori.GroupPairs

/-!
# Bundles for a product of two groups

A bundle for a product of affine groups is a pair of bundles.  The Lie algebra of the product is the
sum of those of the factors, so the determinant line on its bundles is the exterior product of the
two determinant lines.

## Main definitions and results

* `SatakeTheory.IsPointEquivalence.exists_inverse`: inverses of equivalences of prestacks.
* `SatakeTheory.MainEquivalence.bundlePair`: the two bundles of a bundle for a product.
* `SatakeTheory.MainEquivalence.isPointEquivalence_bundlePair`: it is an equivalence.
* `SatakeTheory.MainEquivalence.exists_bundleProduct`: the inverse, with the determinant lines.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
  LanglandsSpectral LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack
  _root_.MainEquivalence.LeviTwist
open scoped TensorProduct
open _root_.MainEquivalence (leftFactor rightFactor eq_of_map_include_eq
  map_includeLeft_map_leftFactor map_includeLeft_map_rightFactor map_includeRight_map_leftFactor
  map_includeRight_map_rightFactor)

namespace SatakeTheory

namespace IsPointEquivalence

variable {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
  {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}

/-- An equivalence has an inverse. -/
theorem exists_inverse (hF : IsPointEquivalence F) :
    ∃ G : Q.toBasedCategory ⥤ᵇ P.toBasedCategory, IsPointEquivalence G ∧
      Nonempty (F.comp G ⟶ BasedFunctor.id _) ∧ Nonempty (G.comp F ⟶ BasedFunctor.id _) := by
  have hid (R : ClassicalPrestack k) : IsPointEquivalence (BasedFunctor.id R.toBasedCategory) :=
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩
  obtain ⟨G, hG, ⟨β⟩⟩ := hF.exists_extension (hid P)
  obtain ⟨F', -, ⟨γ⟩⟩ := hG.exists_extension (hid Q)
  let α : F ⟶ F' := CoarseFunctor.invTransformation (BasedCategory.whiskerLeft F γ) ≫
    BasedCategory.whiskerRight β F'
  exact ⟨G, hG, ⟨β⟩, ⟨BasedCategory.whiskerLeft G α ≫ γ⟩⟩

end IsPointEquivalence

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]

variable (H₁ H₂) in
/-- The two bundles of a bundle for a product of groups. -/
abbrev bundlePair (X : Over (Spec (CommRingCat.of k))) :
    (bunStack X (hopfGroup k (H₁ ⊗[k] H₂))).toBasedCategory ⥤ᵇ
      ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory :=
  prodLift (bunStackMap X (isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂)))
    (bunStackMap X (isogenyHom (FDComod.includeRightBialgHom k H₁ H₂)))

/-- **Bundles for a product of groups are pairs of bundles.** -/
theorem isPointEquivalence_bundlePair (X : Over (Spec (CommRingCat.of k))) :
    IsPointEquivalence (bundlePair H₁ H₂ X) := by
  have := Tori.isIso_lift_algHomEquivSpec
    (LanglandsTheory.bijective_pointsPair_tensor (k := k) (H := H₁) H₂)
  have := bunStackPair_full X (isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂))
    (isogenyHom (FDComod.includeRightBialgHom k H₁ H₂))
  have := bunStackPair_faithful X (isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂))
    (isogenyHom (FDComod.includeRightBialgHom k H₁ H₂))
  exact IsPointEquivalence.of_full_faithful (reachesPoints_bunStackPair X _ _)

variable [Algebra.FiniteType k (H₁ ⊗[k] H₂)]

variable (k H₁ H₂) in
/-- The adjoint representation of a product of groups is the sum of those of the factors. -/
theorem nonempty_adjointComodule_tensor_iso :
    Nonempty (adjointComodule k (H₁ ⊗[k] H₂) ≅ FDComod.prod
      ((adjointComodule k H₁).restrict (FDComod.includeLeftBialgHom k H₁ H₂).toCoalgHom)
      ((adjointComodule k H₂).restrict (FDComod.includeRightBialgHom k H₁ H₂).toCoalgHom)) := by
  let d₁ := LanglandsSpectral.adjointRestrict (FDComod.includeLeftBialgHom k H₁ H₂)
  let d₂ := LanglandsSpectral.adjointRestrict (FDComod.includeRightBialgHom k H₁ H₂)
  let f := d₁ ≫ FDComod.prodInl _ _ + d₂ ≫ FDComod.prodInr _ _
  have hf (ξ : PointDerivation k (H₁ ⊗[k] H₂)) : FDComod.Hom.toLinearMap f ξ =
      (PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂) ξ,
        PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂) ξ) :=
    Prod.ext (add_zero _) (zero_add _)
  have hs (ξ : PointDerivation k H₁) (η : PointDerivation k H₂) :
      ∃ ζ, PointDerivation.map (FDComod.includeLeftBialgHom k H₁ H₂) ζ = ξ ∧
        PointDerivation.map (FDComod.includeRightBialgHom k H₁ H₂) ζ = η :=
    ⟨PointDerivation.map (leftFactor k H₁ H₂) ξ + PointDerivation.map (rightFactor k H₁ H₂) η, by
      rw [map_add, map_includeLeft_map_leftFactor, map_includeLeft_map_rightFactor, add_zero], by
      rw [map_add, map_includeRight_map_leftFactor, map_includeRight_map_rightFactor, zero_add]⟩
  have := (FDComod.isIso_iff_bijective_toLinearMap f).2 ⟨fun ξ η h => by
    have h' := ((hf ξ).symm.trans h).trans (hf η)
    exact eq_of_map_include_eq (congrArg Prod.fst h') (congrArg Prod.snd h'), fun ⟨ξ, η⟩ =>
      (hs ξ η).imp fun ζ h => (hf ζ).trans (Prod.ext h.1 h.2)⟩
  exact ⟨asIso f⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The determinant line of a product of groups** is the exterior product of those of the
factors. -/
theorem nonempty_iso_pullback_bundlePair {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
    (hL₁ : IsDetLine L₁) {L₂ : StackLine (bunStack X (hopfGroup k H₂))} (hL₂ : IsDetLine L₂)
    {L : StackLine (bunStack X (hopfGroup k (H₁ ⊗[k] H₂)))} (hL : IsDetLine L) :
    Nonempty (StackLine.Iso L
      (((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _))).pullback
        (bundlePair H₁ H₂ X))) := by
  have d := Bun.isLineBundle_detAdjoint (H₁ ⊗[k] H₂) X
  have d₁ := Bun.isLineBundle_detAdjoint H₁ X
  have d₂ := Bun.isLineBundle_detAdjoint H₂ X
  obtain ⟨i⟩ := nonempty_iso_sectionsLine hL d
  obtain ⟨i₁⟩ := nonempty_iso_sectionsLine hL₁ d₁
  obtain ⟨i₂⟩ := nonempty_iso_sectionsLine hL₂ d₂
  obtain ⟨a₁⟩ := nonempty_pullbackAlong_detAdjoint (X := X) (FDComod.includeLeftBialgHom k H₁ H₂)
  obtain ⟨a₂⟩ := nonempty_pullbackAlong_detAdjoint (X := X) (FDComod.includeRightBialgHom k H₁ H₂)
  have hX : (Scheme.Modules.structureModule X.left).IsVectorBundle :=
    Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := X.left) ⊤⟩
  obtain ⟨e⟩ := nonempty_adjointComodule_tensor_iso k H₁ H₂
  obtain ⟨b⟩ := FurtherNotions.nonempty_normalisedDet_iso_of_iso (C := X) hX e
  obtain ⟨c⟩ := FurtherNotions.nonempty_normalisedDet_iso_tensor (C := X) hX _ (FDComod.shortExact_prod
    ((adjointComodule k H₁).restrict (FDComod.includeLeftBialgHom k H₁ H₂).toCoalgHom)
    ((adjointComodule k H₂).restrict (FDComod.includeRightBialgHom k H₁ H₂).toCoalgHom))
  let p₁ := isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂)
  let p₂ := isogenyHom (FDComod.includeRightBialgHom k H₁ H₂)
  let F := bundlePair H₁ H₂ X
  let M₁ := L₁.pullback (prodFst (bunStack X (hopfGroup k H₁)) (bunStack X (hopfGroup k H₂)))
  let M₂ := L₂.pullback (prodSnd (bunStack X (hopfGroup k H₁)) (bunStack X (hopfGroup k H₂)))
  let t₁ : StackLine.Iso (L₁.pullback (bunStackMap X p₁)) (M₁.pullback F) :=
    (L₁.pullbackCompIso F (prodFst _ _)).symm
  let t₂ : StackLine.Iso (L₂.pullback (bunStackMap X p₂)) (M₂.pullback F) :=
    (L₂.pullbackCompIso F (prodSnd _ _)).symm
  let t := (t₁.tensor t₂).trans (StackLine.pullbackTensorIso F M₁ M₂)
  exact ⟨i.trans ((sectionsIso _ _ (b ≪≫ c ≪≫ StackModule.tensorIsoOfIso a₁.symm a₂.symm)).trans
    ((sectionsTensorIso _ _).symm.trans ((((sectionsPullbackIso _ d₁).symm.trans
      (i₁.symm.pullback _)).tensor ((sectionsPullbackIso _ d₂).symm.trans
        (i₂.symm.pullback _))).trans t)))⟩

/-- **A pair of bundles as a bundle for the product of the groups**, with its determinant. -/
theorem exists_bundleProduct {L₁ : StackLine (bunStack X (hopfGroup k H₁))} (hL₁ : IsDetLine L₁)
    {L₂ : StackLine (bunStack X (hopfGroup k H₂))} (hL₂ : IsDetLine L₂)
    {L : StackLine (bunStack X (hopfGroup k (H₁ ⊗[k] H₂)))} (hL : IsDetLine L) :
    ∃ F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
        (bunStack X (hopfGroup k (H₁ ⊗[k] H₂))).toBasedCategory,
      IsPointEquivalence F ∧ Nonempty (BasedFunctor.id _ ⟶ (bundlePair H₁ H₂ X).comp F) ∧
      Nonempty (F.comp (bundlePair H₁ H₂ X) ⟶ BasedFunctor.id _) ∧
      Nonempty (StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
        (L.pullback F)) := by
  obtain ⟨F, hF, ⟨α⟩, ⟨β⟩⟩ := (isPointEquivalence_bundlePair (H₁ := H₁) (H₂ := H₂) X).exists_inverse
  obtain ⟨i⟩ := nonempty_iso_pullback_bundlePair hL₁ hL₂ hL
  let N := (L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _))
  exact ⟨F, hF, ⟨CoarseFunctor.invTransformation α⟩, ⟨β⟩,
    ⟨((i.pullback F).trans ((N.pullbackCompIso F (bundlePair H₁ H₂ X)).trans
      ((N.pullbackTransform β).trans N.pullbackIdIso))).symm⟩⟩

end MainEquivalence

end SatakeTheory

end
