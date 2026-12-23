/-
Associativity modifications with the whiskerings of the opposite tensor.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.HigherFusion.FusionTwo.ModuleAssociator
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic

/-!
# Tidied associativity modifications

The opposite tensor of module endofunctors whiskers with identities. An associativity modification
without them is completed to one with them, and read at an object.

* `FarTopology.Fusion.componentIso`: the component of an isomorphism of module transformations.
* `FarTopology.Fusion.assocTidyIso`: the completed modification.
* `FarTopology.Fusion.componentIso_assocTidyIso`: its components.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.ModuleTwoFunctor

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  {A : ModuleTwoCategory MC M}

/-- The component at an object of an isomorphism of module transformations. -/
abbrev componentIso {N : Type*} [Bicategory N] {A' : ModuleTwoCategory MC N}
    {F G : ModuleTwoFunctor A A'} {φ ψ : F ⟶ G} (Γ : φ ≅ ψ) (m : M) :
    φ.trans.app m ≅ ψ.trans.app m :=
  ⟨Γ.hom.1.as.app m, Γ.inv.1.as.app m, congrArg (fun z => z.1.as.app m) Γ.hom_inv_id,
    congrArg (fun z => z.1.as.app m) Γ.inv_hom_id⟩

variable {Fx Fy Fz Fp Fq G : ModuleTwoFunctor A A} (p : Fy.comp Fx ⟶ Fp) (r : Fz.comp Fy ⟶ Fq)
  {t : Fz.comp Fp ⟶ G} (s : Fq.comp Fx ⟶ G)

/-- An associativity modification with the whiskerings of the opposite tensor. -/
def assocTidyIso
    (Γ : preTransformation Fz p ≫ t ≅
      (assocTransformationInv Fz Fy Fx : Fz.comp (Fy.comp Fx) ⟶ _) ≫
        postTransformation r Fx ≫ s) :
    (postTransformation (𝟙 Fz) (Fy.comp Fx) ≫ preTransformation Fz p) ≫ t ≅
      (assocTransformationInv Fz Fy Fx : Fz.comp (Fy.comp Fx) ⟶ _) ≫
        (postTransformation r Fx ≫ preTransformation Fq (𝟙 Fx)) ≫ s :=
  whiskerRightIso (whiskerRightIso (postWhiskerIdIso Fz _) _ ≪≫ λ_ _) t ≪≫ Γ ≪≫
    (readComp (Iso.refl _)
      (readComp (whiskerLeftIso _ (preWhiskerIdIso Fq Fx) ≪≫ ρ_ _) (Iso.refl _))).symm

/-- The tidied modification at an object. -/
theorem componentIso_assocTidyIso
    (Γ : preTransformation Fz p ≫ t ≅
      (assocTransformationInv Fz Fy Fx : Fz.comp (Fy.comp Fx) ⟶ _) ≫
        postTransformation r Fx ≫ s) (m : M) :
    componentIso (assocTidyIso p r s Γ) m =
      whiskerRightIso (whiskerRightIso ((Fy.comp Fx).toPseudofunctor.mapId (Fz.obj m)) _ ≪≫
          λ_ (p.trans.app (Fz.obj m))) _ ≪≫ componentIso Γ m ≪≫
        (readComp (Iso.refl _)
          (readComp (ρ_ (Fx.map (r.trans.app m))) (Iso.refl (s.trans.app m)))).symm := by
  have hρ {o o' : M} (z : o ⟶ o') : whiskerLeftIso z (Iso.refl (𝟙 o')) ≪≫ ρ_ z = ρ_ z := by
    ext
    simp
  have h : componentIso (assocTidyIso p r s Γ) m =
      whiskerRightIso (whiskerRightIso ((Fy.comp Fx).toPseudofunctor.mapId (Fz.obj m)) _ ≪≫
          λ_ (p.trans.app (Fz.obj m))) _ ≪≫ componentIso Γ m ≪≫
        (readComp (Iso.refl _) (readComp (whiskerLeftIso _ (Iso.refl _) ≪≫
          ρ_ (Fx.map (r.trans.app m))) (Iso.refl (s.trans.app m)))).symm :=
    Iso.ext rfl
  erw [hρ] at h
  exact h

end FarTopology.Fusion

end
