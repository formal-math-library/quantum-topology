import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSections
import Canon.Lemmas.MainEquivalence.Crystals.ExteriorModules
import Canon.Lemmas.MainEquivalence.Crystals.ProductHomology
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.ExternalDModule
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.ProductOperators

/-!
# Sections of external products of D-modules

The sections of an external product of D-modules over a product of affine opens are the tensor
product of the sections of the factors, with the operators of the factors, naturally in both. So
this holds for the cohomology of the external product of a complex with a D-module.

## Main results

* `SatakeTheory.isExteriorProduct_openSections`: D-modules.
* `SatakeTheory.isExteriorProduct_homology`: a complex and a D-module.
-/

noncomputable section

universe w w' w'' u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry ClassicalLanglands
  DerivedGeometry.SmoothCrystals LanglandsSatake TensorProduct ModuleCat
open DerivedCategory (singleFunctor homologyFunctor)

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

section

variable {X Y Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
  (H : IsPullback p.left q.left X.hom Y.hom) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} {U : X.left.Opens} {V : Y.left.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen V)

include H hU hV in
/-- **Pairings and operators** that act on products of functions by operators of the factors. -/
theorem operatorSMul_pairing_of_mul [CharZero k] [Smooth X.hom] [Smooth Y.hom]
    (ψ : DModulePairing p q M N E) {P : differentialOperatorsOn X U}
    {Q : differentialOperatorsOn Y V} {L : differentialOperatorsOn Z (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)}
    (h : ∀ a b, L.1 ⟨_, le_rfl⟩ (pullbackSections p inf_le_left a *
        pullbackSections q inf_le_right b) =
      pullbackSections p inf_le_left (P.1 ⟨U, le_rfl⟩ a) *
        pullbackSections q inf_le_right (Q.1 ⟨V, le_rfl⟩ b))
    (m : DSections M U) (n : DSections N V) :
    operatorSMul E L (ψ.app U V m n) = ψ.app U V (operatorSMul M P m) (operatorSMul N Q n) := by
  have h1 : L = extendOperator H.flip inf_le_left P * extendOperator H inf_le_right Q := by
    refine operators_eq_of_eq_on_products H hU hV fun a b => (h a b).trans ?_
    have hP := isFactorOperator_extendOperator H.flip
      (inf_le_left : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _) P
    have hQ := isFactorOperator_extendOperator H
      (inf_le_right : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _) Q
    generalize extendOperator H.flip (inf_le_left : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _) P = P' at hP ⊢
    generalize extendOperator H (inf_le_right : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _) Q = Q' at hQ ⊢
    change _ = P'.1 ⟨_, le_rfl⟩ (Q'.1 ⟨_, le_rfl⟩ _)
    rw [hQ.apply_mul le_rfl inf_le_left, hQ.apply_pullback le_rfl le_rfl inf_le_right,
      mul_comm (pullbackSections p _ a), hP.apply_mul le_rfl inf_le_right,
      hP.apply_pullback le_rfl le_rfl inf_le_left, mul_comm]
  rw [h1]
  exact (operatorSMul_mul E _ _ _).trans ((congrArg (operatorSMul E _)
    (operatorSMul_pairing_right H ψ Q m n)).trans (operatorSMul_pairing_left H ψ P m _))

end

variable {X Y : Over (Spec (CommRingCat.of k))} {U : X.left.Opens} {V : Y.left.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen V)

/-- The operator with given values on the functions of an affine open. -/
theorem openOperatorsEquiv_symm_apply (P : differentialOperators k Γ(X.left, U))
    (a : Γ(X.left, U)) : ((openOperatorsEquiv hU).symm P).1 ⟨U, le_rfl⟩ a =
      (P : Module.End k Γ(X.left, U)) a :=
  congrArg (fun Q : differentialOperators k Γ(X.left, U) => (Q : Module.End k Γ(X.left, U)) a)
    ((openOperatorsEquiv hU).apply_symm_apply P)

attribute [local instance] sectionsScalars in
/-- The sections of a D-module over an affine open as a vector space, in two ways. -/
def openSectionsEquiv (M : DModule X) : (openSections hU).obj M ≃ₗ[k] DSections M.obj U :=
  AddEquiv.toLinearEquiv (AddEquiv.refl (M.obj.val.obj (op U))) fun r x =>
    congrArg (fun P => operatorSMul M.obj P (show DSections M.obj U from x))
      ((openOperatorsEquiv hU).symm.commutes r)

/-- **Sections of a product of D-modules given by a pairing**, over products of affine opens. -/
theorem isExteriorProduct_of_pairing [CharZero k] [Smooth X.hom] [Smooth Y.hom]
    {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
    (H : IsPullback p.left q.left X.hom Y.hom)
    {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (h : ∀ M N, isQuasicoherentDModule X M → isQuasicoherentDModule Y N →
      isQuasicoherentDModule Z ((F.obj M).obj N))
    (ψ : ∀ M N, DModulePairing p q M N ((F.obj M).obj N))
    (hψ : ∀ {M M' N N'} (a : M ⟶ M') (b : N ⟶ N') (m : DSections M U) (n : DSections N V),
      ((F.map a).app N ≫ (F.obj M').map b).val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))
          ((ψ M N).app U V m n) =
        (ψ M' N').app U V (a.val.app (op U) m) (b.val.app (op V) n))
    (he : ∀ {M N}, isQuasicoherentDModule X M → isQuasicoherentDModule Y N →
      ∃ e : DSections M U ⊗[k] DSections N V ≃+
          DSections ((F.obj M).obj N) (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V),
        ∀ m n, e (m ⊗ₜ n) = (ψ M N).app U V m n)
    (hW : IsAffineOpen (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) :
    IsExteriorProduct (pullbackSections p inf_le_left) (pullbackSections q inf_le_right)
      (openSections hU) (openSections hV) (Functor.uncurry.obj (restrictBifunctor
        (isQuasicoherentDModule X) (isQuasicoherentDModule Y) h) ⋙ openSections hW) := by
  choose e he using fun M : DModule X × DModule Y => he M.1.property M.2.property
  refine ⟨fun M => (TensorProduct.congr (openSectionsEquiv hU M.1)
    (openSectionsEquiv hV M.2)).toAddEquiv.trans (e M), fun M N f x y => ?_,
      fun M P Q L h x y => ?_⟩
  · exact (congrArg _ (he M _ _)).trans ((hψ f.1.hom f.2.hom (openSectionsEquiv hU M.1 x)
      (openSectionsEquiv hV M.2 y)).trans (he N _ _).symm)
  · refine (congrArg (operatorSMul _ _) (he M _ _)).trans
      ((operatorSMul_pairing_of_mul H hU hV (ψ M.1.obj M.2.obj)
        (P := (openOperatorsEquiv hU).symm P) (Q := (openOperatorsEquiv hV).symm Q)
        (L := (openOperatorsEquiv hW).symm L)
        (fun a b => ?_) _ _).trans (he M _ _).symm)
    exact (openOperatorsEquiv_symm_apply hW L _).trans ((h a b).trans (congrArg₂ (fun a b =>
      pullbackSections p inf_le_left a * pullbackSections q inf_le_right b)
      (openOperatorsEquiv_symm_apply hU P a) (openOperatorsEquiv_symm_apply hV Q b)).symm)

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]
  (hW : IsAffineOpen ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))

/-- **Sections of external products of D-modules** over products of affine opens. -/
theorem isExteriorProduct_openSections :
    IsExteriorProduct (pullbackSections (prod.fst : X ⨯ Y ⟶ X) inf_le_left)
      (pullbackSections (prod.snd : X ⨯ Y ⟶ Y) inf_le_right) (openSections hU) (openSections hV)
      (Functor.uncurry.obj (externalDModuleFunctor X Y) ⋙ openSections hW) := by
  have hE : externalDModuleFunctor X Y = restrictBifunctor (F := externalProduct X Y) _ _ _ := rfl
  rw [hE]
  exact isExteriorProduct_of_pairing (F := externalProduct X Y) hU hV (isPullback_prod_left X Y) _
    (externalPairing X Y) (fun a b => externalProduct_map_externalPairing a b U V)
      (fun hM hN => exists_addEquiv_externalPairing X Y hM hN hU hV) hW

variable [HasDerivedCategory.{w} (DModule X)] [HasDerivedCategory.{w'} (DModule Y)]
  [HasDerivedCategory.{w''} (DModule (X ⨯ Y))]

/-- External products with a D-module are additive. -/
instance additive_externalDModuleFunctor_flip (N : DModule Y) :
    ((externalDModuleFunctor X Y).flip.obj N).Additive := by
  have h : externalDModuleFunctor X Y = restrictBifunctor (F := externalProduct X Y) _ _ _ := rfl
  rw [h]
  exact additive_restrictBifunctor_flip (F := externalProduct X Y) _ N

/-- External products with a D-module are left exact. -/
instance preservesFiniteLimits_externalDModuleFunctor_flip (N : DModule Y) :
    PreservesFiniteLimits ((externalDModuleFunctor X Y).flip.obj N) := by
  have h : externalDModuleFunctor X Y = restrictBifunctor (F := externalProduct X Y) _ _ _ := rfl
  rw [h]
  exact preservesFiniteLimits_restrictBifunctor_flip (F := externalProduct X Y) _ N

/-- External products with a D-module are right exact. -/
instance preservesFiniteColimits_externalDModuleFunctor_flip (N : DModule Y) :
    PreservesFiniteColimits ((externalDModuleFunctor X Y).flip.obj N) := by
  have h : externalDModuleFunctor X Y = restrictBifunctor (F := externalProduct X Y) _ _ _ := rfl
  rw [h]
  exact preservesFiniteColimits_restrictBifunctor_flip (F := externalProduct X Y) _ N

/-- The cohomology of the external product of a complex with a D-module. -/
def derivedExternalHomologyIso (n : ℤ) : (𝟭 _).prod (singleFunctor _ 0) ⋙
      derivedExternalDModule X Y ⋙ homologyFunctor _ n ≅
    (homologyFunctor _ n).prod (𝟭 _) ⋙ Functor.uncurry.obj (externalDModuleFunctor X Y) :=
  derivedPairsHomologyIso (externalDModuleFunctor X Y) _ n

/-- **The cohomology of the external product of a complex with a D-module**, over products of
affine opens. -/
theorem isExteriorProduct_homology (n : ℤ) :
    IsExteriorProduct (pullbackSections (prod.fst : X ⨯ Y ⟶ X) inf_le_left)
      (pullbackSections (prod.snd : X ⨯ Y ⟶ Y) inf_le_right)
      (homologyFunctor _ n ⋙ openSections hU) (openSections hV)
      ((𝟭 _).prod (singleFunctor _ 0) ⋙ (derivedExternalDModule X Y ⋙ homologyFunctor _ n) ⋙
        openSections hW) := by
  have h := (isExteriorProduct_openSections hU hV hW).comp (homologyFunctor _ n) (𝟭 _)
  exact h.of_iso (Iso.refl _) (Iso.refl _) ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedExternalHomologyIso n).symm (openSections hW))

end SatakeTheory

end
