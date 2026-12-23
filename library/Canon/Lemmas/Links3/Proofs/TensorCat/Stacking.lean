import Canon.Lemmas.SharedLemmasB.Proofs.SuperModular
import Canon.Lemmas.Links3.Proofs.TensorCat.ModularData
import Canon.Lemmas.ModularExtension.Mext.ChargeEquivalence
import Canon.Lemmas.ModularExtension.Mext.ProductCharge
import Canon.Lemmas.ModularExtension.Mext.ProductExists
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SixteenClasses
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingAssembly
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingCongr

/-!
# Stacking of minimal modular extensions: the two definitions agree

`TensorCat.IsProductOverSVec E₁ E₂ E₃` says that the modular extension `E₃` of `B` is the category
of local modules over the algebra of the diagonal fermion in a Deligne product of `E₁` and `E₂`.
`Canon.MinimalModularExtension.IsStacking M N P` says the same of the extension `P` of `B` through a
functor from the centralizer of the diagonal fermion. For a super-modular category `B` both hold
exactly when the central charge of the third extension is the product of the other two.

## Main results

* `Published3.Links.Stacking.multiplicativeCentralCharge_eq`: the central charges agree.
* `Published3.Links.Stacking.isStacking_iff_isProductOverSVec`: the two products agree for unitary
  extensions of a super-modular category.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.Stacking

section Charge

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsFusionCategory ℂ C]

/-- A ribbon fusion category with its twist is a pre-modular category. -/
theorem isPremodular_otherTwist : IsPremodular ℂ (otherTwist C) :=
  ⟨IsFusion.of_otherFusionCategory ℂ C, isRibbon_otherTwist C⟩

/-- The multiplicative central charge of a ribbon fusion category is that of its twist. -/
theorem multiplicativeCentralCharge_eq :
    Canon.multiplicativeCentralCharge C = centralCharge (RingHom.id ℂ) (otherTwist C) := by
  have h := isPremodular_otherTwist C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  have e := otherSphericalDim_eq ℂ (isRibbon_otherTwist C) h
  rw [toOtherRibbonCategory_otherTwist] at e
  rw [Canon.multiplicativeCentralCharge, centralCharge, if_pos h, ModularData.gaussSum_eq ℂ C h, e]
  rfl

variable {C} in
/-- If all simple objects of a ribbon fusion category have positive dimensions, its twist is
positive. -/
theorem isPositiveTwist_otherTwist (h : Canon.HasPositiveDimensions C) :
    IsPositiveTwist (RingHom.id ℂ) (otherTwist C) := by
  refine (isPositiveTwist_iff_forall_simple _ _).2 ⟨isPremodular_otherTwist C, fun X hX => ?_⟩
  obtain ⟨r, hr, hd⟩ := h X hX
  refine ⟨r, hr, ?_⟩
  have e := qdim_eq_ribbonScalarDim ℂ (isRibbon_otherTwist C) X
  rw [toOtherRibbonCategory_otherTwist] at e
  rw [← e]
  exact Canon.endScalar_eq_iff.2 hd

variable {C} in
/-- The charge of a modular extension is the multiplicative central charge of an equivalent
extension with positive dimensions. -/
theorem charge_eq {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] {E : ModularExtension B} (hC : Canon.HasPositiveDimensions C) {ι : B ⥤ C}
    [ι.Braided] (h : IsEquivalentExtension E.ι ι) :
    E.charge = Canon.multiplicativeCentralCharge C := by
  obtain ⟨F, _, _, _, _, -⟩ := h
  rw [multiplicativeCentralCharge_eq]
  exact E.charge_eq_centralCharge_of_equivalence F (isPositiveTwist_otherTwist hC)

end Charge

section Product

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B]

/-- A modular extension of a super-modular category is the product of two others exactly when its
charge is the product of their charges. -/
theorem isProductOverSVec_iff_charge {θ : 𝟭 B ≅ 𝟭 B} (hB : IsSuperModular B θ)
    (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1) (E₃ : ModularExtension B) :
    IsProductOverSVec E₁ E₂ E₃ ↔ E₃.charge = E₁.charge * E₂.charge := by
  refine ⟨ModularExtension.charge_eq_mul_of_isProductOverSVec E₁ E₂ E₃, fun h => ?_⟩
  obtain ⟨E, hE⟩ := ModularExtension.exists_isProductOverSVec hB E₁ E₂
  have e := ModularExtension.charge_eq_mul_of_isProductOverSVec E₁ E₂ E hE
  obtain ⟨η, _, ha, hl, hf, hf', hη, hd⟩ := hE
  exact ⟨η, inferInstance, ha, hl, hf, hf', hη, hd.of_isEquivalentExtension
    (ModularExtension.isEquivalentExtension_of_charge_eq hB E₃ E (h.trans e.symm))⟩

end Product

section Stacking

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [Canon.RibbonCategory B]
  {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [Canon.IsFusionCategory ℂ E]

/-- An extension with positive dimensions of a super-modular category is obtained by stacking two
others exactly when its central charge is the product of their central charges. -/
theorem isStacking_iff_charge (hB : Canon.IsSuperModular B) (hE : Canon.IsSuperVectorCategory E)
    {M P : Canon.MinimalModularExtension B} {N : Canon.MinimalModularExtension E}
    (hM : letI := M.ribbon; Canon.HasPositiveDimensions M.carrier)
    (hN : letI := N.ribbon; Canon.HasPositiveDimensions N.carrier)
    (hP : letI := P.ribbon; Canon.HasPositiveDimensions P.carrier) :
    letI := M.ribbon; letI := N.ribbon; letI := P.ribbon
    M.IsStacking N P ↔ Canon.multiplicativeCentralCharge P.carrier =
      Canon.multiplicativeCentralCharge M.carrier *
        Canon.multiplicativeCentralCharge N.carrier := by
  have := hB.1
  refine ⟨fun h => h.multiplicativeCentralCharge_eq hM hN hP, fun h => ?_⟩
  obtain ⟨P', hs, hp⟩ := M.exists_isStacking hB.2.2.2 hE N hM hN
  exact hs.of_isEquivalent (P'.isEquivalent_of_charge hB.2.2.1 hB.2.2.2 P hp hP
    ((hs.multiplicativeCentralCharge_eq hM hN hp).trans h.symm))

end Stacking

section SuperVector

variable {V : Type u'} [Category.{v'} V] [Preadditive V] [MonoidalCategory V] [BraidedCategory V]

/-- A category that is braided equivalent to that of super vector spaces is one in the sense of the
proofs. -/
theorem isSuperVectorCategory_of_equivalence (J : SVec.1 ⥤ V) [J.Braided] [J.Additive]
    [J.IsEquivalence] : Canon.IsSuperVectorCategory V where
  symmetric X Y := by
    have h : mugerCenter V (J.obj (J.objPreimage X)) :=
      mugerCenter_map_of_essSurj J (SVec.mugerCenter_eq_top ▸ trivial)
    exact (mugerCenter V).prop_of_iso (J.objObjPreimageIso X) h Y trivial
  exists_fermion := by
    obtain ⟨e⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
    refine ⟨J.obj SVec.fermion, ⟨simple_obj J SVec.fermion, ⟨?_⟩,
      braiding_self_eq_neg_id_of_braided J _ SVec.braiding_fermion_fermion⟩, fun X hX => ?_⟩
    · exact Functor.Monoidal.μIso J _ _ ≪≫ J.mapIso e ≪≫ (Functor.Monoidal.εIso J).symm
    · have : Simple (J.objPreimage X) :=
        (simple_obj_iff J _).1 (Simple.of_iso (J.objObjPreimageIso X))
      exact (SVec.nonempty_iso_unit_or_fermion_of_simple (J.objPreimage X)).imp
        (fun ⟨i⟩ => ⟨(J.objObjPreimageIso X).symm ≪≫ J.mapIso i ≪≫ (Functor.Monoidal.εIso J).symm⟩)
        fun ⟨i⟩ => ⟨(J.objObjPreimageIso X).symm ≪≫ J.mapIso i⟩

end SuperVector

section Main

variable {B : Type u} [Category.{0} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [Canon.RibbonCategory B]
  {V : Type u'} [Category.{v'} V] [Abelian V] [Linear ℂ V] [MonoidalCategory V]
  [MonoidalPreadditive V] [MonoidalLinear ℂ V] [RigidCategory V] [BraidedCategory V]
  [Canon.IsFusionCategory ℂ V]

/-- **Stacking and the product over super vector spaces.** Let `M` and `P` be unitary minimal
modular extensions of a super-modular category `B` and `N` one of a category `V` of super vector
spaces, and let `E₁`, `E₃` and `E₂` be equivalent extensions in the official sense. Then `P` is
obtained by stacking `M` with `N` exactly when `E₃` is the product of `E₁` and `E₂`. -/
theorem isStacking_iff_isProductOverSVec (hB : Canon.IsSuperModular B)
    {M P : Canon.MinimalModularExtension B} {N : Canon.MinimalModularExtension V}
    (hM : M.IsUnitaryExtension) (hN : N.IsUnitaryExtension) (hP : P.IsUnitaryExtension)
    (J : SVec.1 ⥤ V) [J.Braided] [J.Additive] [J.IsEquivalence]
    {E₁ E₃ : ModularExtension B} {E₂ : ModularExtension SVec.1}
    (h₁ : IsEquivalentExtension E₁.ι M.incl) (h₂ : IsEquivalentExtension E₂.ι (J ⋙ N.incl))
    (h₃ : IsEquivalentExtension E₃.ι P.incl) :
    M.IsStacking N P ↔ IsProductOverSVec E₁ E₂ E₃ := by
  let := M.ribbon
  let := N.ribbon
  let := P.ribbon
  obtain ⟨_, _, _, hB'⟩ := SharedLemmasB.SuperModular.isSuperModular_iff.1 hB
  rw [isStacking_iff_charge hB (isSuperVectorCategory_of_equivalence J) hM.2 hN.2 hP.2,
    isProductOverSVec_iff_charge hB', charge_eq hM.2 h₁, charge_eq hN.2 h₂, charge_eq hP.2 h₃]

end Main

end Published3.Links.Stacking
