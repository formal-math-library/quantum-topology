/-
Radford's isomorphism of a finite tensor category in its enveloping category.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Spherical
import Canon.Lemmas.TensorCat.RadfordEquivalence.DoubleDualTrace
import Canon.Lemmas.TensorCat.RadfordEquivalence.InternalEnd

/-!
# Traces of Radford's isomorphism in the enveloping category

Let `T` be a tensor category with enveloping category `P` and canonical algebra `A`, and suppose
that the distinguished invertible object of `T` is isomorphic to the unit object, so that `A` is
isomorphic to its dual. Radford's isomorphism `Vᘁᘁ ≅ ᘁᘁV` is defined by the double dual of the
isomorphism `(V ⊠ 𝟙) ⊗ A ≅ (𝟙 ⊠ V) ⊗ A`. Its trace against a morphism `ᘁV ⊠ 𝟙 ⟶ (V ⊠ 𝟙)ᘁ` is the
trace of a morphism `𝟙 ⊠ V ⟶ (𝟙 ⊠ V)ᘁᘁ`.

## Main results

* `CategoryTheory.EnvelopingCategory.radfordBoxIso`: the isomorphism `ᘁᘁV ⊠ 𝟙 ≅ (V ⊠ 𝟙)ᘁᘁ`.
* `CategoryTheory.EnvelopingCategory.trace_radfordBoxIso`: its traces.
-/

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory.EnvelopingCategory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction

open scoped RightMod

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T]

attribute [local instance] internalHomModFunctorLeftLinear

variable {E : EnvelopingCategory k T P} [RightRigidCategory P] [RigidCategory T]
  (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)
  {hE : E.IsNaturalAction} (D : E.DualDistinguishedObject hE) (u : 𝟙_ T ≅ D.obj)

/-- The isomorphism `A ≅ (D ⊠ 𝟙) ⊗ A` of the canonical algebra `A` by an isomorphism `𝟙 ≅ D`. -/
noncomputable def internalEndUnitIso :
    (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ≅
      (E.tensor.obj D.obj).obj (𝟙_ T) ⊗ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) :=
  (λ_ _).symm ≪≫ whiskerRightIso (dualDistinguishedUnitIso D u).symm _

variable
    (e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T))
    (e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV))

/-- The equation by which Radford's isomorphism is defined, in the enveloping category. -/
theorem radfordIso_hom_whiskerRight (V : T) :
    (E.tensor.map (radfordIso φ D u e₁ e₂ V).hom).app (𝟙_ T) ▷ _ ≫
        (DualDistinguishedObject.hopfFreeSwapBaseIso φ (ᘁᘁV)).hom =
      _ ◁ (internalEndUnitIso D u).hom ≫ (E.boxDoubleDualIso e₁ V).inv ▷ _ ≫
        DualDistinguishedObject.hopfFreeSwapTilde φ D V ≫
        (E.boxDoubleDualIsoOp e₂ V).hom ▷ _ ≫ _ ◁ (internalEndUnitIso D u).inv := by
  have h := congrArg Mod.Hom.hom
    ((isRadfordIso_iff_eq_radfordIso φ D u e₁ e₂ _).2 rfl V)
  have h' : (E.tensor.map (radfordIso φ D u e₁ e₂ V).hom).app (𝟙_ T) ▷
        (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) =
      (whiskerLeftIso _ (dualDistinguishedUnitIso D u) ≪≫ ρ_ _).inv ▷
          (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ≫
        ((α_ _ _ _).hom ≫ (E.boxDoubleDualIso e₁ V).inv ▷ _ ≫
          DualDistinguishedObject.hopfFreeSwapTilde φ D V ≫
          (E.boxDoubleDualIsoOp e₂ V).hom ▷ _ ≫ (α_ _ _ _).inv) ≫
        (whiskerLeftIso _ (dualDistinguishedUnitIso D u) ≪≫ ρ_ _).hom ▷ _ ≫
        (DualDistinguishedObject.hopfFreeSwapBaseIso φ (ᘁᘁV)).inv := h
  have e : ∀ W : P, (whiskerLeftIso W (dualDistinguishedUnitIso D u) ≪≫ ρ_ W).inv ▷
      (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ≫ (α_ _ _ _).hom =
      W ◁ (internalEndUnitIso D u).hom := fun W => by
    simp [internalEndUnitIso]
  have e' : ∀ W : P, (α_ _ _ _).inv ≫ (whiskerLeftIso W (dualDistinguishedUnitIso D u) ≪≫
      ρ_ W).hom ▷ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) =
      W ◁ (internalEndUnitIso D u).inv := fun W => by
    simp [internalEndUnitIso]
  rw [h']
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% e, e']

/-- The isomorphism `ᘁᘁV ⊠ 𝟙 ≅ (V ⊠ 𝟙)ᘁᘁ` by the inverse of `radfordIso`. -/
noncomputable def radfordBoxIso (V : T) :
    (E.tensor.obj (ᘁᘁV)).obj (𝟙_ T) ≅ ((((E.tensor.obj V).obj (𝟙_ T))ᘁ : P)ᘁ : P) :=
  ((E.tensor.mapIso (radfordIso φ D u e₁ e₂ V)).app (𝟙_ T)).symm ≪≫
    (E.boxDoubleDualIso e₁ V).symm

omit [RigidCategory T] in
/-- The isomorphism to which the double dual of `(V ⊠ 𝟙) ⊗ A ≅ (𝟙 ⊠ V) ⊗ A` descends, followed by
the form on `(D ⊠ 𝟙) ⊗ A`. -/
theorem hopfFreeSwapTilde_comp_form (V : T) :
    DualDistinguishedObject.hopfFreeSwapTilde φ D V ≫ _ ◁ formOfDualIso D.iso ≫ (ρ_ _).hom =
      doubleDualContract ((ρ_ _).inv ≫ (E.tensor.obj V).obj (𝟙_ T) ◁
        (MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
          (DualDistinguishedObject.hopfFreeSwapBaseIso φ V).hom) D.iso.hom := by
  rw [← conjugationDescend_comp_form D.iso D.iso_hom_act]
  rfl

/-- The double dual of `V ⊠ 𝟙 ⟶ (𝟙 ⊠ V) ⊗ A`, evaluated at `(D ⊠ 𝟙) ⊗ A ≅ Aᘁ`, through Radford's
isomorphism. -/
theorem doubleDualContract_hopfFreeSwap (V : T) :
    doubleDualContract ((ρ_ _).inv ≫ (E.tensor.obj V).obj (𝟙_ T) ◁
        (MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
          (DualDistinguishedObject.hopfFreeSwapBaseIso φ V).hom) D.iso.hom =
      (radfordBoxIso φ D u e₁ e₂ V).inv ▷ _ ≫ _ ◁ (internalEndUnitIso D u).inv ≫
        (DualDistinguishedObject.hopfFreeSwapBaseIso φ (ᘁᘁV)).hom ≫
        _ ◁ ((internalEndUnitIso D u).hom ≫ formOfDualIso D.iso) ≫ (ρ_ _).hom ≫
        (E.boxDoubleDualIsoOp e₂ V).inv := by
  have h := radfordIso_hom_whiskerRight φ D u e₁ e₂ V
  have h' : (radfordBoxIso φ D u e₁ e₂ V).inv = (E.boxDoubleDualIso e₁ V).hom ≫
      (E.tensor.map (radfordIso φ D u e₁ e₂ V).hom).app (𝟙_ T) := rfl
  rw [h', comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, reassoc_of% h,
    ← hopfFreeSwapTilde_comp_form]
  simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc,
    hom_inv_whiskerRight_assoc, Category.assoc]
  rw [← whisker_exchange_assoc]
  simp

omit [RigidCategory T] in
/-- The morphism `V ⊠ 𝟙 ⟶ (𝟙 ⊠ V) ⊗ A` through the evaluation of `A`. -/
theorem hopfFreeSwap_unit_ev (V : T) :
    ((ρ_ _).inv ≫ (E.tensor.obj V).obj (𝟙_ T) ◁
        (MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
          (DualDistinguishedObject.hopfFreeSwapBaseIso φ V).hom) ⊵ₗ 𝟙_ T ≫ (αₗ _ _ _).hom ≫
        _ ⊴ₗ internalHomEv P (𝟙_ T) (𝟙_ T) =
      (leftActionUnitIso φ V).hom ≫ (rightActionUnitIso φ V).inv := by
  have h := unit_actionHomLeft_ev P ((E.tensor.obj V).obj (𝟙_ T)) (𝟙_ T)
  rw [← Category.assoc (ρ_ _).inv, comp_actionHomLeft_assoc, hopfFreeSwapBaseIso_hom_ev,
    reassoc_of% h]

omit [RigidCategory T] in
/-- The isomorphism `A ≅ (D ⊠ 𝟙) ⊗ A` is one of right modules. -/
theorem internalEndUnitIso_mul :
    (internalEndUnitIso D u).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
        (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ⊗ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ⟶ _) =
      MonObj.mul ≫ (internalEndUnitIso D u).hom := by
  have h := whisker_exchange (dualDistinguishedUnitIso D u).inv (MonObj.mul :
    (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ⊗ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T) ⟶ _)
  simp only [internalEndUnitIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
  rw [← h, leftUnitor_inv_naturality_assoc]
  simp

/-- Let `h : K ⟶ (V ⊠ 𝟙)ᘁ` be the mate of `t ⊠ 𝟙`, for `t : V ⟶ ᘁᘁV` and a dual `K` of `ᘁᘁV ⊠ 𝟙`,
times the value of the form of `A` at the unit. The trace of `ᘁᘁV ⊠ 𝟙 ≅ (V ⊠ 𝟙)ᘁᘁ` and `h` is the
trace of `𝟙 ⊠ t : 𝟙 ⊠ V ⟶ 𝟙 ⊠ ᘁᘁV ≅ (𝟙 ⊠ V)ᘁᘁ` times the same value. -/
theorem trace_radfordBoxIso (V : T) (t : V ⟶ ᘁᘁV) {K : P}
    [ExactPairing ((E.tensor.obj (ᘁᘁV)).obj (𝟙_ T)) K]
    (h : K ⟶ (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P))
    (hh : h ▷ _ ≫ ε_ _ _ = K ◁ (E.tensor.map t).app (𝟙_ T) ≫
      ε_ ((E.tensor.obj (ᘁᘁV)).obj (𝟙_ T)) K ≫
      (MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
        (internalEndUnitIso D u).hom ≫ formOfDualIso D.iso) :
    η_ ((E.tensor.obj (𝟙_ T)).obj V) (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≫
        ((E.tensor.obj (𝟙_ T)).map t ≫ (ρ_ _).inv ≫
          _ ◁ ((MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
            (internalEndUnitIso D u).hom ≫ formOfDualIso D.iso) ≫ (ρ_ _).hom ≫
          (E.boxDoubleDualIsoOp e₂ V).inv) ▷ _ ≫ ε_ _ _ =
      η_ ((E.tensor.obj (ᘁᘁV)).obj (𝟙_ T)) K ≫ (radfordBoxIso φ D u e₁ e₂ V).hom ▷ K ≫
        _ ◁ h ≫ ε_ _ _ := by
  refine trace_eq_of_doubleDualContract_eq D.iso D.iso_hom_act _
    (DualDistinguishedObject.hopfFreeSwapBaseIso φ (ᘁᘁV)).hom
    (pairingToInternalEnd P (rightActionUnitIso φ (ᘁᘁV) ≪≫ (leftActionUnitIso φ (ᘁᘁV)).symm))
    ((E.tensor.obj (𝟙_ T)).map t) ((E.tensor.map t).app (𝟙_ T)) (internalEndUnitIso D u)
    (internalEndUnitIso_mul D u) (radfordBoxIso φ D u e₁ e₂ V) (E.boxDoubleDualIsoOp e₂ V)
    (doubleDualContract_hopfFreeSwap φ D u e₁ e₂ V) ?_ ?_ h hh
  · apply coevaluation_pairingToInternalEnd
    rw [hopfFreeSwapBaseIso_hom_ev]
    rfl
  · apply pairingToInternalEnd_mul
    have h' := rightActionUnitIso_naturality φ t
    rw [hopfFreeSwap_unit_ev, Category.assoc, Iso.trans_hom, Iso.symm_hom, reassoc_of% h',
      Iso.inv_hom_id_assoc, ← Category.assoc, Iso.comp_inv_eq, leftActionUnitIso_naturality]

end CategoryTheory.EnvelopingCategory
