import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.AffineSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Stalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.KunnethDevissage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.KunnethFree
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.ProductChart

/-!
# The Künneth formula of the external product

On smooth quasi-compact separated schemes over a field of characteristic zero the external product
of de Rham classes of two quasi-coherent D-modules is bijective: the product of the free modules on
affine charts is free on the product, and over it the sections of `A ⊠ B` are the tensor product of
the sections of `A` and `B`.

## Main results

* `LanglandsSatake.isIso_freePairingHom_externalProduct`
* `LanglandsSatake.bijective_product_externalProduct`: the Künneth formula.
-/

noncomputable section

universe w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SheafOfModules

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule smooth_prod

variable {k : Type u} [Field k]

section Linear

variable {X : Over (Spec (CommRingCat.of k))} (U : X.left.Opens)
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

attribute [local instance] sectionsScalars in
/-- Maps out of the free module on an open are the sections over it, over the constants. -/
def freeOnLinearEquiv : (freeOn (differentialOperatorSheaf X) U ⟶ M) ≃ₗ[k] DSections M U :=
  (freeOnEquiv U M).toLinearEquiv fun c f =>
    ((app_freeOnSection (c • f)).symm.trans
      (constantSmul_app c f (op U) (freeOnSection (differentialOperatorSheaf X) U))).trans
        (congrArg (constantOperator X (op U) c • ·) (app_freeOnSection f))

end Linear

section General

universe t v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- The product in degree zero is bijective when, in coordinates on the three spaces of maps, it is
a bijection out of the tensor product. -/
theorem bijective_lift_pairing_zero {X X' : C₁} {Y Y' : C₂} {S₁ S₂ S₃ : Type*} [AddCommGroup S₁]
    [Module k S₁] [AddCommGroup S₂] [Module k S₂] [AddCommGroup S₃] (σ₁ : (X ⟶ X') ≃ₗ[k] S₁)
    (σ₂ : (Y ⟶ Y') ≃ₗ[k] S₂) (σ₃ : ((B.obj X).obj Y ⟶ (B.obj X').obj Y') ≃+ S₃)
    (μ : S₁ ⊗[k] S₂ ≃+ S₃)
    (h : ∀ f g, σ₃ ((B.map f).app Y ≫ (B.obj X').map g) = μ (σ₁ f ⊗ₜ σ₂ g)) :
    Function.Bijective (TensorProduct.lift (ExtExternal.pairing (k := k) B (zero_add 0) :
      Ext.{w₁} X X' 0 →ₗ[k] Ext.{w₂} Y Y' 0 →ₗ[k]
        Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') 0)) := by
  let τ₁ : Ext.{w₁} X X' 0 ≃ₗ[k] S₁ := (Ext.linearEquiv₀ (R := k)).trans σ₁
  let τ₂ : Ext.{w₂} Y Y' 0 ≃ₗ[k] S₂ := (Ext.linearEquiv₀ (R := k)).trans σ₂
  let τ₃ : Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') 0 ≃+ S₃ :=
    (Ext.linearEquiv₀ (R := k)).toAddEquiv.trans σ₃
  refine (Function.Bijective.of_comp_iff' τ₃.bijective _).1 ?_
  rw [show τ₃ ∘ _ = μ ∘ TensorProduct.congr τ₁ τ₂ from funext fun t => ?_]
  · exact μ.bijective.comp (TensorProduct.congr τ₁ τ₂).bijective
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [Function.comp_apply] at hx hy ⊢
    rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
    have e : ∀ {C : Type u₃} [Category.{v₃} C] [Abelian C] [Linear k C] [HasExt.{w₃} C] {P Q : C}
        (f : P ⟶ Q), (Ext.linearEquiv₀ (R := k) : Ext.{w₃} P Q 0 ≃ₗ[k] _) (Ext.mk₀ f) = f :=
      fun f => (Ext.linearEquiv₀ (R := k)).apply_symm_apply f
    have e₁ : (Ext.linearEquiv₀ (R := k) : Ext.{w₁} X X' 0 ≃ₗ[k] _) (Ext.mk₀ f) = f :=
      (Ext.linearEquiv₀ (R := k)).apply_symm_apply f
    have e₂ : (Ext.linearEquiv₀ (R := k) : Ext.{w₂} Y Y' 0 ≃ₗ[k] _) (Ext.mk₀ g) = g :=
      (Ext.linearEquiv₀ (R := k)).apply_symm_apply g
    simp only [Function.comp_apply, TensorProduct.lift.tmul, ExtExternal.pairing_apply,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, TensorProduct.congr_tmul, τ₁, τ₂, τ₃,
      AddEquiv.trans_apply, LinearEquiv.trans_apply, e₁, e₂]
    exact (congrArg σ₃ (e _)).trans (h f g)

/-- The product in degree zero is bijective when it is so in coordinates, those on the third space
of maps being read after an isomorphism. -/
theorem bijective_lift_pairing_zero_of_iso {X X' : C₁} {Y Y' : C₂} {P : D}
    (θ : P ≅ (B.obj X).obj Y) {S₁ S₂ S₃ : Type*} [AddCommGroup S₁] [Module k S₁] [AddCommGroup S₂]
    [Module k S₂] [AddCommGroup S₃] (σ₁ : (X ⟶ X') ≃ₗ[k] S₁) (σ₂ : (Y ⟶ Y') ≃ₗ[k] S₂)
    (σ₃ : (P ⟶ (B.obj X').obj Y') ≃+ S₃) (μ : S₁ ⊗[k] S₂ ≃+ S₃)
    (h : ∀ f g, σ₃ (θ.hom ≫ (B.map f).app Y ≫ (B.obj X').map g) = μ (σ₁ f ⊗ₜ σ₂ g)) :
    Function.Bijective (TensorProduct.lift (ExtExternal.pairing (k := k) B (zero_add 0) :
      Ext.{w₁} X X' 0 →ₗ[k] Ext.{w₂} Y Y' 0 →ₗ[k]
        Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') 0)) :=
  bijective_lift_pairing_zero B σ₁ σ₂ ((AddEquiv.mk' θ.symm.homFromEquiv fun f g =>
    Preadditive.comp_add _ _ _ θ.hom f g).trans σ₃) μ h

/-- Higher extensions out of isomorphic objects vanish together. -/
theorem subsingleton_ext_source_of_iso {P P' Q : D} (θ : P ≅ P') (n : ℕ)
    [Subsingleton (Ext.{w₃} P Q n)] : Subsingleton (Ext.{w₃} P' Q n) :=
  ⟨fun x y => by
    rw [← Ext.mk₀_id_comp x, ← Ext.mk₀_id_comp y, ← θ.inv_hom_id, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc _ _ x (zero_add 0) (zero_add _) (by omega),
      Ext.comp_assoc _ _ y (zero_add 0) (zero_add _) (by omega),
      Subsingleton.elim ((Ext.mk₀ θ.hom).comp x (zero_add _))
        ((Ext.mk₀ θ.hom).comp y (zero_add _))]⟩

end General

variable [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]

/-- The external pairing is natural in the second module. -/
theorem externalProduct_obj_map_app_externalPairing
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (g : N ⟶ N') (U : X.left.Opens)
    (V : Y.left.Opens) (m : DSections M U) (n : DSections N V) :
    ((((externalProduct X Y).obj M).map g).val.app
        (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))).hom
        ((externalPairing X Y M N).app U V m n) =
      (externalPairing X Y M N').app U V m ((g.val.app (op V)).hom n) := by
  have h := externalProduct_map_externalPairing (𝟙 M) g U V m n
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

variable {U : X.left.Opens} {V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  {r s : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r))
  (e : CoordinateSystem k Γ(Y.left, V) (Fin s))

include hU hV c e in
/-- **The external product of free modules on affine charts is free on their product.** -/
theorem isIso_freePairingHom_externalProduct :
    IsIso (freePairingHom (externalPairing X Y (freeOn (differentialOperatorSheaf X) U)
      (freeOn (differentialOperatorSheaf Y) V))) := by
  have H := isPullback_prod_left X Y
  refine isIso_freePairingHom _ hU hV (isAffineOpen_prodOpen H hU hV) c e
    (prodCoordinates H hU hV c e) (prodCoordinates_coord H hU hV c e) fun z => ?_
  let := ((prod.fst : X ⨯ Y ⟶ X).left.stalkMap z).hom.toAlgebra
  let := ((prod.snd : X ⨯ Y ⟶ Y).left.stalkMap z).hom.toAlgebra
  obtain ⟨T, hT, hTs, hT1⟩ := exists_boxStalkEquiv (M := freeOn (differentialOperatorSheaf X) U)
    (N := freeOn (differentialOperatorSheaf Y) V) z
  refine ⟨{ toFun := T, map_add' := map_add T, map_smul' := hTs }, hT, fun a b => ?_⟩
  obtain ⟨U', hzU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (freeOn (differentialOperatorSheaf X) U).val.presheaf a
  obtain ⟨V', hzV, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (freeOn (differentialOperatorSheaf Y) V).val.presheaf b
  exact (hT1 hzU hzV m n).trans (germPairing_germ (externalPairing X Y
    (freeOn (differentialOperatorSheaf X) U) (freeOn (differentialOperatorSheaf Y) V))
    hzU hzV m n).symm

section Charts

variable {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : isQuasicoherentDModule X A)
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hB : isQuasicoherentDModule Y B)

/-- The free module on the product of two charts is the external product of the free modules. -/
def freeOnProductIso : freeOn (differentialOperatorSheaf (X ⨯ Y))
      ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V) ≅
    ((externalProduct X Y).obj (freeOn (differentialOperatorSheaf X) U)).obj
      (freeOn (differentialOperatorSheaf Y) V) :=
  haveI := isIso_freePairingHom_externalProduct hU hV c e
  asIso (freePairingHom (externalPairing X Y (freeOn (differentialOperatorSheaf X) U)
    (freeOn (differentialOperatorSheaf Y) V)))

include hA hB hU hV c e in
/-- The external product of two free modules on charts has no higher classes in that of two
quasi-coherent modules. -/
theorem subsingleton_ext_externalProduct_freeOn
    [HasExt.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))] (l : ℕ) :
    Subsingleton (Ext.{w₃} (((externalProduct X Y).obj (freeOn (differentialOperatorSheaf X) U)).obj
      (freeOn (differentialOperatorSheaf Y) V)) (((externalProduct X Y).obj A).obj B) (l + 1)) :=
  have := Semipurity.subsingleton_ext_freeOn_of_isAffineOpen.{w₃}
    (structureToDifferentialOperatorSheaf (X ⨯ Y))
    (isAffineOpen_prodOpen (isPullback_prod_left X Y) hU hV) _
    (isQuasicoherentDModule_externalProduct X Y hA hB) l
  subsingleton_ext_source_of_iso (freeOnProductIso hU hV c e) (l + 1)

attribute [local instance] sectionsScalars in
/-- Sections of the external product of two maps out of free modules. -/
theorem freeOnEquiv_freeOnProductIso {μ : DSections A U ⊗[k] DSections B V ≃+
      DSections (((externalProduct X Y).obj A).obj B)
        ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V)}
    (hμ : ∀ m n, μ (m ⊗ₜ n) = (externalPairing X Y A B).app U V m n)
    (f : freeOn (differentialOperatorSheaf X) U ⟶ A)
    (g : freeOn (differentialOperatorSheaf Y) V ⟶ B) :
    freeOnEquiv _ (((externalProduct X Y).obj A).obj B) ((freeOnProductIso hU hV c e).hom ≫
        ((externalProduct X Y).map f).app _ ≫ ((externalProduct X Y).obj A).map g) =
      μ (freeOnLinearEquiv U A f ⊗ₜ freeOnLinearEquiv V B g) := by
  refine Eq.trans ?_ (hμ _ _).symm
  refine (freeOnEquiv_comp _ _).trans ?_
  refine (congrArg _ ((freeOnEquiv _ _).apply_symm_apply _)).trans ?_
  refine (congrArg (((((externalProduct X Y).obj A).map g)).val.app (op _))
    (externalProduct_map_app_externalPairing X Y f _ U V _ _)).trans ?_
  refine (externalProduct_obj_map_app_externalPairing A g U V _ _).trans ?_
  exact congrArg₂ (fun m n => (externalPairing X Y A B).app U V m n)
    (app_freeOnSection f) (app_freeOnSection g)

variable [HasExt.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasExt.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))]

attribute [local instance] sectionsScalars in
include hA hB hU hV c e in
/-- Maps out of two free modules on charts are, multiplied, the maps out of their external
product. -/
theorem bijective_lift_pairing_freeOn :
    Function.Bijective (TensorProduct.lift
      (ExtExternal.pairing (k := k) (externalProduct X Y) (zero_add 0) :
        Ext.{w₁} (freeOn (differentialOperatorSheaf X) U) A 0 →ₗ[k]
          Ext.{w₂} (freeOn (differentialOperatorSheaf Y) V) B 0 →ₗ[k] Ext.{w₃} _ _ 0)) := by
  obtain ⟨μ, hμ⟩ := exists_addEquiv_externalPairing X Y hA hB hU hV
  exact bijective_lift_pairing_zero_of_iso (externalProduct X Y) (freeOnProductIso hU hV c e)
    (freeOnLinearEquiv U A) (freeOnLinearEquiv V B) (freeOnEquiv _ _) μ
    (freeOnEquiv_freeOnProductIso hU hV c e hμ)

end Charts

variable [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsSeparated X.hom] [IsSeparated Y.hom]
  [HasExt.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasExt.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf Y))]

attribute [local instance] sectionsScalars in
/-- **The Künneth formula of the external product**: the products of de Rham classes of two
quasi-coherent D-modules are the classes of their external product. -/
theorem bijective_product_externalProduct
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : isQuasicoherentDModule X A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hB : isQuasicoherentDModule Y B)
    (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) (externalProduct X Y) A (structureModule Y) B
      (structureModule X) n) :=
  kunneth_structureModule (externalProduct X Y) hA hB
    (fun hU _ c _ hV _ e => ⟨subsingleton_ext_externalProduct_freeOn hU hV c e hA hB,
      bijective_lift_pairing_freeOn hU hV c e hA hB⟩) n

end SatakePackage.LanglandsSatake

end
