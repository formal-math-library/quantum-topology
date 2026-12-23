import Canon.Lemmas.Algebra.Homology.UniversalPairing
import Canon.Lemmas.CategoryTheory.Sites.SheafTensor
import Canon.Lemmas.CategoryTheory.Sites.SheafTensorMaps
import Canon.Lemmas.Homology.TensorQuasiIso
import Canon.Lemmas.WeightDuality.Evaluation

/-!
# Tensor products and complexes of sheaves of maps

Let `K` be a complex of sheaves of modules on a site. The functor `Hom(K, -)`, whose values are the
complexes of the sheaves of maps, is right adjoint to the tensor product with `K`.

## Main results

* `WeightDuality.nonempty_tensorHomAdjunction`: the adjunction.
-/

open CategoryTheory CochainComplex.HomComplex Limits MonoidalCategory Opposite TensorProduct
open WebsterWilliamson

noncomputable section

namespace WeightDuality

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R]

section

variable {P A B : Cᵒᵖ ⥤ ModuleCat.{0} R}

/-- The bilinear maps of sections that a map from a tensor product defines. -/
def sectionPairing (φ : P ⊗ A ⟶ B) (X : C) :
    P.obj (op X) →ₗ[R] A.obj (op X) →ₗ[R] B.obj (op X) :=
  TensorProduct.curry (φ.app (op X)).hom

theorem sectionPairing_map (φ : P ⊗ A ⟶ B) {X Y : C} (f : Y ⟶ X) (x : P.obj (op X))
    (a : A.obj (op X)) : sectionPairing φ Y (P.map f.op x) (A.map f.op a) =
      B.map f.op (sectionPairing φ X x a) :=
  ConcreteCategory.congr_hom (φ.naturality f.op) (x ⊗ₜ[R] a)

/-- Let a map from the tensor product of two presheaves `P` and `A` be given. Then a section of `P`
over an object `X` defines a map from the restriction of `A` to `X`. -/
def pairingMaps (φ : P ⊗ A ⟶ B) (X : C) :
    P.obj (op X) →ₗ[R] ((Over.forget X).op ⋙ A ⟶ (Over.forget X).op ⋙ B) where
  toFun x :=
    { app Y := ModuleCat.ofHom (sectionPairing φ Y.unop.left (P.map Y.unop.hom.op x))
      naturality Y Z g := ModuleCat.hom_ext (LinearMap.ext fun y ↦ by
        refine Eq.trans ?_ (sectionPairing_map φ g.unop.left (P.map Y.unop.hom.op x) y)
        rw [← Over.w g.unop, op_comp, P.map_comp]
        rfl) }
  map_add' x y := NatTrans.ext (funext fun Y ↦ congrArg ModuleCat.ofHom
    ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)))
  map_smul' r x := NatTrans.ext (funext fun Y ↦ congrArg ModuleCat.ofHom
    ((congrArg _ (map_smul _ r x)).trans (map_smul _ _ _)))

theorem pairingMaps_map (φ : P ⊗ A ⟶ B) {X Y : C} (f : Y ⟶ X) (x : P.obj (op X)) :
    pairingMaps φ Y (P.map f.op x) = Functor.whiskerLeft (Over.map f).op (pairingMaps φ X x) :=
  NatTrans.ext (funext fun Z ↦ congrArg (fun x ↦ ModuleCat.ofHom (sectionPairing φ Z.unop.left x))
    (ConcreteCategory.congr_hom (P.map_comp f.op Z.unop.hom.op) x).symm)

end

variable [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  (K L : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ) {n p q : ℤ}

/-- The values of the sections of `Hom(K, L)` at the sections of `K`. -/
def presheafValue (h : n + p = q) :
    ((homComplex K L).X n).obj ⊗ (K.X p).obj ⟶ (L.X q).obj where
  app _ := ModuleCat.ofHom (TensorProduct.lift (homApply p q ((add_comm _ _).trans h)))
  naturality _ _ f := ModuleCat.hom_ext (TensorProduct.ext' fun φ s ↦ homApply_map f.unop φ _ s)

/-- The maps from a presheaf `P` to `Hom(K, L)` are the families of maps from tensor products of
`P`. -/
theorem bijective_presheafValue (P : Cᵒᵖ ⥤ ModuleCat.{0} R) (n : ℤ) :
    Function.Bijective fun (g : P ⟶ ((homComplex K L).X n).obj) (T : Triplet n) ↦
      g ▷ (K.X T.p).obj ≫ presheafValue K L ((add_comm _ _).trans T.hpq) := by
  refine ⟨fun g g' h ↦ ?_, fun φ ↦ ?_⟩
  · refine NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      hom_section_ext fun Y f p q hpq a ↦ ?_))
    have key (g : P ⟶ ((homComplex K L).X n).obj) :
        homApply p q hpq (((homComplex K L).X n).obj.map f.op (g.app X x)) a =
          (g ▷ (K.X p).obj ≫ presheafValue K L ((add_comm _ _).trans hpq)).app (op Y)
            (P.map f.op x ⊗ₜ[R] a) :=
      congrArg (homApply p q hpq · a) (ConcreteCategory.congr_hom (g.naturality f.op) x).symm
    exact (key g).trans ((congrArg (fun φ ↦ (φ ⟨p, q, hpq⟩).app (op Y) (P.map f.op x ⊗ₜ[R] a))
      h).trans (key g').symm)
  · let z (X : C) : P.obj (op X) →ₗ[R] Cochain (restrictedComplex K X) (restrictedComplex L X) n :=
      LinearMap.pi fun T ↦ pairingMaps (φ T) X
    refine ⟨⟨fun X ↦ ModuleCat.ofHom (homCochain.symm.toLinearMap ∘ₗ z X.unop),
      fun X _ f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ homCochain.injective ?_)⟩,
        funext fun T ↦ NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (TensorProduct.ext'
          fun x a ↦ ?_))⟩
    · refine (homCochain.apply_symm_apply _).trans (Eq.trans ?_ (homCochain_map f.unop _).symm)
      refine Eq.trans ?_ (congrArg (restrictCochain f.unop)
        (homCochain.apply_symm_apply (z X.unop x)).symm)
      exact funext fun T ↦ pairingMaps_map (φ T) f.unop x
    · refine (congrArg (fun z : Cochain _ _ n ↦ restrictedApp (z T) (𝟙 X.unop) a)
        (homCochain.apply_symm_apply (z X.unop x))).trans ?_
      exact congrArg (fun x ↦ sectionPairing (φ T) X.unop x a)
        (ConcreteCategory.congr_hom (P.map_id X) x)

/-- The differential of a value. -/
theorem presheafValue_d (h : n + p = q) :
    presheafValue K L h ≫ (L.d q (q + 1)).hom =
      ((homComplex K L).d n (n + 1)).hom ▷ (K.X p).obj ≫ presheafValue K L (by lia) +
        n.negOnePow • ((homComplex K L).X n).obj ◁ (K.d p (p + 1)).hom ≫
          presheafValue K L (by lia) := by
  refine NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (TensorProduct.ext' fun φ s ↦ ?_))
  change (L.d q (q + 1)).hom.app X (homApply p q _ φ s) =
    homApply p (q + 1) _ (((homComplex K L).d n (n + 1)).hom.app X φ) s +
      n.negOnePow • homApply (p + 1) (q + 1) _ φ ((K.d p (p + 1)).hom.app X s)
  have h₁ := homApply_d φ (p := p) (q := q) (by lia) rfl (p' := p + 1) (by lia) rfl rfl s
  rw [Int.negOnePow_succ, Units.neg_smul, ← sub_eq_add_neg] at h₁
  exact (sub_eq_iff_eq_add.1 h₁.symm)

variable {K L} in
/-- The values are natural. -/
theorem homComplexMap_presheafValue {L' : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} (g : L ⟶ L')
    (h : n + p = q) : ((homComplexMap (𝟙 K) g).f n).hom ▷ (K.X p).obj ≫ presheafValue K L' h =
      presheafValue K L h ≫ (g.f q).hom :=
  NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun φ s ↦
    homApply_homComplexMap (𝟙 K) g φ _ s))

variable [(J.W (A := ModuleCat.{0} R)).IsMonoidal]

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory

/-- The maps from a sheaf `F` to `Hom(K, L)` are the families of maps from tensor products of `F`.
-/
theorem bijective_tensorLift_presheafValue (F : Sheaf J (ModuleCat.{0} R)) (n : ℤ) :
    Function.Bijective fun (g : F ⟶ (homComplex K L).X n) (T : Triplet n) ↦
      g ▷ K.X T.p ≫ SheafTensor.tensorLift
        (presheafValue K L ((add_comm _ _).trans T.hpq)) :=
  SheafTensor.bijective_whiskerRight_tensorLift (G := fun T : Triplet n ↦ K.X T.p)
    (H := fun T ↦ L.X T.q) (fun T ↦ presheafValue K L ((add_comm _ _).trans T.hpq))
      (bijective_presheafValue K L F.obj n)

/-- Tensor products of sheaves of modules are additive. -/
theorem monoidalPreadditive : MonoidalPreadditive (Sheaf J (ModuleCat.{0} R)) :=
  SheafTensor.monoidalPreadditive

omit [(J.W (A := ModuleCat.{0} R)).IsMonoidal] in
theorem hasColimits : HasColimitsOfSize.{0, 0} (Sheaf J (ModuleCat.{0} R)) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Tensor products of sheaves of modules commute with colimits. -/
theorem preservesColimits_curriedTensor (F : Sheaf J (ModuleCat.{0} R)) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (Sheaf J (ModuleCat.{0} R))).obj F) :=
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft F) :=
    ⟨fun {_ _} ↦ SheafTensor.preservesColimitsOfShape_tensorLeft (fun _ ↦ inferInstance) F⟩
  this

attribute [local instance] monoidalPreadditive hasColimits preservesColimits_curriedTensor

theorem hasTensor (F G : GradedObject ℤ (Sheaf J (ModuleCat.{0} R))) : GradedObject.HasTensor F G :=
  DerivedTensor.hasTensor F G

attribute [local instance] hasTensor

theorem tensorLift_presheafValue_d (h : n + p = q) :
    SheafTensor.tensorLift (presheafValue K L h) ≫ L.d q (q + 1) =
      (homComplex K L).d n (n + 1) ▷ K.X p ≫
        SheafTensor.tensorLift (presheafValue K L (n := n + 1) (q := q + 1) (by lia)) +
          n.negOnePow • (homComplex K L).X n ◁ K.d p (p + 1) ≫
            SheafTensor.tensorLift (presheafValue K L (q := q + 1) (by lia)) := by
  rw [SheafTensor.tensorLift_comp, SheafTensor.whiskerRight_tensorLift,
    SheafTensor.whiskerLeft_tensorLift, ← SheafTensor.tensorLift_units_smul,
    ← SheafTensor.tensorLift_add, presheafValue_d]

attribute [local instance] DerivedTensor.complexMonoidal DerivedTensor.complexSymmetric

/-- The functor `Hom(K, -)` is right adjoint to the tensor product with `K`. -/
theorem nonempty_tensorHomAdjunction :
    Nonempty (tensorRight K ⊣ (Functor.curry.obj (homFunctor J R)).obj (op K)) :=
  ⟨DerivedTensor.tensorRightAdjunction ((Functor.curry.obj (homFunctor J R)).obj (op K))
    (fun L _ _ _ h ↦ SheafTensor.tensorLift (presheafValue K L h))
    (fun L _ _ _ h ↦ tensorLift_presheafValue_d K L h)
    (fun g _ _ _ h ↦ (SheafTensor.whiskerRight_tensorLift _ _).trans
      ((congrArg SheafTensor.tensorLift (homComplexMap_presheafValue g h)).trans
        (SheafTensor.tensorLift_comp _ _).symm))
    fun L ↦ bijective_tensorLift_presheafValue K L⟩

end WeightDuality
