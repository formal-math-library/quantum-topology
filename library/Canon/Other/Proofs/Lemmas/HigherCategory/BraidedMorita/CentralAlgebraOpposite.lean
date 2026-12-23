import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorOpposite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The opposites of a central algebra

An object of the centre of a monoidal category `C` becomes one of the centre of `Cᴹᵒᵖ` by its
inverse half-braiding. The braiding of the centre, or its inverse taken the other way round,
compares tensor products, giving two monoidal functors that reverse the braiding; they differ by a
double braiding. Using one of them on each of the two acting categories turns an `A`-`B`-central
algebra into a `B`-`A`-central algebra on the opposite tensor category, in two ways, and these
are the candidates for its two adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal

namespace Canon

universe w v u

section

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- The two ways of reversing a threefold product by braidings agree. -/
theorem braiding_reversal (X Y Z : E) :
    Z ◁ (β_ Y X).hom ≫ (β_ Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom =
      (α_ Z Y X).inv ≫ (β_ Z Y).hom ▷ X ≫ (β_ (Y ⊗ Z) X).hom := by
  simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (BraidedCategory.yang_baxter Z Y X).symm

end

namespace DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object of the centre, in the centre of the monoidal opposite by its inverse half-braiding. -/
noncomputable def mopObj (X : DrinfeldCenter C) : DrinfeldCenter Cᴹᵒᵖ :=
  ⟨mop X.1,
    { β := fun U ↦ (X.2.β U.unmop).symm.mop
      monoidal := fun U U' ↦ MonoidalOpposite.hom_ext <| by
        change (X.2.β (U'.unmop ⊗ U.unmop)).inv =
          (α_ U'.unmop U.unmop X.1).hom ≫ U'.unmop ◁ (X.2.β U.unmop).inv ≫
            (α_ U'.unmop X.1 U.unmop).inv ≫ (X.2.β U'.unmop).inv ▷ U.unmop ≫
              (α_ X.1 U'.unmop U.unmop).hom
        rw [← cancel_mono (X.2.β (U'.unmop ⊗ U.unmop)).hom, Iso.inv_hom_id, X.2.monoidal]
        simp
      naturality := fun f ↦ MonoidalOpposite.hom_ext <| by
        change f.unmop ▷ X.1 ≫ (X.2.β _).inv = (X.2.β _).inv ≫ X.1 ◁ f.unmop
        rw [Iso.comp_inv_eq, Category.assoc, X.2.naturality, Iso.inv_hom_id_assoc] }⟩

/-- The functor from the centre to the centre of the monoidal opposite. -/
noncomputable def mopFunctor : DrinfeldCenter C ⥤ DrinfeldCenter Cᴹᵒᵖ where
  obj := mopObj
  map {X Y} f :=
    ⟨f.f.mop, fun U ↦ MonoidalOpposite.hom_ext <| by
      change U.unmop ◁ f.f ≫ (Y.2.β U.unmop).inv = (X.2.β U.unmop).inv ≫ f.f ▷ U.unmop
      rw [Iso.comp_inv_eq, Category.assoc, f.comm, Iso.inv_hom_id_assoc]⟩
  map_id X := DrinfeldCenter.hom_ext rfl
  map_comp f g := DrinfeldCenter.hom_ext rfl

/-- The tensor product of two objects moved to the opposite, compared with their product by the
braiding. -/
noncomputable def mopμIso (X Y : DrinfeldCenter C) :
    mopObj X ⊗ mopObj Y ≅ mopObj (X ⊗ Y) :=
  letI f : mopObj X ⊗ mopObj Y ⟶ mopObj (X ⊗ Y) :=
    ⟨(Y.2.β X.1).hom.mop, fun U ↦ MonoidalOpposite.hom_ext <| by
      have h : (Y.2.β X.1).hom ▷ U.unmop ≫ ((X ⊗ Y).2.β U.unmop).hom =
          ((Y ⊗ X).2.β U.unmop).hom ≫ U.unmop ◁ (Y.2.β X.1).hom := (β_ Y X).hom.comm U.unmop
      change U.unmop ◁ (Y.2.β X.1).hom ≫ ((X ⊗ Y).2.β U.unmop).inv =
        ((α_ U.unmop Y.1 X.1).inv ≫ (Y.2.β U.unmop).inv ▷ X.1 ≫ (α_ Y.1 U.unmop X.1).hom ≫
          Y.1 ◁ (X.2.β U.unmop).inv ≫ (α_ Y.1 X.1 U.unmop).inv) ≫ (Y.2.β X.1).hom ▷ U.unmop
      refine (Iso.comp_inv_eq _).2 ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) h.symm)
      simp only [tensor_β]
      simp⟩
  haveI : IsIso f.f := ⟨⟨(Y.2.β X.1).inv.mop,
    MonoidalOpposite.hom_ext (Y.2.β X.1).hom_inv_id,
    MonoidalOpposite.hom_ext (Y.2.β X.1).inv_hom_id⟩⟩
  Center.isoMk f

/-- The passage to the centre of the opposite is monoidal. -/
noncomputable instance : (mopFunctor (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        letI f : 𝟙_ (DrinfeldCenter Cᴹᵒᵖ) ⟶ mopObj (𝟙_ (DrinfeldCenter C)) :=
          ⟨𝟙 _, fun U ↦ MonoidalOpposite.hom_ext <| by
            change U.unmop ◁ 𝟙 (𝟙_ C) ≫ ((𝟙_ (DrinfeldCenter C)).2.β U.unmop).inv =
              ((ρ_ U.unmop).hom ≫ (λ_ U.unmop).inv) ≫ 𝟙 (𝟙_ C) ▷ U.unmop
            simp⟩
        @Center.isoMk _ _ _ _ _ f ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
      μIso := mopμIso
      μIso_hom_natural_left := fun {X Y} f Z ↦
        DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
          change Z.1 ◁ f.f ≫ (Z.2.β Y.1).hom = (Z.2.β X.1).hom ≫ f.f ▷ Z.1
          exact Z.2.naturality f.f))
      μIso_hom_natural_right := fun {X Y} Z f ↦
        DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
          change f.f ▷ Z.1 ≫ (Y.2.β Z.1).hom = (X.2.β Z.1).hom ≫ Z.1 ◁ f.f
          exact f.comm Z.1))
      associativity := fun X Y Z ↦ DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
        change Z.1 ◁ (Y.2.β X.1).hom ≫ (Z.2.β (X.1 ⊗ Y.1)).hom ≫ (α_ X.1 Y.1 Z.1).hom =
          (α_ Z.1 Y.1 X.1).inv ≫ (Z.2.β Y.1).hom ▷ X.1 ≫ ((Y ⊗ Z).2.β X.1).hom
        have h := congrArg Center.Hom.f (braiding_reversal X Y Z)
        dsimp at h ⊢
        rw [associator_inv_f] at h
        exact h))
      left_unitality := fun X ↦ DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
        change (ρ_ X.1).hom = X.1 ◁ 𝟙 (𝟙_ C) ≫ (X.2.β (𝟙_ C)).hom ≫ (λ_ X.1).hom
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact (congrArg Center.Hom.f (braiding_leftUnitor X)).symm))
      right_unitality := fun X ↦ DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
        change (λ_ X.1).hom = 𝟙 (𝟙_ C) ▷ X.1 ≫ ((𝟙_ (DrinfeldCenter C)).2.β X.1).hom ≫ (ρ_ X.1).hom
        rw [id_whiskerRight, Category.id_comp]
        exact (congrArg Center.Hom.f (braiding_rightUnitor X)).symm)) }

/-- The functor to the centre of the monoidal opposite, meant with the inverse braiding as
comparison of tensor products. -/
noncomputable def mopFunctorInv : DrinfeldCenter C ⥤ DrinfeldCenter Cᴹᵒᵖ :=
  mopFunctor

/-- The tensor product of two objects moved to the opposite, compared with their product by the
inverse braiding. -/
noncomputable def mopμInvIso (X Y : DrinfeldCenter C) :
    mopObj X ⊗ mopObj Y ≅ mopObj (X ⊗ Y) :=
  mopμIso X Y ≪≫ mopFunctor.mapIso ((β_ X Y) ≪≫ (β_ Y X)).symm

/-- The component of the comparison by the inverse braiding is the inverse half-braiding. -/
theorem mopμInvIso_hom (X Y : DrinfeldCenter C) :
    (mopμInvIso X Y).hom.f.unmop = (X.2.β Y.1).inv := by
  have h : ((β_ X Y) ≪≫ (β_ Y X)).inv.f = (β_ Y X).inv.f ≫ (β_ X Y).inv.f := rfl
  have h' : ∀ U V : DrinfeldCenter C, (β_ U V).inv.f = (U.2.β V.1).inv := fun U V ↦ by
    refine (cancel_epi (U.2.β V.1).hom).1 (Eq.trans ?_ (Iso.hom_inv_id _).symm)
    exact congrArg Center.Hom.f (β_ U V).hom_inv_id
  change (Y.2.β X.1).hom ≫ ((β_ X Y) ≪≫ (β_ Y X)).inv.f = _
  rw [h, h' Y X, h' X Y]
  exact Iso.hom_inv_id_assoc _ _

/-- The passage to the centre of the opposite is monoidal by the inverse braiding too. -/
noncomputable instance : (mopFunctorInv (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (mopFunctor (C := C))
      μIso := mopμInvIso
      μIso_hom_natural_left := fun {X Y} f Z ↦
        DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
          change Z.1 ◁ f.f ≫ (mopμInvIso Y Z).hom.f.unmop =
            (mopμInvIso X Z).hom.f.unmop ≫ f.f ▷ Z.1
          rw [mopμInvIso_hom, mopμInvIso_hom]
          exact (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (f.comm Z.1)).trans (Iso.inv_hom_id_assoc _ _))).symm))
      μIso_hom_natural_right := fun {X Y} Z f ↦
        DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
          change f.f ▷ Z.1 ≫ (mopμInvIso Z Y).hom.f.unmop =
            (mopμInvIso Z X).hom.f.unmop ≫ Z.1 ◁ f.f
          rw [mopμInvIso_hom, mopμInvIso_hom]
          exact (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (Z.2.naturality f.f)).trans (Iso.inv_hom_id_assoc _ _))).symm))
      associativity := fun X Y Z ↦ DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
        change Z.1 ◁ (mopμInvIso X Y).hom.f.unmop ≫ (mopμInvIso (X ⊗ Y) Z).hom.f.unmop ≫
            (α_ X.1 Y.1 Z.1).hom =
          (α_ Z.1 Y.1 X.1).inv ≫ (mopμInvIso Y Z).hom.f.unmop ▷ X.1 ≫
            (mopμInvIso X (Y ⊗ Z)).hom.f.unmop
        rw [mopμInvIso_hom, mopμInvIso_hom, mopμInvIso_hom, mopμInvIso_hom]
        have h := congrArg Center.Hom.f
          (@braiding_reversal (DrinfeldCenter C) _ _ (reverseBraiding _) X Y Z)
        have h' : ∀ U V : DrinfeldCenter C, (β_ U V).inv.f = (U.2.β V.1).inv := fun U V ↦ by
          refine (cancel_epi (U.2.β V.1).hom).1 (Eq.trans ?_ (Iso.hom_inv_id _).symm)
          exact congrArg Center.Hom.f (β_ U V).hom_inv_id
        dsimp at h
        rw [associator_inv_f] at h
        rw [← h' X Y, ← h' (X ⊗ Y) Z, ← h' Y Z, ← h' X (Y ⊗ Z)]
        exact h))
      left_unitality := fun X ↦ DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
        change (ρ_ X.1).hom = X.1 ◁ 𝟙 (𝟙_ C) ≫
          (mopμInvIso (𝟙_ (DrinfeldCenter C)) X).hom.f.unmop ≫ (λ_ X.1).hom
        rw [mopμInvIso_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact (Iso.eq_inv_comp _).2 (congrArg Center.Hom.f (braiding_rightUnitor X))))
      right_unitality := fun X ↦ DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
        change (λ_ X.1).hom = 𝟙 (𝟙_ C) ▷ X.1 ≫
          (mopμInvIso X (𝟙_ (DrinfeldCenter C))).hom.f.unmop ≫ (ρ_ X.1).hom
        rw [mopμInvIso_hom, id_whiskerRight, Category.id_comp]
        exact (Iso.eq_inv_comp _).2 (congrArg Center.Hom.f (braiding_leftUnitor X)))) }

/-- The passage to the centre of the opposite reverses the braiding. -/
theorem μ_mopFunctor_braiding (X Y : DrinfeldCenter C) :
    μ (mopFunctor (C := C)) X Y ≫ mopFunctor.map (β_ Y X).inv =
      (β_ (mopFunctor.obj X) (mopFunctor.obj Y)).hom ≫ μ (mopFunctor (C := C)) Y X :=
  DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
    have h : (β_ Y X).inv.f = (Y.2.β X.1).inv := by
      refine (cancel_epi (Y.2.β X.1).hom).1 (Eq.trans ?_ (Iso.hom_inv_id _).symm)
      exact congrArg Center.Hom.f (β_ Y X).hom_inv_id
    change (Y.2.β X.1).hom ≫ (β_ Y X).inv.f = (X.2.β Y.1).inv ≫ (X.2.β Y.1).hom
    rw [h]
    exact (Iso.hom_inv_id _).trans (Iso.inv_hom_id _).symm))

/-- With the inverse braiding too, the passage to the centre of the opposite reverses the
braiding. -/
theorem μ_mopFunctorInv_braiding (X Y : DrinfeldCenter C) :
    μ (mopFunctorInv (C := C)) X Y ≫ mopFunctorInv.map (β_ Y X).inv =
      (β_ (mopFunctorInv.obj X) (mopFunctorInv.obj Y)).hom ≫ μ (mopFunctorInv (C := C)) Y X :=
  DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
    have h : (β_ Y X).inv.f = (Y.2.β X.1).inv := by
      refine (cancel_epi (Y.2.β X.1).hom).1 (Eq.trans ?_ (Iso.hom_inv_id _).symm)
      exact congrArg Center.Hom.f (β_ Y X).hom_inv_id
    change (mopμInvIso X Y).hom.f.unmop ≫ (β_ Y X).inv.f =
      (X.2.β Y.1).inv ≫ (mopμInvIso Y X).hom.f.unmop
    rw [h, mopμInvIso_hom, mopμInvIso_hom]
    rfl))

variable {D : Type*} [Category D] [MonoidalCategory D]
  (F : D ⥤ DrinfeldCenter C) [F.Monoidal] {x y : D}

/-- A monoidal functor to the centre carrying some morphism to an inverse braiding carries it to
a braiding of the centre of the opposite. -/
theorem μ_comp_mopFunctor (f : x ⊗ y ⟶ y ⊗ x)
    (h : μ F x y ≫ F.map f = (β_ (F.obj y) (F.obj x)).inv ≫ μ F y x) :
    μ (F ⋙ mopFunctor) x y ≫ (F ⋙ mopFunctor).map f =
      (β_ ((F ⋙ mopFunctor).obj x) ((F ⋙ mopFunctor).obj y)).hom ≫
        μ (F ⋙ mopFunctor) y x := by
  simp only [comp_μ, Functor.comp_map, Functor.comp_obj, Category.assoc]
  rw [← Functor.map_comp, h, Functor.map_comp, ← Category.assoc, μ_mopFunctor_braiding,
    Category.assoc]

/-- A monoidal functor to the centre carrying some morphism to an inverse braiding carries it to
a braiding of the centre of the opposite, taken with the inverse braiding. -/
theorem μ_comp_mopFunctorInv (f : x ⊗ y ⟶ y ⊗ x)
    (h : μ F x y ≫ F.map f = (β_ (F.obj y) (F.obj x)).inv ≫ μ F y x) :
    μ (F ⋙ mopFunctorInv) x y ≫ (F ⋙ mopFunctorInv).map f =
      (β_ ((F ⋙ mopFunctorInv).obj x) ((F ⋙ mopFunctorInv).obj y)).hom ≫
        μ (F ⋙ mopFunctorInv) y x := by
  simp only [comp_μ, Functor.comp_map, Functor.comp_obj, Category.assoc]
  rw [← Functor.map_comp, h, Functor.map_comp, ← Category.assoc, μ_mopFunctorInv_braiding,
    Category.assoc]

end DrinfeldCenter

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebra

variable (C : CentralAlgebra A B)

open DrinfeldCenter

/-- A cocontinuous linear functor to the centre stays one in the centre of the opposite. -/
theorem isCocontinuousLinear_mopFunctor (F : E.carrier ⥤ DrinfeldCenter C.carrier)
    (h : IsCocontinuousLinear k (F ⋙ DrinfeldCenter.forget C.carrier)) :
    IsCocontinuousLinear k ((F ⋙ mopFunctor) ⋙ DrinfeldCenter.forget C.carrierᴹᵒᵖ) := by
  have := h.additive
  have := h.linear
  have := h.preservesColimits
  have : (CategoryTheory.mopFunctor C.carrier).Additive := ⟨rfl⟩
  have : (CategoryTheory.mopFunctor C.carrier).Linear k := { map_smul := fun _ _ ↦ rfl }
  exact ⟨inferInstanceAs
      ((F ⋙ DrinfeldCenter.forget C.carrier) ⋙ CategoryTheory.mopFunctor C.carrier).Additive,
    inferInstanceAs
      (((F ⋙ DrinfeldCenter.forget C.carrier) ⋙ CategoryTheory.mopFunctor C.carrier).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{v, v}
      ((F ⋙ DrinfeldCenter.forget C.carrier) ⋙ (mopEquiv C.carrier).functor))⟩

/-- The images of the two acting categories still centralize each other in the centre of the
opposite. -/
theorem centralize_mopFunctor (b : B.carrier) (a : A.carrier) :
    (β_ (mopFunctor.obj (C.central.right.obj b)) (mopFunctor.obj (C.central.left.obj a))).hom ≫
      (β_ (mopFunctor.obj (C.central.left.obj a)) (mopFunctor.obj (C.central.right.obj b))).hom =
        𝟙 _ :=
  DrinfeldCenter.hom_ext (MonoidalOpposite.hom_ext (by
    change ((C.central.right.obj b).2.β (C.central.left.obj a).1).inv ≫
        ((C.central.left.obj a).2.β (C.central.right.obj b).1).inv = 𝟙 _
    have h : ((C.central.left.obj a).2.β (C.central.right.obj b).1).hom ≫
        ((C.central.right.obj b).2.β (C.central.left.obj a).1).hom = 𝟙 _ :=
      congrArg Center.Hom.f (C.central.centralize a b)
    rw [← cancel_epi ((C.central.right.obj b).2.β (C.central.left.obj a).1).hom,
      Iso.hom_inv_id_assoc, Category.comp_id]
    exact ((cancel_epi _).1 (h.trans (Iso.hom_inv_id _).symm)).symm))

/-- The central functor of the second category carries a braiding to an inverse braiding. -/
theorem μ_right_map_braiding (x y : B.carrier) :
    μ C.central.right x y ≫ C.central.right.map (β_ x y).hom =
      (β_ (C.central.right.obj y) (C.central.right.obj x)).inv ≫ μ C.central.right y x := by
  have h := C.central.right_braided y x
  rw [eq_comm, Iso.inv_comp_eq, ← reassoc_of% h, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The central functor of the first category carries an inverse braiding to an inverse
braiding. -/
theorem μ_left_map_braiding_inv (x y : A.carrier) :
    μ C.central.left x y ≫ C.central.left.map (β_ y x).inv =
      (β_ (C.central.left.obj y) (C.central.left.obj x)).inv ≫ μ C.central.left y x := by
  have h := Functor.LaxBraided.braided (F := C.central.left) y x
  rw [eq_comm, Iso.inv_comp_eq, ← reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The opposite of an `A`-`B`-central algebra: the opposite tensor category, with the central
functors exchanged and moved to its centre, that of `B` by the braiding and that of `A` by the
inverse braiding. It is a `B`-`A`-central algebra. -/
noncomputable def mop : CentralAlgebra B A where
  toTensorCat := C.toTensorCat.mop
  central :=
    { left := C.central.right ⋙ mopFunctor
      leftBraided :=
        { toMonoidal := inferInstanceAs (C.central.right ⋙ mopFunctor).Monoidal
          braided := fun x y ↦
            μ_comp_mopFunctor C.central.right (β_ x y).hom (C.μ_right_map_braiding x y) }
      right := C.central.left ⋙ mopFunctorInv
      rightMonoidal := inferInstanceAs (C.central.left ⋙ mopFunctorInv).Monoidal
      right_braided := fun x y ↦
        μ_comp_mopFunctorInv C.central.left (β_ y x).inv (C.μ_left_map_braiding_inv x y)
      centralize := C.centralize_mopFunctor
      left_additive := (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.right_additive,
          C.central.right_linear,
          C.central.right_preservesColimits⟩).additive
      left_linear := (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.right_additive,
          C.central.right_linear,
          C.central.right_preservesColimits⟩).linear
      left_preservesColimits :=
        (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.right_additive, C.central.right_linear,
          C.central.right_preservesColimits⟩).preservesColimits
      right_additive := (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.left_additive,
          C.central.left_linear,
          C.central.left_preservesColimits⟩).additive
      right_linear := (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.left_additive,
          C.central.left_linear,
          C.central.left_preservesColimits⟩).linear
      right_preservesColimits :=
        (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.left_additive, C.central.left_linear,
          C.central.left_preservesColimits⟩).preservesColimits }

/-- The other opposite of an `A`-`B`-central algebra: the braiding and its inverse trade places
in moving the two central functors. -/
noncomputable def mopInv : CentralAlgebra B A where
  toTensorCat := C.toTensorCat.mop
  central :=
    { left := C.central.right ⋙ mopFunctorInv
      leftBraided :=
        { toMonoidal := inferInstanceAs (C.central.right ⋙ mopFunctorInv).Monoidal
          braided := fun x y ↦
            μ_comp_mopFunctorInv C.central.right (β_ x y).hom (C.μ_right_map_braiding x y) }
      right := C.central.left ⋙ mopFunctor
      rightMonoidal := inferInstanceAs (C.central.left ⋙ mopFunctor).Monoidal
      right_braided := fun x y ↦
        μ_comp_mopFunctor C.central.left (β_ y x).inv (C.μ_left_map_braiding_inv x y)
      centralize := C.centralize_mopFunctor
      left_additive := (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.right_additive,
          C.central.right_linear,
          C.central.right_preservesColimits⟩).additive
      left_linear := (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.right_additive,
          C.central.right_linear,
          C.central.right_preservesColimits⟩).linear
      left_preservesColimits :=
        (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.right_additive, C.central.right_linear,
          C.central.right_preservesColimits⟩).preservesColimits
      right_additive := (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.left_additive,
          C.central.left_linear,
          C.central.left_preservesColimits⟩).additive
      right_linear := (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.left_additive,
          C.central.left_linear,
          C.central.left_preservesColimits⟩).linear
      right_preservesColimits :=
        (C.isCocontinuousLinear_mopFunctor _ ⟨C.central.left_additive, C.central.left_linear,
          C.central.left_preservesColimits⟩).preservesColimits }

end CentralAlgebra

end Canon
