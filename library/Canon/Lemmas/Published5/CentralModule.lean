/-
The tensor product of modules over a commutative algebra of the Drinfeld centre.
-/
import Canon.Published5.CentralModule
import Canon.TensorCat.RightModule

/-!
# The tensor product of modules over a commutative algebra of the Drinfeld centre

The tensor product over `F(A)` of two modules of `Published5.CentralMod A` is a quotient of the
tensor product of the underlying objects.  This file describes the structure morphisms of the
monoidal category `Published5.CentralMod A` on these quotients.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Limits TensorCat DrinfeldCenter
open scoped CategoryTheory.Obj

namespace Published5.CentralMod

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
variable {A : DrinfeldCenter D} [MonObj A]

/-- The left action on a module is the half-braiding followed by the right action. -/
theorem actLeft_eq (M : CentralMod A) :
    M.toBimod.actLeft = (halfBraiding A M.X).hom ≫ M.act :=
  M.property

/-- Morphisms of modules with the same underlying morphism are equal. -/
theorem hom_ext {M N : CentralMod A} {f g : M ⟶ N} (h : val f = val g) : f = g :=
  ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ h)

/-- The underlying morphism of a composite. -/
@[reassoc]
theorem comp_val {M N K : CentralMod A} (f : M ⟶ N) (g : N ⟶ K) : val (f ≫ g) = val f ≫ val g :=
  rfl

/-- The underlying morphism of an identity. -/
theorem id_val (M : CentralMod A) : val (𝟙 M) = 𝟙 M.X :=
  rfl

/-- The underlying morphism of a morphism of modules commutes with the right actions. -/
theorem act_val {M N : CentralMod A} (f : M ⟶ N) :
    M.act ≫ val f = val f ▷ (forget D).obj A ≫ N.act :=
  f.hom.right_act_hom

/-- A morphism of `D` that commutes with the right actions is a morphism of modules. -/
noncomputable def homMk {M N : CentralMod A} (f : M.X ⟶ N.X)
    (h : M.act ≫ f = f ▷ (forget D).obj A ≫ N.act) : M ⟶ N :=
  ObjectProperty.homMk
    (show M.toBimod ⟶ N.toBimod from
      { hom := f
        left_act_hom := by
          rw [actLeft_eq, actLeft_eq, Category.assoc, h, reassoc_of% halfBraiding_naturality A f]
        right_act_hom := h })

/-- An isomorphism of modules from an isomorphism of `D` that commutes with the right actions. -/
noncomputable def isoMk {M N : CentralMod A} (e : M.X ≅ N.X)
    (h : M.act ≫ e.hom = e.hom ▷ (forget D).obj A ≫ N.act) : M ≅ N where
  hom := homMk e.hom h
  inv := homMk e.inv (by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp])
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

section OfRightMod

variable [IsCommMonObj A]

/-- Acting twice from the right does not depend on the order of the two factors, for the
half-braiding of `A`. -/
theorem act_halfBraiding_act (V : RightMod ((forget D).obj A)) :
    V.X ◁ (halfBraiding A ((forget D).obj A)).hom ≫ (α_ _ _ _).inv ≫
        V.act ▷ (forget D).obj A ≫ V.act =
      (α_ _ _ _).inv ≫ V.act ▷ (forget D).obj A ≫ V.act := by
  rw [← V.act_mul, ← whiskerLeft_comp_assoc, halfBraiding_mul]

/-- A right module over the underlying algebra, as an object of `CentralMod A`. -/
noncomputable def ofRightMod (V : RightMod ((forget D).obj A)) : CentralMod A where
  obj :=
    { X := V.X
      actLeft := (halfBraiding A V.X).hom ≫ V.act
      one_actLeft := by
        show η[(forget D).obj A] ▷ V.X ≫ (halfBraiding A V.X).hom ≫ V.act = (λ_ V.X).hom
        rw [reassoc_of% TensorCat.CentralMod.one_halfBraiding A V.X, V.act_one, Iso.inv_hom_id,
          Category.comp_id]
      left_assoc := by
        show μ[(forget D).obj A] ▷ V.X ≫ (halfBraiding A V.X).hom ≫ V.act = (α_ _ _ V.X).hom ≫
          (forget D).obj A ◁ ((halfBraiding A V.X).hom ≫ V.act) ≫ (halfBraiding A V.X).hom ≫ V.act
        rw [reassoc_of% TensorCat.CentralMod.mul_halfBraiding A V.X, V.act_mul, whiskerLeft_comp,
          Category.assoc, reassoc_of% halfBraiding_naturality A V.act, halfBraiding_tensor]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [act_halfBraiding_act, Iso.hom_inv_id_assoc]
      actRight := V.act
      actRight_one := V.act_one
      right_assoc := V.act_mul
      middle_assoc := by
        show ((halfBraiding A V.X).hom ≫ V.act) ▷ (forget D).obj A ≫ V.act = (α_ _ V.X _).hom ≫
          (forget D).obj A ◁ V.act ≫ (halfBraiding A V.X).hom ≫ V.act
        rw [reassoc_of% halfBraiding_naturality A V.act, halfBraiding_tensor]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
        rw [act_halfBraiding_act, Iso.hom_inv_id_assoc] }
  property := rfl

end OfRightMod

variable [IsCommMonObj A] [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection `M ⊗ N ⟶ M ⊗_A N` from the tensor product in `D` of the underlying objects of two
modules. -/
noncomputable def tensorπ (M N : CentralMod A) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  coequalizer.π (M.act ▷ N.X) ((α_ M.X _ N.X).hom ≫ M.X ◁ N.toBimod.actLeft)

instance epi_tensorπ (M N : CentralMod A) : Epi (tensorπ M N) :=
  inferInstanceAs (Epi (coequalizer.π _ _))

instance epi_whiskerLeft_tensorπ (M N : CentralMod A) (Z : D) : Epi (Z ◁ tensorπ M N) :=
  inferInstanceAs (Epi ((tensorLeft Z).map (coequalizer.π _ _)))

instance epi_tensorπ_whiskerRight (M N : CentralMod A) (Z : D) : Epi (tensorπ M N ▷ Z) :=
  inferInstanceAs (Epi ((tensorRight Z).map (coequalizer.π _ _)))

/-- The projection equalizes the right action on the first factor and the left action on the
second. -/
theorem tensorπ_condition (M N : CentralMod A) :
    M.act ▷ N.X ≫ tensorπ M N =
      (α_ M.X _ N.X).hom ≫ M.X ◁ ((halfBraiding A N.X).hom ≫ N.act) ≫ tensorπ M N := by
  rw [← actLeft_eq]
  exact (coequalizer.condition _ _).trans (Category.assoc _ _ _)

/-- The morphism out of `M ⊗_A N` induced by a morphism `f` out of `M ⊗ N` that gives the same
result whether `A` acts on `M` from the right or on `N` from the left. -/
noncomputable def tensorDesc {M N : CentralMod A} {Z : D} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f =
      (α_ M.X _ N.X).hom ≫ M.X ◁ ((halfBraiding A N.X).hom ≫ N.act) ≫ f) : (M ⊗ N).X ⟶ Z :=
  coequalizer.desc (f := M.act ▷ N.X)
    (g := (α_ M.X _ N.X).hom ≫ M.X ◁ N.toBimod.actLeft) f (by
      rw [actLeft_eq]
      exact h.trans (Category.assoc _ _ _).symm)

/-- The morphism induced on the tensor product restricts to the given one. -/
@[reassoc]
theorem tensorπ_desc {M N : CentralMod A} {Z : D} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f =
      (α_ M.X _ N.X).hom ≫ M.X ◁ ((halfBraiding A N.X).hom ≫ N.act) ≫ f) :
    tensorπ M N ≫ tensorDesc f h = f :=
  coequalizer.π_desc _ _

/-- The algebra acts on `M ⊗_A N` through the second factor. -/
@[reassoc]
theorem tensorπ_act (M N : CentralMod A) :
    tensorπ M N ▷ (forget D).obj A ≫ (M ⊗ N).act =
      (α_ M.X N.X _).hom ≫ M.X ◁ N.act ≫ tensorπ M N :=
  Bimod.TensorBimod.π_tensor_id_actRight M.toBimod N.toBimod

/-- `M ⊗_A f` is induced by `M ⊗ f`. -/
@[reassoc]
theorem tensorπ_whiskerLeft (M : CentralMod A) {N₁ N₂ : CentralMod A} (f : N₁ ⟶ N₂) :
    tensorπ M N₁ ≫ val (M ◁ f) = M.X ◁ val f ≫ tensorπ M N₂ :=
  (ι_colimMap _ _).trans rfl

/-- `f ⊗_A N` is induced by `f ⊗ N`. -/
@[reassoc]
theorem tensorπ_whiskerRight {M₁ M₂ : CentralMod A} (f : M₁ ⟶ M₂) (N : CentralMod A) :
    tensorπ M₁ N ≫ val (f ▷ N) = val f ▷ N.X ≫ tensorπ M₂ N :=
  (ι_colimMap _ _).trans rfl

/-- The associator of modules is induced by that of `D`. -/
@[reassoc]
theorem tensorπ_associator (M N K : CentralMod A) :
    tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K ≫ val (α_ M N K).hom =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) :=
  bimod_π_associator_hom M.toBimod N.toBimod K.toBimod

/-- The inverse associator of modules is induced by that of `D`. -/
@[reassoc]
theorem tensorπ_associator_inv (M N K : CentralMod A) :
    M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) ≫ val (α_ M N K).inv =
      (α_ M.X N.X K.X).inv ≫ tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K := by
  rw [← cancel_epi (α_ M.X N.X K.X).hom, Iso.hom_inv_id_assoc, ← tensorπ_associator_assoc,
    ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id]

/-- The left unitor of modules is induced by the left action. -/
@[reassoc]
theorem tensorπ_leftUnitor (M : CentralMod A) :
    tensorπ (𝟙_ (CentralMod A)) M ≫ val (λ_ M).hom = (halfBraiding A M.X).hom ≫ M.act :=
  (bimod_π_leftUnitor_hom M.toBimod).trans M.property

/-- The right unitor of modules is induced by the right action. -/
@[reassoc]
theorem tensorπ_rightUnitor (M : CentralMod A) :
    tensorπ M (𝟙_ (CentralMod A)) ≫ val (ρ_ M).hom = M.act :=
  bimod_π_rightUnitor_hom M.toBimod

end Published5.CentralMod
