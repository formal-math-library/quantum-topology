/-
The reversed monoidal structure of the homotopy 2-category of a dicategory object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.StatementNotions.Dicategory.ReversedAssociator
import Canon.Lemmas.StatementNotions.Dicategory.UnitComparisons
import Canon.Lemmas.Tricategory.UnitPseudofunctor

/-!
# The reversed monoidal homotopy 2-category

The homotopy 2-category of a dicategory object in symmetric monoidal categories is a monoidal
bicategory with the reversed tensor product, too. Its constraints compare 1-morphisms that one
isomorphism of 0-cells gives, and there is only one such comparison.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.reversedMonoidalBicategory C`: the homotopy 2-category of a
  dicategory object `C` with the reversed tensor product, as a monoidal bicategory.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory TensorAssociator TensorUnit

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}}

/-! ### Comparisons -/

section

variable {a b c a' b' c' : HomotopyTwoCategory C} {φ : a.cell ⟶ a'.cell} {H H' : a ⟶ a'}
  {ψ : b.cell ⟶ b'.cell} {L L' : b ⟶ b'} {χ : c.cell ⟶ c'.cell} {M : c ⟶ c'}

/-- The naturality of inverse associators at companions is coherent. -/
theorem isCoherent_assocSquare_inv_companion (φ : a.cell ⟶ a'.cell) (ψ : b.cell ⟶ b'.cell)
    (χ : c.cell ⟶ c'.cell) :
    IsCoherent (a := (tensor C).obj (a, (tensor C).obj (b, c)))
      (b := (tensor C).obj ((tensor C).obj (a', b'), c'))
      (liftComp (liftTensor (Iso.refl (companionHom φ)) (liftTensor (Iso.refl (companionHom ψ))
        (Iso.refl (companionHom χ))))
          (Iso.refl (companionHom (MonoidalCategory.associator a'.cell b'.cell c'.cell).inv)))
      (liftComp (Iso.refl (companionHom (MonoidalCategory.associator a.cell b.cell c.cell).inv))
        (liftTensor (liftTensor (Iso.refl (companionHom φ)) (Iso.refl (companionHom ψ)))
          (Iso.refl (companionHom χ))))
      (companionSquare (isOver_assocOneIso_inv (companionHom φ) (companionHom ψ)
        (companionHom χ))).hom := by
  have r {x y : HomotopyTwoCategory C} (θ : x.cell ⟶ y.cell) :
      Corresponds (companionArrow θ) (companionArrow θ) (𝟙 (𝟙 x))
        (Iso.refl (companionHom θ)).hom := corresponds_id _
  have t := corresponds_tensorAssoc_mapId a b c
  have t' := (t.symm t.source t.target).of_eq (tensorLeftAssoc_mapId_inv (tensor C) a b c)
    (tensorRightAssoc_mapId_inv (tensor C) a b c)
  refine isCoherent_companionSquare (isOver_assocOneIso_inv (companionHom φ) (companionHom ψ)
    (companionHom χ)) ?_ (corresponds_liftTensor (r φ) (corresponds_liftTensor (r ψ) (r χ)))
      (corresponds_liftTensor (corresponds_liftTensor (r φ) (r ψ)) (r χ))
      (j := (assocOneIso (𝟙 a : a ⟶ a).as (𝟙 b : b ⟶ b).as (𝟙 c : c ⟶ c).as).inv) ?_ ?_
  · exact MonoidalCategory.associator_inv_naturality φ ψ χ
  · obtain ⟨x, y, hx, hy, j⟩ := t'
    exact ⟨y, x, hy, hx, CellClasses.Joins.symm
      (φ := C.id₁.toFunctor.mapIso (MonoidalCategory.associator ..)) (ψ := assocOneIso ..) j⟩
  · have key {A : Type u} [Category.{v} A] {x y z w : A} (i : x ≅ y) (j : z ≅ w) {f : x ⟶ z}
        {g : y ⟶ w} (h : f ≫ j.hom = i.hom ≫ g) : g ≫ j.inv = i.inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
    exact key _ _ (assocIso_naturality ..)

/-- The naturality of inverse associators is coherent. -/
theorem isCoherent_assocSquare_inv (u : companionHom φ ≅ H) (v : companionHom ψ ≅ L)
    (w : companionHom χ ≅ M) :
    IsCoherent (a := (tensor C).obj (a, (tensor C).obj (b, c)))
      (b := (tensor C).obj ((tensor C).obj (a', b'), c'))
      (liftComp (liftTensor u (liftTensor v w))
        (Iso.refl (companionHom (MonoidalCategory.associator a'.cell b'.cell c'.cell).inv)))
      (liftComp (Iso.refl (companionHom (MonoidalCategory.associator a.cell b.cell c.cell).inv))
        (liftTensor (liftTensor u v) w)) (companionSquare (isOver_assocOneIso_inv H L M)).hom := by
  have k := companionSquare_naturality (isOver_assocOneIso_inv (companionHom φ) (companionHom ψ)
    (companionHom χ)) (isOver_assocOneIso_inv H L M)
    (corresponds_tensorAssoc_map₂ (X := ((a, b), c)) (Y := ((a', b'), c'))
      (f := (companionHom φ ×ₘ companionHom ψ) ×ₘ companionHom χ) (g := (H ×ₘ L) ×ₘ M)
      ((u.hom ×ₘ v.hom) ×ₘ w.hom)).flip
  refine IsCoherent.of_comp (((isCoherent_self u).tensor ((isCoherent_self v).tensor
    (isCoherent_self w))).whiskerRight (Iso.refl _)) ?_
  exact k ▸ (isCoherent_assocSquare_inv_companion φ ψ χ).comp
    ((((isCoherent_self u).tensor (isCoherent_self v)).tensor (isCoherent_self w)).whiskerLeft
      (Iso.refl _))

variable (H L M) [CellIso H] [CellIso H'] [CellIso L] [CellIso L'] [CellIso M]

instance : CellIso ((reversedAssociator C).tensorHom H L) :=
  inferInstanceAs (CellIso ((tensorAssociator C).tensorHom L H))

instance : CellIso ((reversedAssociator C).assocApp a b c) :=
  ⟨(MonoidalCategory.associator c.cell b.cell a.cell).inv, Iso.refl _⟩

instance (x : H ≅ H') (y : L ≅ L') [IsComparison x.hom] [IsComparison y.hom] :
    IsComparison ((reversedAssociator C).tensorHomIso x y).hom :=
  inferInstanceAs (IsComparison ((tensorAssociator C).tensorHomIso y x).hom)

instance : IsComparison ((reversedAssociator C).tensorIdIso a b).hom :=
  inferInstanceAs (IsComparison ((tensorAssociator C).tensorIdIso b a).hom)

instance {a'' b'' : HomotopyTwoCategory C} (H₂ : a' ⟶ a'') (L₂ : b' ⟶ b'') [CellIso H₂]
    [CellIso L₂] : IsComparison (tensorator (reversedAssociator C).tensor H H₂ L L₂).hom :=
  inferInstanceAs (IsComparison (tensorator (tensorAssociator C).tensor L L₂ H H₂).hom)

instance : IsComparison ((reversedAssociator C).assocNat H L M).hom :=
  ⟨isCoherent_assocSquare_inv CellIso.iso CellIso.iso CellIso.iso⟩

instance {x y z w p x' y' z' w' p' : HomotopyTwoCategory C} (f₁ : x ⟶ y) (f₂ : y ⟶ z) (f₃ : z ⟶ w)
    (g₁ : x ⟶ p) (g₂ : p ⟶ w) (f₁' : x' ⟶ y') (f₂' : y' ⟶ z') (f₃' : z' ⟶ w') (g₁' : x' ⟶ p')
    (g₂' : p' ⟶ w') [CellIso f₁] [CellIso f₂] [CellIso f₃] [CellIso g₁] [CellIso g₂] [CellIso f₁']
    [CellIso f₂'] [CellIso f₃'] [CellIso g₁'] [CellIso g₂'] (π : f₁ ≫ f₂ ≫ f₃ ≅ g₁ ≫ g₂)
    (π' : f₁' ≫ f₂' ≫ f₃' ≅ g₁' ≫ g₂') [IsComparison π.hom] [IsComparison π'.hom] :
    IsComparison ((reversedAssociator C).tensorIso3 π π').hom :=
  inferInstanceAs (IsComparison ((tensorAssociator C).tensorIso3 π' π).hom)

instance {d : HomotopyTwoCategory C} : IsComparison ((reversedPentagonator C).app a b c d).hom :=
  ⟨isCoherent_eqToIso (pentagon_inv_tensorHom d.cell c.cell b.cell a.cell) _ _⟩

end

/-! ### The unit -/

section

variable (C) in
/-- The unit of the reversed tensor product, with the unitors exchanged. -/
def reversedUnit : TensorUnit (reversedAssociator C) where
  unit := tensorUnit C
  leftUnitor := Pseudofunctor.copyEquivalence
    (F := (Prod.sectL (HomotopyTwoCategory C) (tensorUnit C)).toPseudofunctor.comp (tensor C))
    (mapId' := ((Prod.sectR (tensorUnit C) (HomotopyTwoCategory C)).toPseudofunctor.comp
      (reversedTensor C)).mapId)
    (mapComp' := ((Prod.sectR (tensorUnit C) (HomotopyTwoCategory C)).toPseudofunctor.comp
      (reversedTensor C)).mapComp)
    (fun _ => rfl) (fun f g => Iso.ext (congrArg (fun i => (tensor C).map₂ (𝟙 (f ≫ g) ×ₘ i) ≫
      ((tensor C).mapComp (f ×ₘ 𝟙 (tensorUnit C)) (g ×ₘ 𝟙 (tensorUnit C))).hom)
        unitors_inv_equal.symm)) (rightUnitor C)
  rightUnitor := Pseudofunctor.copyEquivalence
    (F := (Prod.sectR (tensorUnit C) (HomotopyTwoCategory C)).toPseudofunctor.comp (tensor C))
    (mapId' := ((Prod.sectL (HomotopyTwoCategory C) (tensorUnit C)).toPseudofunctor.comp
      (reversedTensor C)).mapId)
    (mapComp' := ((Prod.sectL (HomotopyTwoCategory C) (tensorUnit C)).toPseudofunctor.comp
      (reversedTensor C)).mapComp)
    (fun _ => rfl) (fun f g => Iso.ext (congrArg (fun i => (tensor C).map₂ (i ×ₘ 𝟙 (f ≫ g)) ≫
      ((tensor C).mapComp (𝟙 (tensorUnit C) ×ₘ f) (𝟙 (tensorUnit C) ×ₘ g)).hom)
        unitors_inv_equal)) (leftUnitor C)

variable {a b : HomotopyTwoCategory C} (H : a ⟶ b) [CellIso H]

instance : CellIso ((reversedUnit C).lApp a) :=
  inferInstanceAs (CellIso ((unitWithUnitors C).rApp a))

instance : CellIso ((reversedUnit C).rApp a) :=
  inferInstanceAs (CellIso ((unitWithUnitors C).lApp a))

instance : IsComparison ((reversedUnit C).lNat H).hom :=
  inferInstanceAs (IsComparison ((unitWithUnitors C).rNat H).hom)

instance : IsComparison ((reversedUnit C).rNat H).hom :=
  inferInstanceAs (IsComparison ((unitWithUnitors C).lNat H).hom)

end

/-! ### The 2-unitors -/

section

open MonoidalCategory

variable {A : Type*} [Category A] [MonoidalCategory A] (x y : A)

/-- The right unitor of a tensor product, with the inverse associator. -/
theorem rightUnitor_inv_tensorHom :
    𝟙 y ⊗ₘ (ρ_ x).hom = (α_ y x (𝟙_ A)).inv ≫ (ρ_ (y ⊗ x)).hom := by
  simp

/-- The triangle identity, with the inverse associator. -/
theorem triangle_inv_tensorHom :
    𝟙 y ⊗ₘ (λ_ x).hom = (α_ y (𝟙_ A) x).inv ≫ ((ρ_ y).hom ⊗ₘ 𝟙 x) := by
  simp

/-- The left unitor of a tensor product, with the inverse associator. -/
theorem leftUnitor_inv_tensorHom :
    (λ_ (y ⊗ x)).hom = (α_ (𝟙_ A) y x).inv ≫ ((λ_ y).hom ⊗ₘ 𝟙 x) := by
  simp

end

variable (C) in
/-- The 2-unitors of the reversed tensor product. -/
def reversedTwoUnitors : TwoUnitors (reversedUnit C) where
  lambda A B := (liftTensor (companionId B) (Iso.refl _)).symm ≪≫
    eqToIso (congrArg companionHom (rightUnitor_inv_tensorHom A.cell B.cell)) ≪≫
      liftComp (Iso.refl _) (Iso.refl _)
  lambda_naturality f g := Fits.modification
    ((fits_idNat g).tensorNat (fits_refl (isOver_rightUnitorOne f)))
    ((fits_refl (isOver_assocOneIso_inv g f (𝟙 (tensorUnit C)))).paste
      (fits_refl (isOver_rightUnitorOne ((tensor C).map (g ×ₘ f)))))
    (rightUnitor_inv_tensorHom _ _) (rightUnitor_inv_tensorHom _ _)
    ((Iso.eq_inv_comp _).2 (swapTensor_cancelUnit ..).symm)
  mu A B := (liftTensor (companionId B) (Iso.refl _)).symm ≪≫
    eqToIso (congrArg companionHom (triangle_inv_tensorHom A.cell B.cell)) ≪≫
      liftComp (Iso.refl _) (liftTensor (Iso.refl _) (companionId A))
  mu_naturality f g := Fits.modification
    ((fits_idNat g).tensorNat (fits_refl (isOver_leftUnitorOne f)))
    ((fits_refl (isOver_assocOneIso_inv g (𝟙 (tensorUnit C)) f)).paste
      ((fits_refl (isOver_rightUnitorOne g)).tensorNat (fits_idNat f)))
    (triangle_inv_tensorHom _ _) (triangle_inv_tensorHom _ _)
    ((Iso.eq_inv_comp _).2 (triangle_cancelUnit ..).symm)
  rho A B := (Iso.refl _).symm ≪≫
    eqToIso (congrArg companionHom (leftUnitor_inv_tensorHom A.cell B.cell)) ≪≫
      liftComp (Iso.refl _) (liftTensor (Iso.refl _) (companionId A))
  rho_naturality f g := Fits.modification
    (fits_refl (isOver_leftUnitorOne ((tensor C).map (g ×ₘ f))))
    ((fits_refl (isOver_assocOneIso_inv (𝟙 (tensorUnit C)) g f)).paste
      ((fits_refl (isOver_leftUnitorOne g)).tensorNat (fits_idNat f)))
    (leftUnitor_inv_tensorHom _ _) (leftUnitor_inv_tensorHom _ _)
    ((Iso.eq_inv_comp _).2 (assocIso_cancelUnit ..).symm)

variable {a b : HomotopyTwoCategory C}

instance : IsComparison ((reversedTwoUnitors C).leftApp a b).hom :=
  ⟨(isCoherent_eqToIso (rightUnitor_inv_tensorHom a.cell b.cell) _ _).inv⟩

instance : IsComparison ((reversedTwoUnitors C).middleApp a b).hom :=
  ⟨(isCoherent_eqToIso (triangle_inv_tensorHom a.cell b.cell) _ _).inv⟩

instance : IsComparison ((reversedTwoUnitors C).rightApp a b).hom :=
  ⟨(isCoherent_eqToIso (leftUnitor_inv_tensorHom a.cell b.cell) _ _).inv⟩

variable (C) in
set_option synthInstance.maxSize 1000 in
/-- The homotopy 2-category with the reversed tensor product is a monoidal bicategory. -/
def reversedMonoidalBicategory : MonoidalBicategory (HomotopyTwoCategory C) where
  __ := reversedAssociator C
  pentagonator := reversedPentagonator C
  associahedron _ _ _ _ _ := IsComparison.eq inferInstance inferInstance
  tensorUnit := reversedUnit C
  twoUnitors := reversedTwoUnitors C
  unitPrism₂ _ _ _ := IsComparison.eq inferInstance inferInstance
  unitPrism₃ _ _ _ := IsComparison.eq inferInstance inferInstance

end StatementNotions.HomotopyTwoCategory
