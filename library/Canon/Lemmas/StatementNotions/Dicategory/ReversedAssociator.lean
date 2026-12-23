/-
The reversed tensor product on the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionCoherence
import Canon.Lemmas.StatementNotions.Dicategory.CompanionTensor

/-!
# The reversed tensor product

On the homotopy 2-category of a dicategory object in symmetric monoidal categories, the factors of a
tensor product can be exchanged. The reversed product is associative up to equivalence, by the
inverses of the associators of 0-cells.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.reversedTensor C`: the tensor product of `Y` and `X`, as a
  pseudofunctor of `X` and `Y`.
* `StatementNotions.HomotopyTwoCategory.reversedAssociator C`: this product with its associator.
* `StatementNotions.HomotopyTwoCategory.reversedPentagonator C`: its pentagonator.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### The associator -/

variable {C : Dicategory smc.{u, v}} {a b c a' b' c' : HomotopyTwoCategory C}

variable (C) in
/-- The tensor product with its factors exchanged: `X` and `Y` have the product `Y ⊗ X`. -/
def reversedTensor : HomotopyTwoCategory C × HomotopyTwoCategory C ⥤ᵖ HomotopyTwoCategory C where
  obj X := (tensor C).obj (X.2, X.1)
  map f := (tensor C).map (f.2 ×ₘ f.1)
  map₂ η := (tensor C).map₂ (η.2 ×ₘ η.1)
  map₂_id f := (tensor C).map₂_id (f.2 ×ₘ f.1)
  map₂_comp {_ _ f g h} η θ := (tensor C).map₂_comp (f := f.2 ×ₘ f.1) (g := g.2 ×ₘ g.1)
    (h := h.2 ×ₘ h.1) (η.2 ×ₘ η.1) (θ.2 ×ₘ θ.1)
  mapId X := (tensor C).mapId (X.2, X.1)
  mapComp f g := (tensor C).mapComp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)
  map₂_whisker_left f g h η := (tensor C).map₂_whisker_left (f.2 ×ₘ f.1) (g := g.2 ×ₘ g.1)
    (h := h.2 ×ₘ h.1) (η.2 ×ₘ η.1)
  map₂_whisker_right {_ _ _ f g} η h := (tensor C).map₂_whisker_right (f := f.2 ×ₘ f.1)
    (g := g.2 ×ₘ g.1) (η.2 ×ₘ η.1) (h.2 ×ₘ h.1)
  map₂_associator f g h := (tensor C).map₂_associator (f.2 ×ₘ f.1) (g.2 ×ₘ g.1) (h.2 ×ₘ h.1)
  map₂_left_unitor f := (tensor C).map₂_left_unitor (f.2 ×ₘ f.1)
  map₂_right_unitor f := (tensor C).map₂_right_unitor (f.2 ×ₘ f.1)

/-- The inverse of the associator of 1-cells is over the inverses of the associators of 0-cells. -/
theorem isOver_assocOneIso_inv (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    IsOver (D := (tensor C).map (f ×ₘ (tensor C).map (g ×ₘ h)))
      (E := (tensor C).map ((tensor C).map (f ×ₘ g) ×ₘ h)) (α_ a.cell b.cell c.cell).inv
      (α_ a'.cell b'.cell c'.cell).inv (assocOneIso f.as g.as h.as).inv :=
  ⟨IsEqUpTo.isoInv (i := C.s₀.toFunctor.mapIso _) (assocOneIso_source ..),
    IsEqUpTo.isoInv (i := C.t₀.toFunctor.mapIso _) (assocOneIso_target ..)⟩

variable (C) in
/-- The transformation between the two reversed threefold products that the inverses of the
associators of 0-cells and of 1-cells give. -/
def reversedAssociatorTrans :
    tensorLeftAssoc (reversedTensor C) ⟶ tensorRightAssoc (reversedTensor C) where
  app X := companionHom (α_ X.2.cell X.1.2.cell X.1.1.cell).inv
  naturality f := companionSquare (isOver_assocOneIso_inv f.2 f.1.2 f.1.1)
  naturality_naturality {X Y f g} η := companionSquare_naturality _ _
    (corresponds_tensorAssoc_map₂ (X := ((X.2, X.1.2), X.1.1)) (Y := ((Y.2, Y.1.2), Y.1.1))
      (f := (f.2 ×ₘ f.1.2) ×ₘ f.1.1) (g := (g.2 ×ₘ g.1.2) ×ₘ g.1.1) ((η.2 ×ₘ η.1.2) ×ₘ η.1.1)).flip
  naturality_id X := companionSquare_unit _ (by
    have h := corresponds_tensorAssoc_mapId X.2 X.1.2 X.1.1
    rw [tensorRightAssoc_mapId] at h ⊢
    obtain ⟨x, y, hx, hy, j⟩ := h
    exact ⟨y, x, hy, hx, CellClasses.Joins.symm (φ := assocOneIso ..)
      (ψ := C.id₁.toFunctor.mapIso (MonoidalCategory.associator ..)) j⟩)
  naturality_comp {X Y Z} f g := companionSquare_split _ _ _ (by
    have w := IsEqUpTo.trans (assocOneIso_target f.2.as f.1.2.as f.1.1.as)
      (assocOneIso_source g.2.as g.1.2.as g.1.1.as).symm
    have h := corresponds_tensorAssoc_mapComp (X := ((X.2, X.1.2), X.1.1))
      (Y := ((Y.2, Y.1.2), Y.1.1)) (Z := ((Z.2, Z.1.2), Z.1.1)) ((f.2 ×ₘ f.1.2) ×ₘ f.1.1)
      ((g.2 ×ₘ g.1.2) ×ₘ g.1.1) w
    rw [tensorRightAssoc_mapComp] at h ⊢
    obtain ⟨x, y, hx, hy, j⟩ := h
    exact ⟨y, x, hy, hx, CellClasses.Joins.symm (φ := assocOneIso ..)
      (ψ := C.hcomp.toFunctor.mapIso (StrictPullback.isoMk (x := ⟨_, _, w.left⟩)
        (y := ⟨_, _, w.right⟩) (assocOneIso ..) (assocOneIso ..) (w.comm _ _))) j⟩)

variable (C) in
/-- The reversed tensor product with its associator, which the inverses of the associators of
0-cells give. -/
def reversedAssociator : TensorAssociator (HomotopyTwoCategory C) where
  tensor := reversedTensor C
  associator := equivalenceOfIso (reversedAssociatorTrans C)
    (fun X => (α_ X.2.cell X.1.2.cell X.1.1.cell).symm) (fun _ => rfl)

/-! ### The pentagonator -/

section

variable {A : Type*} [Category A] [MonoidalCategory A]

/-- The pentagon identity of inverse associators, with tensor products of isomorphisms. -/
theorem pentagon_inv_tensorHom (w x y z : A) :
    (𝟙 w ⊗ₘ (α_ x y z).inv) ≫ (α_ w (x ⊗ y) z).inv ≫ ((α_ w x y).inv ⊗ₘ 𝟙 z) =
      (α_ w x (y ⊗ z)).inv ≫ (α_ (w ⊗ x) y z).inv := by
  simp

/-- The inverse associators of tensor decompositions satisfy the pentagon identity. -/
theorem assocIso_pentagon_inv {d e f g de ef fg d_e_f d_ef ef_g e_fg p q r s t : A}
    (t₁ : p ≅ d_e_f ⊗ g) (t₂ : d_e_f ≅ de ⊗ f) (t₃ : de ≅ d ⊗ e) (t₄ : d_ef ≅ d ⊗ ef)
    (t₅ : ef ≅ e ⊗ f) (t₆ : q ≅ d_ef ⊗ g) (t₇ : r ≅ d ⊗ ef_g) (t₈ : ef_g ≅ ef ⊗ g)
    (t₉ : e_fg ≅ e ⊗ fg) (t₁₀ : fg ≅ f ⊗ g) (t₁₁ : s ≅ d ⊗ e_fg) (t₁₂ : t ≅ de ⊗ fg) :
    (t₁₁.hom ≫ (𝟙 d ⊗ₘ (assocIso t₈ t₅ t₉ t₁₀).inv) ≫ t₇.inv) ≫ (assocIso t₆ t₄ t₇ t₈).inv ≫
      (t₆.hom ≫ ((assocIso t₂ t₃ t₄ t₅).inv ⊗ₘ 𝟙 g) ≫ t₁.inv) =
    (assocIso t₁₂ t₃ t₁₁ t₉).inv ≫ (assocIso t₁ t₂ t₁₂ t₁₀).inv := by
  simp [assocIso, ← MonoidalCategory.whisker_exchange_assoc]

end

variable (C) in
/-- The pentagonator of the reversed tensor product. -/
def reversedPentagonator : Pentagonator (reversedAssociator C) where
  app A B X D := (liftComp (liftTensor (companionId D) (Iso.refl _))
      (liftComp (Iso.refl _) (liftTensor (Iso.refl _) (companionId A)))).symm ≪≫
    eqToIso (congrArg companionHom (pentagon_inv_tensorHom D.cell X.cell B.cell A.cell)) ≪≫
      liftComp (Iso.refl _) (Iso.refl _)
  naturality f g h k := Fits.modification
    (((fits_idNat k).tensorNat (fits_refl (isOver_assocOneIso_inv h g f))).paste
      ((fits_refl (isOver_assocOneIso_inv k ((tensor C).map (h ×ₘ g)) f)).paste
        ((fits_refl (isOver_assocOneIso_inv k h g)).tensorNat (fits_idNat f))))
    ((fits_refl (isOver_assocOneIso_inv k h ((tensor C).map (g ×ₘ f)))).paste
      (fits_refl (isOver_assocOneIso_inv ((tensor C).map (k ×ₘ h)) g f)))
    (pentagon_inv_tensorHom _ _ _ _) (pentagon_inv_tensorHom _ _ _ _)
    (assocIso_pentagon_inv ..)

end StatementNotions.HomotopyTwoCategory
