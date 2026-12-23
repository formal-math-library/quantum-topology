/-
Comparisons of 1-morphisms that one isomorphism of 0-cells of a dicategory object gives.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorCoherence

/-!
# Comparisons of companions

There is only one comparison of two 1-morphisms that one isomorphism of 0-cells of a dicategory
object gives. All constraints of the homotopy 2-category and of its tensor product are such
comparisons, and so are their composites. This proves equations between them.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.IsComparison x`: the 2-morphism `x` is such a comparison.
* `StatementNotions.HomotopyTwoCategory.unitWithUnitors C`: the unit of the tensor product, with its
  unitors.

## Main results

* `StatementNotions.HomotopyTwoCategory.IsComparison.eq`: there is only one.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomotopyTwoCategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### Comparisons -/

section

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : HomotopyTwoCategory C}

/-- An isomorphism of 0-cells that gives the 1-morphism `H`, up to isomorphism. -/
class CellIso (H : a ⟶ b) where
  /-- The isomorphism of 0-cells. -/
  base : a.cell ⟶ b.cell
  /-- The isomorphism with the 1-morphism that it gives. -/
  iso : companionHom base ≅ H

/-- The 2-morphism `x` is the comparison of 1-morphisms that one isomorphism of 0-cells gives. -/
class IsComparison {H H' : a ⟶ b} [CellIso H] [CellIso H'] (x : H ⟶ H') : Prop where
  isCoherent : IsCoherent (CellIso.iso (H := H)) (CellIso.iso (H := H')) x

instance (φ : a.cell ⟶ b.cell) : CellIso (companionHom φ) := ⟨φ, Iso.refl _⟩

instance : CellIso (𝟙 a) := ⟨𝟙 _, companionId a⟩

instance (H : a ⟶ b) (L : b ⟶ c) [CellIso H] [CellIso L] : CellIso (H ≫ L) :=
  ⟨CellIso.base H ≫ CellIso.base L, liftComp CellIso.iso CellIso.iso⟩

variable {H H' H'' : a ⟶ b} [CellIso H] [CellIso H'] [CellIso H''] {L L' : b ⟶ c} [CellIso L]
  [CellIso L'] {M : c ⟶ d} [CellIso M]

/-- There is only one comparison of two given 1-morphisms. -/
theorem IsComparison.eq {x y : H ⟶ H'} (h : IsComparison x) (h' : IsComparison y) : x = y :=
  h.isCoherent.eq h'.isCoherent

instance : IsComparison (𝟙 H) := ⟨isCoherent_id⟩

instance (x : H ⟶ H') (y : H' ⟶ H'') [IsComparison x] [IsComparison y] : IsComparison (x ≫ y) :=
  ⟨IsComparison.isCoherent.comp IsComparison.isCoherent⟩

instance (y : L ⟶ L') [IsComparison y] : IsComparison (H ◁ y) :=
  ⟨IsComparison.isCoherent.whiskerLeft _⟩

instance (x : H ⟶ H') [IsComparison x] : IsComparison (x ▷ L) :=
  ⟨IsComparison.isCoherent.whiskerRight _⟩

instance (x : H ≅ H') [h : IsComparison x.hom] : IsComparison x.inv := ⟨h.isCoherent.inv⟩

instance (x : H ≅ H') (y : H' ≅ H'') [h : IsComparison x.hom] [h' : IsComparison y.hom] :
    IsComparison (x ≪≫ y).hom :=
  ⟨h.isCoherent.comp h'.isCoherent⟩

instance (x : H ≅ H') [h : IsComparison x.hom] : IsComparison x.symm.hom := ⟨h.isCoherent.inv⟩

instance : IsComparison (Iso.refl H).hom := ⟨isCoherent_id⟩

instance (y : L ≅ L') [IsComparison y.hom] : IsComparison (whiskerLeftIso H y).hom :=
  inferInstanceAs (IsComparison (H ◁ y.hom))

instance (x : H ≅ H') [IsComparison x.hom] : IsComparison (whiskerRightIso x L).hom :=
  inferInstanceAs (IsComparison (x.hom ▷ L))

instance : IsComparison (α_ H L M).hom := ⟨isCoherent_associator _ _ _⟩

instance : IsComparison (λ_ H).hom := ⟨isCoherent_leftUnitor _⟩

instance : IsComparison (ρ_ H).hom := ⟨isCoherent_rightUnitor _⟩

/-! ### Composites up to unitors and associators -/

open BicategoricalCoherence

instance : IsComparison (refl H).iso.hom := inferInstanceAs (IsComparison (Iso.refl H).hom)

instance [BicategoricalCoherence L L'] [IsComparison (iso (f := L) (g := L')).hom] :
    IsComparison (BicategoricalCoherence.whiskerLeft H L L').iso.hom :=
  inferInstanceAs (IsComparison (whiskerLeftIso H ⊗𝟙).hom)

instance [BicategoricalCoherence H H'] [IsComparison (iso (f := H) (g := H')).hom] :
    IsComparison (BicategoricalCoherence.whiskerRight H H' L).iso.hom :=
  inferInstanceAs (IsComparison (whiskerRightIso ⊗𝟙 L).hom)

instance {N : b ⟶ b} [CellIso N] [BicategoricalCoherence (𝟙 b) N]
    [IsComparison (iso (f := 𝟙 b) (g := N)).hom] : IsComparison (tensorRight H N).iso.hom :=
  inferInstanceAs (IsComparison ((ρ_ H).symm ≪≫ whiskerLeftIso H ⊗𝟙).hom)

instance {N : b ⟶ b} [CellIso N] [BicategoricalCoherence N (𝟙 b)]
    [IsComparison (iso (f := N) (g := 𝟙 b)).hom] : IsComparison (tensorRight' H N).iso.hom :=
  inferInstanceAs (IsComparison (whiskerLeftIso H ⊗𝟙 ≪≫ ρ_ H).hom)

instance [BicategoricalCoherence H H'] [IsComparison (iso (f := H) (g := H')).hom] :
    IsComparison (left H H').iso.hom :=
  inferInstanceAs (IsComparison (λ_ H ≪≫ ⊗𝟙).hom)

instance [BicategoricalCoherence H H'] [IsComparison (iso (f := H) (g := H')).hom] :
    IsComparison (left' H H').iso.hom :=
  inferInstanceAs (IsComparison (⊗𝟙 ≪≫ (λ_ H').symm).hom)

instance [BicategoricalCoherence H H'] [IsComparison (iso (f := H) (g := H')).hom] :
    IsComparison (right H H').iso.hom :=
  inferInstanceAs (IsComparison (ρ_ H ≪≫ ⊗𝟙).hom)

instance [BicategoricalCoherence H H'] [IsComparison (iso (f := H) (g := H')).hom] :
    IsComparison (right' H H').iso.hom :=
  inferInstanceAs (IsComparison (⊗𝟙 ≪≫ (ρ_ H').symm).hom)

instance {N : a ⟶ d} [CellIso N] [BicategoricalCoherence (H ≫ L ≫ M) N]
    [IsComparison (iso (f := H ≫ L ≫ M) (g := N)).hom] : IsComparison (assoc H L M N).iso.hom :=
  inferInstanceAs (IsComparison (α_ H L M ≪≫ ⊗𝟙).hom)

instance {N : a ⟶ d} [CellIso N] [BicategoricalCoherence N (H ≫ L ≫ M)]
    [IsComparison (iso (f := N) (g := H ≫ L ≫ M)).hom] : IsComparison (assoc' H L M N).iso.hom :=
  inferInstanceAs (IsComparison (⊗𝟙 ≪≫ (α_ H L M).symm).hom)

instance {N : a ⟶ b} [CellIso N] (x : H ⟶ H') (y : H'' ⟶ N) [BicategoricalCoherence H' H'']
    [IsComparison x] [IsComparison y] [IsComparison (iso (f := H') (g := H'')).hom] :
    IsComparison (x ⊗≫ y) :=
  inferInstanceAs (IsComparison (x ≫ ⊗𝟙.hom ≫ y))

end

/-! ### Tensor products -/

section

open TensorAssociator

variable {C : Dicategory smc.{u, v}} {a b c d a' b' c' : HomotopyTwoCategory C}

instance (H : a ⟶ a') (L : b ⟶ b') [CellIso H] [CellIso L] :
    CellIso ((tensorAssociator C).tensorHom H L) :=
  ⟨MonoidalCategory.tensorHom (CellIso.base H) (CellIso.base L),
    liftTensor CellIso.iso CellIso.iso⟩

instance : CellIso ((tensorAssociator C).assocApp a b c) :=
  ⟨(MonoidalCategory.associator a.cell b.cell c.cell).hom, Iso.refl _⟩

variable {H H' : a ⟶ a'} {L L' : b ⟶ b'} {M : c ⟶ c'} [CellIso H] [CellIso H'] [CellIso L]
  [CellIso L'] [CellIso M]

instance (x : H ≅ H') (y : L ≅ L') [h : IsComparison x.hom] [h' : IsComparison y.hom] :
    IsComparison ((tensorAssociator C).tensorHomIso x y).hom :=
  ⟨h.isCoherent.tensor h'.isCoherent⟩

instance : IsComparison ((tensorAssociator C).tensorIdIso a b).hom :=
  ⟨isCoherent_tensor_mapId a b⟩

instance {a'' b'' : HomotopyTwoCategory C} (H₂ : a' ⟶ a'') (L₂ : b' ⟶ b'') [CellIso H₂]
    [CellIso L₂] : IsComparison (tensorator (tensorAssociator C).tensor H H₂ L L₂).hom :=
  ⟨(isCoherent_tensor_mapComp CellIso.iso CellIso.iso CellIso.iso CellIso.iso).inv⟩

instance : IsComparison ((tensorAssociator C).assocNat H L M).hom :=
  ⟨isCoherent_assocNat CellIso.iso CellIso.iso CellIso.iso⟩

instance {x y z w p x' y' z' w' p' : HomotopyTwoCategory C} (f₁ : x ⟶ y) (f₂ : y ⟶ z) (f₃ : z ⟶ w)
    (g₁ : x ⟶ p) (g₂ : p ⟶ w) (f₁' : x' ⟶ y') (f₂' : y' ⟶ z') (f₃' : z' ⟶ w') (g₁' : x' ⟶ p')
    (g₂' : p' ⟶ w') [CellIso f₁] [CellIso f₂] [CellIso f₃] [CellIso g₁] [CellIso g₂] [CellIso f₁']
    [CellIso f₂'] [CellIso f₃'] [CellIso g₁'] [CellIso g₂'] (π : f₁ ≫ f₂ ≫ f₃ ≅ g₁ ≫ g₂)
    (π' : f₁' ≫ f₂' ≫ f₃' ≅ g₁' ≫ g₂') [IsComparison π.hom] [IsComparison π'.hom] :
    IsComparison ((tensorAssociator C).tensorIso3 π π').hom :=
  inferInstanceAs (IsComparison (whiskerLeftIso _ (tensorator (tensorAssociator C).tensor ..) ≪≫
    tensorator (tensorAssociator C).tensor f₁ _ f₁' _ ≪≫ (tensorAssociator C).tensorHomIso π π' ≪≫
      (tensorator (tensorAssociator C).tensor ..).symm).hom)

end

/-! ### Unitors -/

section

open TensorUnit

variable (C : Dicategory smc.{u, v})

/-- The unit of the tensor product, with its unitors. -/
def unitWithUnitors : TensorUnit (tensorAssociator C) :=
  ⟨tensorUnit C, leftUnitor C, rightUnitor C⟩

variable {C} {a b : HomotopyTwoCategory C} (H : a ⟶ b) [CellIso H]

instance : CellIso ((unitWithUnitors C).lApp a) :=
  ⟨(MonoidalCategory.leftUnitor a.cell).hom, Iso.refl _⟩

instance : CellIso ((unitWithUnitors C).rApp a) :=
  ⟨(MonoidalCategory.rightUnitor a.cell).hom, Iso.refl _⟩

instance : IsComparison ((unitWithUnitors C).lNat H).hom := ⟨isCoherent_leftUnitorNat CellIso.iso⟩

instance : IsComparison ((unitWithUnitors C).rNat H).hom := ⟨isCoherent_rightUnitorNat CellIso.iso⟩

end

end StatementNotions.HomotopyTwoCategory
