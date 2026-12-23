/-
The bimonoid attached to a cocommutative comonoid and an oplax braided functor (Ševera).
-/
import Canon.Lemmas.Quantization.OplaxComonoid
import Mathlib.CategoryTheory.Monoidal.Bimon_

/-!
# Bimonoids from oplax braided functors

Let `F` be an oplax braided functor and `M` a cocommutative comonoid.  If `F M ⟶ 𝟙` and the maps
`F ((X ⊗ M) ⊗ Y) ⟶ F (X ⊗ M) ⊗ F (M ⊗ Y)` are invertible, then `F (M ⊗ M)` is a bimonoid: its
comultiplication is that of the comonoid `M ⊗ M`, and its product forgets the middle factor of
`F ((M ⊗ M) ⊗ M)`.  This is the construction of P. Ševera, *Quantization of Lie bialgebras
revisited*, Theorem 1.

## Main definitions

* `CategoryTheory.Quantization.split`: the map that splits the middle comonoid in two.
* `CategoryTheory.Quantization.mul`, `CategoryTheory.Quantization.one`: product and unit.
* `CategoryTheory.Quantization.coinvariantBimon`: the bimonoid `F (M ⊗ M)`.

## Main results

* `CategoryTheory.Quantization.split_natural`: naturality of `split`.
* `CategoryTheory.Quantization.split_mul`: the product after splitting forgets the middle factor.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
open scoped ComonObj MonObj

namespace CategoryTheory.Quantization

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [BraidedCategory D]
  (F : C ⥤ D) [F.OplaxMonoidal] (M : C) [ComonObj M]

attribute [local instance] Functor.obj.instComonObj

/-- The map that doubles the middle factor and then separates the two copies. -/
def split (X Y : C) : F.obj ((X ⊗ M) ⊗ Y) ⟶ F.obj (X ⊗ M) ⊗ F.obj (M ⊗ Y) :=
  F.map ((X ◁ Δ[M]) ▷ Y ≫ (α_ X M M).inv ▷ Y ≫ (α_ (X ⊗ M) M Y).hom) ≫ δ F (X ⊗ M) (M ⊗ Y)

omit [BraidedCategory C] [BraidedCategory D] in
variable {M} in
/-- Splitting is natural in the two outer factors. -/
@[reassoc]
theorem split_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (f ▷ M ⊗ₘ g) ≫ split F M X' Y' =
      split F M X Y ≫ (F.map (f ▷ M) ⊗ₘ F.map (M ◁ g)) := by
  simp only [split, Category.assoc, δ_natural, ← Functor.map_comp_assoc]
  congr 2
  rw [← tensorHom_id (X ◁ Δ[M]), ← tensorHom_id (X' ◁ Δ[M]), tensorHom_comp_tensorHom_assoc,
    ← whisker_exchange, Category.comp_id, ← tensorHom_id ((α_ X M M).inv),
    ← tensorHom_id ((α_ X' M M).inv), tensorHom_comp_tensorHom_assoc, Category.assoc,
    associator_inv_naturality_left, Category.comp_id, ← id_tensorHom M g, ← associator_naturality,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp]
  simp

/-- Forgetting the middle factor. -/
def forgetMiddle : (M ⊗ M) ⊗ M ⟶ M ⊗ M :=
  (M ◁ ε[M] ≫ (ρ_ M).hom) ▷ M

/-- The product on `F (M ⊗ M)`: split backwards, then forget the middle factor. -/
noncomputable def mul [IsIso (split F M M M)] :
    F.obj (M ⊗ M) ⊗ F.obj (M ⊗ M) ⟶ F.obj (M ⊗ M) :=
  inv (split F M M M) ≫ F.map (forgetMiddle M)

/-- The unit of `F (M ⊗ M)`: the comultiplication of `M` seen on `𝟙 ≅ F M`. -/
noncomputable def one [IsIso ε[F.obj M]] : 𝟙_ D ⟶ F.obj (M ⊗ M) :=
  inv ε[F.obj M] ≫ F.map Δ[M]

omit [BraidedCategory C] [BraidedCategory D] in
/-- The product after splitting forgets the middle factor. -/
@[reassoc]
theorem split_mul [IsIso (split F M M M)] :
    split F M M M ≫ mul F M = F.map (forgetMiddle M) :=
  IsIso.hom_inv_id_assoc _ _

omit [BraidedCategory C] [BraidedCategory D] in
/-- The two ways of splitting four factors in three agree. -/
theorem split_split :
    split F M (M ⊗ M) M ≫ split F M M M ▷ F.obj (M ⊗ M) ≫ (α_ _ _ _).hom =
      F.map (α_ (M ⊗ M) M M).hom ≫ split F M M (M ⊗ M) ≫
        F.obj (M ⊗ M) ◁ (F.map (α_ M M M).inv ≫ split F M M M) := by
  simp only [split, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    δ_natural_left_assoc, δ_natural_right_assoc, Functor.map_comp, associativity]
  simp only [← Functor.map_comp_assoc]
  congr 2
  calc
    _ = 𝟙 _ ⊗≫ ((M ⊗ M) ◁ Δ[M] ≫ (M ◁ Δ[M]) ▷ (M ⊗ M)) ▷ M ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((M ◁ Δ[M]) ▷ M ≫ (M ⊗ M ⊗ M) ◁ Δ[M]) ▷ M ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

omit [BraidedCategory C] [BraidedCategory D] in
/-- The product is associative. -/
theorem mul_assoc' [IsIso (split F M M M)] [IsIso (split F M (M ⊗ M) M)] :
    mul F M ▷ F.obj (M ⊗ M) ≫ mul F M =
      (α_ _ _ _).hom ≫ F.obj (M ⊗ M) ◁ mul F M ≫ mul F M := by
  have h : split F M (M ⊗ M) M ≫ F.map (forgetMiddle M) ▷ F.obj (M ⊗ M) =
      F.map (forgetMiddle M ▷ M) ≫ split F M M M := by
    have h0 := split_natural F (M := M) (M ◁ ε[M] ≫ (ρ_ M).hom) (𝟙 M)
    simp only [tensorHom_id, whiskerLeft_id, Functor.map_id] at h0
    exact h0.symm
  have h' : split F M M (M ⊗ M) ≫ F.obj (M ⊗ M) ◁ (F.map (α_ M M M).inv ≫
      F.map (forgetMiddle M)) =
      F.map ((M ⊗ M) ◁ (ε[M] ▷ M ≫ (λ_ M).hom)) ≫ split F M M M := by
    have h0 := split_natural F (M := M) (𝟙 M) (ε[M] ▷ M ≫ (λ_ M).hom)
    simp only [id_whiskerRight, Functor.map_id, id_tensorHom] at h0
    rw [h0, ← Functor.map_comp]
    congr 3
    simp only [forgetMiddle]
    monoidal
  rw [← cancel_epi (split F M M M ▷ F.obj (M ⊗ M)), ← cancel_epi (split F M (M ⊗ M) M)]
  rw [← comp_whiskerRight_assoc, split_mul, reassoc_of% h, split_mul,
    reassoc_of% (split_split F M), ← whiskerLeft_comp_assoc, Category.assoc, split_mul,
    reassoc_of% h', split_mul, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  simp only [forgetMiddle]
  calc
    _ = 𝟙 _ ⊗≫ (M ◁ ε[M] ≫ (ρ_ M).hom) ▷ M ▷ M ⊗≫ M ◁ ε[M] ▷ M ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (M ◁ (ε[M] ▷ M ≫ 𝟙_ C ◁ ε[M])) ▷ M ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (M ◁ (M ◁ ε[M] ≫ ε[M] ▷ 𝟙_ C)) ▷ M ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

omit [BraidedCategory C] [BraidedCategory D] in
/-- The unit is a left unit. -/
theorem one_mul' [IsIso (split F M M M)] [IsIso ε[F.obj M]] :
    one F M ▷ F.obj (M ⊗ M) ≫ mul F M = (λ_ _).hom := by
  have h1 : F.map (Δ[M] ▷ M ≫ (α_ M M M).hom) ≫ δ F M (M ⊗ M) ≫ F.map Δ[M] ▷ F.obj (M ⊗ M) =
      F.map (Δ[M] ▷ M) ≫ split F M M M := by
    simp only [split, δ_natural_left, ← Functor.map_comp_assoc]
    congr 2
    calc
      _ = 𝟙 _ ⊗≫ (Δ[M] ≫ Δ[M] ▷ M) ▷ M ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Δ[M] ≫ M ◁ Δ[M] ≫ (α_ M M M).inv) ▷ M ⊗≫ 𝟙 _ := by
        rw [ComonObj.comul_assoc_flip]
      _ = _ := by monoidal
  have h2 : F.map (Δ[M] ▷ M ≫ (α_ M M M).hom) ≫ δ F M (M ⊗ M) ≫
      ε[F.obj M] ▷ F.obj (M ⊗ M) = (λ_ _).inv := by
    simp only [Functor.obj.ε_def, comp_whiskerRight]
    rw [δ_natural_left_assoc, ← Functor.map_comp_assoc, left_unitality]
    congr 2
    calc
      _ = 𝟙 _ ⊗≫ (Δ[M] ≫ ε[M] ▷ M) ▷ M ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ComonObj.counit_comul]; monoidal
  set p := F.map (Δ[M] ▷ M ≫ (α_ M M M).hom) ≫ δ F M (M ⊗ M) with hp
  have e : p = (λ_ _).inv ≫ inv ε[F.obj M] ▷ F.obj (M ⊗ M) := by
    rw [← h2, hp, Category.assoc, Category.assoc, ← comp_whiskerRight, IsIso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  have h3 : p ≫ F.map Δ[M] ▷ F.obj (M ⊗ M) ≫ mul F M = 𝟙 _ := by
    rw [hp, Category.assoc, reassoc_of% h1, split_mul, ← Functor.map_comp, ← F.map_id]
    congr 1
    calc
      _ = (Δ[M] ≫ M ◁ ε[M]) ▷ M ≫ (ρ_ M).hom ▷ M := by simp only [forgetMiddle, comp_whiskerRight, Category.assoc]
      _ = _ := by rw [ComonObj.comul_counit, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  rw [e, Category.assoc, ← comp_whiskerRight_assoc] at h3
  rw [one, ← cancel_epi (λ_ (F.obj (M ⊗ M))).inv, h3, Iso.inv_hom_id]

omit [BraidedCategory C] [BraidedCategory D] in
/-- The unit is a right unit. -/
theorem mul_one' [IsIso (split F M M M)] [IsIso ε[F.obj M]] :
    F.obj (M ⊗ M) ◁ one F M ≫ mul F M = (ρ_ _).hom := by
  have h1 : F.map (M ◁ Δ[M] ≫ (α_ M M M).inv) ≫ δ F (M ⊗ M) M ≫
      F.obj (M ⊗ M) ◁ F.map Δ[M] = F.map (M ◁ Δ[M] ≫ (α_ M M M).inv) ≫ split F M M M := by
    simp only [split, δ_natural_right, ← Functor.map_comp_assoc]
    congr 2
    calc
      _ = 𝟙 _ ⊗≫ M ◁ (Δ[M] ≫ M ◁ Δ[M]) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ M ◁ (Δ[M] ≫ Δ[M] ▷ M ≫ (α_ M M M).hom) ⊗≫ 𝟙 _ := by
        rw [ComonObj.comul_assoc]
      _ = _ := by monoidal
  have h2 : F.map (M ◁ Δ[M] ≫ (α_ M M M).inv) ≫ δ F (M ⊗ M) M ≫
      F.obj (M ⊗ M) ◁ ε[F.obj M] = (ρ_ _).inv := by
    simp only [Functor.obj.ε_def, MonoidalCategory.whiskerLeft_comp]
    rw [δ_natural_right_assoc, ← Functor.map_comp_assoc, right_unitality]
    congr 2
    calc
      _ = 𝟙 _ ⊗≫ M ◁ (Δ[M] ≫ M ◁ ε[M]) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ComonObj.comul_counit]; monoidal
  set p := F.map (M ◁ Δ[M] ≫ (α_ M M M).inv) ≫ δ F (M ⊗ M) M with hp
  have e : p = (ρ_ _).inv ≫ F.obj (M ⊗ M) ◁ inv ε[F.obj M] := by
    rw [← h2, hp, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      IsIso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  have h3 : p ≫ F.obj (M ⊗ M) ◁ F.map Δ[M] ≫ mul F M = 𝟙 _ := by
    rw [hp, Category.assoc, reassoc_of% h1, split_mul, ← Functor.map_comp, ← F.map_id]
    congr 1
    simp only [forgetMiddle]
    calc
      _ = M ◁ (Δ[M] ≫ ε[M] ▷ M) ≫ M ◁ (λ_ M).hom := by monoidal
      _ = _ := by rw [ComonObj.counit_comul, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        whiskerLeft_id]
  rw [e, Category.assoc, ← whiskerLeft_comp_assoc] at h3
  rw [one, ← cancel_epi (ρ_ (F.obj (M ⊗ M))).inv, h3, Iso.inv_hom_id]

variable {F M}

section

attribute [local instance] ComonObj.instTensorUnit

/-- The counit is a morphism of comonoids to the trivial one. -/
theorem isComonHom_counit {E : Type*} [Category E] [MonoidalCategory E] (A : E) [ComonObj A] :
    IsComonHom ε[A] :=
  (default : Comon.mk A ⟶ Comon.trivial E).isComonHom_hom

variable {A B X : C} [ComonObj A] [ComonObj B] [ComonObj X]

/-- Whiskering a morphism of comonoids on the left gives a morphism of comonoids. -/
theorem isComonHom_whiskerLeft (g : A ⟶ B) [IsComonHom g] : IsComonHom (X ◁ g) :=
  (Comon.mk X ◁ (⟨g⟩ : Comon.mk A ⟶ Comon.mk B)).isComonHom_hom

/-- Whiskering a morphism of comonoids on the right gives a morphism of comonoids. -/
theorem isComonHom_whiskerRight {g : A ⟶ B} (hg : IsComonHom g) (X : C) [ComonObj X] :
    IsComonHom (g ▷ X) :=
  have := hg
  let f : Comon.mk A ⟶ Comon.mk B := ⟨g⟩
  (f ▷ Comon.mk X).isComonHom_hom

/-- The associator of comonoids is a morphism of comonoids. -/
theorem isComonHom_associator_hom : IsComonHom (α_ A B X).hom :=
  by
    have h := ((α_ (Comon.mk A) (Comon.mk B) (Comon.mk X)).hom).isComonHom_hom
    simp only [Comon.monoidal_associator_hom_hom] at h
    change IsComonHom ((𝟙 (A ⊗ B)) ▷ X ≫ (α_ A B X).hom ≫ A ◁ (𝟙 (B ⊗ X))) at h
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
    exact h

/-- The inverse associator of comonoids is a morphism of comonoids. -/
theorem isComonHom_associator_inv : IsComonHom (α_ A B X).inv :=
  by
    have h := ((α_ (Comon.mk A) (Comon.mk B) (Comon.mk X)).inv).isComonHom_hom
    simp only [Comon.monoidal_associator_inv_hom] at h
    change IsComonHom (A ◁ (𝟙 (B ⊗ X)) ≫ (α_ A B X).inv ≫ (𝟙 (A ⊗ B)) ▷ X) at h
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
    exact h

/-- The right unitor of a comonoid is a morphism of comonoids. -/
theorem isComonHom_rightUnitor : IsComonHom (ρ_ A).hom :=
  by
    have h := ((ρ_ (Comon.mk A)).hom).isComonHom_hom
    simp only [Comon.monoidal_rightUnitor_hom_hom] at h
    change IsComonHom (A ◁ (𝟙 (𝟙_ C)) ≫ (ρ_ A).hom) at h
    simp only [whiskerLeft_id, Category.id_comp] at h
    exact h

end

/-- Splitting in three is a morphism of comonoids. -/
theorem isComonHom_split (hF : IsBraidedOplax F) [IsCommComonObj M] :
    IsComonHom (split F M M M) := by
  have := isComonHom_comul M
  have := isComonHom_δ hF (M ⊗ M) (M ⊗ M)
  have h1 : IsComonHom ((M ◁ Δ[M]) ▷ M) := isComonHom_whiskerRight (isComonHom_whiskerLeft _) _
  have h2 : IsComonHom ((α_ M M M).inv ▷ M) := isComonHom_whiskerRight isComonHom_associator_inv _
  have h3 : IsComonHom (α_ (M ⊗ M) M M).hom := isComonHom_associator_hom
  unfold split
  infer_instance

/-- The product is a morphism of comonoids. -/
theorem isComonHom_mul (hF : IsBraidedOplax F) [IsCommComonObj M] [IsIso (split F M M M)] :
    IsComonHom (mul F M) := by
  have := isComonHom_split hF (M := M)
  let _ := ComonObj.instTensorUnit C
  have : IsComonHom (forgetMiddle M) := by
    have : IsComonHom ε[M] := isComonHom_counit M
    have h1 : IsComonHom (M ◁ ε[M]) := isComonHom_whiskerLeft _
    have h2 : IsComonHom (ρ_ M).hom := isComonHom_rightUnitor
    have : IsComonHom (M ◁ ε[M] ≫ (ρ_ M).hom) := inferInstance
    exact isComonHom_whiskerRight this _
  unfold mul
  infer_instance

attribute [local instance] ComonObj.instTensorUnit

omit [BraidedCategory D] in
/-- The unit is a morphism of comonoids. -/
theorem isComonHom_one [IsCommComonObj M] [IsIso ε[F.obj M]] : IsComonHom (one F M) := by
  have := isComonHom_comul M
  have : IsComonHom ε[F.obj M] := isComonHom_counit _
  unfold one
  infer_instance

variable (F M) in
/-- The bimonoid `F (M ⊗ M)` of an oplax braided functor `F` and a cocommutative comonoid `M`. -/
@[instance_reducible]
noncomputable def coinvariantBimon (hF : IsBraidedOplax F) [IsCommComonObj M]
    [IsIso (split F M M M)] [IsIso (split F M (M ⊗ M) M)] [IsIso ε[F.obj M]] :
    BimonObj (F.obj (M ⊗ M)) := by
  have hm := isComonHom_mul hF (M := M)
  have ho := isComonHom_one (F := F) (M := M)
  exact
  { one := one F M
    mul := mul F M
    one_mul := one_mul' F M
    mul_one := mul_one' F M
    mul_assoc := mul_assoc' F M
    toComonObj := inferInstance
    mul_comul := by
      rw [hm.hom_comul, Comon.tensorObj_comul, Category.assoc]
    one_comul := by
      rw [ho.hom_comul]
      simp [MonObj.tensorObj.one_def]
      rfl
    mul_counit := hm.hom_counit
    one_counit := by
      rw [ho.hom_counit]
      rfl }

end CategoryTheory.Quantization
