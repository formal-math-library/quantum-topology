/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.FusionTower.SectorHom
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The sector functor of a family of frames

Let `A` be an object of a unitary fusion category `C`, `N₀ = End_𝔇(𝟙)` the algebra of the tower of
`A`, and `P` a class of objects of `C` closed under the tensor product, each object `c` of which
carries a frame `Fr c`. Sending an object to the sector of its frame and a morphism to its matrix
in the two frames is a functor from the full subcategory on `P` to the sectors of `N₀`. It is
monoidal: the tensorator is the matrix of the identity from the product frame to the chosen frame
of the tensor product, the unit that of the identity from the unit frame. It is additive and
`ℂ`-linear, and faithful when the unit object is a retract of `A`.

## Main definitions and results

* `TensorCat.TowerFrame.sectIso`: the isomorphism of sectors of an isomorphism of `C`.
* `TensorCat.TowerFrame.tensorIso`, `TensorCat.TowerFrame.unitIso`: the product of the sectors of
  two frames is the sector of any frame of the tensor product, the unit sector is the sector of
  any frame of the unit object.
* `TensorCat.towerSect P Fr`: the sector functor of the family of frames `Fr`.
* `TensorCat.towerSect_monoidal`, `TensorCat.towerSect_additive`, `TensorCat.towerSect_linear`,
  `TensorCat.towerSect_faithful`.
* `TensorCat.towerSect_ε_comp_map_mat`, `TensorCat.towerSect_μ_comp_map_mat`: the matrices of a
  unit and a multiplication transported by the functor.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory Subfactor

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C}

namespace TowerFrame

/-- The isomorphism of sectors of an isomorphism of `C`, in two frames. -/
noncomputable def sectIso {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (e : c ≅ d) :
    F.toSect ≅ G.toSect where
  hom := F.sectHom G e.hom
  inv := G.sectHom F e.inv
  hom_inv_id := by rw [← sectHom_comp, e.hom_inv_id, sectHom_id]
  inv_hom_id := by rw [← sectHom_comp, e.inv_hom_id, sectHom_id]

/-- Right whiskering of the morphism of sectors of a morphism of `C`, in product frames. -/
@[reassoc]
theorem sectHom_whiskerRight {c c' d : C} (F : TowerFrame A c) (F' : TowerFrame A c')
    (G : TowerFrame A d) (g : c ⟶ c') :
    F.sectHom F' g ▷ G.toSect ≫ (F'.tensorToSect G).hom =
      (F.tensorToSect G).hom ≫ (F.tensor G).sectHom (F'.tensor G) (g ▷ d) := by
  rw [← tensorHom_id, ← tensorHom_id, ← sectHom_id G, sectHom_tensorHom]

/-- Left whiskering of the morphism of sectors of a morphism of `C`, in product frames. -/
@[reassoc]
theorem sectHom_whiskerLeft {c d d' : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (G' : TowerFrame A d') (h : d ⟶ d') :
    F.toSect ◁ G.sectHom G' h ≫ (F.tensorToSect G').hom =
      (F.tensorToSect G).hom ≫ (F.tensor G).sectHom (F.tensor G') (c ◁ h) := by
  rw [← id_tensorHom, ← id_tensorHom, ← sectHom_id F, sectHom_tensorHom]

/-- The product of the sectors of two frames is the sector of any frame of the tensor product:
the matrix is that of the identity from the product frame. -/
noncomputable def tensorIso {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (H : TowerFrame A (c ⊗ d)) : F.toSect ⊗ G.toSect ≅ H.toSect :=
  F.tensorToSect G ≪≫ (F.tensor G).sectIso H (Iso.refl _)

/-- The unit sector is the sector of any frame of the unit object: the matrix is that of the
identity from the unit frame. -/
noncomputable def unitIso (H : TowerFrame A (𝟙_ C)) : 𝟙_ (Sect ℂ (towerAlg A)) ≅ H.toSect :=
  unitToSect A ≪≫ (unit A).sectIso H (Iso.refl _)

/-- The morphism of `F.tensorIso G H`: the comparison `F.tensorToSect G` followed by the morphism of
sectors of the identity from the product frame to `H`. -/
theorem tensorIso_hom {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (H : TowerFrame A (c ⊗ d)) :
    (F.tensorIso G H).hom = (F.tensorToSect G).hom ≫ (F.tensor G).sectHom H (𝟙 _) :=
  rfl

/-- The morphism of `unitIso H`: the comparison `unitToSect A` followed by the morphism of sectors
of the identity from the unit frame to `H`. -/
theorem unitIso_hom (H : TowerFrame A (𝟙_ C)) :
    (unitIso H).hom = (unitToSect A).hom ≫ (unit A).sectHom H (𝟙 _) :=
  rfl

/-- The tensorator followed by the morphism of sectors of a morphism out of the tensor product
is that morphism from the product frame. -/
theorem tensorIso_hom_comp_sectHom {c d e : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (H : TowerFrame A (c ⊗ d)) (K : TowerFrame A e) (m : c ⊗ d ⟶ e) :
    (F.tensorIso G H).hom ≫ H.sectHom K m =
      (F.tensorToSect G).hom ≫ (F.tensor G).sectHom K m := by
  rw [tensorIso_hom, Category.assoc, ← sectHom_comp, Category.id_comp]

/-- The unit followed by the morphism of sectors of a morphism out of the unit object is that
morphism from the unit frame. -/
theorem unitIso_hom_comp_sectHom {e : C} (H : TowerFrame A (𝟙_ C)) (K : TowerFrame A e)
    (η : 𝟙_ C ⟶ e) :
    (unitIso H).hom ≫ H.sectHom K η = (unitToSect A).hom ≫ (unit A).sectHom K η := by
  rw [unitIso_hom, Category.assoc, ← sectHom_comp, Category.id_comp]

/-- The tensorator is natural in the first variable. -/
theorem tensorIso_natural_left {c c' d : C} (F : TowerFrame A c) (F' : TowerFrame A c')
    (G : TowerFrame A d) (H : TowerFrame A (c ⊗ d)) (H' : TowerFrame A (c' ⊗ d)) (g : c ⟶ c') :
    F.sectHom F' g ▷ G.toSect ≫ (F'.tensorIso G H').hom =
      (F.tensorIso G H).hom ≫ H.sectHom H' (g ▷ d) := by
  rw [tensorIso_hom, tensorIso_hom, sectHom_whiskerRight_assoc, Category.assoc, ← sectHom_comp,
    ← sectHom_comp, Category.comp_id, Category.id_comp]

/-- The tensorator is natural in the second variable. -/
theorem tensorIso_natural_right {c d d' : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (G' : TowerFrame A d') (H : TowerFrame A (c ⊗ d)) (H' : TowerFrame A (c ⊗ d')) (h : d ⟶ d') :
    F.toSect ◁ G.sectHom G' h ≫ (F.tensorIso G' H').hom =
      (F.tensorIso G H).hom ≫ H.sectHom H' (c ◁ h) := by
  rw [tensorIso_hom, tensorIso_hom, sectHom_whiskerLeft_assoc, Category.assoc, ← sectHom_comp,
    ← sectHom_comp, Category.comp_id, Category.id_comp]

/-- The tensorator is associative. -/
theorem tensorIso_associativity {c d e : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (K : TowerFrame A e) (H₁ : TowerFrame A (c ⊗ d)) (H₂ : TowerFrame A ((c ⊗ d) ⊗ e))
    (H₃ : TowerFrame A (d ⊗ e)) (H₄ : TowerFrame A (c ⊗ d ⊗ e)) :
    (F.tensorIso G H₁).hom ▷ K.toSect ≫ (H₁.tensorIso K H₂).hom ≫
        H₂.sectHom H₄ (α_ c d e).hom =
      (α_ F.toSect G.toSect K.toSect).hom ≫ F.toSect ◁ (G.tensorIso K H₃).hom ≫
        (F.tensorIso H₃ H₄).hom := by
  have hl : (F.tensorIso G H₁).hom ▷ K.toSect ≫ (H₁.tensorIso K H₂).hom ≫
      H₂.sectHom H₄ (α_ c d e).hom =
      ((F.tensorToSect G).hom ▷ K.toSect ≫ ((F.tensor G).tensorToSect K).hom ≫
        ((F.tensor G).tensor K).sectHom (F.tensor (G.tensor K)) (α_ c d e).hom) ≫
        (F.tensor (G.tensor K)).sectHom H₄ (𝟙 _) := by
    rw [tensorIso_hom, tensorIso_hom, comp_whiskerRight, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, sectHom_whiskerRight_assoc, ← sectHom_comp,
      ← sectHom_comp, ← sectHom_comp]
    simp
  have hr : (α_ F.toSect G.toSect K.toSect).hom ≫ F.toSect ◁ (G.tensorIso K H₃).hom ≫
      (F.tensorIso H₃ H₄).hom =
      ((α_ F.toSect G.toSect K.toSect).hom ≫ F.toSect ◁ (G.tensorToSect K).hom ≫
        (F.tensorToSect (G.tensor K)).hom) ≫ (F.tensor (G.tensor K)).sectHom H₄ (𝟙 _) := by
    rw [tensorIso_hom, tensorIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, Category.assoc, sectHom_whiskerLeft_assoc, ← sectHom_comp]
    simp
  rw [hl, hr, tensorToSect_associator]

/-- The tensorator and the unit are compatible with the left unitor. -/
theorem tensorIso_left_unitality {c : C} (F : TowerFrame A c) (H₀ : TowerFrame A (𝟙_ C))
    (H : TowerFrame A (𝟙_ C ⊗ c)) :
    (λ_ F.toSect).hom =
      (unitIso H₀).hom ▷ F.toSect ≫ (H₀.tensorIso F H).hom ≫ H.sectHom F (λ_ c).hom := by
  rw [tensorToSect_leftUnitor, unitIso_hom, tensorIso_hom, comp_whiskerRight, Category.assoc,
    Category.assoc, sectHom_whiskerRight_assoc, ← sectHom_comp, ← sectHom_comp]
  simp

/-- The tensorator and the unit are compatible with the right unitor. -/
theorem tensorIso_right_unitality {c : C} (F : TowerFrame A c) (H₀ : TowerFrame A (𝟙_ C))
    (H : TowerFrame A (c ⊗ 𝟙_ C)) :
    (ρ_ F.toSect).hom =
      F.toSect ◁ (unitIso H₀).hom ≫ (F.tensorIso H₀ H).hom ≫ H.sectHom F (ρ_ c).hom := by
  rw [tensorToSect_rightUnitor, unitIso_hom, tensorIso_hom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, sectHom_whiskerLeft_assoc, ← sectHom_comp, ← sectHom_comp]
  simp

end TowerFrame

section Functor

variable (P : ObjectProperty C) [P.IsMonoidal]

/-- The sector functor of a family of frames of the objects of a full monoidal subcategory: an
object goes to the sector of its frame, a morphism to its matrix in the two frames. -/
noncomputable def towerSect (Fr : ∀ c : P.FullSubcategory, TowerFrame A c.obj) :
    P.FullSubcategory ⥤ Sect ℂ (towerAlg A) where
  obj c := (Fr c).toSect
  map g := (Fr _).sectHom (Fr _) g.hom
  map_id c := TowerFrame.sectHom_id (Fr c)
  map_comp g h := TowerFrame.sectHom_comp _ _ _ g.hom h.hom

variable {P} (Fr : ∀ c : P.FullSubcategory, TowerFrame A c.obj)

/-- The monoidal structure of the sector functor: the tensorator is the matrix of the identity
from the product frame, the unit that of the identity from the unit frame. -/
noncomputable def towerSectCore : (towerSect P Fr).CoreMonoidal where
  εIso := TowerFrame.unitIso (Fr (𝟙_ P.FullSubcategory))
  μIso c d := (Fr c).tensorIso (Fr d) (Fr (c ⊗ d))
  μIso_hom_natural_left {c c'} g d :=
    TowerFrame.tensorIso_natural_left (Fr c) (Fr c') (Fr d) (Fr (c ⊗ d)) (Fr (c' ⊗ d)) g.hom
  μIso_hom_natural_right {d d'} c h :=
    TowerFrame.tensorIso_natural_right (Fr c) (Fr d) (Fr d') (Fr (c ⊗ d)) (Fr (c ⊗ d')) h.hom
  associativity c d e :=
    TowerFrame.tensorIso_associativity (Fr c) (Fr d) (Fr e) (Fr (c ⊗ d)) (Fr ((c ⊗ d) ⊗ e))
      (Fr (d ⊗ e)) (Fr (c ⊗ d ⊗ e))
  left_unitality c :=
    TowerFrame.tensorIso_left_unitality (Fr c) (Fr (𝟙_ P.FullSubcategory))
      (Fr (𝟙_ P.FullSubcategory ⊗ c))
  right_unitality c :=
    TowerFrame.tensorIso_right_unitality (Fr c) (Fr (𝟙_ P.FullSubcategory))
      (Fr (c ⊗ 𝟙_ P.FullSubcategory))

/-- The sector functor is monoidal. -/
noncomputable instance towerSect_monoidal : (towerSect P Fr).Monoidal :=
  (towerSectCore Fr).toMonoidal

/-- The matrix of a morphism out of the unit object, transported by the sector functor and
composed with its unit: the matrix from the unit frame. This is the matrix in the field `unit` of
`Subfactor.SectorModel`. -/
theorem towerSect_ε_comp_map_mat {a : P.FullSubcategory} (η : 𝟙_ P.FullSubcategory ⟶ a) :
    (Functor.LaxMonoidal.ε (towerSect P Fr) ≫ (towerSect P Fr).map η).mat =
      (TowerFrame.unit A).intertwiner (Fr a) η.hom := by
  have h := TowerFrame.unitIso_hom_comp_sectHom (Fr (𝟙_ P.FullSubcategory)) (Fr a) η.hom
  exact (congrArg Sect.Hom.mat h).trans
    (Sect.mat_comp_of_isReindex (TowerFrame.isReindex_unitToSect_hom A) _)

/-- The matrix of a morphism out of a tensor product, transported by the sector functor and
composed with its tensorator: the matrix from the product frame. This is the matrix in the field
`mul` of `Subfactor.SectorModel`. -/
theorem towerSect_μ_comp_map_mat {a c d : P.FullSubcategory} (m : c ⊗ d ⟶ a) :
    (Functor.LaxMonoidal.μ (towerSect P Fr) c d ≫ (towerSect P Fr).map m).mat =
      ((Fr c).tensor (Fr d)).intertwiner (Fr a) m.hom := by
  have h := TowerFrame.tensorIso_hom_comp_sectHom (Fr c) (Fr d) (Fr (c ⊗ d)) (Fr a) m.hom
  exact (congrArg Sect.Hom.mat h).trans
    (Sect.mat_comp_of_isReindex (TowerFrame.isReindex_tensorToSect_hom (Fr c) (Fr d)) _)

/-- The sector functor is additive. -/
instance towerSect_additive : (towerSect P Fr).Additive where
  map_add {c d g h} := TowerFrame.sectHom_add (Fr c) (Fr d) g.hom h.hom

/-- The sector functor is `ℂ`-linear. -/
instance towerSect_linear : (towerSect P Fr).Linear ℂ where
  map_smul {c d} g r := TowerFrame.sectHom_smul (Fr c) (Fr d) r g.hom

omit [P.IsMonoidal] in
/-- The sector functor is faithful when the unit object is a retract of the tower object. -/
theorem towerSect_faithful (r : Retract (𝟙_ C) A) : (towerSect P Fr).Faithful where
  map_injective {c d} g h hgh := by
    ext
    exact TowerFrame.sectHom_injective r (Fr c) (Fr d) hgh

end Functor

end TensorCat
