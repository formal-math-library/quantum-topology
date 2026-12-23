import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.OddPart
import Canon.Other.Proofs.Lemmas.Category.Unitary.IsometrySplit

/-!
# The product of the extension by the odd objects

The product of two objects of the extension is the ambient product, of which only the part coming
from `B` is kept between the odd parts of the factors. It is the range of a natural self-adjoint
idempotent, split by an isometry. Statements natural in objects of the extension are checked on
objects coming from `B` and on odd objects.

## Main definitions

* `Canon.OddAmbient.prodProj`: the idempotent cutting out the product.
* `Canon.OddAmbient.prodObj`, `Canon.OddAmbient.prodι`, `Canon.OddAmbient.prodπ`: its splitting.
* `Canon.OddAmbient.prodHom`: the product of morphisms.

## Main results

* `Canon.OddAmbient.hom_ext_homogeneous`
* `Canon.OddAmbient.inExtension_prodObj`
-/

open CategoryTheory MonoidalCategory Limits
open scoped ZeroObject

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

/-- An object is homogeneous if it comes from `B` or is odd. -/
def IsHomogeneous (X : A.carrier) : Prop :=
  A.even.prop X ∨ A.IsOdd X

theorem oddProj_of_prop {X : A.carrier} (hX : A.even.prop X) : A.oddProj X = 0 := by
  simp [oddProj, A.evenProj_of_prop hX]

theorem oddProj_of_isOdd {X : A.carrier} (hX : A.IsOdd X) : A.oddProj X = 𝟙 X := by
  simp [oddProj, hX.evenProj_eq_zero]

@[reassoc]
theorem oddProj_naturality {X Y : A.carrier} (f : X ⟶ Y) :
    A.oddProj X ≫ f = f ≫ A.oddProj Y := by
  simp [oddProj, A.evenProj_naturality]

@[reassoc (attr := simp)]
theorem oddProj_idem (X : A.carrier) : A.oddProj X ≫ A.oddProj X = A.oddProj X := by
  simp [oddProj]

theorem dagger_oddProj (X : A.carrier) : A.unitary.dagger (A.oddProj X) = A.oddProj X := by
  have h : A.oddProj X = 𝟙 X + (-1 : ℂ) • A.evenProj X := by simp [oddProj, sub_eq_add_neg]
  rw [h, A.unitary.dagger_add, A.unitary.dagger_smul,
    A.unitary.toMonoidalUnitaryStructure.dagger_id', A.dagger_evenProj]
  simp

/-- The projection to the product: it drops what does not come from `B` between odd parts. -/
def prodProj (X Y : A.carrier) : X ⊗ Y ⟶ X ⊗ Y :=
  𝟙 _ - (A.oddProj X ⊗ₘ A.oddProj Y) ≫ A.oddProj (X ⊗ Y)

@[reassoc]
theorem prodProj_naturality {X X' Y Y' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') :
    A.prodProj X Y ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ A.prodProj X' Y' := by
  simp only [prodProj, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, Category.assoc, A.oddProj_naturality]
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, A.oddProj_naturality,
    A.oddProj_naturality]

@[reassoc (attr := simp)]
theorem prodProj_idem (X Y : A.carrier) :
    A.prodProj X Y ≫ A.prodProj X Y = A.prodProj X Y := by
  have h : (A.oddProj X ⊗ₘ A.oddProj Y) ≫ A.oddProj (X ⊗ Y) ≫
      (A.oddProj X ⊗ₘ A.oddProj Y) ≫ A.oddProj (X ⊗ Y) =
        (A.oddProj X ⊗ₘ A.oddProj Y) ≫ A.oddProj (X ⊗ Y) := by
    rw [← Category.assoc (A.oddProj (X ⊗ Y)), A.oddProj_naturality, Category.assoc,
      tensorHom_comp_tensorHom_assoc]
    simp
  simp [prodProj, h]

@[reassoc]
theorem prodProj_braiding (X Y : A.carrier) :
    A.prodProj X Y ≫ (β_ X Y).hom = (β_ X Y).hom ≫ A.prodProj Y X := by
  simp only [prodProj, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, Category.assoc, A.oddProj_naturality]
  rw [BraidedCategory.braiding_naturality_assoc]

theorem dagger_prodProj (X Y : A.carrier) :
    A.unitary.dagger (A.prodProj X Y) = A.prodProj X Y := by
  have h : A.prodProj X Y =
      𝟙 _ + (-1 : ℂ) • ((A.oddProj X ⊗ₘ A.oddProj Y) ≫ A.oddProj (X ⊗ Y)) := by
    simp [prodProj, sub_eq_add_neg]
  rw [h, A.unitary.dagger_add, A.unitary.dagger_smul,
    A.unitary.toMonoidalUnitaryStructure.dagger_id', A.unitary.dagger_comp,
    A.unitary.dagger_tensorHom, A.dagger_oddProj, A.dagger_oddProj, A.dagger_oddProj,
    A.oddProj_naturality]
  simp

theorem prodProj_of_even_left {X : A.carrier} (hX : A.even.prop X) (Y : A.carrier) :
    A.prodProj X Y = 𝟙 _ := by
  simp [prodProj, A.oddProj_of_prop hX]

theorem prodProj_of_even_right (X : A.carrier) {Y : A.carrier} (hY : A.even.prop Y) :
    A.prodProj X Y = 𝟙 _ := by
  simp [prodProj, A.oddProj_of_prop hY]

/-- Between odd objects the product is the even part of the ambient one. -/
theorem prodProj_of_isOdd {X Y : A.carrier} (hX : A.IsOdd X) (hY : A.IsOdd Y) :
    A.prodProj X Y = A.evenProj (X ⊗ Y) := by
  rw [prodProj, A.oddProj_of_isOdd hX, A.oddProj_of_isOdd hY, oddProj]
  simp

theorem exists_prod (X Y : A.carrier) : ∃ (T : A.carrier) (i : T ⟶ X ⊗ Y) (p : X ⊗ Y ⟶ T),
    i ≫ p = 𝟙 T ∧ p ≫ i = A.prodProj X Y ∧ A.unitary.dagger i = p ∧ A.unitary.dagger p = i :=
  haveI : IsFusionCategory ℂ A.carrier := A.isModular.toIsFusionCategory
  A.unitary.toMonoidalUnitaryStructure.exists_isometry_splitting A.isPositiveDefinite _
    (A.prodProj_idem X Y) (A.dagger_prodProj X Y)

/-- The product of two objects. -/
def prodObj (X Y : A.carrier) : A.carrier :=
  (A.exists_prod X Y).choose

/-- The inclusion of the product into the ambient one. -/
def prodι (X Y : A.carrier) : A.prodObj X Y ⟶ X ⊗ Y :=
  (A.exists_prod X Y).choose_spec.choose

/-- The projection of the ambient product to the product. -/
def prodπ (X Y : A.carrier) : X ⊗ Y ⟶ A.prodObj X Y :=
  (A.exists_prod X Y).choose_spec.choose_spec.choose

@[reassoc (attr := simp)]
theorem prodι_π (X Y : A.carrier) : A.prodι X Y ≫ A.prodπ X Y = 𝟙 _ :=
  (A.exists_prod X Y).choose_spec.choose_spec.choose_spec.1

@[reassoc (attr := simp)]
theorem prodπ_ι (X Y : A.carrier) : A.prodπ X Y ≫ A.prodι X Y = A.prodProj X Y :=
  (A.exists_prod X Y).choose_spec.choose_spec.choose_spec.2.1

theorem dagger_prodι (X Y : A.carrier) : A.unitary.dagger (A.prodι X Y) = A.prodπ X Y :=
  (A.exists_prod X Y).choose_spec.choose_spec.choose_spec.2.2.1

theorem dagger_prodπ (X Y : A.carrier) : A.unitary.dagger (A.prodπ X Y) = A.prodι X Y :=
  (A.exists_prod X Y).choose_spec.choose_spec.choose_spec.2.2.2

@[reassoc (attr := simp)]
theorem prodι_proj (X Y : A.carrier) : A.prodι X Y ≫ A.prodProj X Y = A.prodι X Y := by
  rw [← A.prodπ_ι, A.prodι_π_assoc]

@[reassoc (attr := simp)]
theorem prodProj_π (X Y : A.carrier) : A.prodProj X Y ≫ A.prodπ X Y = A.prodπ X Y := by
  rw [← A.prodπ_ι, Category.assoc, A.prodι_π, Category.comp_id]

/-- The product of two morphisms. -/
def prodHom {X X' Y Y' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') :
    A.prodObj X Y ⟶ A.prodObj X' Y' :=
  A.prodι X Y ≫ (f ⊗ₘ g) ≫ A.prodπ X' Y'

@[simp]
theorem prodHom_id (X Y : A.carrier) : A.prodHom (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  simp [prodHom]

@[reassoc]
theorem prodHom_comp {X X' X'' Y Y' Y'' : A.carrier} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') :
    A.prodHom f g ≫ A.prodHom f' g' = A.prodHom (f ≫ f') (g ≫ g') := by
  simp only [prodHom, Category.assoc, A.prodπ_ι_assoc]
  rw [A.prodProj_naturality_assoc, A.prodProj_π, tensorHom_comp_tensorHom_assoc]

@[reassoc]
theorem prodHom_prodι {X X' Y Y' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') :
    A.prodHom f g ≫ A.prodι X' Y' = A.prodι X Y ≫ (f ⊗ₘ g) := by
  simp only [prodHom, Category.assoc, A.prodπ_ι]
  rw [← A.prodProj_naturality, A.prodι_proj_assoc]

@[reassoc]
theorem prodπ_prodHom {X X' Y Y' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') :
    A.prodπ X Y ≫ A.prodHom f g = (f ⊗ₘ g) ≫ A.prodπ X' Y' := by
  simp only [prodHom, A.prodπ_ι_assoc]
  rw [A.prodProj_naturality_assoc, A.prodProj_π]

theorem dagger_prodHom {X X' Y Y' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') :
    A.unitary.dagger (A.prodHom f g) = A.prodHom (A.unitary.dagger f) (A.unitary.dagger g) := by
  simp only [prodHom, A.unitary.dagger_comp, A.dagger_prodι, A.dagger_prodπ,
    A.unitary.dagger_tensorHom, Category.assoc]

theorem even_prodObj_of_even {X Y : A.carrier} (hX : A.even.prop X) (hY : A.even.prop Y) :
    A.even.prop (A.prodObj X Y) :=
  A.even.prop.prop_of_retract ⟨A.prodι X Y, A.prodπ X Y, A.prodι_π X Y⟩
    (A.even.prop_tensor _ _ hX hY)

theorem even_prodObj_of_isOdd {X Y : A.carrier} (hX : A.IsOdd X) (hY : A.IsOdd Y) :
    A.even.prop (A.prodObj X Y) :=
  A.even.prop.prop_of_retract ⟨A.prodι X Y ≫ A.even.partπ _, A.even.partι _ ≫ A.prodπ X Y, by
    have h : A.evenProj (X ⊗ Y) = A.prodProj X Y := (A.prodProj_of_isOdd hX hY).symm
    simp only [evenProj] at h
    simp [reassoc_of% h]⟩ (A.even.part_prop _)

theorem isOdd_prodObj_of_even_left {X Y : A.carrier} (hX : A.even.prop X) (hY : A.IsOdd Y) :
    A.IsOdd (A.prodObj X Y) :=
  (hY.tensor_left hX).of_retract ⟨A.prodι X Y, A.prodπ X Y, A.prodι_π X Y⟩

theorem isOdd_prodObj_of_even_right {X Y : A.carrier} (hX : A.IsOdd X) (hY : A.even.prop Y) :
    A.IsOdd (A.prodObj X Y) :=
  (hX.tensor_right hY).of_retract ⟨A.prodι X Y, A.prodπ X Y, A.prodι_π X Y⟩

/-- An object of the extension is the sum of an object coming from `B` and an odd one. -/
theorem exists_homogeneous_total {X : A.carrier} (hX : A.inExtension X) :
    ∃ (E O : A.carrier) (i : E ⟶ X) (p : X ⟶ E) (j : O ⟶ X) (q : X ⟶ O),
      A.even.prop E ∧ A.IsOdd O ∧ i ≫ p = 𝟙 E ∧ j ≫ q = 𝟙 O ∧ p ≫ i + q ≫ j = 𝟙 X := by
  obtain ⟨O, j, q, hO, hjq, hqj⟩ := inExtension_iff.1 hX
  exact ⟨_, O, A.even.partι X, A.even.partπ X, j, q, A.even.part_prop X, hO,
    A.even.partι_π X, hjq, by simp [hqj, oddProj, evenProj]⟩

/-- Morphisms out of the image of an object of the extension under an additive functor are
determined on the images of homogeneous objects. -/
theorem hom_ext_homogeneous {D : Type*} [Category D] [Preadditive D] (L : A.carrier ⥤ D)
    [L.Additive] {X : A.carrier} (hX : A.inExtension X) {Z : D} {f g : L.obj X ⟶ Z}
    (h : ∀ (H : A.carrier) (i : H ⟶ X), A.IsHomogeneous H → L.map i ≫ f = L.map i ≫ g) :
    f = g := by
  obtain ⟨E, O, i, p, j, q, hE, hO, -, -, htot⟩ := A.exists_homogeneous_total hX
  rw [← Category.id_comp f, ← Category.id_comp g, ← L.map_id, ← htot, L.map_add, L.map_comp,
    L.map_comp, Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, h E i (.inl hE), h O j (.inr hO)]

/-- Morphisms out of a product of two objects of the extension are determined on products of
homogeneous objects. -/
theorem tensor_hom_ext_homogeneous {X Y Z : A.carrier} (hX : A.inExtension X)
    (hY : A.inExtension Y) {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (H K : A.carrier) (i : H ⟶ X) (j : K ⟶ Y), A.IsHomogeneous H → A.IsHomogeneous K →
      (i ⊗ₘ j) ≫ f = (i ⊗ₘ j) ≫ g) : f = g :=
  A.hom_ext_homogeneous (tensorRight Y) hX fun H i hH =>
    A.hom_ext_homogeneous (tensorLeft H) hY fun K j hK => by
      simpa [tensorHom_def'] using h H K i j hH hK

/-- Morphisms out of a product of three objects of the extension are determined on products of
homogeneous objects. -/
theorem tensor_hom_ext_homogeneous₃ {X Y W Z : A.carrier} (hX : A.inExtension X)
    (hY : A.inExtension Y) (hW : A.inExtension W) {f g : (X ⊗ Y) ⊗ W ⟶ Z}
    (h : ∀ (H K M : A.carrier) (i : H ⟶ X) (j : K ⟶ Y) (l : M ⟶ W), A.IsHomogeneous H →
      A.IsHomogeneous K → A.IsHomogeneous M →
        ((i ⊗ₘ j) ⊗ₘ l) ≫ f = ((i ⊗ₘ j) ⊗ₘ l) ≫ g) : f = g :=
  A.hom_ext_homogeneous (tensorLeft (X ⊗ Y)) hW fun M l hM =>
    A.hom_ext_homogeneous (tensorRight Y ⋙ tensorRight M) hX fun H i hH =>
      A.hom_ext_homogeneous (tensorLeft H ⋙ tensorRight M) hY fun K j hK => by
        have e := h H K M i j l hH hK hM
        rw [tensorHom_def, tensorHom_def' i j] at e
        simpa using e

/-- Morphisms out of a product of four objects of the extension are determined on products of
homogeneous objects. -/
theorem tensor_hom_ext_homogeneous₄ {X Y W V Z : A.carrier} (hX : A.inExtension X)
    (hY : A.inExtension Y) (hW : A.inExtension W) (hV : A.inExtension V)
    {f g : ((X ⊗ Y) ⊗ W) ⊗ V ⟶ Z}
    (h : ∀ (H K M N : A.carrier) (i : H ⟶ X) (j : K ⟶ Y) (l : M ⟶ W) (n : N ⟶ V),
      A.IsHomogeneous H → A.IsHomogeneous K → A.IsHomogeneous M → A.IsHomogeneous N →
        (((i ⊗ₘ j) ⊗ₘ l) ⊗ₘ n) ≫ f = (((i ⊗ₘ j) ⊗ₘ l) ⊗ₘ n) ≫ g) : f = g :=
  A.hom_ext_homogeneous (tensorLeft ((X ⊗ Y) ⊗ W)) hV fun N n hN =>
    A.hom_ext_homogeneous (tensorLeft (X ⊗ Y) ⋙ tensorRight N) hW fun M l hM =>
      A.hom_ext_homogeneous (tensorRight Y ⋙ tensorRight M ⋙ tensorRight N) hX fun H i hH =>
        A.hom_ext_homogeneous (tensorLeft H ⋙ tensorRight M ⋙ tensorRight N) hY
          fun K j hK => by
            have e := h H K M N i j l n hH hK hM hN
            rw [tensorHom_def, tensorHom_def (i ⊗ₘ j) l, tensorHom_def' i j] at e
            simpa using e

/-- The extension is closed under the product. -/
theorem inExtension_prodObj {X Y : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y) :
    A.inExtension (A.prodObj X Y) := fun S _ f hf => by
  obtain ⟨E, O, i, p, j, q, hE, hO, -, -, htot⟩ := A.exists_homogeneous_total hX
  obtain ⟨E', O', i', p', j', q', hE', hO', -, -, htot'⟩ := A.exists_homogeneous_total hY
  have hsum : A.prodHom p p' ≫ A.prodHom i i' + A.prodHom p q' ≫ A.prodHom i j' +
      (A.prodHom q p' ≫ A.prodHom j i' + A.prodHom q q' ≫ A.prodHom j j') = 𝟙 _ := by
    simp only [A.prodHom_comp]
    rw [← A.prodHom_id, ← htot, ← htot']
    simp only [prodHom, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
      Preadditive.add_comp, Preadditive.comp_add]
    abel
  have key : ∀ {T : A.carrier} (r : A.prodObj X Y ⟶ T), A.inExtension T → f ≫ r ≠ 0 →
      A.even.prop S ∨ A.IsOdd S := fun r hT hne => hT S (f ≫ r) hne
  by_cases h1 : f ≫ A.prodHom p p' ≠ 0
  · exact key _ (inExtension_of_even (A.even_prodObj_of_even hE hE')) h1
  by_cases h2 : f ≫ A.prodHom p q' ≠ 0
  · exact key _ (A.isOdd_prodObj_of_even_left hE hO').inExtension h2
  by_cases h3 : f ≫ A.prodHom q p' ≠ 0
  · exact key _ (A.isOdd_prodObj_of_even_right hO hE').inExtension h3
  by_cases h4 : f ≫ A.prodHom q q' ≠ 0
  · exact key _ (inExtension_of_even (A.even_prodObj_of_isOdd hO hO')) h4
  simp only [ne_eq, not_not] at h1 h2 h3 h4
  refine absurd ?_ hf
  rw [← Category.comp_id f, ← hsum]
  simp [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4]

instance : A.inExtension.IsClosedUnderQuotients where
  prop_of_epi f _ hX := A.inExtension.prop_of_retract (exists_retract_of_epi f).choose hX

instance : A.inExtension.ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun _ _ f hf => absurd ((isZero_zero _).eq_of_tgt f 0) hf⟩

end OddAmbient

end Canon

end
