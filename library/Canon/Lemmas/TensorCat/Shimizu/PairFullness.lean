/-
Morphisms of the centre between products of the two embeddings, for a trivial Müger centre.
-/
import Canon.Lemmas.TensorCat.Shimizu.TransparentPairing
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.MonoidalComp

/-!
# Morphisms between products of the two embeddings into the centre

Write `M_{Y,U}` for the double braiding of `Y` and `U`.  A morphism `f : X ⊗ Y ⟶ X' ⊗ Y'`
underlies a morphism of the centre from `(X, c) ⊗ (Y, c⁻¹)` to `(X', c) ⊗ (Y', c⁻¹)` exactly
when `f ▷ U` takes `X ◁ M_{Y,U}` to `X' ◁ M_{Y',U}`.  Bending `X` and `Y'` gives a morphism
`Y ⊗ ᘁY' ⟶ ᘁX ⊗ X'` which then absorbs `M_{Y ⊗ ᘁY',U}`, so its image is transparent.  When
the Müger centre is trivial the image is a sum of copies of the unit object, and bending back
gives a finite sum of tensor products.

## Main results

* `TensorCat.exists_sum_tensorHom_of_doubleBraiding_comm`: such an `f` is a sum of `a ⊗ₘ b`.
* `TensorCat.exists_sum_tensorHom_ofBraided_ofReverseBraided`: every morphism of the centre
  between products of the two embeddings is a sum of products of images of morphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of a tensor product with a third object: the double braiding of the
first factor, conjugated by the braidings of the second. -/
theorem doubleBraiding_tensor_obj (Y E U : C) :
    (β_ (Y ⊗ E) U).hom ≫ (β_ U (Y ⊗ E)).hom =
      (α_ Y E U).hom ≫ Y ◁ (β_ E U).hom ≫ (α_ Y U E).inv ≫
        ((β_ Y U).hom ≫ (β_ U Y).hom) ▷ E ≫ (α_ Y U E).hom ≫ Y ◁ (β_ U E).hom ≫
          (α_ Y E U).inv := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp

/-- If `h : Y ⟶ Q ⊗ Y'` intertwines the double braidings of `Y` and `Y'` with every object,
bending `Y'` gives a morphism that absorbs the double braiding. -/
theorem doubleBraiding_comp_bend {Y Y' E Q : C} [ExactPairing E Y'] (h : Y ⟶ Q ⊗ Y') (U : C)
    (hU : ((β_ Y U).hom ≫ (β_ U Y).hom) ≫ h ▷ U = h ▷ U ≫ (α_ Q Y' U).hom ≫
      Q ◁ ((β_ Y' U).hom ≫ (β_ U Y').hom) ≫ (α_ Q Y' U).inv) :
    ((β_ (Y ⊗ E) U).hom ≫ (β_ U (Y ⊗ E)).hom) ≫ ((tensorRightHomEquiv Y E Y' Q).symm h) ▷ U =
      ((tensorRightHomEquiv Y E Y' Q).symm h) ▷ U := by
  have hε : ((β_ (Y' ⊗ E) U).hom ≫ (β_ U (Y' ⊗ E)).hom) ≫ ε_ E Y' ▷ U = ε_ E Y' ▷ U := by
    have h1 : (β_ (𝟙_ C) U).hom ≫ (β_ U (𝟙_ C)).hom = 𝟙 _ := centralize_unit_left U
    rw [Category.assoc, ← doubleBraiding_naturality_left, h1, Category.comp_id]
  change _ ≫ (h ▷ E ≫ (α_ Q Y' E).hom ≫ Q ◁ ε_ E Y' ≫ (ρ_ Q).hom) ▷ U =
    (h ▷ E ≫ (α_ Q Y' E).hom ≫ Q ◁ ε_ E Y' ≫ (ρ_ Q).hom) ▷ U
  rw [doubleBraiding_tensor_obj]
  calc
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ E U).hom ⊗≫ ((β_ Y U).hom ≫ (β_ U Y).hom) ▷ E ⊗≫
        (Y ◁ (β_ U E).hom ≫ h ▷ (E ⊗ U)) ⊗≫ Q ◁ (ε_ E Y' ▷ U) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ E U).hom ⊗≫ (((β_ Y U).hom ≫ (β_ U Y).hom) ≫ h ▷ U) ▷ E ⊗≫
        (Q ⊗ Y') ◁ (β_ U E).hom ⊗≫ Q ◁ (ε_ E Y' ▷ U) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ (β_ E U).hom ≫ h ▷ (U ⊗ E)) ⊗≫
        Q ◁ (((β_ Y' U).hom ≫ (β_ U Y').hom) ▷ E) ⊗≫
          (Q ⊗ Y') ◁ (β_ U E).hom ⊗≫ Q ◁ (ε_ E Y' ▷ U) ⊗≫ 𝟙 _ := by
      rw [hU]
      monoidal
    _ = h ▷ E ▷ U ⊗≫ Q ◁ (((α_ Y' E U).hom ≫ Y' ◁ (β_ E U).hom ≫ (α_ Y' U E).inv ≫
        ((β_ Y' U).hom ≫ (β_ U Y').hom) ▷ E ≫ (α_ Y' U E).hom ≫ Y' ◁ (β_ U E).hom ≫
          (α_ Y' E U).inv) ≫ ε_ E Y' ▷ U) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [← doubleBraiding_tensor_obj, hε]
      monoidal

/-- If `f : X ⊗ Y ⟶ X' ⊗ Y'` takes the double braiding of `Y` to that of `Y'`, bending `X`
gives a morphism that does the same. -/
theorem doubleBraiding_comp_leftBend {X Y X' Y' D : C} [ExactPairing D X]
    (f : X ⊗ Y ⟶ X' ⊗ Y') (U : C)
    (hf : (α_ X Y U).hom ≫ X ◁ ((β_ Y U).hom ≫ (β_ U Y).hom) ≫ (α_ X Y U).inv ≫ f ▷ U =
      f ▷ U ≫ (α_ X' Y' U).hom ≫ X' ◁ ((β_ Y' U).hom ≫ (β_ U Y').hom) ≫ (α_ X' Y' U).inv) :
    ((β_ Y U).hom ≫ (β_ U Y).hom) ≫
        (tensorLeftHomEquiv Y D X _ f ≫ (α_ D X' Y').inv) ▷ U =
      (tensorLeftHomEquiv Y D X _ f ≫ (α_ D X' Y').inv) ▷ U ≫ (α_ (D ⊗ X') Y' U).hom ≫
        (D ⊗ X') ◁ ((β_ Y' U).hom ≫ (β_ U Y').hom) ≫ (α_ (D ⊗ X') Y' U).inv := by
  change _ ≫ (((λ_ Y).inv ≫ η_ D X ▷ Y ≫ (α_ D X Y).hom ≫ D ◁ f) ≫ (α_ D X' Y').inv) ▷ U =
    (((λ_ Y).inv ≫ η_ D X ▷ Y ≫ (α_ D X Y).hom ≫ D ◁ f) ≫ (α_ D X' Y').inv) ▷ U ≫ _
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ ((β_ Y U).hom ≫ (β_ U Y).hom) ≫ η_ D X ▷ (Y ⊗ U)) ⊗≫
        D ◁ (f ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ D X ▷ (Y ⊗ U) ⊗≫
        D ◁ ((α_ X Y U).hom ≫ X ◁ ((β_ Y U).hom ≫ (β_ U Y).hom) ≫ (α_ X Y U).inv ≫
          f ▷ U) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [hf]
      monoidal

omit [BraidedCategory C] in
/-- Bending back a morphism through the unit object gives a tensor product of two morphisms. -/
theorem exists_tensorHom_eq_unbend {X Y X' Y' D E : C} [ExactPairing D X] [ExactPairing E Y']
    (p : Y ⊗ E ⟶ 𝟙_ C) (q : 𝟙_ C ⟶ D ⊗ X') :
    ∃ (a : X ⟶ X') (b : Y ⟶ Y'), (tensorLeftHomEquiv Y D X _).symm
      (tensorRightHomEquiv Y E Y' _ (p ≫ q) ≫ (α_ D X' Y').hom) = a ⊗ₘ b := by
  refine ⟨(ρ_ X).inv ≫ X ◁ q ≫ (α_ X D X').inv ≫ ε_ D X ▷ X' ≫ (λ_ X').hom,
    (ρ_ Y).inv ≫ Y ◁ η_ E Y' ≫ (α_ Y E Y').inv ≫ p ▷ Y' ≫ (λ_ Y').hom, ?_⟩
  change X ◁ (((ρ_ Y).inv ≫ Y ◁ η_ E Y' ≫ (α_ Y E Y').inv ≫ (p ≫ q) ▷ Y') ≫
      (α_ D X' Y').hom) ≫ (α_ X D (X' ⊗ Y')).inv ≫ ε_ D X ▷ (X' ⊗ Y') ≫
        (λ_ (X' ⊗ Y')).hom = _
  rw [tensorHom_def']
  monoidal

variable [Abelian C] [MonoidalPreadditive C] [LeftRigidCategory C]

omit [MonoidalPreadditive C] in
/-- A morphism that absorbs the double braiding of its source with every object factors
through a transparent object. -/
theorem exists_mugerCenter_factor {A B : C} (g : A ⟶ B)
    (hg : ∀ U : C, ((β_ A U).hom ≫ (β_ U A).hom) ≫ g ▷ U = g ▷ U) :
    ∃ (I : C) (e : A ⟶ I) (m : I ⟶ B), mugerCenter C I ∧ e ≫ m = g := by
  refine ⟨Abelian.image g, Abelian.factorThruImage g, Abelian.image.ι g, fun U _ => ?_,
    Abelian.image.fac g⟩
  have := (tensorRightAdjunction (ᘁU : C) U).isRightAdjoint
  have : Mono (Abelian.image.ι g ▷ U) := (tensorRight U).map_mono _
  have := BraidedCategory.exactPairing_swap (ᘁU : C) U
  have := (tensorRightAdjunction U (ᘁU : C)).isLeftAdjoint
  have : Epi (Abelian.factorThruImage g ▷ U) := (tensorRight U).map_epi _
  have h1 : ((β_ A U).hom ≫ (β_ U A).hom) ≫ Abelian.factorThruImage g ▷ U =
      Abelian.factorThruImage g ▷ U := by
    rw [← cancel_mono (Abelian.image.ι g ▷ U), Category.assoc, ← comp_whiskerRight,
      Abelian.image.fac, hg]
  rw [Category.assoc, ← doubleBraiding_naturality_left] at h1
  exact (cancel_epi (Abelian.factorThruImage g ▷ U)).1 (h1.trans (Category.comp_id _).symm)

/-- If the Müger centre is trivial, a morphism `f : X ⊗ Y ⟶ X' ⊗ Y'` that takes the double
braiding of `Y` with every object to that of `Y'` is a finite sum of tensor products of
morphisms. -/
theorem exists_sum_tensorHom_of_doubleBraiding_comm (hC : HasTrivialMugerCenter C)
    {X Y X' Y' : C} (f : X ⊗ Y ⟶ X' ⊗ Y')
    (hf : ∀ U : C, (α_ X Y U).hom ≫ X ◁ ((β_ Y U).hom ≫ (β_ U Y).hom) ≫ (α_ X Y U).inv ≫
      f ▷ U = f ▷ U ≫ (α_ X' Y' U).hom ≫ X' ◁ ((β_ Y' U).hom ≫ (β_ U Y').hom) ≫
        (α_ X' Y' U).inv) :
    ∃ (n : ℕ) (a : Fin n → (X ⟶ X')) (b : Fin n → (Y ⟶ Y')), f = ∑ t, a t ⊗ₘ b t := by
  let h := tensorLeftHomEquiv Y (ᘁX : C) X _ f ≫ (α_ (ᘁX : C) X' Y').inv
  let g := (tensorRightHomEquiv Y (ᘁY' : C) Y' _).symm h
  obtain ⟨I, e, m, hI, hem⟩ := exists_mugerCenter_factor g fun U =>
    doubleBraiding_comp_bend h U (doubleBraiding_comp_leftBend f U (hf U))
  obtain ⟨n, c, ⟨hc⟩, ⟨ψ⟩⟩ := hC I hI
  choose a b hab using fun t : Fin n => exists_tensorHom_eq_unbend (X := X) (Y' := Y')
    (e ≫ ψ.hom ≫ c.π t) (c.ι t ≫ ψ.inv ≫ m)
  refine ⟨n, a, b, ?_⟩
  have hsum : g = ∑ t, (e ≫ ψ.hom ≫ c.π t) ≫ c.ι t ≫ ψ.inv ≫ m := by
    calc
      g = e ≫ ψ.hom ≫ (∑ t, c.π t ≫ c.ι t) ≫ ψ.inv ≫ m := by simp [IsBilimit.total hc, hem]
      _ = _ := by simp [Preadditive.sum_comp, Preadditive.comp_sum]
  have hf' : f = (tensorLeftHomEquiv Y (ᘁX : C) X _).symm
      (tensorRightHomEquiv Y (ᘁY' : C) Y' _ g ≫ (α_ (ᘁX : C) X' Y').hom) := by
    simp [g, h]
  rw [hf', hsum, ← Finset.sum_congr rfl fun t _ => hab t]
  simp [tensorRightHomEquiv, tensorLeftHomEquiv, sum_whiskerRight, whiskerLeft_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]

open DrinfeldCenter in
/-- If the Müger centre of a braided abelian rigid category is trivial, every morphism of the
centre between products of the two embeddings is a finite sum of products of images of
morphisms. -/
theorem exists_sum_tensorHom_ofBraided_ofReverseBraided (hC : HasTrivialMugerCenter C)
    {X Y X' Y' : C} (G : (ofBraided C).obj X ⊗ (ofReverseBraided C).obj Y ⟶
      (ofBraided C).obj X' ⊗ (ofReverseBraided C).obj Y') :
    ∃ (n : ℕ) (a : Fin n → (X ⟶ X')) (b : Fin n → (Y ⟶ Y')),
      (forget C).map G = ∑ t, a t ⊗ₘ b t ∧
        G = ∑ t, (ofBraided C).map (a t) ⊗ₘ (ofReverseBraided C).map (b t) := by
  let f : X ⊗ Y ⟶ X' ⊗ Y' := (forget C).map G
  have hcomm : ∀ U : C, f ▷ U ≫ (α_ X' Y' U).hom ≫ X' ◁ (β_ U Y').inv ≫ (α_ X' U Y').inv ≫
        (β_ X' U).hom ▷ Y' ≫ (α_ U X' Y').hom =
      ((α_ X Y U).hom ≫ X ◁ (β_ U Y).inv ≫ (α_ X U Y).inv ≫
        (β_ X U).hom ▷ Y ≫ (α_ U X Y).hom) ≫ U ◁ f := fun U => halfBraiding_comm G U
  have hsplit : ∀ A B U : C, (β_ (A ⊗ B) U).hom =
      ((α_ A B U).hom ≫ A ◁ ((β_ B U).hom ≫ (β_ U B).hom) ≫ (α_ A B U).inv) ≫
        (α_ A B U).hom ≫ A ◁ (β_ U B).inv ≫ (α_ A U B).inv ≫
          (β_ A U).hom ▷ B ≫ (α_ U A B).hom := fun A B U => by
    simp
  obtain ⟨n, a, b, hab⟩ := exists_sum_tensorHom_of_doubleBraiding_comm hC f fun U => by
    have h1 := BraidedCategory.braiding_naturality_left f U
    rw [hsplit, hsplit, Category.assoc _ _ (U ◁ f), ← hcomm U] at h1
    simp only [← Category.assoc, cancel_mono] at h1
    simpa only [Category.assoc] using h1.symm
  refine ⟨n, a, b, hab, (forget C).map_injective ?_⟩
  rw [Functor.map_sum]
  exact hab

end TensorCat
