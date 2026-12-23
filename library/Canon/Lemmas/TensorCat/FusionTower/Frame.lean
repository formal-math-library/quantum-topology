import Canon.Lemmas.TensorCat.FusionTower.Dagger
import Mathlib.Data.Fintype.BigOperators

/-!
# Frames in the limit category of a tower

A frame of an object `c` of a unitary fusion category, for the tower of an object `A`, is a
finite family of morphisms `f a : 𝟙 ⟶ c` of the limit category `TowerLimit A` with
`∑ f_a f_a† = 𝟙_c`.

## Main definitions

* `TensorCat.TowerFrame A c`: the frames of `c`.
* `TensorCat.TowerFrame.unit A`: the frame of the unit object, the identity.
* `TensorCat.TowerFrame.tensor F G`: the product frame of `c ⊗ d`, `(a, b) ↦ (f_a ⊗ 𝟙_d) ∘ g_b`.
* `TensorCat.TowerFrame.map F u hu`: the transport of a frame along a coisometry.

## Main statements

* `TensorCat.TowerFrame.tensor_tensor_f`, `TensorCat.TowerFrame.unit_tensor_f`,
  `TensorCat.TowerFrame.tensor_unit_f`: the product of frames is associative and unital, through
  the associator and the unitors of the category.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Frame

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- A frame of the object `c`: a finite family `f a : 𝟙 ⟶ c` of morphisms of the limit category
with `∑ f_a f_a† = 𝟙_c`. -/
structure TowerFrame (A : C) (c : C) where
  /-- The index type. -/
  J : Type
  [fintype : Fintype J]
  [decEq : DecidableEq J]
  /-- The morphisms `𝟙 ⟶ c` of the limit category. -/
  f : J → ((⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩)
  /-- The frame relation `∑ f_a f_a† = 𝟙_c`. -/
  sum_dagger_comp : ∑ a, dagger (f a) ≫ f a = 𝟙 _

namespace TowerFrame

variable {A : C}

/-- The index type of a frame is finite. -/
instance instFintypeJ {c : C} (F : TowerFrame A c) : Fintype F.J :=
  F.fintype

/-- The index type of a frame has decidable equality. -/
instance instDecidableEqJ {c : C} (F : TowerFrame A c) : DecidableEq F.J :=
  F.decEq

/-- The frame of the unit object: the identity. -/
noncomputable def unit (A : C) : TowerFrame A (𝟙_ C) where
  J := Unit
  f _ := 𝟙 _
  sum_dagger_comp := by
    rw [Fintype.sum_unique, DaggerCategory.dagger_id, Category.comp_id]

/-- The product frame of `c ⊗ d`: `(a, b) ↦ (f_a ⊗ 𝟙_d) ∘ g_b`. -/
noncomputable def tensor {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) :
    TowerFrame A (c ⊗ d) where
  J := F.J × G.J
  f p := G.f p.2 ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight (F.f p.1) d
  sum_dagger_comp := by
    have key : ∀ a : F.J,
        ∑ b : G.J, dagger (G.f b ≫ TowerLimit.ofHom A (λ_ d).inv ≫
            TowerLimit.whiskerRight (F.f a) d) ≫
          G.f b ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight (F.f a) d =
        TowerLimit.whiskerRight (dagger (F.f a) ≫ F.f a) d := by
      intro a
      have h : ∀ b : G.J,
          dagger (G.f b ≫ TowerLimit.ofHom A (λ_ d).inv ≫
              TowerLimit.whiskerRight (F.f a) d) ≫
            G.f b ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight (F.f a) d =
          (TowerLimit.whiskerRight (dagger (F.f a)) d ≫ TowerLimit.ofHom A (λ_ d).hom) ≫
            (dagger (G.f b) ≫ G.f b) ≫
              TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight (F.f a) d := by
        intro b
        rw [dagger_comp, dagger_comp, TowerLimit.dagger_whiskerRight, TowerLimit.dagger_ofHom,
          IsUnitaryFusion.dagger_leftUnitor_inv]
        simp only [Category.assoc]
      rw [Finset.sum_congr rfl fun b _ => h b, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        G.sum_dagger_comp, Category.id_comp, Category.assoc,
        ← Category.assoc (TowerLimit.ofHom A (λ_ d).hom), ← TowerLimit.ofHom_comp,
        Iso.hom_inv_id, TowerLimit.ofHom_id, Category.id_comp, ← TowerLimit.whiskerRight_comp]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => key a,
      ← TowerLimit.whiskerRight_sum, F.sum_dagger_comp, TowerLimit.whiskerRight_id]

/-- Transport of a frame along a morphism `u : c ⟶ d` with `u u† = 𝟙_d` (a coisometry), e.g. a
unitary isomorphism. -/
noncomputable def map {c d : C} (F : TowerFrame A c) (u : c ⟶ d) (hu : dagger u ≫ u = 𝟙 d) :
    TowerFrame A d where
  J := F.J
  f a := F.f a ≫ TowerLimit.ofHom A u
  sum_dagger_comp := by
    have h : ∀ a : F.J, dagger (F.f a ≫ TowerLimit.ofHom A u) ≫ F.f a ≫ TowerLimit.ofHom A u =
        TowerLimit.ofHom A (dagger u) ≫ (dagger (F.f a) ≫ F.f a) ≫ TowerLimit.ofHom A u := by
      intro a
      rw [dagger_comp, TowerLimit.dagger_ofHom]
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun a _ => h a, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      F.sum_dagger_comp, Category.id_comp, ← TowerLimit.ofHom_comp, hu, TowerLimit.ofHom_id]

/-- Associativity of product frames. -/
theorem tensor_tensor_f {c d e : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (H : TowerFrame A e) (a : F.J) (b : G.J) (k : H.J) :
    ((F.tensor G).tensor H).f ((a, b), k) ≫ TowerLimit.ofHom A (α_ c d e).hom =
      (F.tensor (G.tensor H)).f (a, (b, k)) := by
  show (H.f k ≫ TowerLimit.ofHom A (λ_ e).inv ≫ TowerLimit.whiskerRight
      (G.f b ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight (F.f a) d) e) ≫
        TowerLimit.ofHom A (α_ c d e).hom =
    (H.f k ≫ TowerLimit.ofHom A (λ_ e).inv ≫ TowerLimit.whiskerRight (G.f b) e) ≫
      TowerLimit.ofHom A (λ_ (d ⊗ e)).inv ≫ TowerLimit.whiskerRight (F.f a) (d ⊗ e)
  rw [TowerLimit.whiskerRight_comp, TowerLimit.whiskerRight_comp, TowerLimit.whiskerRight_ofHom,
    TowerLimit.whiskerRight_tensor, leftUnitor_tensor_inv, TowerLimit.ofHom_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (TowerLimit.ofHom A (α_ (𝟙_ C) d e).hom), ← TowerLimit.ofHom_comp,
    Iso.hom_inv_id, TowerLimit.ofHom_id, Category.id_comp]

/-- The product of the unit frame and a frame is the frame, through the left unitor. -/
theorem unit_tensor_f {c : C} (F : TowerFrame A c) (a : F.J) :
    ((unit A).tensor F).f ((), a) ≫ TowerLimit.ofHom A (λ_ c).hom = F.f a := by
  show (F.f a ≫ TowerLimit.ofHom A (λ_ c).inv ≫ TowerLimit.whiskerRight (𝟙 _) c) ≫
    TowerLimit.ofHom A (λ_ c).hom = F.f a
  rw [TowerLimit.whiskerRight_id, Category.comp_id, Category.assoc, ← TowerLimit.ofHom_comp,
    Iso.inv_hom_id, TowerLimit.ofHom_id, Category.comp_id]

/-- The product of a frame and the unit frame is the frame, through the right unitor. -/
theorem tensor_unit_f {c : C} (F : TowerFrame A c) (a : F.J) :
    (F.tensor (unit A)).f (a, ()) ≫ TowerLimit.ofHom A (ρ_ c).hom = F.f a := by
  show (𝟙 _ ≫ TowerLimit.ofHom A (λ_ (𝟙_ C)).inv ≫ TowerLimit.whiskerRight (F.f a) (𝟙_ C)) ≫
    TowerLimit.ofHom A (ρ_ c).hom = F.f a
  rw [TowerLimit.whiskerRight_unit, Category.id_comp]
  simp only [Category.assoc]
  rw [← TowerLimit.ofHom_comp, Iso.inv_hom_id, TowerLimit.ofHom_id, Category.comp_id,
    ← Category.assoc, ← TowerLimit.ofHom_comp, ← unitors_equal, Iso.inv_hom_id,
    TowerLimit.ofHom_id, Category.id_comp]

end TowerFrame

end Frame

end TensorCat
