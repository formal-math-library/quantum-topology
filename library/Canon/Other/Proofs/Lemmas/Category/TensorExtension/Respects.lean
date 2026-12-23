import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Associator

/-!
# Morphisms respected by the associativity comparison

A morphism between values of the base, carried by the bifunctor to the morphisms prescribed on
tensor products of values, is respected by the associativity comparison when the prescriptions
match under the associator of the source.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v₁ v₂ u₁ u₂

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {P : Type u₂} [Category.{v₂} P]
  {Adm : (P ⥤ P) → Prop} {b : E ⥤ P} (X : TensorExtension Adm b)

namespace TensorExtension

/-- The associativity comparison respects, in the first variable, a morphism whose images on
tensor products of values of the base match under the associator of the source. -/
theorem baseAssoc_left_of_eq {x x' y z : E} {w : b.obj x ⟶ b.obj x'}
    {r : b.obj (x ⊗ y) ⟶ b.obj (x' ⊗ y)}
    {r₂ : b.obj ((x ⊗ y) ⊗ z) ⟶ b.obj ((x' ⊗ y) ⊗ z)}
    {r₃ : b.obj (x ⊗ y ⊗ z) ⟶ b.obj (x' ⊗ y ⊗ z)}
    (h₁ : (X.T.map w).app (b.obj y) ≫ (X.e x' y).hom = (X.e x y).hom ≫ r)
    (h₂ : (X.T.map r).app (b.obj z) ≫ (X.e (x' ⊗ y) z).hom = (X.e (x ⊗ y) z).hom ≫ r₂)
    (h₃ : (X.T.map w).app (b.obj (y ⊗ z)) ≫ (X.e x' (y ⊗ z)).hom =
      (X.e x (y ⊗ z)).hom ≫ r₃)
    (h : r₂ ≫ b.map (α_ x' y z).hom = b.map (α_ x y z).hom ≫ r₃) :
    (X.T.map ((X.T.map w).app (b.obj y))).app (b.obj z) ≫ (X.baseAssoc x' y z).hom =
      (X.baseAssoc x y z).hom ≫ (X.T.map w).app ((X.T.obj (b.obj y)).obj (b.obj z)) := by
  simp only [TensorExtension.baseAssoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← X.T.map_comp, h₁, X.T.map_comp, NatTrans.comp_app_assoc,
    reassoc_of% h₂, reassoc_of% h, NatTrans.naturality]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [Iso.comp_inv_eq, Category.assoc, h₃, Iso.inv_hom_id_assoc]

/-- The associativity comparison respects, in the second variable, a morphism whose images on
tensor products of values of the base match under the associator of the source. -/
theorem baseAssoc_middle_of_eq {x y y' z : E} {w : b.obj y ⟶ b.obj y'}
    {r : b.obj (x ⊗ y) ⟶ b.obj (x ⊗ y')}
    {r₂ : b.obj ((x ⊗ y) ⊗ z) ⟶ b.obj ((x ⊗ y') ⊗ z)} {r₃ : b.obj (y ⊗ z) ⟶ b.obj (y' ⊗ z)}
    {r₄ : b.obj (x ⊗ y ⊗ z) ⟶ b.obj (x ⊗ y' ⊗ z)}
    (h₁ : (X.T.obj (b.obj x)).map w ≫ (X.e x y').hom = (X.e x y).hom ≫ r)
    (h₂ : (X.T.map r).app (b.obj z) ≫ (X.e (x ⊗ y') z).hom = (X.e (x ⊗ y) z).hom ≫ r₂)
    (h₃ : (X.T.map w).app (b.obj z) ≫ (X.e y' z).hom = (X.e y z).hom ≫ r₃)
    (h₄ : (X.T.obj (b.obj x)).map r₃ ≫ (X.e x (y' ⊗ z)).hom =
      (X.e x (y ⊗ z)).hom ≫ r₄)
    (h : r₂ ≫ b.map (α_ x y' z).hom = b.map (α_ x y z).hom ≫ r₄) :
    (X.T.map ((X.T.obj (b.obj x)).map w)).app (b.obj z) ≫ (X.baseAssoc x y' z).hom =
      (X.baseAssoc x y z).hom ≫ (X.T.obj (b.obj x)).map ((X.T.map w).app (b.obj z)) := by
  simp only [TensorExtension.baseAssoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← X.T.map_comp, h₁, X.T.map_comp, NatTrans.comp_app_assoc,
    reassoc_of% h₂, reassoc_of% h]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  have h₃' : (X.e y z).inv ≫ (X.T.map w).app (b.obj z) = r₃ ≫ (X.e y' z).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, h₃, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp, h₃', Functor.map_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [Iso.comp_inv_eq, Category.assoc, h₄, Iso.inv_hom_id_assoc]

/-- The associativity comparison respects, in the third variable, a morphism whose images on
tensor products of values of the base match under the associator of the source. -/
theorem baseAssoc_right_of_eq {x y z z' : E} {w : b.obj z ⟶ b.obj z'}
    {r : b.obj ((x ⊗ y) ⊗ z) ⟶ b.obj ((x ⊗ y) ⊗ z')} {r₃ : b.obj (y ⊗ z) ⟶ b.obj (y ⊗ z')}
    {r₄ : b.obj (x ⊗ y ⊗ z) ⟶ b.obj (x ⊗ y ⊗ z')}
    (h₁ : (X.T.obj (b.obj (x ⊗ y))).map w ≫ (X.e (x ⊗ y) z').hom = (X.e (x ⊗ y) z).hom ≫ r)
    (h₃ : (X.T.obj (b.obj y)).map w ≫ (X.e y z').hom = (X.e y z).hom ≫ r₃)
    (h₄ : (X.T.obj (b.obj x)).map r₃ ≫ (X.e x (y ⊗ z')).hom =
      (X.e x (y ⊗ z)).hom ≫ r₄)
    (h : r ≫ b.map (α_ x y z').hom = b.map (α_ x y z).hom ≫ r₄) :
    (X.T.obj ((X.T.obj (b.obj x)).obj (b.obj y))).map w ≫ (X.baseAssoc x y z').hom =
      (X.baseAssoc x y z).hom ≫ (X.T.obj (b.obj x)).map ((X.T.obj (b.obj y)).map w) := by
  simp only [TensorExtension.baseAssoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [NatTrans.naturality_assoc, reassoc_of% h₁, reassoc_of% h]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  have h₃' : (X.e y z).inv ≫ (X.T.obj (b.obj y)).map w = r₃ ≫ (X.e y z').inv := by
    rw [Iso.eq_comp_inv, Category.assoc, h₃, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp, h₃', Functor.map_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [Iso.comp_inv_eq, Category.assoc, h₄, Iso.inv_hom_id_assoc]

end TensorExtension

end Canon
