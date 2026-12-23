/-
Tensor products of families, realised inside a monoidal category.
-/
import Canon.Lemmas.Published5.FamilyTensor
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Realisations of a family

Let categories `M g` with products `M g × M h → M (g h)` come with functors to a monoidal category
`D` that carry these products to the tensor product of `D`. Then the functor `X ↦ ⨁ X g` carries the
tensor product of families to that of `D`.

* `Published5.FamilyTensor.Realisation T D`: the functors.
* `Published5.FamilyTensor.Realisation.sum`: the functor `X ↦ ⨁ X g`.
* `Published5.FamilyTensor.Realisation.sumTensor`: the isomorphism
  `(⨁ X g) ⊗ (⨁ Y g) ≅ ⨁ (X ⊗ Y) g`, with its naturality and coherence.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe t v u v' u'

namespace FamilyTensor

/-- Functors from the categories `M g` to a monoidal category `D` that carry the products to the
tensor product. -/
structure Realisation {G : Type t} [Mul G] {M : G → Type u} [∀ g, Category.{v} (M g)]
    [∀ g, Preadditive (M g)] (T : FamilyTensor M) (D : Type u') [Category.{v'} D] [Preadditive D]
    [MonoidalCategory D] where
  /-- The functors. -/
  functor (g : G) : M g ⥤ D
  /-- They are additive. -/
  additive (g : G) : (functor g).Additive
  /-- They carry the products to the tensor product. -/
  mul {g h m : G} (p : g * h = m) (x : M g) (y : M h) :
    (functor m).obj (((T.mul p).obj x).obj y) ≅ (functor g).obj x ⊗ (functor h).obj y
  /-- This is natural in the first object. -/
  mul_left {g h m : G} (p : g * h = m) {x x' : M g} (φ : x ⟶ x') (y : M h) :
    (functor m).map (((T.mul p).map φ).app y) ≫ (mul p x' y).hom =
      (mul p x y).hom ≫ (functor g).map φ ▷ (functor h).obj y
  /-- This is natural in the second object. -/
  mul_right {g h m : G} (p : g * h = m) (x : M g) {y y' : M h} (φ : y ⟶ y') :
    (functor m).map (((T.mul p).obj x).map φ) ≫ (mul p x y').hom =
      (mul p x y).hom ≫ (functor g).obj x ◁ (functor h).map φ
  /-- The associativity isomorphisms are carried to the associator. -/
  mul_assoc {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b) (q' : f * b = m)
      (x : M f) (y : M g) (z : M h) :
    (mul q (((T.mul p).obj x).obj y) z).hom ≫ (mul p x y).hom ▷ (functor h).obj z ≫
        (α_ ((functor f).obj x) ((functor g).obj y) ((functor h).obj z)).hom =
      (functor m).map (T.assoc p q p' q' x y z).hom ≫
        (mul q' x (((T.mul p').obj y).obj z)).hom ≫ (functor f).obj x ◁ (mul p' y z).hom

namespace Realisation

attribute [reassoc] mul_left mul_right mul_assoc

variable {G : Type t} [Semigroup G] [Finite G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] [∀ g, HasFiniteBiproducts (M g)] {T : FamilyTensor M} {D : Type u'}
  [Category.{v'} D] [Preadditive D] [MonoidalCategory D] (R : T.Realisation D)

omit [Finite G] [∀ g, HasFiniteBiproducts (M g)] in
instance additive_functor (g : G) : (R.functor g).Additive :=
  R.additive g

omit [Finite G] [∀ g, HasFiniteBiproducts (M g)] in
@[reassoc]
theorem mul_inv_left {g h m : G} (p : g * h = m) {x x' : M g} (φ : x ⟶ x') (y : M h) :
    (R.functor g).map φ ▷ (R.functor h).obj y ≫ (R.mul p x' y).inv =
      (R.mul p x y).inv ≫ (R.functor m).map (((T.mul p).map φ).app y) := by
  rw [Iso.comp_inv_eq, Category.assoc, mul_left, Iso.inv_hom_id_assoc]

omit [Finite G] [∀ g, HasFiniteBiproducts (M g)] in
@[reassoc]
theorem mul_inv_right {g h m : G} (p : g * h = m) (x : M g) {y y' : M h} (φ : y ⟶ y') :
    (R.functor g).obj x ◁ (R.functor h).map φ ≫ (R.mul p x y').inv =
      (R.mul p x y).inv ≫ (R.functor m).map (((T.mul p).obj x).map φ) := by
  rw [Iso.comp_inv_eq, Category.assoc, mul_right, Iso.inv_hom_id_assoc]

omit [Finite G] [∀ g, HasFiniteBiproducts (M g)] in
@[reassoc]
theorem mul_assoc_inv {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b)
    (q' : f * b = m) (x : M f) (y : M g) (z : M h) :
    (R.mul p x y).inv ▷ (R.functor h).obj z ≫ (R.mul q (((T.mul p).obj x).obj y) z).inv ≫
        (R.functor m).map (T.assoc p q p' q' x y z).hom =
      (α_ ((R.functor f).obj x) ((R.functor g).obj y) ((R.functor h).obj z)).hom ≫
        (R.functor f).obj x ◁ (R.mul p' y z).inv ≫
          (R.mul q' x (((T.mul p').obj y).obj z)).inv := by
  rw [← cancel_mono (R.mul q' x (((T.mul p').obj y).obj z)).hom,
    ← cancel_mono ((R.functor f).obj x ◁ (R.mul p' y z).hom)]
  simp only [Category.assoc]
  rw [← R.mul_assoc p q p' q']
  simp

variable [HasFiniteBiproducts D]

/-- The direct sum of the parts of a family. -/
abbrev sumObj (X : ∀ g, M g) : D :=
  ⨁ fun g => (R.functor g).obj (X g)

/-- The inclusion of a part. -/
abbrev ι (X : ∀ g, M g) (g : G) : (R.functor g).obj (X g) ⟶ R.sumObj X :=
  biproduct.ι (fun g => (R.functor g).obj (X g)) g

/-- The direct sum of the parts of a morphism of families. -/
def sumMap {X Y : ∀ g, M g} (φ : X ⟶ Y) : R.sumObj X ⟶ R.sumObj Y :=
  biproduct.map fun g => (R.functor g).map (φ g)

omit [∀ g, HasFiniteBiproducts (M g)] in
@[reassoc]
theorem ι_sumMap {X Y : ∀ g, M g} (φ : X ⟶ Y) (g : G) :
    R.ι X g ≫ R.sumMap φ = (R.functor g).map (φ g) ≫ R.ι Y g :=
  biproduct.ι_map (fun g => (R.functor g).map (φ g)) g

/-- Morphisms out of the direct sum of a tensor product of families are determined on the
products. -/
theorem hom_ext_tensor {X Y : ∀ g, M g} {W : D} {φ ψ : R.sumObj (T.tensorObj X Y) ⟶ W}
    (h : ∀ {g h m : G} (p : g * h = m),
      (R.functor m).map (T.inj X Y p) ≫ R.ι (T.tensorObj X Y) m ≫ φ =
        (R.functor m).map (T.inj X Y p) ≫ R.ι (T.tensorObj X Y) m ≫ ψ) : φ = ψ :=
  biproduct.hom_ext' _ _ fun m => hom_ext_mapBiproduct (F := R.functor m) fun p => h p.2

/-- The morphism `(X ⊗ Y) m ⟶ (⨁ X g) ⊗ (⨁ Y g)`. -/
def splitPart (X Y : ∀ g, M g) (m : G) :
    (R.functor m).obj (T.tensorObj X Y m) ⟶ R.sumObj X ⊗ R.sumObj Y :=
  mapBiproductDesc (F := R.functor m) fun p =>
    (R.mul p.2 (X p.1.1) (Y p.1.2)).hom ≫ (R.ι X p.1.1 ⊗ₘ R.ι Y p.1.2)

/-- The morphism `⨁ (X ⊗ Y) g ⟶ (⨁ X g) ⊗ (⨁ Y g)`. -/
def split (X Y : ∀ g, M g) : R.sumObj (T.tensorObj X Y) ⟶ R.sumObj X ⊗ R.sumObj Y :=
  biproduct.desc (R.splitPart X Y)

@[reassoc]
theorem inj_split (X Y : ∀ g, M g) {g h m : G} (p : g * h = m) :
    (R.functor m).map (T.inj X Y p) ≫ R.ι (T.tensorObj X Y) m ≫ R.split X Y =
      (R.mul p (X g) (Y h)).hom ≫ (R.ι X g ⊗ₘ R.ι Y h) := by
  rw [split, biproduct.ι_desc]
  exact map_ι_mapBiproductDesc (F := R.functor m) _ (⟨(g, h), p⟩ : { p : G × G // p.1 * p.2 = m })

variable [MonoidalPreadditive D]

omit [Semigroup G] [∀ g, HasFiniteBiproducts (M g)] in
/-- Morphisms out of a tensor product of direct sums are determined on the summands. -/
theorem hom_ext_sum {A B : G → D} {W : D} {φ ψ : (⨁ A) ⊗ (⨁ B) ⟶ W}
    (h : ∀ g h, (biproduct.ι A g ⊗ₘ biproduct.ι B h) ≫ φ =
      (biproduct.ι A g ⊗ₘ biproduct.ι B h) ≫ ψ) : φ = ψ :=
  hom_ext_mapBiproduct (F := tensorRight (⨁ B)) fun g =>
    hom_ext_mapBiproduct (F := tensorLeft (A g)) fun h' => by
      simpa [tensorHom_def'] using h g h'

/-- The morphism `(⨁ X g) ⊗ (⨁ Y g) ⟶ ⨁ (X ⊗ Y) g`. -/
def join (X Y : ∀ g, M g) : R.sumObj X ⊗ R.sumObj Y ⟶ R.sumObj (T.tensorObj X Y) :=
  mapBiproductDesc (F := tensorRight (R.sumObj Y)) fun g =>
    mapBiproductDesc (F := tensorLeft ((R.functor g).obj (X g))) fun h =>
      (R.mul rfl (X g) (Y h)).inv ≫ (R.functor (g * h)).map (T.inj X Y rfl) ≫
        R.ι (T.tensorObj X Y) (g * h)

@[reassoc]
theorem ι_join (X Y : ∀ g, M g) {g h m : G} (p : g * h = m) :
    (R.ι X g ⊗ₘ R.ι Y h) ≫ R.join X Y =
      (R.mul p (X g) (Y h)).inv ≫ (R.functor m).map (T.inj X Y p) ≫ R.ι (T.tensorObj X Y) m := by
  subst p
  have h₁ : R.ι X g ▷ R.sumObj Y ≫ R.join X Y = _ :=
    map_ι_mapBiproductDesc (F := tensorRight (R.sumObj Y)) _ g
  rw [tensorHom_def', Category.assoc, h₁]
  exact map_ι_mapBiproductDesc (F := tensorLeft ((R.functor g).obj (X g))) _ h

/-- The direct sum of the parts carries the tensor product of families to the tensor product. -/
def sumTensor (X Y : ∀ g, M g) : R.sumObj X ⊗ R.sumObj Y ≅ R.sumObj (T.tensorObj X Y) where
  hom := R.join X Y
  inv := R.split X Y
  hom_inv_id := hom_ext_sum fun g h => by
    rw [ι_join_assoc R X Y rfl, inj_split, Iso.inv_hom_id_assoc, Category.comp_id]
  inv_hom_id := R.hom_ext_tensor fun p => by
    rw [inj_split_assoc, ι_join R X Y p, Iso.hom_inv_id_assoc, Category.comp_id]

theorem join_left {X X' : ∀ g, M g} (φ : X ⟶ X') (Y : ∀ g, M g) :
    R.sumMap φ ▷ R.sumObj Y ≫ R.join X' Y = R.join X Y ≫ R.sumMap (T.whiskerRight φ Y) :=
  hom_ext_sum fun g h => by
    rw [tensorHom_comp_whiskerRight_assoc, ι_sumMap, ← whiskerRight_comp_tensorHom_assoc,
      ι_join R X' Y rfl, ι_join_assoc R X Y rfl, ι_sumMap, ← Functor.map_comp_assoc,
      inj_whiskerRight, Functor.map_comp_assoc, Iso.eq_inv_comp, ← mul_left_assoc,
      Iso.hom_inv_id_assoc]

theorem join_right (X : ∀ g, M g) {Y Y' : ∀ g, M g} (φ : Y ⟶ Y') :
    R.sumObj X ◁ R.sumMap φ ≫ R.join X Y' = R.join X Y ≫ R.sumMap (T.whiskerLeft X φ) :=
  hom_ext_sum fun g h => by
    rw [tensorHom_comp_whiskerLeft_assoc, ι_sumMap, ← whiskerLeft_comp_tensorHom_assoc,
      ι_join R X Y' rfl, ι_join_assoc R X Y rfl, ι_sumMap, ← Functor.map_comp_assoc,
      inj_whiskerLeft, Functor.map_comp_assoc, Iso.eq_inv_comp, ← mul_right_assoc,
      Iso.hom_inv_id_assoc]

omit [Semigroup G] [∀ g, HasFiniteBiproducts (M g)] in
/-- Morphisms out of a tensor product of three direct sums are determined on the summands. -/
theorem hom_ext_sum₃ {A B C : G → D} {W : D} {φ ψ : ((⨁ A) ⊗ (⨁ B)) ⊗ (⨁ C) ⟶ W}
    (h : ∀ f g h, ((biproduct.ι A f ⊗ₘ biproduct.ι B g) ⊗ₘ biproduct.ι C h) ≫ φ =
      ((biproduct.ι A f ⊗ₘ biproduct.ι B g) ⊗ₘ biproduct.ι C h) ≫ ψ) : φ = ψ :=
  hom_ext_mapBiproduct (F := tensorRight (⨁ B) ⋙ tensorRight (⨁ C)) fun a =>
    hom_ext_mapBiproduct (F := tensorLeft (A a) ⋙ tensorRight (⨁ C)) fun b =>
      hom_ext_mapBiproduct (F := tensorLeft (A a ⊗ B b)) fun c => by
        simpa [tensorHom_def'] using h a b c

theorem join_assoc (X Y Z : ∀ g, M g) :
    R.join X Y ▷ R.sumObj Z ≫ R.join (T.tensorObj X Y) Z ≫ R.sumMap (T.assocHom X Y Z) =
      (α_ (R.sumObj X) (R.sumObj Y) (R.sumObj Z)).hom ≫
        R.sumObj X ◁ R.join Y Z ≫ R.join X (T.tensorObj Y Z) :=
  hom_ext_sum₃ fun f g h => by
    have p : f * (g * h) = f * g * h := (_root_.mul_assoc f g h).symm
    rw [tensorHom_comp_whiskerRight_assoc, ι_join R X Y rfl, ← whiskerRight_comp_tensorHom_assoc,
      ← whiskerRight_comp_tensorHom_assoc, ι_join_assoc R _ Z rfl, ι_sumMap,
      mul_inv_left_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
      T.map_inj_assocHom X Y Z rfl rfl rfl p, Functor.map_comp_assoc,
      R.mul_assoc_inv_assoc rfl rfl rfl p, MonoidalCategory.associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, ι_join R Y Z rfl, ← whiskerLeft_comp_tensorHom_assoc,
      ← whiskerLeft_comp_tensorHom_assoc, ι_join R X _ p, mul_inv_right_assoc, injRight,
      Functor.map_comp_assoc]

end Realisation

end FamilyTensor

end Published5

end
