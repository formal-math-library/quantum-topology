/-
Labelled copies of a preadditive category: pairs of an object and a degree, with the morphisms
that vanish unless the degrees agree.
-/
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Simple

/-!
# Homogeneous objects

For a preadditive category `C` and a type `G` of degrees, `TensorCat.Homogeneous C G` is the
category of pairs `(X, g)` of an object of `C` and a degree, a morphism `(X, g) ⟶ (Y, h)` being
a morphism `X ⟶ Y` of `C` that is zero unless `g = h`. It is the category of the objects of
`C` placed in a single degree, inside the `G`-graded objects of `C`.

When `C` is monoidal, with a tensor product that is additive in each variable, and `G` is a
monoid, the pairs are tensored componentwise, `(X, g) ⊗ (Y, h) = (X ⊗ Y, g * h)`.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- A pair of an object of `C` and a degree in `G`. -/
structure Homogeneous (C : Type u) (G : Type w) where
  /-- The underlying object. -/
  obj : C
  /-- The degree. -/
  deg : G

namespace Homogeneous

variable {C : Type u} [Category.{v} C] [Preadditive C] {G : Type w}

/-- The morphisms of `C` between the underlying objects that vanish unless the degrees
agree. -/
def homSubgroup (A B : Homogeneous C G) : AddSubgroup (A.obj ⟶ B.obj) where
  carrier := {f | A.deg ≠ B.deg → f = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {a b} ha hb h => by rw [ha h, hb h, add_zero]
  neg_mem' := fun {a} ha h => by rw [ha h, neg_zero]

/-- The category of the pairs: a morphism is a morphism of the underlying objects that vanishes
unless the degrees agree. -/
instance : Category.{v} (Homogeneous C G) where
  Hom A B := homSubgroup A B
  id A := ⟨𝟙 A.obj, fun h => absurd rfl h⟩
  comp {A B D} f g := ⟨f.1 ≫ g.1, fun h => by
    by_cases h1 : A.deg = B.deg
    · have h2 : B.deg ≠ D.deg := fun h2 => h (h1.trans h2)
      rw [g.2 h2, comp_zero]
    · rw [f.2 h1, zero_comp]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

/-- The identity of a pair is the identity of the underlying object. -/
@[simp]
theorem id_val (A : Homogeneous C G) : (𝟙 A : A ⟶ A).1 = 𝟙 A.obj :=
  rfl

/-- Morphisms of pairs are composed as morphisms of the underlying objects. -/
@[simp]
theorem comp_val {A B D : Homogeneous C G} (f : A ⟶ B) (g : B ⟶ D) : (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

/-- Morphisms of pairs are added as morphisms of the underlying objects. -/
instance : Preadditive (Homogeneous C G) where
  homGroup A B := inferInstanceAs (AddCommGroup (homSubgroup A B))
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

/-- The zero morphism of pairs is the zero morphism of the underlying objects. -/
@[simp]
theorem zero_val (A B : Homogeneous C G) : (0 : A ⟶ B).1 = 0 :=
  rfl

/-- A morphism between two objects of the same degree. -/
def homMk {A B : Homogeneous C G} (f : A.obj ⟶ B.obj) (h : A.deg = B.deg) : A ⟶ B :=
  ⟨f, fun h' => absurd h h'⟩

/-- An isomorphism between two objects of the same degree. -/
def isoMk {A B : Homogeneous C G} (e : A.obj ≅ B.obj) (h : A.deg = B.deg) : A ≅ B where
  hom := homMk e.hom h
  inv := homMk e.inv h.symm
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- A morphism between objects of different degrees is zero. -/
theorem eq_zero_of_deg_ne {A B : Homogeneous C G} (f : A ⟶ B) (h : A.deg ≠ B.deg) : f = 0 :=
  Subtype.ext (f.2 h)

/-- An isomorphism of pairs gives an isomorphism of the underlying objects. -/
def objIso {A B : Homogeneous C G} (e : A ≅ B) : A.obj ≅ B.obj where
  hom := e.hom.1
  inv := e.inv.1
  hom_inv_id := congrArg Subtype.val e.hom_inv_id
  inv_hom_id := congrArg Subtype.val e.inv_hom_id

/-- Isomorphic pairs with non-zero underlying objects have the same degree. -/
theorem deg_eq_of_iso {A B : Homogeneous C G} (e : A ≅ B) (hA : 𝟙 A.obj ≠ 0) :
    A.deg = B.deg := by
  by_contra h
  apply hA
  have h1 := congrArg Subtype.val e.hom_inv_id
  rw [eq_zero_of_deg_ne e.hom h] at h1
  simpa using h1.symm

/-- A simple object of `C`, placed in any degree, is a simple object. -/
theorem simple_mk (Y : C) [Simple Y] (g : G) : Simple (⟨Y, g⟩ : Homogeneous C G) where
  mono_isIso_iff_nonzero {B} f _ := by
    constructor
    · intro hf h0
      have h1 : 𝟙 Y = 0 := by
        have h2 : (inv f).1 ≫ f.1 = 𝟙 Y := congrArg Subtype.val (IsIso.inv_hom_id f)
        rw [congrArg Subtype.val h0, zero_val, comp_zero] at h2
        exact h2.symm
      exact id_nonzero Y h1
    · intro hf
      have hdeg : B.deg = g := by
        by_contra h
        exact hf (eq_zero_of_deg_ne f h)
      have hmono : Mono f.1 := ⟨fun {W} a b hab => by
        have h3 : (homMk (A := ⟨W, B.deg⟩) (B := B) a rfl) ≫ f =
            homMk (A := ⟨W, B.deg⟩) b rfl ≫ f :=
          Subtype.ext hab
        exact congrArg Subtype.val ((cancel_mono f).1 h3)⟩
      have hne : f.1 ≠ 0 := fun h => hf (Subtype.ext h)
      have hiso : IsIso f.1 := (Simple.mono_isIso_iff_nonzero f.1).2 hne
      exact ⟨homMk (A := ⟨Y, g⟩) (B := B) (inv f.1) hdeg.symm,
        Subtype.ext (IsIso.hom_inv_id f.1), Subtype.ext (IsIso.inv_hom_id f.1)⟩

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [Monoid G]

/-- The tensor product of pairs: the tensor product of the underlying objects, in the product
of the degrees; the unit is the unit object in degree one. -/
instance : MonoidalCategoryStruct (Homogeneous C G) where
  tensorObj A B := ⟨A.obj ⊗ B.obj, A.deg * B.deg⟩
  whiskerLeft A {B D} f := ⟨A.obj ◁ f.1, fun h => by
    have h2 : B.deg ≠ D.deg := fun h2 => h (congrArg (A.deg * ·) h2)
    rw [f.2 h2, MonoidalPreadditive.whiskerLeft_zero]⟩
  whiskerRight {A B} f D := ⟨f.1 ▷ D.obj, fun h => by
    have h2 : A.deg ≠ B.deg := fun h2 => h (congrArg (· * D.deg) h2)
    rw [f.2 h2, MonoidalPreadditive.zero_whiskerRight]⟩
  tensorHom {A B D E} f g := ⟨f.1 ⊗ₘ g.1, fun h => by
    by_cases h1 : A.deg = B.deg
    · have h2 : D.deg ≠ E.deg := fun h2 => h (congrArg₂ (· * ·) h1 h2)
      rw [g.2 h2, MonoidalPreadditive.tensor_zero]
    · rw [f.2 h1, MonoidalPreadditive.zero_tensor]⟩
  tensorUnit := ⟨𝟙_ C, 1⟩
  associator A B D := isoMk (α_ A.obj B.obj D.obj) (mul_assoc _ _ _)
  leftUnitor A := isoMk (λ_ A.obj) (one_mul _)
  rightUnitor A := isoMk (ρ_ A.obj) (mul_one _)

/-- The pairs form a monoidal category, with the associativity and unit constraints of the
underlying objects. -/
instance : MonoidalCategory (Homogeneous C G) where
  tensorHom_def f g := Subtype.ext (tensorHom_def f.1 g.1)
  id_tensorHom_id A B := Subtype.ext (id_tensorHom_id A.obj B.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Subtype.ext (tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id A B := Subtype.ext (whiskerLeft_id A.obj B.obj)
  id_whiskerRight A B := Subtype.ext (id_whiskerRight A.obj B.obj)
  associator_naturality f₁ f₂ f₃ := Subtype.ext (associator_naturality f₁.1 f₂.1 f₃.1)
  leftUnitor_naturality f := Subtype.ext (leftUnitor_naturality f.1)
  rightUnitor_naturality f := Subtype.ext (rightUnitor_naturality f.1)
  pentagon A B D E := Subtype.ext (pentagon A.obj B.obj D.obj E.obj)
  triangle A B := Subtype.ext (triangle A.obj B.obj)

end Monoidal

section Linear

variable (k : Type*) [Semiring k] [Linear k C]

/-- Scalars act on morphisms of pairs as on morphisms of the underlying objects. -/
instance : Linear k (Homogeneous C G) where
  homModule A B :=
    { smul := fun c f => ⟨c • f.1, fun h => by rw [f.2 h, smul_zero]⟩
      one_smul := fun f => Subtype.ext (one_smul k f.1)
      mul_smul := fun c c' f => Subtype.ext (mul_smul c c' f.1)
      smul_zero := fun c => Subtype.ext (smul_zero c)
      smul_add := fun c f f' => Subtype.ext (smul_add c f.1 f'.1)
      add_smul := fun c c' f => Subtype.ext (add_smul c c' f.1)
      zero_smul := fun f => Subtype.ext (zero_smul k f.1) }
  smul_comp _ _ _ c f g := Subtype.ext (Linear.smul_comp _ _ _ c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (Linear.comp_smul _ _ _ f.1 c g.1)

end Linear

section Bicone

/-- A binary bicone of `C`, placed in one degree. -/
def biconeMk {P Q : C} (b : BinaryBicone P Q) (g : G) :
    BinaryBicone (⟨P, g⟩ : Homogeneous C G) ⟨Q, g⟩ where
  pt := ⟨b.pt, g⟩
  fst := homMk b.fst rfl
  snd := homMk b.snd rfl
  inl := homMk b.inl rfl
  inr := homMk b.inr rfl
  inl_fst := Subtype.ext b.inl_fst
  inl_snd := Subtype.ext b.inl_snd
  inr_fst := Subtype.ext b.inr_fst
  inr_snd := Subtype.ext b.inr_snd

/-- A biproduct of `C`, placed in one degree, is a biproduct. -/
def biconeMkIsBilimit {P Q : C} {b : BinaryBicone P Q} (hb : b.IsBilimit) (g : G) :
    (biconeMk b g).IsBilimit :=
  isBinaryBilimitOfTotal _ (Subtype.ext (IsBilimit.binary_total hb))

end Bicone

end Homogeneous

end TensorCat
