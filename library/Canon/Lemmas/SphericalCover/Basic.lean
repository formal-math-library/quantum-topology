/-
The spherical cover of a monoidal category: objects with a two-sided dual for which the two
traces agree, and the morphisms whose two mates agree.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.SquaredNorm.Twist
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.TransferInstance

/-!
# The spherical cover of a monoidal category

Let `C` be a monoidal category. An object `X` with a two-sided dual `X'`, that is with exact
pairings `(X, X')` and `(X', X)`, has a right and a left trace on its endomorphisms
(`Pivotal.rightTrace`, `Pivotal.leftTrace`). The spherical cover of `C` has as objects the
objects of `C` together with a two-sided dual for which the two traces agree, and as morphisms
the morphisms of `C` whose two mates agree (`Pivotal.MatesAgree`).

* `TensorCat.matesAgree_iff_twist`: the two mates of `f` agree exactly when `f` is its own
  double mate `SquaredNorm.twist`; such morphisms contain the zero morphism and are closed
  under sums, negatives and scalar multiples.
* `TensorCat.SphericalCover C`: the spherical cover, with its category structure, the forgetful
  functor `TensorCat.SphericalCover.forget` to `C`, which is faithful, and, when `C` is
  preadditive or linear with a compatible tensor product, the preadditive or linear structure
  for which the forgetful functor is additive or linear.

Choosing a two-sided dual of `X` amounts to choosing a dual and an isomorphism of `X` with its
double dual, so the spherical cover is a form of the pivotalization of Etingof, Nikshych and
Ostrik (*On fusion categories*, Remark 3.1), cut down to the objects on which the two traces
agree. Its monoidal structure, duals and spherical structure are in
`Canon.Lemmas.SphericalCover.Monoidal` and `Canon.Lemmas.SphericalCover.Pivotal`.
-/

open CategoryTheory MonoidalCategory Pivotal

universe w v u

namespace TensorCat

section LeftMate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {X X' Y Y' : C} [ExactPairing X' X] [ExactPairing Y' Y]

/-- Two morphisms with the same right mate are equal. -/
theorem rightMate_injective {f g : Y' ⟶ X'}
    (h : rightMate Y' Y X' X f = rightMate Y' Y X' X g) : f = g := by
  rw [← leftMate_rightMate Y' Y X' X f, ← leftMate_rightMate Y' Y X' X g, h]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The left mate of a zero morphism is zero. -/
theorem leftMate_zero : leftMate X X' Y Y' (0 : X ⟶ Y) = 0 := by
  apply rightMate_injective (X := X) (Y := Y)
  rw [rightMate_leftMate, CenterInduction.rightMate_zero]

/-- Taking left mates is additive. -/
theorem leftMate_add (f g : X ⟶ Y) :
    leftMate X X' Y Y' (f + g) = leftMate X X' Y Y' f + leftMate X X' Y Y' g := by
  apply rightMate_injective (X := X) (Y := Y)
  rw [rightMate_leftMate, CenterInduction.rightMate_add, rightMate_leftMate, rightMate_leftMate]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Taking left mates commutes with scalars. -/
theorem leftMate_smul (c : k) (f : X ⟶ Y) :
    leftMate X X' Y Y' (c • f) = c • leftMate X X' Y Y' f := by
  apply rightMate_injective (X := X) (Y := Y)
  rw [rightMate_leftMate, CenterInduction.rightMate_smul, rightMate_leftMate]

end LeftMate

section Agree

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- The two mates of a morphism agree exactly when the morphism is its own double mate. -/
theorem matesAgree_iff_twist (f : X ⟶ Y) :
    MatesAgree X X' Y Y' f ↔ SquaredNorm.twist X X' Y Y' f = f := by
  unfold MatesAgree SquaredNorm.twist
  constructor
  · intro h
    rw [h, rightMate_leftMate]
  · intro h
    apply rightMate_injective (X := X) (Y := Y)
    rw [h, rightMate_leftMate]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The two mates of a zero morphism agree. -/
theorem matesAgree_zero : MatesAgree X X' Y Y' (0 : X ⟶ Y) := by
  unfold MatesAgree
  rw [CenterInduction.rightMate_zero, leftMate_zero]

/-- If the two mates of `f` and of `g` agree, so do those of `f + g`. -/
theorem matesAgree_add {f g : X ⟶ Y} (hf : MatesAgree X X' Y Y' f)
    (hg : MatesAgree X X' Y Y' g) : MatesAgree X X' Y Y' (f + g) := by
  unfold MatesAgree at hf hg ⊢
  rw [CenterInduction.rightMate_add, leftMate_add, hf, hg]

/-- If the two mates of `f` agree, so do those of `-f`. -/
theorem matesAgree_neg {f : X ⟶ Y} (hf : MatesAgree X X' Y Y' f) :
    MatesAgree X X' Y Y' (-f) := by
  unfold MatesAgree at hf ⊢
  have h1 : rightMate X X' Y Y' (-f) = -rightMate X X' Y Y' f := by
    rw [eq_neg_iff_add_eq_zero, ← CenterInduction.rightMate_add, neg_add_cancel,
      CenterInduction.rightMate_zero]
  have h2 : leftMate X X' Y Y' (-f) = -leftMate X X' Y Y' f := by
    rw [eq_neg_iff_add_eq_zero, ← leftMate_add, neg_add_cancel, leftMate_zero]
  rw [h1, h2, hf]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- If the two mates of `f` agree, so do those of a scalar multiple of `f`. -/
theorem matesAgree_smul (c : k) {f : X ⟶ Y} (hf : MatesAgree X X' Y Y' f) :
    MatesAgree X X' Y Y' (c • f) := by
  unfold MatesAgree at hf ⊢
  rw [CenterInduction.rightMate_smul, leftMate_smul, hf]

end Agree

/-- The spherical cover of a monoidal category `C`: its objects are the objects of `C` with a
two-sided dual, that is an object `dual` and two exact pairings, `(obj, dual)` and
`(dual, obj)`, such that the right and the left trace of every endomorphism of `obj` agree. -/
structure SphericalCover (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The underlying object. -/
  obj : C
  /-- The two-sided dual of the underlying object. -/
  dual : C
  /-- The pairing that makes `dual` a right dual of `obj`. -/
  pairing : ExactPairing obj dual
  /-- The pairing that makes `dual` a left dual of `obj`. -/
  copairing : ExactPairing dual obj
  /-- The right and the left trace agree on every endomorphism. -/
  balanced : ∀ f : obj ⟶ obj, rightTrace obj dual f = leftTrace obj dual f

namespace SphericalCover

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

instance instPairing (A : SphericalCover C) : ExactPairing A.obj A.dual :=
  A.pairing

instance instCopairing (A : SphericalCover C) : ExactPairing A.dual A.obj :=
  A.copairing

/-- A morphism of the spherical cover: a morphism of the underlying objects whose two mates,
for the two pairings of source and target, agree. -/
structure Hom (A B : SphericalCover C) where
  /-- The underlying morphism. -/
  hom : A.obj ⟶ B.obj
  /-- Its two mates agree. -/
  agree : MatesAgree A.obj A.dual B.obj B.dual hom

instance instCategory : Category (SphericalCover C) where
  Hom A B := Hom A B
  id A := ⟨𝟙 A.obj, CenterInduction.matesAgree_id A.obj A.dual⟩
  comp f g := ⟨f.hom ≫ g.hom, CenterInduction.matesAgree_comp f.agree g.agree⟩
  id_comp f := by
    cases f
    simp
  comp_id f := by
    cases f
    simp
  assoc f g h := by
    simp

/-- Two morphisms of the spherical cover with the same underlying morphism are equal. -/
theorem hom_ext {A B : SphericalCover C} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The underlying morphism of a composite. -/
theorem comp_hom {A B D : SphericalCover C} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

variable (C) in
/-- The functor from the spherical cover to the category that forgets the two-sided dual. -/
def forget : SphericalCover C ⥤ C where
  obj A := A.obj
  map f := f.hom

instance : (forget C).Faithful where
  map_injective h := hom_ext h

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The morphisms between the underlying objects whose two mates agree, as an additive
subgroup. -/
def homAddSubgroup (A B : SphericalCover C) : AddSubgroup (A.obj ⟶ B.obj) where
  carrier := {f | MatesAgree A.obj A.dual B.obj B.dual f}
  zero_mem' := matesAgree_zero
  add_mem' := matesAgree_add
  neg_mem' := matesAgree_neg

/-- The morphisms of the spherical cover are the morphisms of the underlying objects whose two
mates agree. -/
def homEquiv (A B : SphericalCover C) : (A ⟶ B) ≃ homAddSubgroup A B where
  toFun f := ⟨f.hom, f.agree⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPreadditive : Preadditive (SphericalCover C) where
  homGroup A B := (homEquiv A B).addCommGroup
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add ..)

instance : (forget C).Additive where
  map_add := rfl

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance instLinear : Linear k (SphericalCover C) where
  homModule A B :=
    letI : SMul k (A ⟶ B) := ⟨fun r f => ⟨r • f.hom, matesAgree_smul r f.agree⟩⟩
    Function.Injective.module k (forget C).mapAddHom (forget C).map_injective fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul ..)

instance : (forget C).Linear k where
  map_smul _ _ := rfl

end Preadditive

end SphericalCover

end TensorCat
