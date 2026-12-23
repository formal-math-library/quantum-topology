import Canon.Supergeometry.EuclideanLine.Twist

/-!
# Families of topological algebras and their bimodules

The internal category `TA` of topological algebras, in families over supermanifolds.  Its objects
are the families of topological algebras, its morphisms are the families of bimodules, and two
bimodules are composed by their tensor product over the algebra in the middle.  A tensor product is
given by its universal bilinear map.  All composites and tensor products exist: see the files
`Composite` and `Tensor` of this folder.

## Main definitions

* `Supermanifold.AlgebraSheaf S`: the families of topological algebras over `S`, with their maps
  `AlgebraSheaf.Map` over morphisms of parameter spaces.
* `Supermanifold.BimoduleSheaf A₁ A₀`: the families of bimodules, with their maps
  `BimoduleSheaf.Map`.
* `Supermanifold.AlgebraSheaf.bimodule A`: the unit, the algebra `A` as a bimodule over itself.
* `Supermanifold.BimoduleSheaf.IsComposite`: the composition of bimodules.
* `Supermanifold.AlgebraSheaf.IsTensor`, `Supermanifold.BimoduleSheaf.IsTensor`: the tensor products
  of algebras and of bimodules, the symmetric monoidal structure.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {S' S : Supermanifold.{u}}

/-- A **family of topological algebras** over `S`: a monoid among the families of topological vector
spaces with the completed projective tensor product.

See more: stolz-teichner-supersymmetric-field-theories p.52
See more: stolz-teichner-supersymmetric-field-theories p.53 -/
structure AlgebraSheaf (S : Supermanifold.{u}) where
  /-- The family of topological vector spaces. -/
  obj : ModuleSheaf S
  /-- The multiplication. -/
  mul : Bilinear obj obj obj
  /-- The unit. -/
  one : obj.sections ⊤
  parity_one : obj.parity ⊤ one = one
  mul_assoc : ∀ U x y z, mul.app U (mul.app U x y) z = mul.app U x (mul.app U y z)
  one_mul : ∀ U x, mul.app U (obj.restrict le_top one) x = x
  mul_one : ∀ U x, mul.app U x (obj.restrict le_top one) = x

/-- A map of families of algebras over a morphism `f` of parameter spaces, in the groupoid of
algebras: a multiplicative map that makes `A'` the pullback of `A`.

See more: stolz-teichner-supersymmetric-field-theories p.52
See more: stolz-teichner-supersymmetric-field-theories p.53 -/
structure AlgebraSheaf.Map (f : Hom S' S) (A' : AlgebraSheaf S') (A : AlgebraSheaf S) extends
    Cohomomorphism f A.obj A'.obj where
  isPullback : toCohomomorphism.IsPullback
  map_mul : ∀ U x y, app U (A.mul.app U x y) = A'.mul.app _ (app U x) (app U y)
  map_one : app ⊤ A.one = A'.one

/-- A **family of bimodules** over the families of algebras `A₁`, on the left, and `A₀`, on the
right.  In the internal category it is a morphism from `A₀` to `A₁`.

See more: stolz-teichner-supersymmetric-field-theories p.52
See more: stolz-teichner-supersymmetric-field-theories p.53 -/
structure BimoduleSheaf (A₁ A₀ : AlgebraSheaf S) where
  /-- The family of topological vector spaces. -/
  obj : ModuleSheaf S
  /-- The left action. -/
  left : Bilinear A₁.obj obj obj
  /-- The right action. -/
  right : Bilinear obj A₀.obj obj
  one_left : ∀ U x, left.app U (A₁.obj.restrict le_top A₁.one) x = x
  right_one : ∀ U x, right.app U x (A₀.obj.restrict le_top A₀.one) = x
  mul_left : ∀ U a b x, left.app U (A₁.mul.app U a b) x = left.app U a (left.app U b x)
  right_mul : ∀ U x a b, right.app U x (A₀.mul.app U a b) = right.app U (right.app U x a) b
  left_right : ∀ U a x b, right.app U (left.app U a x) b = left.app U a (right.app U x b)

/-- A cartesian map of families of bimodules over the maps `φ₁` and `φ₀` of the algebras: it is
compatible with the actions and makes `B'` the pullback of `B`.

See more: stolz-teichner-supersymmetric-field-theories p.52
See more: stolz-teichner-supersymmetric-field-theories p.53 -/
structure BimoduleSheaf.Map {f : Hom S' S} {A₁' A₀' : AlgebraSheaf S'} {A₁ A₀ : AlgebraSheaf S}
    (φ₁ : AlgebraSheaf.Map f A₁' A₁) (φ₀ : AlgebraSheaf.Map f A₀' A₀) (B' : BimoduleSheaf A₁' A₀')
    (B : BimoduleSheaf A₁ A₀) extends Cohomomorphism f B.obj B'.obj where
  isPullback : toCohomomorphism.IsPullback
  map_left : ∀ U a x, app U (B.left.app U a x) = B'.left.app _ (φ₁.app U a) (app U x)
  map_right : ∀ U x a, app U (B.right.app U x a) = B'.right.app _ (app U x) (φ₀.app U a)

/-- An algebra as a bimodule over itself, the identity morphism of the internal category.

See more: stolz-teichner-supersymmetric-field-theories p.52 -/
def AlgebraSheaf.bimodule (A : AlgebraSheaf S) : BimoduleSheaf A A where
  obj := A.obj
  left := A.mul
  right := A.mul
  one_left := A.one_mul
  right_one := A.mul_one
  mul_left := A.mul_assoc
  right_mul U x a b := (A.mul_assoc U x a b).symm
  left_right := A.mul_assoc

/-- The bilinear map `m` makes the bimodule `B` the **composite** of `B₂` and `B₁`, their tensor
product over the algebra `A₁` in the middle.  It always exists (`BimoduleSheaf.exists_isComposite`).

See more: stolz-teichner-supersymmetric-field-theories p.52 -/
structure BimoduleSheaf.IsComposite {A₂ A₁ A₀ : AlgebraSheaf S} {B₂ : BimoduleSheaf A₂ A₁}
    {B₁ : BimoduleSheaf A₁ A₀} {B : BimoduleSheaf A₂ A₀} (m : Bilinear B₂.obj B₁.obj B.obj) :
    Prop where
  isTensorOver : m.IsTensorOver B₂.right B₁.left
  left : ∀ U a x y, m.app U (B₂.left.app U a x) y = B.left.app U a (m.app U x y)
  right : ∀ U x y a, m.app U x (B₁.right.app U y a) = B.right.app U (m.app U x y) a

/-- The bilinear map `m` makes the algebra `D` the tensor product of `A` and `C`.  Homogeneous
sections that pass each other change the sign.  It always exists (`AlgebraSheaf.exists_isTensor`).

See more: stolz-teichner-supersymmetric-field-theories p.52
See more: stolz-teichner-supersymmetric-field-theories p.29 -/
structure AlgebraSheaf.IsTensor {A C D : AlgebraSheaf S} (m : Bilinear A.obj C.obj D.obj) :
    Prop where
  isTensor : Bilinear.IsTensor m
  one : m.app ⊤ A.one C.one = D.one
  mul : ∀ U a c a' c' p q, A.obj.HasDegree a' p → C.obj.HasDegree c q →
    D.mul.app U (m.app U a c) (m.app U a' c') =
      (-1 : ℤ) ^ (p * q) • m.app U (A.mul.app U a a') (C.mul.app U c c')

/-- The bilinear map `m` makes the bimodule `D` the tensor product of `B` and `C`, over the tensor
products `m₁` and `m₀` of the algebras.  It always exists (`BimoduleSheaf.exists_isTensor`).

See more: stolz-teichner-supersymmetric-field-theories p.52
See more: stolz-teichner-supersymmetric-field-theories p.29 -/
structure BimoduleSheaf.IsTensor {A₁ A₀ C₁ C₀ D₁ D₀ : AlgebraSheaf S} {B : BimoduleSheaf A₁ A₀}
    {C : BimoduleSheaf C₁ C₀} {D : BimoduleSheaf D₁ D₀} (m₁ : Bilinear A₁.obj C₁.obj D₁.obj)
    (m₀ : Bilinear A₀.obj C₀.obj D₀.obj) (m : Bilinear B.obj C.obj D.obj) : Prop where
  isTensor : Bilinear.IsTensor m
  left : ∀ U a c x y p q, B.obj.HasDegree x p → C₁.obj.HasDegree c q →
    D.left.app U (m₁.app U a c) (m.app U x y) =
      (-1 : ℤ) ^ (p * q) • m.app U (B.left.app U a x) (C.left.app U c y)
  right : ∀ U x y a c p q, A₀.obj.HasDegree a p → C.obj.HasDegree y q →
    D.right.app U (m.app U x y) (m₀.app U a c) =
      (-1 : ℤ) ^ (p * q) • m.app U (B.right.app U x a) (C.right.app U y c)

end Supermanifold

end
