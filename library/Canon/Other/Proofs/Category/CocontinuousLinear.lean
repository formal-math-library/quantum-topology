import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor

/-!
# Cocontinuous linear functors and bifunctors

The morphisms between presentable linear categories are the linear functors which preserve small
colimits. The functors out of pairs are linear and cocontinuous in each variable, and may be
balanced over a monoidal category acting on the two factors.

The size of the colimits is the universe `v` of the spaces of morphisms.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u₁ u₂ u₃ u

variable (k : Type w) [CommRing k]

section

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N]

/-- A functor between linear categories which is linear and preserves small colimits: a morphism
of presentable linear categories when both categories are locally presentable.


-/
structure IsCocontinuousLinear {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M]
    {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] (F : M ⥤ N) : Prop where
  /-- The functor is additive on morphisms. -/
  additive : F.Additive
  /-- The functor commutes with scalar multiplication. -/
  linear : F.Linear k
  /-- The functor preserves small colimits. -/
  preservesColimits : PreservesColimitsOfSize.{v, v} F

variable (M N)

/-- Cocontinuous linear functors, as a property of objects of the functor category. -/
def cocontinuousLinearFunctors : ObjectProperty (M ⥤ N) := fun F ↦ IsCocontinuousLinear k F

/-- The category of cocontinuous linear functors and all natural transformations between them.

-/
abbrev CocontinuousLinearFunctor :=
  (cocontinuousLinearFunctors k M N).FullSubcategory

end

section

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A bifunctor which is linear and cocontinuous in each of its two variables.

-/
structure IsCocontinuousBilinear {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] (B : C ⥤ D ⥤ P) : Prop where
  /-- Cocontinuous and linear in the second variable. -/
  cocontinuousLinear_left : ∀ X : C, IsCocontinuousLinear k (B.obj X)
  /-- Cocontinuous and linear in the first variable. -/
  cocontinuousLinear_right : ∀ Y : D, IsCocontinuousLinear k (B.flip.obj Y)

variable (C D) in
/-- The category of bifunctors which are linear and cocontinuous in each variable. -/
abbrev CocontinuousBilinearFunctor (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :=
  ObjectProperty.FullSubcategory fun B : C ⥤ D ⥤ L ↦ IsCocontinuousBilinear k B

end

section

universe w₁

variable {k}
  {A : Type w₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]

variable (k A M N) in
/-- Balanced functors which are linear and cocontinuous in each variable, as a property of
balanced functors. -/
def cocontinuousBalancedFunctors (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    ObjectProperty (BalancedFunctor k A M N L) :=
  fun F ↦ IsCocontinuousBilinear k F.toFunctor

variable (k A M N) in
/-- The category of balanced functors that are linear and cocontinuous in each variable, with all
balanced transformations.

-/
abbrev CocontinuousBalancedFunctor (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :=
  (cocontinuousBalancedFunctors k A M N L).FullSubcategory

end

end Canon
