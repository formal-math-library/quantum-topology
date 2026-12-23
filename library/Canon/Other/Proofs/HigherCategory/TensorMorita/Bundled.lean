import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule

/-!
# Finite tensor categories and finite bimodule categories, bundled

The objects and the 1-morphisms of the Morita 3-category of finite tensor categories: finite
rigid linear monoidal categories, and bimodule categories between them whose underlying linear
category is finite. Equivalence of bimodule categories is a property of a bimodule functor.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable (k : Type w) [Field k]

/-- A finite tensor category over `k`, bundled: a finite linear abelian category with a bilinear
rigid monoidal structure.


-/
structure FiniteTensorCat where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  [rigid : RigidCategory carrier]
  [isFiniteCategory : IsFiniteCategory k carrier]

namespace FiniteTensorCat

variable {k}

instance (S : FiniteTensorCat.{w, v, u} k) : Category.{v} S.carrier := S.category

instance (S : FiniteTensorCat.{w, v, u} k) : Abelian S.carrier := S.abelian

instance (S : FiniteTensorCat.{w, v, u} k) : Linear k S.carrier := S.linear

instance (S : FiniteTensorCat.{w, v, u} k) : MonoidalCategory S.carrier := S.monoidal

instance (S : FiniteTensorCat.{w, v, u} k) : MonoidalPreadditive S.carrier :=
  S.monoidalPreadditive

instance (S : FiniteTensorCat.{w, v, u} k) : MonoidalLinear k S.carrier := S.monoidalLinear

instance (S : FiniteTensorCat.{w, v, u} k) : RigidCategory S.carrier := S.rigid

instance (S : FiniteTensorCat.{w, v, u} k) : IsFiniteCategory k S.carrier := S.isFiniteCategory

instance (S : FiniteTensorCat.{w, v, u} k) (X : S.carrier) :
    PreservesFiniteColimits (tensorLeft X) := by
  have := (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  infer_instance

instance (S : FiniteTensorCat.{w, v, u} k) (X : S.carrier) :
    PreservesFiniteColimits (tensorRight X) := by
  have := (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  infer_instance

end FiniteTensorCat

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]

/-- A finite bimodule category, bundled: a bimodule category whose underlying linear category is
finite.

-/
structure FiniteBimoduleCat where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [leftAction : MonoidalLeftAction C carrier]
  [rightAction : MonoidalRightAction D carrier]
  [bimodule : BimoduleCategory k C D carrier]
  [isFiniteCategory : IsFiniteCategory k carrier]

namespace FiniteBimoduleCat

variable {k C D}

instance (M : FiniteBimoduleCat.{w, v, u} k C D) : Category.{v} M.carrier := M.category

instance (M : FiniteBimoduleCat.{w, v, u} k C D) : Abelian M.carrier := M.abelian

instance (M : FiniteBimoduleCat.{w, v, u} k C D) : Linear k M.carrier := M.linear

instance (M : FiniteBimoduleCat.{w, v, u} k C D) : MonoidalLeftAction C M.carrier := M.leftAction

instance (M : FiniteBimoduleCat.{w, v, u} k C D) : MonoidalRightAction D M.carrier :=
  M.rightAction

instance (M : FiniteBimoduleCat.{w, v, u} k C D) : BimoduleCategory k C D M.carrier := M.bimodule

instance (M : FiniteBimoduleCat.{w, v, u} k C D) : IsFiniteCategory k M.carrier :=
  M.isFiniteCategory

end FiniteBimoduleCat

/-- A finite tensor category as a finite bimodule category over itself, by
`BimoduleCategory.regular`. -/
def FiniteTensorCat.regularBimodule (S : FiniteTensorCat.{w, v, u} k) :
    FiniteBimoduleCat.{w, v, u} k S.carrier S.carrier where
  carrier := S.carrier
  leftAction := MonoidalCategory.selfLeftAction S.carrier
  rightAction := MonoidalCategory.selRightfAction S.carrier
  bimodule := BimoduleCategory.regular k S.carrier

section

variable {k C D}
  {M : Type u₃} [Category.{v₃} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₄} [Category.{v₄} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]

/-- A bimodule functor with a bimodule functor in the opposite direction such that both
composites are isomorphic, as bimodule functors, to the identity.

-/
def BimoduleFunctor.IsBimoduleEquivalence (F : BimoduleFunctor k C D M N) : Prop :=
  ∃ G : BimoduleFunctor k C D N M,
    Nonempty (F.comp G ≅ BimoduleFunctor.id k C D M) ∧
      Nonempty (G.comp F ≅ BimoduleFunctor.id k C D N)

variable (k C D M N) in
/-- Two bimodule categories are equivalent if some bimodule functor between them is an equivalence
of bimodule categories.

-/
def AreBimoduleEquivalent : Prop :=
  ∃ F : BimoduleFunctor k C D M N, F.IsBimoduleEquivalence

end

end Canon
