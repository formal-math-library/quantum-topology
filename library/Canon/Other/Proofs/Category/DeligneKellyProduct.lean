import Canon.Other.Proofs.Category.CocontinuousLinear
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Deligne–Kelly products of presentable linear categories

The tensor product of locally presentable linear categories is characterized by a universal
property among bifunctors which are linear and cocontinuous in each variable. Its relative
(balanced) form for a right and a left module category over a monoidal category is characterized
by the same property among balanced bifunctors.

The size of the colimits is the universe `v` of the spaces of morphisms.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u₁ u₂ u₃ u u'

variable (k : Type w) [CommRing k]

section

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N]

/-- A cocontinuous linear functor is right exact. -/
theorem IsCocontinuousLinear.isRightExactLinear {F : M ⥤ N} (h : IsCocontinuousLinear k F) :
    IsRightExactLinear k F where
  additive := h.additive
  linear := h.linear
  preservesFiniteColimits := by
    have := h.preservesColimits
    have : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
    infer_instance

end

section

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A bifunctor cocontinuous in each variable stays so after a cocontinuous linear functor. -/
theorem IsCocontinuousBilinear.comp {B : C ⥤ D ⥤ P} (h : IsCocontinuousBilinear k B)
    {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] {G : P ⥤ L}
    (hG : IsCocontinuousLinear k G) :
    IsCocontinuousBilinear k (B ⋙ (Functor.whiskeringRight D P L).obj G) where
  cocontinuousLinear_left X := by
    obtain ⟨_, _, _⟩ := h.cocontinuousLinear_left X
    obtain ⟨_, _, _⟩ := hG
    exact ⟨inferInstanceAs (B.obj X ⋙ G).Additive, inferInstanceAs ((B.obj X ⋙ G).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (B.obj X ⋙ G))⟩
  cocontinuousLinear_right Y := by
    obtain ⟨_, _, _⟩ := h.cocontinuousLinear_right Y
    obtain ⟨_, _, _⟩ := hG
    exact ⟨inferInstanceAs (B.flip.obj Y ⋙ G).Additive,
      inferInstanceAs ((B.flip.obj Y ⋙ G).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (B.flip.obj Y ⋙ G))⟩

/-- Composition with a bifunctor `B`, from cocontinuous linear functors out of its target to
bifunctors cocontinuous in each variable. -/
def IsCocontinuousBilinear.postcomp {B : C ⥤ D ⥤ P} (h : IsCocontinuousBilinear k B)
    (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    CocontinuousLinearFunctor k P L ⥤ CocontinuousBilinearFunctor k C D L :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ Functor.whiskeringRight D P L ⋙ (Functor.whiskeringLeft C _ _).obj B)
    fun G ↦ h.comp k G.property

end

section

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A bifunctor `B` out of `C` and `D` exhibits the locally presentable category `P` as the
Deligne–Kelly product of `C` and `D` if it is linear and cocontinuous in each variable and
composition with it identifies, for every locally presentable linear category `L`, the groupoid of
cocontinuous linear functors `P ⥤ L` with the groupoid of bifunctors that are linear and
cocontinuous in each variable.


-/
structure IsDeligneKellyProduct (B : C ⥤ D ⥤ P) : Prop where
  /-- The product is locally presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{v} P
  /-- The bifunctor is linear and cocontinuous in each variable. -/
  isCocontinuousBilinear : IsCocontinuousBilinear k B
  /-- Composition with the bifunctor is an equivalence of groupoids. -/
  isEquivalence : ∀ (L : Type (max u (v + 1))) [Category.{v} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{v} L], (isCocontinuousBilinear.postcomp k L).core.IsEquivalence

end

section

universe w₁

variable {k}
  {A : Type w₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]

namespace BalancedFunctor

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Composition with a balanced functor `B` cocontinuous in each variable, from cocontinuous
linear functors out of its target to balanced functors cocontinuous in each variable. -/
def cocontinuousPostcomp {B : BalancedFunctor k A M N P}
    (h : IsCocontinuousBilinear k B.toFunctor)
    (L : Type u') [Category.{v} L] [Preadditive L] [Linear k L] :
    CocontinuousLinearFunctor k P L ⥤ CocontinuousBalancedFunctor k A M N L :=
  ObjectProperty.lift _
    (ObjectProperty.ιOfLE (fun _ hG ↦ IsCocontinuousLinear.isRightExactLinear k hG) ⋙
      B.postcomp L)
    fun G ↦ h.comp k G.property

/-- A balanced functor `B` exhibits the locally presentable category `P` as the balanced
(relative) Deligne–Kelly product of `M` and `N` over `A` if it is linear and cocontinuous in each
variable and composition with it is, for every locally presentable linear category `L`, an
equivalence from cocontinuous linear functors `P ⥤ L` to balanced functors cocontinuous in each
variable.


-/
structure IsBalancedDeligneKellyProduct (B : BalancedFunctor k A M N P) : Prop where
  /-- The product is locally presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{v} P
  /-- The balanced functor is linear and cocontinuous in each variable. -/
  isCocontinuousBilinear : IsCocontinuousBilinear k B.toFunctor
  /-- Composition with the balanced functor is an equivalence of categories. -/
  isEquivalence : ∀ (L : Type (max u (v + 1))) [Category.{v} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{v} L], (cocontinuousPostcomp isCocontinuousBilinear L).IsEquivalence

end BalancedFunctor

end

end Canon
