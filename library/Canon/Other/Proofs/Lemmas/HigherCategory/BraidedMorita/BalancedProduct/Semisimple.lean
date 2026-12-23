import Canon.Other.Proofs.Lemmas.Category.Monad.Semisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Separable
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Universal

/-!
# Semisimple balanced Deligne–Kelly products

When the internal endomorphism algebra is separable and compact, the balanced Deligne–Kelly
product of two ind-completions of finite semisimple categories is again one.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.5.5.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u₁ u₂ u₃

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsIndMultifusionCategory k A]
  {M : Type u₃} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  [MonoidalRightAction A M]
  (hMr : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a))

omit [IsIndFiniteSemisimple k M] in
include hMr in
/-- Acting from the right by a compact object of a cocomplete multifusion category preserves
compact objects. -/
theorem isCompactPreserving_actionRight (c : A) [IsFinitelyPresentable.{v} c] :
    IsCompactPreserving (MonoidalRightAction.actionRight M c) := by
  intro m hm
  obtain ⟨-, ⟨_⟩⟩ := IsIndMultifusionCategory.hasDuals_of_compact (k := k) c ‹_›
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have := (hMr cᘁ).preservesColimits
  have : (MonoidalRightAction.actionRight M cᘁ).IsCardinalAccessible Cardinal.aleph0.{v} :=
    ⟨fun J _ _ ↦ inferInstance⟩
  exact (actionRightAdjunction (M := M) c cᘁ).isCardinalPresentable_leftAdjoint_obj
    Cardinal.aleph0 m

variable {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {g : N} {U : N ⥤ A} (adj : MonoidalLeftAction.actionRight A g ⊣ U)
  [IsFinitelyPresentable.{v} (U.obj g)]
  {s : U.obj g ⟶ U.obj g ⊗ U.obj g}

namespace InternalEnd

attribute [local instance] algebraLinear

omit [Preadditive N] [Linear k N] in
include hMr in
/-- Modules over a separable compact internal endomorphism algebra in the ind-completion of a
finite semisimple category form one again. -/
theorem exists_isIndFiniteSemisimple_algebra [(monad adj M : M ⥤ M).Additive]
    [(monad adj M : M ⥤ M).Linear k]
    (hl : act adj g ≫ s = U.obj g ◁ s ≫ (α_ _ _ _).inv ≫ act adj g ▷ U.obj g)
    (hr : act adj g ≫ s = s ▷ U.obj g ≫ (α_ _ _ _).hom ≫ U.obj g ◁ act adj g)
    (hs : s ≫ act adj g = 𝟙 _) :
    ∃ h : IsAbelianCategory (monad adj M).Algebra,
      letI := h.abelian
      IsIndFiniteSemisimple k (monad adj M).Algebra := by
  have := (monad_isCocontinuousLinear adj M hMr).preservesColimits
  obtain ⟨σ, hσ⟩ := exists_counit_section adj M hl hr hs
  exact exists_isIndFiniteSemisimple_monadAlgebra k (monad adj M)
    (isCompactPreserving_actionRight hMr (U.obj g)) σ hσ

end InternalEnd

end Canon
