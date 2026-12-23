import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.BalancedUnique
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Transfer
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.SeparableCharZero

/-!
# Balanced Deligne–Kelly products of finite semisimple module categories

Over a field of characteristic zero every balanced Deligne–Kelly product over a cocomplete
multifusion category of two ind-completions of finite semisimple categories is again one.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.17.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe v u₁ u₂

variable {k : Type v} [Field k] [CharZero k]
  {A : Type u₁} [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsIndMultifusionCategory k A]
  {N : Type u₂} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]
  [MonoidalLeftAction A N]
  (hNr : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A n))
  (hNl : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N a))
  {M : Type u₂} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  [MonoidalRightAction A M]
  (hMr : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a))
  (hMl : ∀ m, IsCocontinuousLinear k (MonoidalRightAction.actionLeft A m : A ⥤ M))
  {Q : Type (max u₂ v)} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  {B : BalancedFunctor k A M N Q}

include hNr hNl hMr hMl in
/-- In characteristic zero a balanced Deligne–Kelly product of ind-completions of finite
semisimple categories is abelian and is the ind-completion of a finite semisimple category. -/
theorem BalancedFunctor.IsBalancedDeligneKellyProduct.exists_isIndFiniteSemisimple
    (hB : B.IsBalancedDeligneKellyProduct) :
    ∃ h : IsAbelianCategory Q, letI := h.abelian; IsIndFiniteSemisimple k Q := by
  obtain ⟨P, _, _, _, B₀, h₀, hP⟩ :=
    exists_isBalancedDeligneKellyProduct_isIndFiniteSemisimple hNr hNl hMr hMl
  obtain ⟨e, he, -⟩ := h₀.exists_equivalence hB
  have := he.additive
  have := he.linear
  refine ⟨.of_equivalence e, ?_⟩
  let _ := (IsAbelianCategory.of_equivalence e).abelian
  exact .of_equivalence e

end Canon
