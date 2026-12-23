import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Models.FurtherNotions.EnvelopingAlgebra.CentralSubsets
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.Bimodule
import Mathlib.GroupTheory.Perm.Fin

/-!
# The subsets of a monoid with multiplication from the two sides

A monoid `M` is an associative algebra among the sets with the cartesian product.  As a bimodule
over itself, it gives the subsets of `M × Mᵐᵒᵖ`, acting on the subsets of `M`.

## Main results

* `FurtherNotions.PowerSetBimodule.isBimodule`
* `FurtherNotions.PowerSetBimodule.not_isBimodule_left`: multiplication from the left alone.
* `FurtherNotions.PowerSetBimodule.not_isBimodule_self`: the monoid in place of the pairs.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat MonoidBar FoundationalLemmas.MonoidAction
open scoped Pointwise

noncomputable section

namespace FurtherNotions.PowerSetBimodule

/-- A monoid as an algebra among the sets. -/
abbrev algebra (M : Type) [Monoid M] :
    {A : NDelta.{1} 1 ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) A} :=
  ⟨monoidAlg M, isDeltaAlg_monoidAlg M⟩

attribute [local instance] TypeProd.isSymmetricMonoidal_proj

/-- The subsets of `P`, acting on the subsets of `X`, are the monoid `M` as a bimodule over itself.
-/
abbrev IsBimodule (M P X : Type) [Monoid M] [Monoid P] [MulAction P X] : Prop :=
  ∃ N, IsRegularBimodule TypeProd.proj (algebra M) N ∧
    IsModuleCategory (moduleDiagram TypeProd.proj PowerSets.map N.1) (orderedBarProj (Set P))
      (OrderedAction.proj (Set P) (Set X))

/-- The permutations of three points. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

section
attribute [local instance] MulAction.prodOfSMulCommClass

variable (M : Type) [Monoid M]

/-- **A monoid as a bimodule over itself**: the pairs act from the two sides. -/
theorem isBimodule : IsBimodule M (M × Mᵐᵒᵖ) M :=
  ⟨_, isRegularBimodule_actionModule M, PowerSets.isModuleCategory (M × Mᵐᵒᵖ) M⟩

variable {M}

/-- Another action of this kind is isomorphic to it. -/
theorem exists_equiv {P X : Type} [Monoid P] [MulAction P X] (h : IsBimodule M P X) :
    ∃ (τ : Set (M × Mᵐᵒᵖ) ≃ Set P) (μ : Set M ≃ Set X), ∀ g x, μ (g • x) = τ g • μ x := by
  obtain ⟨N, hN, hp⟩ := h
  obtain ⟨m, t, hm, ht, hmt⟩ := (PowerSets.isModuleCategory (M × Mᵐᵒᵖ) M).exists_isEquivalenceOver
    (hp.of_isRegularBimodule hN (isRegularBimodule_actionModule M))
  exact OrderedEndofunctors.exists_equiv hm ht hmt

/-- A set of pairs that multiplies as the identity from the two sides has one element. -/
theorem eq_one_of_smul_eq {T : Set (S₃ × S₃ᵐᵒᵖ)} (h : ∀ x : S₃, T • ({x} : Set S₃) = {x}) :
    T = {1} := by
  have hT : ∀ t ∈ T, t = 1 := fun t ht => by
    have h₂ : ∀ x, t.1 * (x * t.2.unop) = x := fun x => (h x).le ⟨t, ht, x, rfl, rfl⟩
    have h₁ : t.1 * t.2.unop = 1 := by rw [← one_mul t.2.unop]; exact h₂ 1
    obtain ⟨a, b⟩ := t
    obtain rfl : b = MulOpposite.op a⁻¹ :=
      MulOpposite.unop_injective (eq_inv_of_mul_eq_one_right h₁)
    have h₃ : ∀ a : S₃, (∀ x, a * (x * a⁻¹) = x) → a = 1 := by decide
    rw [h₃ a h₂]
    rfl
  obtain ⟨t, ht, -⟩ := (h 1).ge rfl
  exact Set.Subset.antisymm hT (by rw [Set.singleton_subset_iff, ← hT t ht]; exact ht)

end

/-- The monoid itself does not act from the two sides. -/
theorem not_isBimodule_self : ¬ IsBimodule S₃ S₃ S₃ := fun h => by
  obtain ⟨τ, -, -⟩ := exists_equiv h
  have e (X : Type) [Finite X] : Nat.card (Set X) = 2 ^ Nat.card X := by
    have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
  have : Finite S₃ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  have h₁ := Nat.pow_right_injective le_rfl ((e _).symm.trans ((Nat.card_congr τ).trans (e _)))
  rw [Nat.card_prod, Nat.card_congr MulOpposite.opEquiv.symm, Nat.card_eq_fintype_card,
    Fintype.card_perm] at h₁
  exact absurd h₁ (by decide)

/-- Multiplication from the left alone does not make the monoid a bimodule over itself. -/
theorem not_isBimodule_left :
    letI := MulAction.compHom S₃ (MonoidHom.fst S₃ S₃ᵐᵒᵖ)
    ¬ IsBimodule S₃ (S₃ × S₃ᵐᵒᵖ) S₃ := by
  let := MulAction.compHom S₃ (MonoidHom.fst S₃ S₃ᵐᵒᵖ)
  intro h
  obtain ⟨τ, μ, hμ⟩ := exists_equiv h
  have hb (b : S₃ᵐᵒᵖ) (y : Set S₃) : ({(1, b)} : Set (S₃ × S₃ᵐᵒᵖ)) • y = y := by
    rw [Set.singleton_smul]
    exact one_smul S₃ y
  have key (b : S₃ᵐᵒᵖ) : τ.symm {(1, b)} = {1} := eq_one_of_smul_eq fun x => μ.injective
    ((hμ _ _).trans (by rw [Equiv.apply_symm_apply, hb b]))
  have h₁ := τ.symm.injective ((key 1).trans (key (MulOpposite.op (Equiv.swap 0 1))).symm)
  have h₂ := congrArg Prod.snd (Set.singleton_injective h₁)
  exact absurd (congrArg MulOpposite.unop h₂) (by decide)

end FurtherNotions.PowerSetBimodule
