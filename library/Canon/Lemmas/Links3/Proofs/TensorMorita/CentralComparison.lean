import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralComparison
import Canon.Published3.BraidedMorita.CentralComparison

/-!
# Bimodule categories from functors to the Drinfeld centre

A left action of a monoidal category `A` on a right module category over `C` may be compared with
the action of `C` through a monoidal functor from `A` to the Drinfeld centre of `C`, and then the
two actions commute.  The proofs and the official definition give this bimodule category with
slightly different laws for the comparison: naturality in the two variables together or one after
the other, and the half-braiding on one side of the law for tensor products or on the other.

## Main definitions and results

* `Published3.Links.CentralComparison.equiv`: the comparisons are the same.
* `Published3.Links.CentralComparison.bimoduleCategoryEquiv_bimoduleCategory`: so are the bimodule
  categories that they give.
-/

noncomputable section

namespace Published3.Links.CentralComparison

open CategoryTheory MonoidalCategory TensorCat Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {C : Type u} [Category.{v} C]
  [MonoidalCategory C]

section

variable {M : Type u} [Category.{v} M] [MonoidalRightAction C M]

/-- A comparison that is natural in each variable is natural. -/
private theorem natural_of_left_right [MonoidalLeftAction A M] {a a' : A} {m m' : M} {c c' : C}
    {f : a ⟶ a'} {g : m ⟶ m'} {φ : c ⟶ c'} {x : a ⊙ₗ m ⟶ m ⊙ᵣ c} {y : a' ⊙ₗ m ⟶ m ⊙ᵣ c'}
    {z : a' ⊙ₗ m' ⟶ m' ⊙ᵣ c'} (hl : f ⊵ₗ m ≫ y = x ≫ m ⊴ᵣ φ) (hr : a' ⊴ₗ g ≫ z = y ≫ g ⊵ᵣ c') :
    (f ⊙ₗₘ g) ≫ z = x ≫ (g ⊙ᵣₘ φ) := by
  rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def, Category.assoc, hr,
    reassoc_of% hl, MonoidalRightAction.action_exchange]

/-- A natural comparison is natural in the object that acts. -/
private theorem left_of_natural [MonoidalLeftAction A M] {a a' : A} {m : M} {c c' : C}
    {f : a ⟶ a'} {φ : c ⟶ c'} {x : a ⊙ₗ m ⟶ m ⊙ᵣ c} {y : a' ⊙ₗ m ⟶ m ⊙ᵣ c'}
    (h : (f ⊙ₗₘ 𝟙 m) ≫ y = x ≫ (𝟙 m ⊙ᵣₘ φ)) : f ⊵ₗ m ≫ y = x ≫ m ⊴ᵣ φ := by
  simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using h

/-- Two objects may be crossed on one side of an equation or on the other. -/
private theorem eq_comp_cross_iff {n₁ n₂ n₃ m : M} {p q t : C} (β : p ⊗ q ≅ q ⊗ p) {d : t ⟶ p ⊗ q}
    {x : n₁ ⟶ m ⊙ᵣ t} {y₁ : n₁ ⟶ n₂} {y₂ : n₂ ⟶ n₃} {y₃ : n₃ ⟶ (m ⊙ᵣ q) ⊙ᵣ p} :
    x ≫ m ⊴ᵣ d ≫ (αᵣ m p q).hom =
        y₁ ≫ y₂ ≫ y₃ ≫ (αᵣ m q p).inv ≫ m ⊴ᵣ β.inv ≫ (αᵣ m p q).hom ↔
      y₁ ≫ y₂ ≫ y₃ = x ≫ m ⊴ᵣ (d ≫ β.hom) ≫ (αᵣ m q p).hom := by
  rw [← cancel_mono ((αᵣ m p q).inv ≫ m ⊴ᵣ β.hom ≫ (αᵣ m q p).hom), eq_comm]
  simp

end

/-- A functor to the Drinfeld centre, under the name of the centre that the proofs use. -/
def toCenter (F : A ⥤ Center C) : A ⥤ Canon.DrinfeldCenter C := F

instance (F : A ⥤ Center C) [F.Monoidal] : (toCenter F).Monoidal := ‹F.Monoidal›

variable (F : A ⥤ Center C) [F.Monoidal] (M : Type u) [Category.{v} M]
  [MonoidalLeftAction A M] [MonoidalRightAction C M]

/-- **Comparisons.** The comparisons of the proofs are the official ones, with the same
isomorphisms. -/
def equiv : Canon.CentralComparison (toCenter F) M ≃ Published3.CentralComparison F M where
  toFun κ :=
    { iso := κ.iso
      naturality := fun f g => natural_of_left_right (κ.naturality_left f _)
        (κ.naturality_right _ g)
      tensor := fun a b m =>
        (eq_comp_cross_iff ((F.obj a).2.β (F.obj b).1)).1 (κ.iso_tensor a b m)
      unit := κ.iso_unit }
  invFun κ :=
    { iso := κ.iso
      naturality_left := fun f m => left_of_natural (κ.naturality f (𝟙 m))
      naturality_right := fun a _ _ g => κ.actionHomRight_comp_iso a g
      iso_unit := κ.unit
      iso_tensor := fun a b m =>
        (eq_comp_cross_iff ((F.obj a).2.β (F.obj b).1)).2 (κ.tensor a b m) }
  left_inv _ := rfl
  right_inv _ := rfl

variable {F M} {k : Type w} [Field k] [Preadditive A] [Linear k A] [Preadditive C] [Linear k C]
  [Preadditive M] [Linear k M]

/-- **The bimodule categories.** The bimodule category that the proofs make from a comparison, for
linear actions that are right exact in each variable, is the official one. -/
theorem bimoduleCategoryEquiv_bimoduleCategory (κ : Canon.CentralComparison (toCenter F) M)
    (h₁ : ∀ a : A, Canon.IsRightExactLinear k (MonoidalLeftAction.actionLeft M a))
    (h₂ : ∀ m : M, Canon.IsRightExactLinear k (MonoidalLeftAction.actionRight A m))
    (h₃ : ∀ c : C, Canon.IsRightExactLinear k (MonoidalRightAction.actionRight M c))
    (h₄ : ∀ m : M, Canon.IsRightExactLinear k (MonoidalRightAction.actionLeft C m)) :
    (bimoduleCategoryEquiv (κ.bimoduleCategory h₁ h₂ h₃ h₄)).1 =
      Published3.CentralComparison.bimoduleCategory (equiv F M κ) :=
  rfl

end Published3.Links.CentralComparison
