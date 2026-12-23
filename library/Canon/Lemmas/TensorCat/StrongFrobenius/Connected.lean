/-
Simple objects of an indecomposable semisimple module category are connected by the action.
-/
import Canon.Lemmas.TensorCat.StrongFrobenius.Regular

/-!
# Indecomposable module categories are connected

Let `M` be a semisimple module category over a multitensor category `C`.

* `TensorCat.IsIndecomposableAction.exists_hom_ne_zero`: if `M` is indecomposable, then for
  any two simple objects `m` and `n` of `M` some `X ⊙ₗ m` receives a non-zero morphism from
  `n`.
* `TensorCat.isIndecomposableAction_iff_exists_hom_ne_zero`: `M` is indecomposable exactly when
  it has a non-zero object and any two of its simple objects are connected in this way.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M] [IsSemisimple M]

include k in
/-- In an indecomposable semisimple module category `M` over a multitensor category, any two
simple objects are connected by the action: for simple objects `m` and `n` there are an
object `X` of the acting category and a non-zero morphism `n ⟶ X ⊙ₗ m`. -/
theorem IsIndecomposableAction.exists_hom_ne_zero (h : IsIndecomposableAction C M) (m n : M)
    [Simple m] [Simple n] : ∃ (X : C) (f : n ⟶ X ⊙ₗ m), f ≠ 0 :=
  exists_hom_ne_zero_of_forall_decomposition k h.2 m n

include k in
/-- A semisimple module category over a multitensor category is indecomposable exactly when
it has an object that is not zero and any two of its simple objects are connected by the
action. -/
theorem isIndecomposableAction_iff_exists_hom_ne_zero :
    IsIndecomposableAction C M ↔ (∃ m : M, ¬ IsZero m) ∧
      ∀ m n : M, Simple m → Simple n → ∃ (X : C) (f : n ⟶ X ⊙ₗ m), f ≠ 0 :=
  ⟨fun h => ⟨h.1, fun m n _ _ => h.exists_hom_ne_zero k m n⟩,
    fun h => ⟨h.1, fun P Q hP hQ hdec hPQ hQP =>
      isZero_or_isZero_of_exists_hom_ne_zero h.2 P Q hP hQ hdec hPQ hQP⟩⟩

end TensorCat
