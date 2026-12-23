import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Couniversal arrows and products with objects that have a dual

A monoidal functor `F` keeps couniversal arrows `F M ⟶ R` when both sides are multiplied with an
object that has a dual.

## Main results

* `CategoryTheory.Functor.bijective_map_comp_whiskerRight`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- **Couniversal arrows, multiplied with an object that has a dual, are couniversal.** -/
theorem bijective_map_comp_whiskerRight (F : C ⥤ D) [F.Monoidal] {M : C} {R : D}
    {a : F.obj M ⟶ R} (ha : ∀ N, Function.Bijective fun φ : N ⟶ M => F.map φ ≫ a) (K' K : C)
    [ExactPairing K' K] (N : C) :
    Function.Bijective fun φ : N ⟶ M ⊗ K => F.map φ ≫ δ F M K ≫ a ▷ F.obj K := by
  let _ := mapExactPairing F K' K
  refine (Function.Bijective.of_comp_iff _ (tensorRightHomEquiv N K' K M).bijective).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
    ((tensorRightHomEquiv (F.obj N) (F.obj K') (F.obj K) R).bijective.comp
      ((μIso F N K').symm.homFromEquiv.bijective.comp (ha _)))
  have h : η_ (F.obj K') (F.obj K) = ε F ≫ F.map (η_ K' K) ≫ δ F K' K := rfl
  simp [tensorRightHomEquiv, h]

end CategoryTheory.Functor
