import Canon.Lemmas.FurtherTheorems.MonoidalTower.Deloopings

/-!
# Double deloopings

A 3-uple simplicial space that is trivial where one of the first two directions is and satisfies the
Segal condition in every direction is a 3-fold Segal space.  When the last direction is complete,
the space is the double delooping of a braided monoidal (∞,1)-category.

## Main results

* `Supplements.isNFoldSegal_two`, `Supplements.isKMonoidal_two`
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat

namespace Supplements

variable {X : NUpleSimplicialSpace.{u} 3} (hS : IsNUpleSegal X)
  (h : ∀ c : Fin 3 → SimplexCategory, c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌ →
    IsWeakEquivalence (toUnit (X.obj (op c))))

include h in
/-- The levels with a zero in one of the first two directions are trivial. -/
theorem isWeakEquivalence_toUnit_of_eq_zero {i : Fin 3} (hi : i.val < 2)
    {c : Fin 3 → SimplexCategory} (hc : c i = ⦋0⦌) : IsWeakEquivalence (toUnit (X.obj (op c))) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 3, i.val < 2 → i = 0 ∨ i = 1) i hi
  exacts [h c (.inl hc), h c (.inr hc)]

/-- The frozen direction has the index zero. -/
theorem freezeFunctor_obj_frozen {n : ℕ} (i : Fin n) (k l : Fin n → SimplexCategory) :
    (freezeFunctor i k).obj l i = ⦋0⦌ := by
  rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl]

include hS h in
/-- Such a 3-uple Segal space is a 3-fold Segal space. -/
theorem isNFoldSegal_two : IsNFoldSegal X := by
  refine ⟨hS, fun i k l => ?_⟩
  obtain hi | rfl : i.val < 2 ∨ i = 2 := by
    obtain h | h := lt_or_ge i.val 2
    exacts [.inl h, .inr (Fin.ext (by omega))]
  · exact IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_toUnit_of_eq_zero h hi (freezeFunctor_obj_frozen i k l))
      ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
        (isWeakEquivalence_toUnit_of_eq_zero h hi (freezeFunctor_obj_frozen i k _)))
  · have : IsIso ((freezeFunctor (2 : Fin 3) k).map (toZero l)) :=
      (isIso_pi_iff _).2 fun j => by fin_cases j <;> exact inferInstanceAs (IsIso (𝟙 _))
    exact isWeakEquivalence_of_isIso (X.map ((freezeFunctor (2 : Fin 3) k).map (toZero l)).op)

include hS h in
/-- **Double deloopings.**  When the last direction is complete, the space is the double delooping
of a braided monoidal (∞,1)-category. -/
theorem isKMonoidal_two (hC : ∀ k, IsCompleteSegalSpace (X.slice 2 k)) : IsKMonoidal 2 0 X := by
  refine ⟨⟨isNFoldSegal_two hS h, fun k => IsNUpleSegal.kanComplex_obj hS 0 k, fun i hi k => ?_,
    fun i hi => FurtherTheorems.MonoidalTower.satisfiesSC_of_isWeakEquivalence_toUnit
      fun _ => isWeakEquivalence_toUnit_of_eq_zero h hi⟩,
    fun j hj i hi k => isWeakEquivalence_toUnit_of_eq_zero h (by omega)
      (freezeFunctor_obj_frozen _ _ _)⟩
  obtain rfl : i = 2 := Fin.ext (by omega)
  exact hC _

end Supplements
