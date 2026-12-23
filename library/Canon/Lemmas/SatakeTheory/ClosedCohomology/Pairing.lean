import Canon.Lemmas.SatakeTheory.ClosedCohomology.Duality

/-!
# Products other than zero

## Main results

* `SatakeTheory.exists_comp_ne_zero`
-/

open CategoryTheory CategoryTheory.Limits

namespace SatakeTheory

/-- Where a functional makes composition with the maps of degree `a` nondegenerate, every
endomorphism of degree `a` other than zero has a product other than zero. -/
theorem exists_comp_ne_zero {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] {A K : C} (j : A ⟶ K) [IsIso j] {a b c : ℤ}
    (h : b + a = c) (t : Module.Dual k (A ⟶ A⟦c⟧))
    (ht : Function.Injective fun y : A ⟶ K⟦a⟧ => t.comp (Linear.leftComp k _ y))
    {x : ShiftedHom K K a} (hx : x ≠ 0) : ∃ y : ShiftedHom K K b, x.comp y h ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_shiftHomEquiv k K K h
  by_contra! H
  refine hx ((cancel_epi j).1 (ht (LinearMap.ext fun z => ?_)))
  obtain ⟨β, hβ⟩ := s.surjective (z ≫ j⟦c⟧' )
  have h₁ : x ≫ z = 0 := by
    rw [← cancel_mono (j⟦c⟧' ), Category.assoc, ← hβ, hs, H, zero_comp]
  change t ((j ≫ x) ≫ z) = t ((j ≫ 0) ≫ z)
  rw [Category.assoc, h₁, comp_zero, comp_zero, zero_comp]

end SatakeTheory
