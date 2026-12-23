import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Maps from compact objects to coproducts, summand by summand

Let `X` be an object of a preadditive category such that every map from `X` to a coproduct meets
finitely many summands.  A map from `X` to a coproduct is determined by its components, only
finitely many of them are non-zero, and if all but finitely many summands receive only the zero
map from `X`, then every family of maps to the summands is the family of components of a map.

## Main results

* `SatakeTheory.finite_setOf_comp_sigmaProj_ne_zero`
* `SatakeTheory.bijective_comp_sigmaProj`
-/

universe w v u

open CategoryTheory Limits
open CategoryTheory.Triangulated.CompactThick (sigmaProj sigmaRestrict factorsFiniteSums
  ι_sigmaProj_self ι_sigmaProj_of_ne)

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] {J : Type w} (Y : J → C) [HasCoproduct Y]
  {X : C} (hX : factorsFiniteSums.{w} C X)

include hX

/-- Only finitely many components of a map to a coproduct are non-zero. -/
theorem finite_setOf_comp_sigmaProj_ne_zero (f : X ⟶ ∐ Y) :
    {j | f ≫ sigmaProj Y j ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := hX Y f
  refine s.finite_toSet.subset fun j hj => ?_
  by_contra h
  refine hj ?_
  rw [← hs, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Category.assoc, Category.assoc, ι_sigmaProj_of_ne Y fun hij : i = j => h (hij ▸ hi),
    comp_zero, comp_zero]

/-- **Maps to a sparse coproduct are families of maps to the summands.** -/
theorem bijective_comp_sigmaProj (s : Finset J) (hs : ∀ j ∉ s, ∀ f : X ⟶ Y j, f = 0) :
    Function.Bijective fun (f : X ⟶ ∐ Y) (j : J) => f ≫ sigmaProj Y j := by
  classical
  refine ⟨fun f g hfg => ?_, fun m => ⟨∑ j ∈ s, m j ≫ Sigma.ι Y j, funext fun j => ?_⟩⟩
  · obtain ⟨t, ht⟩ := hX Y (f - g)
    rw [← sub_eq_zero, ← ht, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Category.assoc, Preadditive.sub_comp, sub_eq_zero.2 (congrFun hfg j), zero_comp]
  · change (∑ i ∈ s, m i ≫ Sigma.ι Y i) ≫ sigmaProj Y j = m j
    rw [Preadditive.sum_comp]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun i _ hij => by
        rw [Category.assoc, ι_sigmaProj_of_ne Y hij, comp_zero], Category.assoc,
        ι_sigmaProj_self, Category.comp_id]
    · rw [hs j hj (m j)]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Category.assoc, ι_sigmaProj_of_ne Y fun hij : i = j => hj (hij ▸ hi), comp_zero]

end SatakeTheory
