import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardFactor
import Canon.HigherCat.PicardFactor
import Canon.Lemmas.HigherCat.EvaluationInvertible

/-!
# Invertible values and the maximal Picard subgroupoid, in any universe

For targets of every universe an invertible symmetric monoidal functor factors through the maximal
Picard subgroupoid, and one that factors through it, up to equivalence, has invertible values at
all 1-morphisms if the target has category number two.

## Main results

* `StandardForms.AnySize.factorsThroughPicard_of_isInvertibleTheory`
* `StandardForms.AnySize.isInvertible_evalAt_of_factorsThroughPicard`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

namespace StandardForms.AnySize

/-- An invertible theory factors through the maximal Picard subgroupoid of its target. -/
theorem factorsThroughPicard_of_isInvertibleTheory {n : ℕ}
    {A C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsInvertibleTheory Z) :
    symmMonoidalFun.FactorsThroughPicard Z := by
  obtain ⟨W, hW⟩ := (CobordismProgram.mem_range_postcomp_inclusion_iff hC (q := ⦋0⦌) Z).2
    fun v => by
      obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
      rw [op_id, CategoryTheory.Functor.map_id]
      exact hZ
  exact ⟨W, (congrArg (fun P => IsEquivalentObj (symmMonoidalFun A C) P Z) hW).mpr
    (IsEquivalentObj.refl _ Z)⟩

/-- A functor that factors, up to equivalence, through the maximal Picard subgroupoid of its target
has invertible values at all 1-morphisms. -/
theorem isInvertible_evalAt_of_factorsThroughPicard
    {A C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.FactorsThroughPicard Z)
    (p : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌) :
    IsInvertible ((C.obj (1 : ℕ)).cellLine 1) ((symmMonoidalFun.evalAt C _ p).app (op ⦋0⦌) Z) := by
  obtain ⟨W, hW⟩ := hZ
  have transfer : ∀ (L : SimplexCategory ⥤ (Fin (1 + 1) → SimplexCategory))
      (_ : L = NUpleSimplicialSpace.oneLine) (q : ((A.obj (1 : ℕ)).obj (op (L.obj ⦋1⦌))) _⦋0⦌),
      IsInvertible (L.op ⋙ C.obj (1 : ℕ)) ((symmMonoidalFun.evalAt C _ q).app (op ⦋0⦌)
          (symmMonoidalFun.postcompObj (picardSubgroupoid.inclusion C) W)) →
        IsInvertible (L.op ⋙ C.obj (1 : ℕ)) ((symmMonoidalFun.evalAt C _ q).app (op ⦋0⦌) Z) := by
    rintro L rfl q hq
    exact symmMonoidalFun.isInvertible_evalAt_of_isEquivalentObj (hC.2 _) hW q hq
  refine transfer (Prod.sectL SimplexCategory (⦋0⦌ : SimplexCategory) ⋙
    cellIndexFunctor 1 (1 + 1)) ?_ p
    ((CobordismProgram.Picard.isInvertibleTheory_postcomp_inclusion C W).2 1 one_pos (by omega) p)
  refine Functor.pi_ext _ _ fun i => ?_
  fin_cases i <;> rfl

end StandardForms.AnySize
