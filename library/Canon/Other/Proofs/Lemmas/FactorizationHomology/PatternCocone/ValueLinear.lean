import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.DiscValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Linear

/-!
# Values of discs in each variable

The value of a family of discs on the surface of a gluing pattern is cocontinuous and linear in the
object in each disc.

## Main results

* `Canon.GluingPattern.preservesColimits_patternDiscValue`,
  `Canon.GluingPattern.additive_patternDiscValue`, `Canon.GluingPattern.linear_patternDiscValue`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

universe w v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J) (e : DiscEmbeddings P.orientation r) (X : Fin r → A) (i : Fin r)

/-- The value is cocontinuous in each object. -/
theorem preservesColimits_patternDiscValue
    [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
    [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorRight X)] :
    PreservesColimitsOfSize.{v, v}
      (DiscTuple.update X i ⋙ (P.patternDiscValue hJ r).obj ⟨e⟩) := by
  have := DiscTuple.preservesColimits_update_tensorListFunctor X
    (nodup_keyList (P.key (P.shadow r e))) (mem_keyList _ i)
  have : PreservesColimitsOfSize.{v, v} (freeModule a) :=
    (freeModuleAdjunction a).leftAdjoint_preservesColimits
  exact inferInstanceAs (PreservesColimitsOfSize.{v, v}
    ((DiscTuple.update X i ⋙ tensorListFunctor A (keyList (P.key (P.shadow r e)))) ⋙ freeModule a))

variable [Preadditive A] [MonoidalPreadditive A]

/-- The value is additive in each object. -/
theorem additive_patternDiscValue :
    (DiscTuple.update X i ⋙ (P.patternDiscValue hJ r).obj ⟨e⟩).Additive :=
  have := DiscTuple.additive_update_tensorListFunctor X
    (nodup_keyList (P.key (P.shadow r e))) (mem_keyList _ i)
  inferInstanceAs
    ((DiscTuple.update X i ⋙ tensorListFunctor A (keyList (P.key (P.shadow r e)))) ⋙
      freeModule a).Additive

/-- The value is linear in each object. -/
theorem linear_patternDiscValue (k : Type w) [CommRing k] [Linear k A] [MonoidalLinear k A] :
    haveI := additive_patternDiscValue hJ e X i
    (DiscTuple.update X i ⋙ (P.patternDiscValue hJ r).obj ⟨e⟩).Linear k :=
  have := DiscTuple.additive_update_tensorListFunctor X
    (nodup_keyList (P.key (P.shadow r e))) (mem_keyList _ i)
  have := DiscTuple.linear_update_tensorListFunctor k X
    (nodup_keyList (P.key (P.shadow r e))) (mem_keyList _ i)
  inferInstanceAs
    (((DiscTuple.update X i ⋙ tensorListFunctor A (keyList (P.key (P.shadow r e)))) ⋙
      freeModule a).Linear k)

end Canon.GluingPattern

end
