import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra.Sanity
import Canon.Lemmas.FurtherTheory.AGS.LoopUnit

/-!
# The embedding of a factor in the tests of gluing patterns

The tests of gluing patterns embed a factor into a tensor power by the map under which the matrices
of a loop are defined.

## Main results

* `FurtherTheory.AGS.factorIncl_eq`: the two embeddings agree.
-/

universe v u

open CategoryTheory MonoidalCategory
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The embedding of a factor is that of the tests of gluing patterns. -/
theorem factorIncl_eq {A : C} (e : 𝟙_ C ⟶ A) :
    ∀ n, factorIncl e n = GluingPatternSanity.tensorPowIncl e n
  | 0 => funext fun i => i.elim0
  | n + 1 => funext fun i => by
    induction i using Fin.lastCases with
    | last => simp only [factorIncl, GluingPatternSanity.tensorPowIncl, Fin.lastCases_last]
    | cast i =>
      simp only [factorIncl, GluingPatternSanity.tensorPowIncl, Fin.lastCases_castSucc,
        factorIncl_eq e n]

end FurtherTheory.AGS
