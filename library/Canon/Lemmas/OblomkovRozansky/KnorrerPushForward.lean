import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor

/-!
# The push-forward of the Knörrer functor

## Main results

* `FurtherTheory.nonempty_knorrerFunctor_iso`: every push-forward gives the same Knörrer functor.
-/

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {R : LargeHomotopyCategory (upperSpace n)
      (fun z => potential n ((upperInclusion n).toFun z)) (split := false) ⥤
    LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}

/-- **The Knörrer functor does not depend on the push-forward**: it is the pullback along the
projection followed by any right adjoint of the restriction. -/
theorem nonempty_knorrerFunctor_iso (adj : (upperInclusion n).pullbackHomotopy ⊣ R) :
    Nonempty (knorrerFunctor n ≅ upperPullback n ⋙ R) :=
  ⟨Functor.isoWhiskerLeft _ ((upperAdjunction n).rightAdjointUniq adj)⟩

end FurtherTheory
