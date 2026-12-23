/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.BraidComplex

/-!
# The complex of a braid in the derived category

The complex of a braid represents the value of the closure functor on the factorization of a word.
In the derived category it is the complex of the closure of this factorization.

## Main results

* `OblomkovRozansky.nonempty_braidComplex_iso`.
-/

noncomputable section

open CategoryTheory Braid

namespace OblomkovRozansky

variable {n : ℕ}

/-- In the derived category the complex of a braid is that of the factorization of its word. -/
theorem nonempty_braidComplex_iso (β : BraidGroup n) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidComplex β) ≅ (stableQuasiIsos n).Q.obj
      (closureComplex (wordFactorization (exists_braidWord β).choose))) :=
  closureFunctor_obj _

end OblomkovRozansky
