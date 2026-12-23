/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Model
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# State sum models with prescribed ranks of the state spaces

`StateSum.rankModel k r` is the state sum model over `k` in which the triangle with labels
`a`, `b`, `c` has the state space `k ^ r a b c`, and all partition functions are zero.  It serves
to tell the state spaces of different labelled triangles apart by their dimensions.
-/

universe u v

namespace StateSum

variable (k : Type u) [Field k] {I : Type v}

/-- The state sum model in which the triangle with labels `a`, `b`, `c` has the state space
`k ^ r a b c`; its partition functions are zero. -/
noncomputable def rankModel (r : I → I → I → ℕ) : Model.{u, v, u} k I where
  H a b c := Fin (r a b c) → k
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := inferInstance
  pos _ _ _ _ _ _ := 0
  neg _ _ _ _ _ _ := 0

/-- The state space of the triangle with labels `a`, `b`, `c` has dimension `r a b c`. -/
theorem finrank_rankModel_H (r : I → I → I → ℕ) (a b c : I) :
    Module.finrank k ((rankModel k r).H a b c) = r a b c :=
  Module.finrank_fin_fun k

end StateSum
