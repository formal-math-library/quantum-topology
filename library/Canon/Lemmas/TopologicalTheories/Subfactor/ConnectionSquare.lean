/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Category

/-!
# The square of a connection

The product of a connection with its conjugate, as an object of the category of connections of
its upper graph.

## Main definitions

* `FarTopology.Subfactor.connSquare`
-/

open CategoryTheory Subfactor

namespace FarTopology.Subfactor

/-- The product of a connection with its conjugate, in the category of connections. -/
noncomputable abbrev connSquare {K L : StringGraph} (α : Connection K L) : ConnCat K :=
  α.comp α.dual

end FarTopology.Subfactor
