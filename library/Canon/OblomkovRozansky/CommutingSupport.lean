/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.FreeHilbertComplex

/-!
# Complexes whose homology lives on the commuting locus

The flag Hilbert scheme of the plane is the closed subscheme `[X, Y] = 0` of the free one.  A
complex on the free flag Hilbert scheme has homology supported there if the stalks of the homology
vanish at every other point.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.IsSupportedOnCommutingLocus`: the support condition.
-/

noncomputable section

namespace OblomkovRozansky

variable {n : ℕ}

/-- The homology sheaf of the complex on the free flag Hilbert scheme is supported on the commuting
locus `[X, Y] = 0`: its stalk at every stable triple whose matrices do not commute is zero.

See more: oblomkov-rozansky-knot-homology-sheaves p.7
See more: oblomkov-rozansky-knot-homology-sheaves p.18
Convention: the support is meant as a set; stalks are taken at the closed points of the stable locus, as localisations of the homology of the module over all triples. -/
def PeriodicComplex.IsSupportedOnCommutingLocus (C : PeriodicComplex n) : Prop :=
  ∀ p ∈ stableLocus n, p.X * p.Y ≠ p.Y * p.X →
    ∀ x : LocalizedModule (nonvanishing p) C.Homology, x = 0

end OblomkovRozansky
