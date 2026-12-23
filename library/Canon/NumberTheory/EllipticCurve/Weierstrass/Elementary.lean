import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.GroupTheory.Torsion

universe u

noncomputable section

namespace WeierstrassCurve

section Short

variable {R : Type*} [CommRing R]

/-- The short Weierstrass curve `y² = x³ + a x + b` over a commutative ring `R`: the Weierstrass
curve with `a₁ = a₂ = a₃ = 0`, `a₄ = a` and `a₆ = b`.

Over a field `K` it is an elliptic curve in the sense of the source exactly when
`(short a b).IsElliptic`, i.e. when its discriminant `−16 (4a³ + 27b²)` is nonzero. If
`−16 (4a³ + 27b²) = 0`, the curve is still defined but is singular and not elliptic. Over a ring
the condition is that the discriminant be a unit.
See more: stein-ent, Definition 6.1.1.
Catalogue: nt-def-elliptic-curve-5. -/
def short (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- The curve `y² = x³ + a x + b` is in Mathlib's short normal form (`a₁ = a₂ = a₃ = 0`).
See more: stein-ent, Definition 6.1.1.
Catalogue: nt-def-elliptic-curve-5. -/
instance isShortNF_short (a b : R) : (short a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The curve `E_n : y² = x³ − n² x` attached to `n`. It turns the question of whether `n` is a
congruent number into a question about the rational points of `E_n`.

The source takes `n` to be a nonzero rational. Here the curve is defined for every `n` in a
commutative ring. For `n = 0` it is the singular cubic `y² = x³`, which is not elliptic. Over a
field of characteristic `≠ 2`, `E_n` is elliptic exactly when `n ≠ 0`, since its discriminant is
`64 n⁶`.
See more: stein-ent, p. 144, unnumbered, prose.
Catalogue: nt-con-elliptic-curve-associated-to-a-congruent-number. -/
def congruentNumberCurve (n : R) : WeierstrassCurve R :=
  short (-n ^ 2) 0

end Short

section Rank

variable {F : Type u} [Field F] [DecidableEq F]

/-- The (Mordell–Weil) rank of a Weierstrass curve `E` over a field `F`: the rank, as a
`ℤ`-module, of the quotient `E(F)/E(F)_tor` of the group of `F`-rational points by its torsion
subgroup. When `E(F)/E(F)_tor ≅ ℤ^r` (for `F = ℚ`, by Mordell's theorem) this is `r`; in general it
is a cardinal, and it is `0` exactly when `E(F)` is a torsion group.
See more: stein-ent, §6.5.2, prose.
Catalogue: nt-def-rank-of-an-elliptic-curve. -/
def mordellWeilRank (W : WeierstrassCurve F) : Cardinal.{u} :=
  Module.rank ℤ (W.toAffine.Point ⧸ (AddCommGroup.torsion W.toAffine.Point).toIntSubmodule)

end Rank

/-- The folklore conjecture that ranks of elliptic curves over `ℚ` are unbounded: for every natural
number `n` there is an elliptic curve `y² = x³ + a x + b` over `ℚ` (with `−16 (4a³ + 27b²) ≠ 0`)
whose rank is at least `n`. This is a proposition, not asserted.
See more: stein-ent, Conjecture 6.5.5.
Catalogue: nt-def-unboundedness-of-elliptic-curve-rank. -/
def RanksUnbounded : Prop :=
  ∀ n : ℕ, ∃ a b : ℚ, (short a b).IsElliptic ∧ (n : Cardinal) ≤ (short a b).mordellWeilRank

end WeierstrassCurve
