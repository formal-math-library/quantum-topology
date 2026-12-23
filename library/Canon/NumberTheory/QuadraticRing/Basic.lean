import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Discriminant

universe u

/-- A *quadratic ring*: a commutative ring with unit whose underlying additive group is free of
rank 2, i.e. `R` is a free `ℤ`-module with `finrank ℤ R = 2` (hence finitely generated). This is
Mathlib's `Algebra.IsQuadraticExtension ℤ R` under Bhargava's name. Bhargava allows every
discriminant `D ≡ 0, 1 (mod 4)`, including the degenerate `D = 0` (`ℤ[x]/(x²)`) and the
non-domains of square discriminant (`ℤ × ℤ` for `D = 1`).
See more: Bhargava, Higher composition laws I, Ann. of Math. 159 (2004), §3.1, p. 230 (prose
definition preceding eq. (13)).
Catalogue: nt-def-quadratic-ring. -/
abbrev IsQuadraticRing (R : Type u) [CommRing R] : Prop :=
  Algebra.IsQuadraticExtension ℤ R

namespace QuadraticRing

/-- The discriminant `Disc(R) = det(Tr(αᵢ αⱼ)) ∈ ℤ` of a commutative ring `R` that is free of
finite rank over `ℤ`, `{αᵢ}` a `ℤ`-basis of `R` and `Tr` the trace of multiplication on `R`.
Computed on Mathlib's chosen basis; every `ℤ`-basis gives the same value. For a quadratic ring
with basis `1, τ`, `τ² + rτ + s = 0`, it is `r² - 4s`, so `Disc(R) ≡ 0, 1 (mod 4)`.
See more: Bhargava, Higher composition laws I, Ann. of Math. 159 (2004), §3.1, p. 230 (prose
definition of `Disc(R)` preceding eq. (13)).
Catalogue: nt-def-quadratic-ring. -/
noncomputable def discr (R : Type u) [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R] : ℤ :=
  Algebra.discr ℤ (Module.Free.chooseBasis ℤ R)

/-- The quadratic ring `S(D)` of discriminant `D`, for `D ≡ 0, 1 (mod 4)`: the ring with `ℤ`-basis
`1, τ` and `τ² = D/4` (`D ≡ 0 mod 4`) or `τ² = (D - 1)/4 + τ` (`D ≡ 1 mod 4`), i.e. Mathlib's
`QuadraticAlgebra ℤ (D / 4) (D % 4)` (`τ = ω`, `ω² = a + bω`). `S(0) = ℤ[x]/(x²)`; for `D` a
nonzero square it is `ℤ(1, 1) + √D(ℤ ⊕ ℤ)`; otherwise `ℤ[(D + √D)/2]`, eq. (13).
See more: Bhargava, Higher composition laws I, Ann. of Math. 159 (2004), §3.1, eqs. (13)–(14),
p. 230.
Catalogue: nt-def-quadratic-ring. -/
abbrev ofDiscr (D : {D : ℤ // D % 4 = 0 ∨ D % 4 = 1}) : Type :=
  QuadraticAlgebra ℤ (D.1 / 4) (D.1 % 4)

end QuadraticRing
