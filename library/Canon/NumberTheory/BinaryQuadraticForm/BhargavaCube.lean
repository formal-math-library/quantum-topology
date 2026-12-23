import Canon.NumberTheory.BinaryQuadraticForm.Basic

open Matrix
open scoped MatrixGroups

/-- A cube of integers: an element `A` of `ℤ² ⊗ ℤ² ⊗ ℤ²`, given by its eight coordinates
`A i j k`, `i, j, k ∈ {0, 1}`, the coordinate `i` (resp. `j`, `k`) running across the first
(resp. second, third) slicing of the cube.
See more: M. Bhargava, *Higher composition laws I*, Ann. of Math. 159 (2004) 217–250, §2.1,
unnumbered (cubes of integers, `ℤ² ⊗ ℤ² ⊗ ℤ²`), p. 219.
Catalogue: nt-def-integer-cube. -/
def IntegerCube : Type := Fin 2 → Fin 2 → Fin 2 → ℤ
  deriving AddCommGroup, DecidableEq

namespace IntegerCube

/-- The cube `(a, b, c, d, e, f, g, h)` of the source: front face `a b / c d`, back face
`e f / g h`, i.e. `a v₁⊗v₁⊗v₁ + b v₁⊗v₂⊗v₁ + c v₂⊗v₁⊗v₁ + d v₂⊗v₂⊗v₁ + e v₁⊗v₁⊗v₂ + ⋯ + h v₂⊗v₂⊗v₂`.
See more: M. Bhargava, *Higher composition laws I*, Ann. of Math. 159 (2004) 217–250, §2.1,
unnumbered (cubes of integers, `ℤ² ⊗ ℤ² ⊗ ℤ²`), p. 219.
Catalogue: nt-def-integer-cube. -/
def mk (a b c d e f g h : ℤ) : IntegerCube :=
  ![![![a, c], ![b, d]], ![![e, g], ![f, h]]]

/-- The three slicings of a cube into pairs of `2 × 2` matrices: `A.slice n 0 = M_{n+1}` and
`A.slice n 1 = N_{n+1}`, with `M₁ = (a b; c d)`, `N₁ = (e f; g h)`, `M₂ = (a c; e g)`,
`N₂ = (b d; f h)`, `M₃ = (a e; b f)`, `N₃ = (c g; d h)` for `A = (a, b, c, d, e, f, g, h)`.
See more: M. Bhargava, *Higher composition laws I*, Ann. of Math. 159 (2004) 217–250, §2.1,
unnumbered (the three forms `Q₁, Q₂, Q₃`), p. 220.
Catalogue: nt-def-integer-cube. -/
def slice (A : IntegerCube) : Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![fun t => Matrix.of fun r s => A t s r, fun t => Matrix.of fun r s => A r t s,
    fun t => Matrix.of fun r s => A s r t]

/-- The binary quadratic form `Q_{n+1}(x, y) = -Det(M x - N y)` of the `(n+1)`-th slicing
`(M, N) = (A.slice n 0, A.slice n 1)`: the form `[-Det M, Det M + Det N - Det (M - N), -Det N]`.
See more: M. Bhargava, *Higher composition laws I*, Ann. of Math. 159 (2004) 217–250, §2.1,
unnumbered (the three forms `Q₁, Q₂, Q₃`), p. 220.
Catalogue: nt-def-integer-cube. -/
def form (A : IntegerCube) (n : Fin 3) : BinaryQuadraticForm ℤ :=
  BinaryQuadraticForm.mk (-(A.slice n 0).det)
    ((A.slice n 0).det + (A.slice n 1).det - (A.slice n 0 - A.slice n 1).det) (-(A.slice n 1).det)

/-- The discriminant `disc(A) = Disc(Q₁)` of a cube (Cayley's hyperdeterminant); the source shows
`Disc(Q₁) = Disc(Q₂) = Disc(Q₃)`.
See more: M. Bhargava, *Higher composition laws I*, Ann. of Math. 159 (2004) 217–250, §2.1,
unnumbered (the discriminant `Disc(A)`), p. 220.
Catalogue: nt-def-integer-cube. -/
def discr (A : IntegerCube) : ℤ := (A.form 0).discr

/-- A cube is nondegenerate when its discriminant is nonzero.
See more: M. Bhargava, *Higher composition laws I*, Ann. of Math. 159 (2004) 217–250, §2.1,
unnumbered (the discriminant `Disc(A)`), p. 220.
Catalogue: nt-def-integer-cube. -/
def IsNondegenerate (A : IntegerCube) : Prop := A.discr ≠ 0

/-- The action of `Γ = SL₂(ℤ) × SL₂(ℤ) × SL₂(ℤ)` on `ℤ² ⊗ ℤ² ⊗ ℤ²` by `g₁ ⊗ g₂ ⊗ g₃`:
`(g • A) i j k = ∑ g₁ i i' g₂ j j' g₃ k k' A i' j' k'`, so that `(r s; t u)` in the `n`-th factor
replaces `(M_n, N_n)` by `(r M_n + s N_n, t M_n + u N_n)`. Γ-equivalence of cubes is
`MulAction.orbitRel`.
See more: M. Bhargava, *Higher composition laws I*, Ann. of Math. 159 (2004) 217–250, §2.1,
unnumbered (action of `Γ = SL₂(ℤ) × SL₂(ℤ) × SL₂(ℤ)` on cubes), p. 220.
Catalogue: nt-def-sl2z-cubed-action-on-cubes. -/
instance instMulAction : MulAction (SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) IntegerCube where
  smul g A := fun i j k => ∑ i', ∑ j', ∑ k', g.1 i i' * g.2.1 j j' * g.2.2 k k' * A i' j' k'
  one_smul A := by
    funext i j k
    change ∑ i', ∑ j', ∑ k', (1 : Matrix (Fin 2) (Fin 2) ℤ) i i' *
      (1 : Matrix (Fin 2) (Fin 2) ℤ) j j' * (1 : Matrix (Fin 2) (Fin 2) ℤ) k k' * A i' j' k' = _
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Matrix.one_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  mul_smul g h A := by
    funext i j k
    change ∑ i', ∑ j', ∑ k', (g.1 * h.1 : Matrix (Fin 2) (Fin 2) ℤ) i i' *
      (g.2.1 * h.2.1 : Matrix (Fin 2) (Fin 2) ℤ) j j' *
      (g.2.2 * h.2.2 : Matrix (Fin 2) (Fin 2) ℤ) k k' * A i' j' k' =
      ∑ i', ∑ j', ∑ k', g.1 i i' * g.2.1 j j' * g.2.2 k k' *
        ∑ i'', ∑ j'', ∑ k'', h.1 i' i'' * h.2.1 j' j'' * h.2.2 k' k'' * A i'' j'' k''
    simp only [Fin.sum_univ_two, Matrix.mul_apply]
    ring

/-- `(g • A) i j k = ∑ g₁ i i' g₂ j j' g₃ k k' A i' j' k'`.
See more: M. Bhargava, *Higher composition laws I*, Ann. of Math. 159 (2004) 217–250, §2.1,
unnumbered (action of `Γ = SL₂(ℤ) × SL₂(ℤ) × SL₂(ℤ)` on cubes), p. 220.
Catalogue: nt-def-sl2z-cubed-action-on-cubes. -/
@[simp] lemma smul_apply (g : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) (A : IntegerCube) (i j k : Fin 2) :
    (g • A) i j k = ∑ i', ∑ j', ∑ k', g.1 i i' * g.2.1 j j' * g.2.2 k k' * A i' j' k' := rfl

end IntegerCube
