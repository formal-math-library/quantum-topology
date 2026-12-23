import Canon.MatrixFactorization.Equivariant.Category
import Canon.OblomkovRozansky.Space
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The unit and the crossings of Oblomkov and Rozansky

The unit and the elementary crossings are stabilisations of structure sheaves: Koszul complexes
of a few equations on `𝒳_2`, completed by differentials that raise the Koszul degree and by
correction differentials.  Such a completion is unique up to isomorphism but has no closed
formula, so these objects are given by predicates.

With `X̃ = g₁⁻¹ X g₁` and `u = g₁⁻¹ g₂`, the equations of the unit are the entries of `X̃` and of
`u` below the diagonal.  For a crossing of the strands `i` and `j = i + 1` the entry `u_ji` is
replaced by `u_ii (x̃_ii - x̃_jj) + u_ji x̃_ij`.

## Main definitions

* `OblomkovRozansky.IsKoszulStabilisation`: a factorization completing a Koszul complex.
* `OblomkovRozansky.IsUnitFactorization`: the unit.
* `OblomkovRozansky.IsPositiveCrossing`, `OblomkovRozansky.IsNegativeCrossing`: the generators.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

section Stabilisation

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The coefficient of the basis monomial `θ^A'` in the contraction of `θ^A` with the functions
`row`, at a point. -/
def koszulCoeff (row : ι → S.Point → ℂ) (z : S.Point) (A A' : Finset ι) : ℂ :=
  ∑ a ∈ A, if A' = A.erase a then Forms.shuffle {a} A' * row a z else 0

/-- A factorization is a stabilisation of the Koszul complex of the functions `row`: it has a
basis `θ^A`, indexed by the sets of these functions, of eigenvectors of `G × T^ℓ × T_sc` with
character `χ₀ ∏_{a ∈ A} χ a` and parity `p₀ + |A|`, in which the part of the differential that
lowers `|A|` is the contraction with the functions and in which no correction lowers `|A|` or has
a component in the degree `|A| = 0`.  So the projection to that degree is a map to the functions
on the common zero set of the rows.  As the differential is odd, what is left free in its part
without forms raises `|A|`.  The corrections may keep `|A|`, since the span of the rows need not
be stable under the unipotent radical.  For `GL_n`-invariant equations of scaling weight one that
are a regular sequence and generate the ideal of their zeros, two stabilisations with the same
characters and parity are isomorphic up to homotopy:
`OblomkovRozansky.IsKoszulStabilisation.nonempty_iso`.  The equations of the unit and of the
crossings are of this kind: `OblomkovRozansky.exists_isInvariantPresentation_unitRow`,
`OblomkovRozansky.exists_isInvariantPresentation_crossingRow`.

Convention: the rank one case `w = 0` of the push-forward, `K^F` of the rows.  The source fixes the rest of the differentials by existence and uniqueness lemmas, here they are left free; their hypotheses, regular rows and `F` in their ideal, are not imposed.  Parities are integers modulo 2. 

See more: oblomkov-rozansky-knot-homology-sheaves p.44; the complexes `d⁺ + d⁻` p.11
See more: oblomkov-rozansky-knot-homology-sheaves p.15 -/
def IsKoszulStabilisation (row : ι → S.Point → ℂ) (χ : ι → StrongGroup G n ℓ → ℂˣ)
    (χ₀ : StrongGroup G n ℓ → ℂˣ) (p₀ : ℕ) (X : MixedFactorization S F) : Prop :=
  ∃ e : Module.Basis (Finset ι) ℂ X.carrier,
    (∀ s A, X.rep (strongIncl G n ℓ s) (e A) = ((χ₀ s * ∏ a ∈ A, χ a s : ℂˣ) : ℂ) • e A) ∧
    (∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A) ∧
    (∀ z A A', A'.card < A.card → e.repr (X.diff ∅ z (e A)) A' = koszulCoeff row z A A') ∧
    ∀ T, T ≠ ∅ → ∀ z A A', A'.card < A.card ∨ A' = ∅ → e.repr (X.diff T z (e A)) A' = 0

end Stabilisation

variable {n : ℕ}

/-- The matrix `X̃ = g₁⁻¹ X g₁`. -/
def framedX (z : (configurationSpace n 2).Point) : Matrix (Fin n) (Fin n) ℂ :=
  ((z.g 0)⁻¹).val * z.X * (z.g 0).val

/-- The matrix `u = g₁⁻¹ g₂`. -/
def transition (z : (configurationSpace n 2).Point) : Matrix (Fin n) (Fin n) ℂ :=
  ((z.g 0)⁻¹ * z.g 1).val

/-- The equations of the unit, indexed by two copies of the roots: the first gives the entries of
`X̃` below the diagonal, the second those of `u`. -/
def unitRow (a : Root n 2) (z : (configurationSpace n 2).Point) : ℂ :=
  if a.copy = 0 then framedX z a.col a.row else transition z a.col a.row

/-- The character of the generator of an equation of the unit: `μ` times the inverse of the
character of the equation. -/
def unitRowWeight (a : Root n 2) (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  if a.copy = 0 then s.2.2.2 * s.2.2.1 ^ 2 * s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹
  else s.2.2.2 * s.2.1 1 a.row * (s.2.1 0 a.col)⁻¹

/-- The number of entries below the diagonal of an `n × n` matrix. -/
def lowerCount (n : ℕ) : ℕ :=
  n * (n - 1) / 2

/-- The character of the degree zero generator of the unit. -/
def unitBottom (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  (∏ a : Root n 1, s.2.1 0 a.col * (s.2.1 0 a.row)⁻¹) *
    (s.2.2.1⁻¹ ^ (2 * lowerCount n) * s.2.2.2⁻¹ ^ lowerCount n)

/-- The unit of convolution: a stabilisation of the Koszul complex of the entries below the diagonal
of `X̃ = g₁⁻¹ X g₁` and of `g₁⁻¹ g₂`. Convolution with it on the left and on the right is isomorphic
to the identity: `OblomkovRozansky.IsUnitFactorization.nonempty_leftUnitor`,
`OblomkovRozansky.IsUnitFactorization.nonempty_rightUnitor`.

See more: oblomkov-rozansky-knot-homology-sheaves p.65
Convention: the source leaves the degree of the generators implicit.  Here the product of the generators of all the entries of `X̃`, to which the Knörrer functor reduces this complex, is even of degree zero and has trivial weight. -/
def IsUnitFactorization
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  IsKoszulStabilisation unitRow unitRowWeight unitBottom (lowerCount n) X

/-- The strand `i` as an index of rows. -/
def leftStrand (i : Fin (n - 1)) : Fin n :=
  ⟨i, by omega⟩

/-- The strand `i + 1` as an index of rows. -/
def rightStrand (i : Fin (n - 1)) : Fin n :=
  ⟨i + 1, by omega⟩

/-- The simple root of the strands `i` and `i + 1` in the second copy. -/
def crossingRoot (i : Fin (n - 1)) : Root n 2 :=
  ⟨1, leftStrand i, rightStrand i, Fin.mk_lt_mk.2 (Nat.lt_succ_self _)⟩

/-- The equations of a crossing: those of the unit, with the entry `u_ji` replaced by
`u_ii (x̃_ii - x̃_jj) + u_ji x̃_ij`. -/
def crossingRow (i : Fin (n - 1)) (a : Root n 2) (z : (configurationSpace n 2).Point) : ℂ :=
  if a = crossingRoot i then
    transition z (leftStrand i) (leftStrand i) *
        (framedX z (leftStrand i) (leftStrand i) - framedX z (rightStrand i) (rightStrand i)) +
      transition z (rightStrand i) (leftStrand i) * framedX z (leftStrand i) (rightStrand i)
  else unitRow a z

/-- The character of the generator of an equation of a crossing. -/
def crossingRowWeight (i : Fin (n - 1)) (a : Root n 2)
    (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  if a = crossingRoot i then
    s.2.2.2 * s.2.2.1 ^ 2 * s.2.1 1 (leftStrand i) * (s.2.1 0 (leftStrand i))⁻¹
  else unitRowWeight a s

/-- The character of the degree zero generator of a negative crossing.  For equal tori in the two
copies of `B` the product of the generators of all the entries of `X̃` has trivial torus weight,
as for the unit. -/
def crossingBottom (i : Fin (n - 1)) (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  unitBottom s * (s.2.1 0 (leftStrand i) * (s.2.1 1 (leftStrand i))⁻¹ * s.2.2.1⁻¹)

/-- The character of the degree zero generator of a positive crossing. -/
def positiveBottom (i : Fin (n - 1)) (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  crossingBottom i s * (s.2.1 0 (leftStrand i) * (s.2.1 1 (rightStrand i))⁻¹)

/-- The factorization of the positive crossing of the strands `i` and `i + 1`: a stabilisation of
the Koszul complex of the equations of the crossing. There is one
(`OblomkovRozansky.exists_isPositiveCrossing`), and any two are isomorphic up to homotopy
(`OblomkovRozansky.IsPositiveCrossing.nonempty_iso`).

See more: oblomkov-rozansky-knot-homology-sheaves p.67; its equivariant structure p.78
See more: oblomkov-rozansky-knot-homology-sheaves p.78
See more: oblomkov-rozansky-knot-homology-sheaves p.64
Convention: the signs are those of p.67; with the equations and the action on `𝒳_2` of p.78 the crossing printed there as `C_+` is the negative one (proved). On rank `n` the source's `Ind = i_* p^*` adds to the two rows the entries outside the `2 × 2` block. In `T_sc` there is only the shift `(qt)⁻¹` (p.78; its `a` is empty, p.2), keeping parities (p.46): the reduced generator at `g₁ = g₂ = 1` is odd of degree `q`, for equal tori `b` with the character `b_ii (b_{i+1,i+1})⁻¹`, and with none for the negative crossing. -/
def IsPositiveCrossing (i : Fin (n - 1))
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  IsKoszulStabilisation (crossingRow i) (crossingRowWeight i) (positiveBottom i)
    (lowerCount n + 1) X

/-- The factorization of the negative crossing of the strands `i` and `i + 1`: the positive one with
the action of the two copies of `B` twisted by a character, with the same degrees and parities
(`OblomkovRozansky.IsNegativeCrossing.twist_positiveCharacter`). There is one
(`OblomkovRozansky.exists_isNegativeCrossing`), unique up to isomorphism in the homotopy category
(`OblomkovRozansky.IsNegativeCrossing.nonempty_iso`).

See more: oblomkov-rozansky-knot-homology-sheaves p.68; its equivariant structure p.78
See more: oblomkov-rozansky-knot-homology-sheaves p.78
Convention: as p.68 twists the action, `(-χ_i, χ_{i+1})` multiplies the generators' characters by `(b₁)_{ii}⁻¹ (b₂)_{i+1,i+1}`, while a vector of degree `d` is acted on by `d⁻¹`. The result is the crossing that p.78 prints as `C_+` (proved). Induced from rank 2 as the positive one; p.78's macro `a` is empty, so both have shift `(qt)⁻¹`. -/
def IsNegativeCrossing (i : Fin (n - 1))
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  IsKoszulStabilisation (crossingRow i) (crossingRowWeight i) (crossingBottom i)
    (lowerCount n + 1) X

end OblomkovRozansky
