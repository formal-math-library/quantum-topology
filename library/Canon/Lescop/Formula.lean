/-
Lescop's global surgery formula for framed links in the 3-sphere.
-/
import Canon.Diagram.Presents
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.LinkPoly.ConwayPotential
import Canon.LinkPoly.SymmetrizedAlexander
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lescop's global surgery formula

Lescop's formula attaches a rational number `F(L)` to a framed link `L = (L₁, …, Lₙ)` in the
3-sphere, with linking matrix `E`.  For a set `J` of components write `L_J` for the sublink and
`E_J` for its linking matrix.  Then

`F(L) = ∑_{J ≠ ∅} det E_{N ∖ J} (ζ(L_J) + (-1)^|J| L₈(E_J) / 24) + det E · σ(E) / 8`,

where `N` is the set of all components, `σ` is the signature, `ζ` comes from the multivariable
Conway function, and `L₈` is a cubic expression in linking numbers and framings: a sum over the
pairs of cycles through all the components of `J` that share exactly one of them, a figure eight.

## Main definitions

* `Lescop.figureEightLinking E`: the expression `L₈`.
* `Lescop.IsZeta L z`: `z = ζ(L)`.
* `Lescop.IsFormulaValue L x`: `x = F(L)`.

The last two are relations, because a diagram of the link is chosen.
-/

open scoped Manifold
open Diagram

noncomputable section

namespace Lescop

/-- The weight of a cycle through the indices of a list, read in a matrix `E`: the product of the
entries that join each index to the next one, the last to the first.  The cycle on the single
index `i` has weight `E i i`. -/
def cycleWeight {ι R : Type*} [CommRing R] (E : Matrix ι ι R) (l : List ι) : R :=
  (List.zipWith (fun i j => E i j) l (l.rotate 1)).prod

/-- The **figure-eight linking** `L₈` of a linking matrix `E` of size `n`: the sum, over the
orderings `(i, a₁, …, aₙ₋₁)` of all the indices and over the cuts `0 ≤ k < n`, of the product of
the weights of the two cycles `(i, a₁, …, a_k)` and `(i, a_{k+1}, …, aₙ₋₁)`; for `n = 1` the
number `1` is added, so that it is `f² + 1` for one component with framing `f`.  The two cycles
are ordered and directed.

See more: standard textbooks
Convention: Lescop (1996), §1.4: the cycles are directed and the pair is ordered; the value of one component is `f² + 1`, which goes with `ζ(K) = Δ''(1)/2 - 1/24`. -/
def figureEightLinking {n : ℕ} (E : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  (∑ σ : Equiv.Perm (Fin n), ∑ k : Fin n,
      cycleWeight E ((List.ofFn σ).take (k.val + 1)) *
        cycleWeight E ((List.ofFn σ).take 1 ++ (List.ofFn σ).drop (k.val + 1))) +
    if n = 1 then 1 else 0

/-- The variable of the component `a` of a diagram, as a unit of the Laurent polynomials with one
variable for each component. -/
def componentVariable (D : PD) (a : D.Component) :
    (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ where
  val := AddMonoidAlgebra.single (Pi.single a 1) 1
  inv := AddMonoidAlgebra.single (-Pi.single a 1) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]; rfl

/-- The Laurent polynomial `P` is the Conway potential function of the oriented diagram `(D, o)`:
for every base arc, the state sum is `P (x - x⁻¹)`, where `x` is the variable of the component of
the arc.  These are the equations of `LinkPoly.conwayPotential`, solved in Laurent polynomials,
which is possible for a link with two or more components. -/
def IsPotentialPolynomial (D : PD) (o : D.Orientation)
    (P : AddMonoidAlgebra ℤ (D.Component → ℤ)) : Prop :=
  ∀ b : D.Dart ⊕ Fin D.loops,
    LinkPoly.potentialSum D o (fun d => componentVariable D (D.componentOf d)) b =
      P * ((componentVariable D (Sum.elim D.componentOf D.loopComponent b) :
          AddMonoidAlgebra ℤ (D.Component → ℤ)) -
        ((componentVariable D (Sum.elim D.componentOf D.loopComponent b))⁻¹ :
          (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ))

/-- The mixed derivative `∂ⁿ/∂t₁⋯∂tₙ` at `(1, …, 1)` of a Laurent polynomial in the square roots
of `t₁, …, tₙ`: a monomial with exponent `v` in the square roots contributes the product of the
numbers `v i / 2`. -/
def mixedDerivative {ι : Type*} [Fintype ι] (P : AddMonoidAlgebra ℤ (ι → ℤ)) : ℚ :=
  P.coeff.sum fun v c => (c : ℚ) * ∏ i, (v i : ℚ) / 2

/-- The second derivative at `t = 1` of a Laurent polynomial in `T = t^(1/2)`. -/
def secondDerivative (Q : LaurentPolynomial ℤ) : ℚ :=
  Q.coeff.sum fun a c => (c : ℚ) * ((a : ℚ) / 2) * ((a : ℚ) / 2 - 1)

variable {n : ℕ}

/-- The rational number `z` is Lescop's coefficient **`ζ(L)`** of the link `L` in the 3-sphere,
read from an oriented diagram `(D, o)` of `L`.  For a knot it is `Δ''(1) / 2 - 1 / 24`, with `Δ`
the Alexander polynomial in Conway's normalisation.  For `n ≥ 2` components it is the derivative
`∂ⁿΔ/∂t₁⋯∂tₙ` at `(1, …, 1)` of the multivariable Alexander function
`Δ(t₁, …, tₙ) = (-1)^(n-1) ∇(t₁^(1/2), …, tₙ^(1/2))`, with `∇` the Conway potential function.
There is no value for the empty link, and `z` does not depend on the order of the components.

See more: meilhan-borromean-casson p.9
See more: standard textbooks
Convention: Lescop's sign of the multivariable Alexander function is `(-1)^(n-1)` times Conway's potential function, whose value is `1` on the positive Hopf link, so the Borromean rings have `ζ = 1`; the value of a knot is `Δ''(1)/2 - 1/24`. -/
def IsZeta (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℚ) :
    Prop :=
  ∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o L ∧
    ((n = 1 ∧ z = secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2 - 1 / 24) ∨
      (2 ≤ n ∧ ∃ P, IsPotentialPolynomial D o P ∧ z = (-1) ^ (n - 1) * mixedDerivative P))

/-- The rational number `x` is the value **`F(L)`** of Lescop's global surgery formula on the
framed link `L` in the 3-sphere: with `E` the linking matrix and `N` the set of components,
`x = ∑_{J ≠ ∅} det E_{N ∖ J} (ζ(L_J) + (-1)^|J| L₈(E_J) / 24) + det E · σ(E) / 8`, the sum over
the non-empty sets `J` of components.  The determinant of the empty matrix is `1`.  It is `0` for
the empty link.

See more: meilhan-borromean-casson p.2
See more: standard textbooks
Convention: Lescop (1996), 1.4.8 in `S³`: no factor `(-1)^(b₋)` is included in `F`; the framings are the diagonal of `E`, and `σ` is the number of positive less that of negative eigenvalues. -/
def IsFormulaValue
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (x : ℚ) :
    Prop :=
  ∃ ζ : Finset (Fin n) → ℚ,
    (∀ J : Finset (Fin n), J.Nonempty →
      IsZeta (L.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J)) ∧
    x = (∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (·.Nonempty),
          (((L.toLink.linkingMatrix L.framing).submatrix
              (Subtype.val : {i // i ∉ J} → Fin n) Subtype.val).det : ℚ) *
            (ζ J + (-1) ^ J.card *
              (figureEightLinking ((L.toLink.linkingMatrix L.framing).submatrix
                (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) : ℚ) / 24)) +
      ((L.toLink.linkingMatrix L.framing).det : ℚ) *
        (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature : ℚ) / 8

end Lescop
