import Canon.NumberTheory.ModularForms.ModularGroup
import Canon.NumberTheory.ModularForms.UpperHalfPlane
import Mathlib.Algebra.Group.Action.Sum

open Matrix OnePoint
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace ModularGroup

/-- The set `C(Γ)` of cusps of a subgroup `Γ` of `SL(2, ℤ)` (in the source a congruence subgroup):
the set of `Γ`-orbits of `ℙ¹(ℚ) = ℚ ∪ {∞}` for the action by linear fractional transformations.

See more: Stein, *Modular Forms: A Computational Approach*, p. 5, unnumbered.
Catalogue: nt-def-cusps-of-a-congruence-subgroup. -/
abbrev Cusps (Γ : Subgroup SL(2, ℤ)) : Type :=
  MulAction.orbitRel.Quotient Γ (OnePoint ℚ)

/-- Step (1) of the width algorithm: the matrix `γ ∈ SL(2, ℤ)` with `γ(∞) = α` found by the
extended Euclidean algorithm. For `α = ∞` it is `1`; for `α = a/b` in lowest terms (`b > 0`) it
is `(a -y; b x)`, where `a x + b y = 1` are Bézout coefficients (`Int.gcdA`, `Int.gcdB`), so that
its first column is `(a, b)`.

See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 1.19.
Catalogue: nt-con-algorithm-to-compute-the-width-of-a-cusp. -/
def cuspMatrix : OnePoint ℚ → SL(2, ℤ)
  | ∞ => 1
  | OnePoint.some q => ⟨!![q.num, -Int.gcdB q.num q.den; q.den, Int.gcdA q.num q.den], by
      have hg : Int.gcd q.num q.den = 1 := q.reduced
      have h := Int.gcd_eq_gcd_ab q.num q.den
      rw [hg, Nat.cast_one] at h
      rw [det_fin_two_of]
      linear_combination -h⟩

/-- The width of the cusp `α` for a subgroup `Γ` of `SL(2, ℤ)`, as computed by steps (2) and (3)
of the algorithm: with `γ = cuspMatrix α`, the smallest positive integer `h` such that
`δ(h) = γ (1 h; 0 1) γ⁻¹` lies in `Γ`. It is `0` when no such `h` exists (`Γ` of infinite
index), as for Mathlib's `Subgroup.strictWidthInfty`. No sign is adjoined: for `-1 ∉ Γ` this is
the width of the source's algorithm, not the width in `±Γ`.

See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 1.19.
Catalogue: nt-con-algorithm-to-compute-the-width-of-a-cusp. -/
def cuspWidth (Γ : Subgroup SL(2, ℤ)) (α : OnePoint ℚ) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ cuspMatrix α * T ^ h * (cuspMatrix α)⁻¹ ∈ Γ}

end ModularGroup

namespace UpperHalfPlane

/-- The horoball of parameter `t` at a cusp `α ∈ ℙ¹(ℚ)`: for `α = ∞` the half-plane
`{z ∈ ℍ | Im z > t}`; for `α ∈ ℚ` the open disc of radius `t` centred at `α + i t`, which lies in
`ℍ` and is tangent to the real line at `α`. For `t > 0` these are the basic neighbourhoods of `α`
in `ℍ*`, with `α` removed.

See more: Stein, *Modular Forms: A Computational Approach*, p. 6, unnumbered display.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic Analysis, the Trace Formula, and Shimura Varieties.
See more: *Harmonic Analysis, the Trace Formula, and Shimura Varieties* (Clay Math. Proc. 4), §2.1,
prose (p. 552).
Original citation: Milne, Modular Functions and Modular Forms, p. 36.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, §18.1; Lyubich, Conformal
Geometry and Dynamics of Quadratic Polynomials, vol I-II.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.3,
unnumbered.
See more: Milne, *Introduction to Shimura Varieties*, p. 38, prose, unnumbered.
Catalogue: nt-def-extended-upper-half-plane-with-the-satake-topology. -/
def horoball : OnePoint ℚ → ℝ → Set ℍ
  | ∞, t => {z | t < z.im}
  | OnePoint.some q, t => {z | dist (z : ℂ) ((q : ℂ) + t * Complex.I) < t}

end UpperHalfPlane

/-- The extended upper half-plane `ℍ* = ℍ ∪ ℙ¹(ℚ)`: the points of the upper half-plane `ℍ`
together with the cusps `ℚ ∪ {∞}`. It carries the Satake topology
`ExtendedUpperHalfPlane.satakeTopology`.

See more: Stein, *Modular Forms: A Computational Approach*, p. 6, unnumbered display.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic Analysis, the Trace Formula, and Shimura Varieties.
See more: *Harmonic Analysis, the Trace Formula, and Shimura Varieties* (Clay Math. Proc. 4), §2.1,
prose (p. 552).
Original citation: Milne, Modular Functions and Modular Forms, p. 36.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, §18.1; Lyubich, Conformal
Geometry and Dynamics of Quadratic Polynomials, vol I-II.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.3,
unnumbered.
See more: Milne, *Introduction to Shimura Varieties*, p. 38, prose, unnumbered.
Catalogue: nt-def-extended-upper-half-plane-with-the-satake-topology. -/
def ExtendedUpperHalfPlane : Type := ℍ ⊕ OnePoint ℚ

namespace ExtendedUpperHalfPlane

/-- A point `z` of the upper half-plane as a point of `ℍ* = ℍ ∪ ℙ¹(ℚ)`.

See more: Stein, *Modular Forms: A Computational Approach*, p. 6, unnumbered display.
Catalogue: nt-def-extended-upper-half-plane-with-the-satake-topology. -/
abbrev ofUpperHalfPlane (z : ℍ) : ExtendedUpperHalfPlane := Sum.inl z

/-- A cusp `α ∈ ℙ¹(ℚ)` as a point of `ℍ* = ℍ ∪ ℙ¹(ℚ)`.

See more: Stein, *Modular Forms: A Computational Approach*, p. 6, unnumbered display.
Catalogue: nt-def-extended-upper-half-plane-with-the-satake-topology. -/
abbrev cusp (α : OnePoint ℚ) : ExtendedUpperHalfPlane := Sum.inr α

/-- The Satake topology on `ℍ* = ℍ ∪ ℙ¹(ℚ)`: generated by the open subsets of `ℍ` and, for each
cusp `α` and `t > 0`, the set `{α} ∪ horoball α t`. So `ℍ` is an open subspace with its usual
topology, the neighbourhoods of `∞` are `{∞} ∪ {Im z > t}`, and those of `α ∈ ℚ` are `{α} ∪ D`
with `D` an open disc in `ℍ` tangent to the real line at `α`.

See more: Stein, *Modular Forms: A Computational Approach*, p. 6, unnumbered display.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic Analysis, the Trace Formula, and Shimura Varieties.
See more: *Harmonic Analysis, the Trace Formula, and Shimura Varieties* (Clay Math. Proc. 4), §2.1,
prose (p. 552).
Original citation: Milne, Modular Functions and Modular Forms, p. 36.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, §18.1; Lyubich, Conformal
Geometry and Dynamics of Quadratic Polynomials, vol I-II.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.3,
unnumbered.
See more: Milne, *Introduction to Shimura Varieties*, p. 38, prose, unnumbered.
Catalogue: nt-def-extended-upper-half-plane-with-the-satake-topology. -/
@[instance_reducible]
def satakeTopology : TopologicalSpace ExtendedUpperHalfPlane :=
  .generateFrom ({s | ∃ U : Set ℍ, IsOpen U ∧ s = (Sum.inl '' U : Set (ℍ ⊕ OnePoint ℚ))} ∪
    {s | ∃ (α : OnePoint ℚ) (t : ℝ), 0 < t ∧
      s = (insert (Sum.inr α) (Sum.inl '' UpperHalfPlane.horoball α t) : Set (ℍ ⊕ OnePoint ℚ))})

/-- `ℍ*` carries the Satake topology.

Original citation: Milne, Modular Functions and Modular Forms, p. 36.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, §18.1.
Catalogue: nt-def-extended-upper-half-plane-with-the-satake-topology. -/
instance instTopologicalSpace : TopologicalSpace ExtendedUpperHalfPlane := satakeTopology

/-- The action of `SL(2, ℤ)` on `ℍ* = ℍ ∪ ℙ¹(ℚ)` by linear fractional transformations: on `ℍ`
by `UpperHalfPlane.SLAction`, on the cusps by `OnePoint.instSLAction`.

See more: Stein, *Modular Forms: A Computational Approach*, p. 6, unnumbered display.
Original citation: Milne, Modular Functions and Modular Forms, p. 36.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 18, §18.1.
Catalogue: nt-def-extended-upper-half-plane-with-the-satake-topology. -/
instance instMulAction : MulAction SL(2, ℤ) ExtendedUpperHalfPlane :=
  inferInstanceAs (MulAction SL(2, ℤ) (ℍ ⊕ OnePoint ℚ))

end ExtendedUpperHalfPlane

namespace ModularCurve

/-- The modular curve `X₀(N) = Γ₀(N) \ ℍ*`: the quotient of the extended upper half-plane by
`Γ₀(N)` acting by linear fractional transformations, with the quotient of the Satake topology.
(Its Riemann surface structure and its model over `ℚ` are not constructed here.) The source's
`N` is positive; for `N = 0` this is the quotient by `Γ₀(0)`, the matrices with `c = 0`.

See more: Stein, *Modular Forms: A Computational Approach*, §3.1, unnumbered (p. 36).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §4.4,
unnumbered (p. 45, prose).
Catalogue: nt-con-modular-curve-x0-n. -/
abbrev X0 (N : ℕ) : Type :=
  MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma0 N) ExtendedUpperHalfPlane

end ModularCurve
