import Canon.NumberTheory.ModularForms.Cusps

open Matrix OnePoint
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace Subgroup

/-- A Fuchsian group: a subgroup `Γ` of `PSL(2, ℝ) = SL(2, ℝ) / {±1}` which is discrete for the
topology of `PSL(2, ℝ)` (the quotient of the topology of `SL(2, ℝ) ⊆ M₂(ℝ)`).

Original citation: Milne, Modular Functions and Modular Forms, p. 28.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 2, Definition 2.16; Purcell,
Hyperbolic Knot Theory, arXiv:2002.12652, Definition 12.10.
Catalogue: nt-def-fuchsian-group. -/
def IsFuchsian (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  DiscreteTopology Γ

end Subgroup

namespace Matrix.SpecialLinearGroup

/-- A subgroup `Γ` of `SL(2, ℚ)` is arithmetic if it is commensurable with `SL(2, ℤ)` (embedded
in `SL(2, ℚ)`): `Γ ∩ SL(2, ℤ)` has finite index both in `Γ` and in `SL(2, ℤ)`.

Original citation: Milne, Modular Functions and Modular Forms, p. 29.
See more: Morris, Introduction to Arithmetic Groups, arXiv:math/0106063, (5.1.21); Druţu and Kapovich,
Geometric Group Theory, Definition 12.7.
Catalogue: nt-def-arithmetic-subgroup-3. -/
def IsArithmeticSubgroup (Γ : Subgroup SL(2, ℚ)) : Prop :=
  Γ.Commensurable (SpecialLinearGroup.map (Int.castRingHom ℚ)).range

end Matrix.SpecialLinearGroup

namespace UpperHalfPlane

/-- A point `z ∈ ℍ` is an elliptic point of a subgroup `𝒢` of `GL(2, ℝ)` (usually a
discrete subgroup of `SL(2, ℝ)`) if it is fixed by an elliptic element of `𝒢`, i.e. an element
`g` with `tr(g)² < 4 det(g)` (for `g ∈ SL(2, ℝ)`: `|tr g| < 2`).

Original citation: Milne, Modular Functions and Modular Forms, p. 31.
See more: Sutherland, 18.786 Number Theory II (2024), Lecture 4, Definition 4.1.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.3,
unnumbered (p. 9).
Catalogue: nt-def-elliptic-point. -/
def IsEllipticPoint (𝒢 : Subgroup (GL (Fin 2) ℝ)) (z : ℍ) : Prop :=
  ∃ g ∈ 𝒢, (g : Matrix (Fin 2) (Fin 2) ℝ).IsElliptic ∧ g • z = z

/-- A fundamental domain for a group `G` acting on `ℍ` (usually a discrete subgroup of
`SL(2, ℝ)`): a connected open subset `D ⊆ ℍ` no two distinct points of which are `G`-equivalent,
such that `ℍ = ⋃_{g ∈ G} g D̄`.

Original citation: Milne, Modular Functions and Modular Forms, p. 32.
See more: Elstrodt, What is a fundamental domain?, arXiv:2308.11997, §2, Definition 1 with (i');
Wiese, Computational Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-def-fundamental-domain. -/
structure IsConnectedFundamentalDomain (G : Type*) [Group G] [MulAction G ℍ] (D : Set ℍ) : Prop
    extends IsFundamentalDomain G D where
  /-- `D` is connected (in particular nonempty). -/
  isConnected : IsConnected D

/-- A non-Euclidean line (geodesic) of the hyperbolic plane `ℍ`: either a vertical half-line
`{z | Re z = a}` or a half-circle `{z | |z - c| = r}` with centre `c` on the real axis and radius
`r > 0` (so orthogonal to the real axis).

Original citation: Milne, Modular Functions and Modular Forms, p. 62.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §2.1, before Proposition
2.1.24; Purcell, Hyperbolic Knot Theory, arXiv:2002.12652, Theorem 2.5.
Catalogue: nt-def-geodesic-of-the-hyperbolic-plane. -/
def IsHyperbolicLine (L : Set ℍ) : Prop :=
  (∃ a : ℝ, L = {z | z.re = a}) ∨ ∃ c r : ℝ, 0 < r ∧ L = {z : ℍ | dist (z : ℂ) c = r}

end UpperHalfPlane

namespace ModularGroup

/-- The width of the cusp `s ∈ ℙ¹(ℚ)` for a subgroup `Γ` of `SL(2, ℤ) = Γ(1)` (in the sources of
finite index): with `σ = cuspMatrix s ∈ SL(2, ℤ)`, `σ(∞) = s`, the positive generator `h` of the
group of `x` with `±(1 x; 0 1) ∈ σ⁻¹ Γ σ` (Mathlib's `Subgroup.widthInfty`), i.e. `±(1 h; 0 1)`
generates the stabiliser of `∞` in `±σ⁻¹ Γ σ`. It is `0` if there is no such `x ≠ 0`.

Original citation: Milne, Modular Functions and Modular Forms, p. 48.
See more: Brunault, Sturm bounds for general congruence subgroups, §0.1.
See more: Stein, *Modular Forms: A Computational Approach*, p. 6, unnumbered, preceding (1.3.2).
Catalogue: nt-def-width-of-a-cusp. -/
def widthAt (Γ : Subgroup SL(2, ℤ)) (s : OnePoint ℚ) : ℝ :=
  ((Γ.map (MulAut.conj (cuspMatrix s)⁻¹).toMonoidHom).map
    (SpecialLinearGroup.mapGL ℝ)).widthInfty

end ModularGroup
