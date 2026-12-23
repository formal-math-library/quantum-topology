/-
A complex with twelve vertices triangulating a lens space, with an orientation, a flat colouring
by the integers modulo three and a 3-cocycle of that group.
-/
import Canon.GroupCohomology.Cocycle3
import Canon.Lemmas.Triangulation.FacetComplex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A triangulated lens space and a cocycle of the cyclic group of order three

This file gives explicit data on which the Dijkgraaf–Witten phase is not trivial.

* `LensThreeOne.facet`: a table of `54` tetrahedra on `12` vertices.  It was found as a
  triangulation of the lens space `L(3, 1)`; only the combinatorial facts proved below are used.
* `LensThreeOne.complex`, `LensThreeOne.triangulation`: the complex spanned by the table and the
  triangulation of its realisation.
* `LensThreeOne.orientation`: the orientation with the signs `LensThreeOne.sign`.
* `LensThreeOne.colour`: colours in `ZMod 3` on the edges, additive along every triangle
  (`LensThreeOne.colour_add_colour`).
* `LensThreeOne.cocycle`: the 3-cocycle `ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)` of the cyclic
  group of order three, `ζ = exp (2 * π * I / 3)`.
* `LensThreeOne.sum_sign_smul_exponent`: the exponents of the cocycle at the colours of the
  tetrahedra, counted with the signs, add up to `1` modulo three.
-/

namespace LensThreeOne

/-- A table of `54` tetrahedra on the vertices `0, …, 11`, each listed with increasing vertices. -/
def facet : Fin 54 → Fin 4 → Fin 12 :=
  ![
    ![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 8], ![0, 1, 4, 8], ![0, 2, 3, 11],
    ![0, 2, 4, 6], ![0, 2, 6, 11], ![0, 3, 5, 7], ![0, 3, 5, 11], ![0, 3, 7, 8],
    ![0, 4, 6, 10], ![0, 4, 8, 9], ![0, 4, 9, 10], ![0, 5, 7, 9], ![0, 5, 9, 10],
    ![0, 5, 10, 11], ![0, 6, 10, 11], ![0, 7, 8, 9], ![1, 2, 3, 10], ![1, 2, 4, 7],
    ![1, 2, 7, 10], ![1, 3, 6, 8], ![1, 3, 6, 10], ![1, 4, 5, 7], ![1, 4, 5, 8],
    ![1, 5, 6, 8], ![1, 5, 6, 9], ![1, 5, 7, 9], ![1, 6, 9, 11], ![1, 6, 10, 11],
    ![1, 7, 9, 11], ![1, 7, 10, 11], ![2, 3, 9, 10], ![2, 3, 9, 11], ![2, 4, 6, 7],
    ![2, 5, 6, 8], ![2, 5, 6, 9], ![2, 5, 8, 10], ![2, 5, 9, 10], ![2, 6, 7, 8],
    ![2, 6, 9, 11], ![2, 7, 8, 10], ![3, 4, 5, 7], ![3, 4, 5, 11], ![3, 4, 6, 7],
    ![3, 4, 6, 10], ![3, 4, 9, 10], ![3, 4, 9, 11], ![3, 6, 7, 8], ![4, 5, 8, 11],
    ![4, 8, 9, 11], ![5, 8, 10, 11], ![7, 8, 9, 11], ![7, 8, 10, 11]]

/-- The signs of the tetrahedra of the table. -/
def sign : Fin 54 → ℤˣ :=
  ![
    -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1,
    -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1,
    -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1]

/-- Colours on the pairs of vertices: for `a < b` joined by an edge of the table, `colour a b` is
the colour of the edge directed from `a` to `b`; the other entries are not used. -/
def colour : Fin 12 → Fin 12 → ZMod 3 :=
  ![
    ![0, 0, 0, 0, 0, 2, 0, 1, 1, 2, 2, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The rows of the table are increasing. -/
theorem facet_strictMono (i : Fin 54) : StrictMono (facet i) := by
  have h : ∀ i, ∀ a b : Fin 4, a < b → facet i a < facet i b := by decide +kernel
  exact fun a b hab => h i a b hab

/-- Every vertex lies in a tetrahedron of the table. -/
theorem exists_facet_eq : ∀ v : Fin 12, ∃ i j, facet i j = v := by
  decide +kernel

/-- The rows of the table are pairwise distinct. -/
theorem facet_injective : ∀ i j, (∀ k, facet i k = facet j k) → i = j := by
  decide +kernel

/-- The signs cancel around every triangle of the table: the signed tetrahedra form a cycle. -/
theorem sum_sign_eq_zero : ∀ (i₀ : Fin 54) (j₀ : Fin 4), ∑ i, ∑ j : Fin 4,
    (if facet i ∘ j.succAbove = facet i₀ ∘ j₀.succAbove then
      (-1 : ℤ) ^ (j : ℕ) * ((sign i : ℤˣ) : ℤ) else 0) = 0 := by
  decide +kernel

/-- The complex spanned by the table: `12` vertices and `54` tetrahedra. -/
abbrev complex : AbstractSimplicialComplex (Fin 12) :=
  AbstractSimplicialComplex.ofFacets facet exists_facet_eq

/-- The triangulation of the realisation of the complex by the identity map. -/
abbrev triangulation : TriangulationB complex.stdRealization :=
  TriangulationB.ofFacets facet exists_facet_eq

/-- The orientation of the triangulation that gives the `i`-th tetrahedron the sign `sign i`. -/
noncomputable def orientation : triangulation.Orientation 3 :=
  TriangulationB.ofFacets.orientation facet_strictMono facet_injective sign sum_sign_eq_zero

/-- The colours are additive along the triangles: for vertices `a < b < c` of a tetrahedron the
colours of the edges `ab` and `bc` add up to the colour of the edge `ac`. -/
theorem colour_add_colour : ∀ i, ∀ a b c : Fin 4, a < b → b < c →
    colour (facet i a) (facet i b) + colour (facet i b) (facet i c) =
      colour (facet i a) (facet i c) := by
  decide +kernel

/-- The exponent `a * ⌊(b + c) / 3⌋` of the cocycle, for the representatives `0, 1, 2` of
`b` and `c`. -/
def exponent (a b c : ZMod 3) : ZMod 3 :=
  a * ((b.val + c.val) / 3 : ℕ)

/-- The exponent is an additive 3-cocycle. -/
theorem exponent_add : ∀ a b c e : ZMod 3,
    exponent (a + b) c e + exponent a b (c + e) =
      exponent a b c + exponent a (b + c) e + exponent b c e := by
  decide +kernel

/-- The 3-cocycle `ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)` of the cyclic group of order three with
values in the circle group, where `ζ = exp (2 * π * I / 3)` and `b`, `c` are represented by
`0`, `1`, `2`. -/
noncomputable def cocycle (a b c : Multiplicative (ZMod 3)) : Circle :=
  ZMod.toCircle (exponent a.toAdd b.toAdd c.toAdd)

/-- The function `cocycle` satisfies the 3-cocycle equation. -/
theorem isMulCocycle₃_cocycle : groupCohomology.IsMulCocycle₃B cocycle := by
  intro a b c e
  simp only [cocycle, toAdd_mul, ← AddChar.map_add_eq_mul]
  rw [exponent_add]

/-- The third root of unity `ZMod.toCircle 1` is the complex number `exp (2 * π * I / 3)`. -/
theorem coe_toCircle_one :
    ((ZMod.toCircle (1 : ZMod 3) : Circle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [ZMod.toCircle_apply, ZMod.val_one]
  norm_num

/-- The third root of unity `ZMod.toCircle 1` is not `1`. -/
theorem toCircle_one_ne_one : ZMod.toCircle (1 : ZMod 3) ≠ 1 := by
  rw [← AddChar.map_zero_eq_one (ZMod.toCircle (N := 3))]
  exact ZMod.injective_toCircle.ne (by decide)

/-- The third root of unity `ZMod.toCircle 1` is not its own inverse. -/
theorem toCircle_one_ne_inv : ZMod.toCircle (1 : ZMod 3) ≠ (ZMod.toCircle (1 : ZMod 3))⁻¹ := by
  rw [← AddChar.map_neg_eq_inv]
  exact ZMod.injective_toCircle.ne (by decide)

/-- The exponents of the cocycle at the colours of the edges `01`, `12`, `23` of the tetrahedra,
counted with the signs, add up to `1` modulo three. -/
theorem sum_sign_smul_exponent :
    ∑ i, ((sign i : ℤˣ) : ℤ) • exponent (colour (facet i 0) (facet i 1))
      (colour (facet i 1) (facet i 2)) (colour (facet i 2) (facet i 3)) = 1 := by
  decide +kernel

end LensThreeOne
