/-
Seifert manifolds over compact surfaces, given by the genus, the number of boundary tori and a
list of slopes.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.EvenlySpacedHoles
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Defs

/-!
# The Seifert manifolds `M(g, b; α₁/β₁, …, α_k/β_k)`

A compact surface of genus `g` with `m` boundary circles is modelled by a sphere with round holes,
the annulus `1/4 ≤ |z| ≤ 2` with further holes: for `g ≥ 0` it has `m + 2g` boundary circles, the
last `2g` of which are glued in pairs as handles, and for `g < 0` it has `m + |g|` boundary
circles, each of the last `|g|` of which is closed by gluing opposite points, as a crosscap. The
orientable circle bundle over the surface is the product of this planar domain with the circle,
with the same gluing of the base, the fibres being kept in direction over handles and reversed
over crosscaps; it has the section `z ↦ (z, 1)`. The manifold `M(g, b; α₁/β₁, …, α_k/β_k)` is
obtained from this bundle, for `m = b + k`, by Dehn filling along `k` of its boundary tori with
the slopes `α_i/β_i`.

## Main definitions

* `Manifold3.holedAnnulus n`: the round annulus `1/4 ≤ |z| ≤ 2` of the complex plane with `n`
  round holes, evenly spaced around the origin.
* `Manifold3.boundaryCircle n i`: its `n + 2` boundary circles, with their orientations as the
  boundary of the domain.
* `Manifold3.slopeCurve γ r`: the slope `r = α/β` over the circle `γ`.
* `Manifold3.genusGluing g first`: the gluing of the tori over the circles from the index `first`
  on that makes handles or crosscaps.
* `Manifold3.IsSeifertManifold g b r X`: the space `X` is the manifold `M(g, b; r)`.

The last is a relation between the data and a space, not a construction: the spaces that
satisfy it for given data are homeomorphic to each other.
-/

namespace Manifold3

open Metric Real

/-- The centre of the `j`-th of the `b` holes of the annulus with holes: the point of norm
`√(1/2 + 1/(4b)²)` in the direction `exp (2πi j / b)`. -/
noncomputable def holeCentre (b : ℕ) (j : Fin b) : ℂ :=
  (√(1 / 2 + (1 / (4 * b)) ^ 2) : ℝ) * (Circle.exp (2 * π * j / b) : ℂ)

/-- The annulus with `b` holes: the round annulus `1/4 ≤ |z| ≤ 2` of the complex plane, with the
`b` open discs of radius `1/(4b)` about the points `holeCentre b j` removed. The holes are evenly
spaced around the origin, and the inversion `z ↦ 1/(2 z̄)`, which exchanges the two boundary
circles of the annulus, carries each hole onto itself. -/
def holedAnnulus (b : ℕ) : Set ℂ :=
  (closedBall 0 2 \ ball 0 (1 / 4)) \ ⋃ j : Fin b, ball (holeCentre b j) (1 / (4 * b))

/-- The centre of a hole has norm `√(1/2 + 1/(4b)²)`. -/
theorem norm_holeCentre (b : ℕ) (j : Fin b) :
    ‖holeCentre b j‖ = √(1 / 2 + (1 / (4 * b)) ^ 2) := by
  rw [holeCentre, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The radius `1/(4b)` of the holes is at most `1/4`. -/
theorem holeRadius_le (b : ℕ) (j : Fin b) : (1 : ℝ) / (4 * b) ≤ 1 / 4 := by
  have hb : (1 : ℝ) ≤ b := by
    have : 1 ≤ b := Nat.one_le_iff_ne_zero.2 (by
      rintro rfl
      exact j.elim0)
    exact_mod_cast this
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The closed discs of the holes lie in the annulus `1/4 < |z| < 2`: their centres have norm at
most `3/4` and at least the sum of `1/2` and their radius. -/
theorem norm_holeCentre_bounds (b : ℕ) (j : Fin b) :
    1 / (4 * (b : ℝ)) + 1 / 2 ≤ ‖holeCentre b j‖ ∧ ‖holeCentre b j‖ ≤ 3 / 4 := by
  have hρ := holeRadius_le b j
  have hρ0 : (0 : ℝ) ≤ 1 / (4 * b) := by positivity
  rw [norm_holeCentre]
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  · rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    nlinarith

/-- The centres of two holes are further apart than the sum of their radii. -/
theorem two_mul_holeRadius_lt_norm_sub {b : ℕ} {j k : Fin b} (hjk : j ≠ k) :
    1 / (4 * (b : ℝ)) + 1 / (4 * (b : ℝ)) < ‖holeCentre b j - holeCentre b k‖ := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Fin.pos j
  have hs : (1 : ℝ) / 2 < √(1 / 2 + (1 / (4 * (b : ℝ))) ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt
    have : (0 : ℝ) ≤ (1 / (4 * (b : ℝ))) ^ 2 := by positivity
    nlinarith
  have h3 := Circle.one_div_le_norm_exp_sub hjk
  have h4 : (1 : ℝ) / (4 * b) + 1 / (4 * b) = 1 / 2 * (1 / b) := by
    field_simp
    ring
  have h5 : (0 : ℝ) < 1 / b := by positivity
  rw [h4, holeCentre, holeCentre, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith

/-- The outer circle of the annulus, the circle of radius `2` about `0`, lies in the annulus with
holes. -/
theorem outerCircle_mem_holedAnnulus (b : ℕ) (u : Circle) :
    ((2 : ℝ) : ℂ) * (u : ℂ) ∈ holedAnnulus b := by
  have h1 : ‖((2 : ℝ) : ℂ) * (u : ℂ)‖ = 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, h1]
  · rw [mem_ball_zero_iff, h1]
    norm_num
  · simp only [Set.mem_iUnion, mem_ball, not_exists, not_lt]
    intro j
    rw [dist_eq_norm]
    have hρ := holeRadius_le b j
    have h2 := norm_sub_norm_le (((2 : ℝ) : ℂ) * (u : ℂ)) (holeCentre b j)
    rw [h1] at h2
    linarith [(norm_holeCentre_bounds b j).2]

/-- The inner circle of the annulus, the circle of radius `1/4` about `0`, lies in the annulus
with holes. -/
theorem innerCircle_mem_holedAnnulus (b : ℕ) (u : Circle) :
    ((1 / 4 : ℝ) : ℂ) * (u : ℂ) ∈ holedAnnulus b := by
  have h1 : ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, h1]
    norm_num
  · rw [mem_ball_zero_iff, h1]
    exact lt_irrefl _
  · simp only [Set.mem_iUnion, mem_ball, not_exists, not_lt]
    intro j
    rw [dist_eq_norm]
    have h2 := norm_sub_norm_le (holeCentre b j) (((1 / 4 : ℝ) : ℂ) * (u : ℂ))
    rw [h1, norm_sub_rev] at h2
    linarith [(norm_holeCentre_bounds b j).1]

/-- The circle of each hole lies in the annulus with holes. -/
theorem holeCircle_mem_holedAnnulus (b : ℕ) (j : Fin b) (u : Circle) :
    holeCentre b j + ((1 / (4 * b) : ℝ) : ℂ) * (u : ℂ) ∈ holedAnnulus b := by
  have hρ := holeRadius_le b j
  have hρ0 : (0 : ℝ) ≤ 1 / (4 * b) := by positivity
  have h1 : ‖((1 / (4 * b) : ℝ) : ℂ) * (u : ℂ)‖ = 1 / (4 * b) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
  obtain ⟨hc, hc'⟩ := norm_holeCentre_bounds b j
  have h2 := norm_add_le (holeCentre b j) (((1 / (4 * b) : ℝ) : ℂ) * (u : ℂ))
  have h3 := norm_sub_norm_le (holeCentre b j) (-(((1 / (4 * b) : ℝ) : ℂ) * (u : ℂ)))
  rw [sub_neg_eq_add, norm_neg] at h3
  rw [h1] at h2 h3
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff]
    linarith
  · rw [mem_ball_zero_iff, not_lt]
    linarith
  · simp only [Set.mem_iUnion, mem_ball, not_exists, not_lt]
    intro k
    rw [dist_eq_norm]
    rcases eq_or_ne j k with rfl | hjk
    · rw [add_sub_cancel_left, h1]
    · have h4 := two_mul_holeRadius_lt_norm_sub hjk
      have h5 := norm_sub_norm_le (holeCentre b j - holeCentre b k)
        (-(((1 / (4 * b) : ℝ) : ℂ) * (u : ℂ)))
      rw [sub_neg_eq_add, norm_neg, h1] at h5
      rw [add_sub_right_comm]
      linarith

/-- The `n + 2` boundary circles of the annulus with `n` holes, each in the direction that it has
as the boundary of this plane domain, with the domain on its left: index `0` is the outer circle
`u ↦ 2 u`, index `1` is the inner circle `u ↦ u⁻¹ / 4`, and index `j + 2` is the circle
`u ↦ c + u⁻¹ / (4n)` of the hole with centre `c = holeCentre n j`. So the outer circle runs
counterclockwise and all the others run clockwise. -/
noncomputable def boundaryCircle (n : ℕ) : Fin (n + 2) → Circle → holedAnnulus n :=
  Fin.cases (fun u => ⟨((2 : ℝ) : ℂ) * (u : ℂ), outerCircle_mem_holedAnnulus n u⟩)
    (Fin.cases
      (fun u => ⟨((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ), innerCircle_mem_holedAnnulus n u⁻¹⟩)
      fun j u => ⟨holeCentre n j + ((1 / (4 * n) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ),
        holeCircle_mem_holedAnnulus n j u⁻¹⟩)

/-- The boundary torus of `holedAnnulus n × S¹` over the `i`-th boundary circle. -/
def boundaryTorus (n : ℕ) (i : Fin (n + 2)) : Set (holedAnnulus n × Circle) :=
  {x | x.1 ∈ Set.range (boundaryCircle n i)}

/-- The slope `r`, a rational number written `α/β` in lowest terms with `β > 0`, on the torus over
a parametrised circle `γ` in `B`: the closed curve `t ↦ (γ (t ^ β), t ^ α)` of `B × S¹`, which
runs `β` times along `γ`, that is along the section, and `α` times along the fibre. -/
noncomputable def slopeCurve {B : Type*} (γ : Circle → B) (r : ℚ) (t : Circle) : B × Circle :=
  (γ (t ^ r.den), t ^ r.num)

/-- The number of boundary circles of a sphere with holes that are used up for the genus: `2g`
for `g ≥ 0`, two for each handle, and `|g|` for `g < 0`, one for each crosscap. -/
def genusHoles (g : ℤ) : ℕ :=
  if 0 ≤ g then 2 * g.natAbs else g.natAbs

/-- The points `x` and `y` of `holedAnnulus n × S¹` are glued to make the genus `g`, the circles
used for it being those with index `first` or more. For `g ≥ 0` the circles with the indices
`first + 2j` and `first + 2j + 1` are a pair, glued by `u ↦ u⁻¹` in their parameters, as an
orientable handle, and the fibre coordinate is kept. For `g < 0` each of the circles is glued to
itself by the antipodal map `u ↦ -u`, as a crosscap, and the fibre coordinate is inverted. In
both cases the gluing of tori is free, reverses their orientation and respects the section
`t = 1`, so that an orientable circle bundle with a section results. -/
def genusGluing (g : ℤ) {n : ℕ} (first : ℕ) (x y : holedAnnulus n × Circle) : Prop :=
  ∃ (i i' : Fin (n + 2)) (u t : Circle), x = (boundaryCircle n i u, t) ∧
    if 0 ≤ g then
      (∃ j : ℕ, ((i : ℕ) = first + 2 * j ∧ (i' : ℕ) = first + 2 * j + 1) ∨
          ((i : ℕ) = first + 2 * j + 1 ∧ (i' : ℕ) = first + 2 * j)) ∧
        y = (boundaryCircle n i' u⁻¹, t)
    else first ≤ (i : ℕ) ∧ i' = i ∧ y = (boundaryCircle n i (-u), t⁻¹)

/-- The space `X` is the **Seifert manifold** `M(g, b; α₁/β₁, …, α_k/β_k)`, for an integer `g`, a
number `b` of boundary tori and rational numbers `r = [α₁/β₁, …, α_k/β_k]`, each in lowest terms
with `β_i > 0`: it is obtained from the orientable circle bundle over the compact surface
`S_{g, b+k}` by Dehn filling along `k` of the boundary tori with the slopes `α_i/β_i`. For
`g < 0` the surface is non-orientable, the sphere with `|g|` crosscaps and holes.

The bundle is `holedAnnulus n × S¹`, the product of a sphere with holes and the circle, with the
tori over its last `genusHoles g` circles glued by `genusGluing`. The first `k` boundary circles
get the slopes; if `k < 2` the list is filled up with slopes `0` to length `2`, a solid torus
attached with the slope `0` only closing a circle of the base by a disc. The next `b` circles
are left free. Filling and gluing concern different tori: here `Y` is the filled planar piece and
`X` its quotient by the gluing.

The fraction `α/β` is the fibre coefficient over the section coefficient, so that `β` is the
multiplicity of the singular fibre and an integral slope gives no singular fibre. All section
circles are oriented as boundary of the base. This is Hatcher's notation: the manifold depends
only on the slopes up to order and up to adding integers `n_i` with `∑ n_i = 0`. In particular
`M(0, b; r, n) = M(0, b; r + n)` for an integer `n`, so `M(0, 0; r₁, r₂)` is the three-sphere
exactly when `α₁β₂ + α₂β₁ = ±1`; the expression `α₁β₂ - α₂β₁` belongs to `M(0, 0; r₁, -r₂)` and
is not invariant under these changes.

See more: budney-jsj-knot-complements p.7 ; budney-jsj-knot-complements p.8 ; budney-jsj-knot-complements p.9
Convention: α/β is fibre/section, β the multiplicity, circles oriented as boundary of the base, as in Hatcher's notation that the page uses: M(0,b; r,n) = M(0,b; r+n). In this convention the S³ test reads α₁β₂ + α₂β₁ = ±1; the page prints α₁β₂ − α₂β₁ = ±1, and l/p′ on p.10, which fit the opposite sign. Up to homeomorphism; slopes in ℚ; fibring not recorded. -/
def IsSeifertManifold (g : ℤ) (b : ℕ) (r : List ℚ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y)
    (j : holedAnnulus (b + (r.length - 2) + genusHoles g) × Circle → Y) (f : Y → X),
    IsDehnFillingVia j
        (fun i : Fin ((r.length - 2) + 2) =>
          boundaryTorus (b + (r.length - 2) + genusHoles g) (i.castLE (by omega)))
        (fun i => slopeCurve
          (boundaryCircle (b + (r.length - 2) + genusHoles g) (i.castLE (by omega)))
          (r.getD i 0)) ∧
      Topology.IsQuotientMap f ∧
      ∀ y y', f y = f y' ↔ y = y' ∨
        ∃ x x', genusGluing g ((r.length - 2) + 2 + b) x x' ∧ y = j x ∧ y' = j x'

end Manifold3
