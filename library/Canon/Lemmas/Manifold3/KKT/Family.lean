/-
Families of propagators with boundary data on the blown-up diagonal.
-/
import Canon.Manifold.Propagator

/-!
# Families of propagators

A family of two-forms on pairs of points, the parameter a real number, is read as one two-form on
`ℝ × (M × M)`.  Its boundary data on the diagonal is a two-form on `ℝ × (M × ℝ³)`, the last
factor holding a direction in a fixed framing `τ` of the complement of the point at infinity.  At
infinity the boundary value is that of a propagator for `τ`, for every value of the parameter.

A family interpolates between two propagators of one framing, or between propagators of two
framings that agree near the point at infinity; the variation of a series of configuration space
integrals is computed from the boundary data alone.

## Main definitions

* `Manifold3.KKT.ExtendsAs`: a form pulled back by a map with parameter extends to the boundary
  with a given value there.
* `Manifold3.KKT.IsBoundaryData`: the conditions on the data on the diagonal.
* `Manifold3.KKT.IsFamily`: the families.
* `Manifold3.KKT.slice`: the form at one value of the parameter.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- The model of `ℝ × (M × M)` and of `ℝ × (M × ℝ³)`. -/
abbrev familyModel :=
  𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The form `Ω` pulled back by `(u, q) ↦ (u, Q q)` extends smoothly from the points of `dom`
where all depths are positive to `ℝ × dom`, and on the kernel of a depth that vanishes its value
is that of `B`. -/
def ExtendsAs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (Q : P → M × M) (dom : Set P) (depth : Fin k → P →L[ℝ] ℝ)
    (B : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∃ F : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F (univ ×ˢ dom) ∧
    (∀ q : ℝ × P, q.2 ∈ dom → (∀ i, 0 < depth i q.2) →
      F q = (Ω (q.1, Q q.2)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, ℝ × P) familyModel (fun w => (w.1, Q w.2)) q)) ∧
    ∀ i, ∀ q : ℝ × P, q.2 ∈ dom → depth i q.2 = 0 → ∀ a b : ℝ × P, depth i a.2 = 0 →
      depth i b.2 = 0 → F q ![a, b] = B q ![a, b]

/-- The pull-back of the solid angle form by a direction that does not depend on the parameter. -/
def constantDirectionValue {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : P → EuclideanSpace ℝ (Fin 3)) (q : ℝ × P) : (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ :=
  (solidAngleForm (G q.2)).compContinuousLinearMap
    ((fderiv ℝ G q.2).comp (ContinuousLinearMap.snd ℝ ℝ P))

/-- The boundary data on the diagonal, a closed two-form on `ℝ × (M × ℝ³)` at the triples
`(u, x, d)` with `x ≠ ∞ = e 0` and `d ≠ 0`: it is smooth there, odd in the direction `d`, it
depends only on the ray of `d`, and near `∞` it is the solid angle of `d`. -/
structure IsBoundaryData (e : EuclideanSpace ℝ (Fin 3) → M)
    (B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) →
      TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The data is smooth. -/
  smooth : ∀ p₀ : ℝ × (M × EuclideanSpace ℝ (Fin 3)),
    ContDiffOn ℝ ∞ (formInChartB familyModel p₀ B)
      ((extChartAt familyModel p₀).target ∩
        (extChartAt familyModel p₀).symm ⁻¹' {q | q.2.1 ≠ e 0 ∧ q.2.2 ≠ 0})
  /-- The data is closed. -/
  closed : ∀ q : ℝ × (M × EuclideanSpace ℝ (Fin 3)), q.2.1 ≠ e 0 → q.2.2 ≠ 0 →
    Manifold.extDeriv familyModel B q = 0
  /-- The data is odd under the antipodal map of the directions. -/
  odd : ∀ (u : ℝ) (x : M) (d : EuclideanSpace ℝ (Fin 3)), x ≠ e 0 → d ≠ 0 →
    ∀ (s s' : ℝ) (a a' v v' : EuclideanSpace ℝ (Fin 3)),
      B (u, x, -d) ![(s, a, -v), (s', a', -v')] = -B (u, x, d) ![(s, a, v), (s', a', v')]
  /-- The data kills the radial vector. -/
  radial : ∀ (u : ℝ) (x : M) (d : EuclideanSpace ℝ (Fin 3)), x ≠ e 0 → d ≠ 0 →
    ∀ (s : ℝ) (a v : EuclideanSpace ℝ (Fin 3)), B (u, x, d) ![(0, 0, d), (s, a, v)] = 0
  /-- The data is invariant under positive multiples of the direction. -/
  scale : ∀ (u : ℝ) (x : M) (d : EuclideanSpace ℝ (Fin 3)) (c : ℝ), x ≠ e 0 → d ≠ 0 → 0 < c →
    ∀ (s s' : ℝ) (a a' v v' : EuclideanSpace ℝ (Fin 3)),
      B (u, x, c • d) ![(s, a, c • v), (s', a', c • v')] = B (u, x, d) ![(s, a, v), (s', a', v')]
  /-- Near the point at infinity the data is the solid angle of the direction. -/
  standard : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (u : ℝ) (w d : EuclideanSpace ℝ (Fin 3)), w ≠ 0 → ‖w‖ < ρ →
    d ≠ 0 → ∀ (s s' : ℝ) (a a' v v' : EuclideanSpace ℝ (Fin 3)),
      B (u, e w, d) ![(s, a, v), (s', a', v')] = solidAngleForm d ![v, v']

/-- The point with parameter, place and framed direction of a point of the polar map in the chart
at `x₀`. -/
def framedPoint (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x₀ : M)
    (q : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) :
    ℝ × (M × EuclideanSpace ℝ (Fin 3)) :=
  (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1, framedDirection x₀ τ (q.2.1, q.2.2.2))

/-- The two-form `Ω` on `ℝ × (M × M)` is a **family of propagators** with boundary data `B` in
the framing `τ`: it is smooth, closed and antisymmetric at the pairs of distinct points other than
`∞`, and extends to the blown-up pairs with the value `B` on the diagonal and the values of a
propagator for `τ` at infinity. -/
structure IsFamily (o : Orientation (𝓡 3) M) (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) →
      TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The framing is standard at infinity. -/
  frame : IsStandardAtInfinity o e r τ
  /-- The boundary data satisfies its conditions. -/
  data : IsBoundaryData e B
  /-- The family is smooth. -/
  smooth : ∀ p₀ : ℝ × (M × M),
    ContDiffOn ℝ ∞ (formInChartB familyModel p₀ Ω)
      ((extChartAt familyModel p₀).target ∩
        (extChartAt familyModel p₀).symm ⁻¹'
          {q | q.2.1 ≠ q.2.2 ∧ q.2.1 ≠ e 0 ∧ q.2.2 ≠ e 0})
  /-- The family is closed. -/
  closed : ∀ q : ℝ × (M × M), q.2.1 ≠ q.2.2 → q.2.1 ≠ e 0 → q.2.2 ≠ e 0 →
    Manifold.extDeriv familyModel Ω q = 0
  /-- The family is antisymmetric. -/
  antisymm : ∀ (u : ℝ) (x y : M), x ≠ y → x ≠ e 0 → y ≠ e 0 →
    ∀ (s s' : ℝ) (a b a' b' : EuclideanSpace ℝ (Fin 3)),
      Ω (u, y, x) ![(s, b, a), (s', b', a')] = -Ω (u, x, y) ![(s, a, b), (s', a', b')]
  /-- The value on the diagonal. -/
  diagonal : ∀ x₀ : M, ExtendsAs Ω
    (fun q => ((extChartAt (𝓡 3) x₀).symm (polarMap q).1,
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2))
    (polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0})
    (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3))))
    fun q => (B (framedPoint τ x₀ q)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) familyModel
        (framedPoint τ x₀) q)
  /-- The value where the first point tends to infinity. -/
  firstInfinity : ∀ x₀ : M, ExtendsAs Ω
    (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2))
    {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}
    (firstDepth _) (constantDirectionValue fun q => -q.2.1)
  /-- The value where both points tend to infinity. -/
  infinity : ExtendsAs Ω
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
      ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}
    (twoDepths _) (constantDirectionValue fun q => infinityDirection q.2.1 q.2.2.1 q.2.2.2)
  /-- The value where both points tend to infinity, the first one faster. -/
  fasterInfinity : ExtendsAs Ω
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2)))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
      ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}
    (twoDepths _) (constantDirectionValue fun q => fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2)

/-- The form of a family at the value `u` of the parameter. -/
def slice (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ) (u : ℝ)
    (p : M × M) : TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  (show (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ from
      Ω (u, p)).compContinuousLinearMap
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))

end Manifold3.KKT

end
