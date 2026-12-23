/-
Sections of a line bundle along surfaces in the product of a line and a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.EmbeddedContact.Index.Fibre
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sections that follow surfaces

Let `v` be a unit field on a three-manifold `Y`. The spinors `a` with `v a = a n` form a complex
line bundle. Sections of it over the product `ℝ × Y` follow a family of surfaces with multiplicities
if in the limit their zeros lie on the surfaces and if on the boundary of a small disc across one of
the surfaces they turn round zero as often as its multiplicity says.

The parts `α` of solutions of the Seiberg-Witten equations for large perturbations along `v` follow
families of holomorphic curves.

## Main definitions

* `SeibergWitten.SpinorFlow.compactImage`: the closure of surfaces in `[-∞, ∞] × Y`.
* `SeibergWitten.SpinorFlow.Follows`: these sections.
* `SeibergWitten.SpinorFlow.crossingCount`: the number of zeros of spinors along a surface.
-/

open Complex EmbeddedContact Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Type*}

/-- The closure of the surfaces `u k` in `[-∞, ∞] × Y`. -/
def compactImage (u : K → Parametrisation Y) : Set (EReal × Y) :=
  closure (⋃ k, Prod.map Real.toEReal id '' (u k).image)

/-- The zeros of the sections `a i` of the line bundle `v a = a n` over `ℝ × Y` tend to the surfaces
`u k`. On the boundary of a disc which meets the surfaces in one simple point, transversally, the
sections turn as often as the multiplicity `d k` says, with the sign of the intersection. -/
structure Follows (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v n : Y → Fin 3 → ℝ)
    (d : K → ℕ) (u : K → Parametrisation Y) {N : Type*} (l : Filter N) (a : N → ℝ × Y → ℍ[ℝ]) :
    Prop where
  continuous (i : N) : Continuous (a i)
  imQ_mul (i : N) (q : ℝ × Y) : imQ (v q.2) * a i q = a i q * imQ (n q.2)
  eventually_ne_zero (W : Set (EReal × Y)) : W ∈ 𝓝ˢ (compactImage u) →
    ∀ᶠ i in l, ∀ q : ℝ × Y, ((q.1 : EReal), q.2) ∉ W → a i q ≠ 0
  eventually_hasWinding (f : ℂ → ℝ × Y) (φ₀ : ℍ[ℝ]) (r : Σ k, (u k).Domain) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f →
    (∀ z, ‖z‖ ≤ 1 → LargeField.alphaPart (v (f z).2) (n (f z).2) φ₀ ≠ 0) →
    r ∈ fibre u (f 0) → (∀ z, ‖z‖ ≤ 1 → ∀ r' ∈ fibre u (f z), z = 0 ∧ r' = r) →
    intersectionSign α f (u r.1).map 0 r.2 ≠ 0 →
    ∀ᶠ i in l, Ends.HasWinding (fun t => spinorInner (n (f (exp (2 * Real.pi * t * I))).2)
        (a i (f (exp (2 * Real.pi * t * I)))) φ₀) 1
      (d r.1 * intersectionSign α f (u r.1).map 0 r.2)

/-- The sign of the zero `z` of the spinors `b` along the surface `u`. -/
def crossingSign (n : Y → Fin 3 → ℝ) (b : ℝ × Y → ℍ[ℝ]) (u : Parametrisation Y) (z : u.Domain) :
    ℤ :=
  let D : ℂ →L[ℝ] ℍ[ℝ] := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun w => b (u.map w)) z
  SignType.sign (spinorInner (n (u.map z).2) (D I) (D 1)).im

/-- The number of zeros of the spinors `b` along the surface `u`, with signs. -/
def crossingCount (n : Y → Fin 3 → ℝ) (b : ℝ × Y → ℍ[ℝ]) (u : Parametrisation Y) : ℤ :=
  ∑ᶠ z ∈ {z ∈ u.interior | b (u.map z) = 0}, crossingSign n b u z

end SeibergWitten.SpinorFlow
