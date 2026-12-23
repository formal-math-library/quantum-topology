/-
Sections of a line bundle that moves in time, with zeros along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Sections with zeros along moving surfaces

The unit field `v t` on a closed three-manifold comes to rest at both ends. We describe the sections
of the line bundle `v t σ = σ n` whose zeros are a given surface, except in a set where nothing
moves. Near closed orbits the surface may have many sheets at the ends.

## Main definitions

* `SeibergWitten.VortexEnd.IsSheetedEnd`: ends in the tubes about closed orbits.
* `SeibergWitten.VortexEnd.IsSurfaceSection`: these sections.
-/

open Complex EmbeddedContact.Ends Filter Manifold Set SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*}

/-- In the tubes `T` the section `σ` is given for large times by the polynomials with the roots
`a i`, up to phases. The sign of the times is `ς`. -/
def IsSheetedEnd (T : ι → LinearTube e) (ν : ι → ℝ) (ς : ℝ) {m : ι → ℕ}
    (a : (i : ι) → Fin (m i) → ℂ → ℂ) (σ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ (c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ) (d : ι → ℤ) (S : ℝ), ∀ i,
    (∀ j, ∃ δ > 0, HasDecay δ (c i j)) ∧ (1 < m i → HasSheets (T i) (ν i) ς S (c i) (a i)) ∧
      ∀ s p, S < s → ‖p.2‖ < (T i).radius / 2 → σ (ς * s) (T i p) =
        orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) *
          endPolynomial (T i) (c i) s p)

/-- Off the set `V` the zeros of the section `σ` of the bundle `v t σ = σ n` are the surface `Z` and
the cores of the tubes `T` with the multiplicities `k`. Off the tubes they are uniformly transverse.
At the ends the section comes to rest. In the tubes it has the multiplicities `m` and `m'` there,
and no other zeros. Where these are greater than one, the sheets of the surface are `a i` and
`a' i`. -/
structure IsSurfaceSection [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (T : ι → LinearTube e)
    (k m m' : ι → ℕ) (ν : ι → ℝ) (V : Set Y) (Z : Set (ℝ × Y)) (a : (i : ι) → Fin (m i) → ℂ → ℂ)
    (a' : (i : ι) → Fin (m' i) → ℂ → ℂ) (σ : ℝ → Y → ℍ[ℝ]) : Prop where
  isSteady_field : IsSteady e v
  dotProduct_self (t : ℝ) (y : Y) : v t y ⬝ᵥ v t y = 1
  isSteady : IsSteady e σ
  imQ_mul (t : ℝ) (y : Y) : imQ (v t y) * σ t y = σ t y * imQ (direction he u y)
  isMovingSectionAt (p : ℝ × Y) (hp : p.2 ∉ V) : IsMovingSectionAt he u T k Z v σ p
  exists_le : ∃ c > 0, ∀ t y, (∀ i, y ∉ (T i).image ((T i).radius / 3)) → ‖σ t y‖ < c →
    ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) → c * ‖w‖ ≤ ‖normalVector e σ t y w‖
  rotation_eq (i : ι) (hi : 1 < m i ∨ 1 < m' i) (t : ℝ) :
    (T i).rotation t = ν i ∧ (T i).shear t = 0
  ne_core (p : ℝ × Y) (hp : p ∈ Z) (i : ι) (t : ℝ) (hi : k i ≠ 0) : p.2 ≠ T i (t, 0)
  isSheetedEnd_left : IsSheetedEnd T ν (-1) a σ
  isSheetedEnd_right : IsSheetedEnd T ν 1 a' σ
  exists_le_norm (i : ι) (r : ℝ) (hr : r < (T i).radius) : ∃ (c S : ℝ), 0 < c ∧
    ∀ s p, S < |s| → (T i).radius / 2 ≤ ‖p.2‖ → ‖p.2‖ ≤ r → c ≤ ‖σ s (T i p)‖

end SeibergWitten.VortexEnd
