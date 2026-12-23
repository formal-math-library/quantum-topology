/-
Sections of the spinor line bundle whose zeros are a current with sheets at the ends.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Mathlib.NumberTheory.Real.Irrational

/-!
# Sections with zeros along a current

We put together what the approximate solutions of the Seiberg-Witten equations near a current
depend on: a section whose zeros are the current, its limits at the two ends, and the sheets of the
current at the ends with multiplicities.

## Main definitions

* `SeibergWitten.VortexEnd.IsCurrentSection`: these sections.
-/

open Manifold SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The zeros of the section `σ` are the surface `Z` and the cores of the tubes `T` with the
multiplicities `k`. At the ends it tends to the sections `x` and `x'`, whose zeros are the cores
with the multiplicities `m` and `m'`. Where these are greater than one, the flow near the core is
the rotation `ν i`, and the sheets of the current are `a i` and `a' i`. -/
structure IsCurrentSection (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) {ι : Type*} (T : ι → LinearTube e)
    (k m m' : ι → ℕ) (ν : ι → ℝ) (Z : Set (ℝ × Y)) (a : (i : ι) → Fin (m i) → ℂ → ℂ)
    (a' : (i : ι) → Fin (m' i) → ℂ → ℂ) (x x' : Y → ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]) : Prop where
  rotation_eq (i : ι) (hi : 1 < m i ∨ 1 < m' i) :
    Irrational (ν i * (T i).period / (2 * Real.pi)) ∧
      ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0
  ne_core (p : ℝ × Y) (hp : p ∈ Z) (i : ι) (t : ℝ) (hi : k i ≠ 0) : p.2 ≠ T i (t, 0)
  isSectionAt (p : ℝ × Y) : IsSectionAt he u v T k Z σ p
  isOrbitSection : IsOrbitSection he u v T m x ∧ IsOrbitSection he u v T m' x'
  exists_end : ∃ (c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ) (c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ)
    (n n' : ι → ℤ) (S : ℝ), IsPolynomialEnd he u v T k Z (-1) c ∧
      IsPolynomialEnd he u v T k Z 1 c' ∧ HasPolynomialEnd T c n x (fun s => σ (-s)) ∧
      HasPolynomialEnd T c' n' x' σ ∧ (∀ i, 1 < m i → HasSheets (T i) (ν i) (-1) S (c i) (a i)) ∧
      ∀ i, 1 < m' i → HasSheets (T i) (ν i) 1 S (c' i) (a' i)

end SeibergWitten.VortexEnd
