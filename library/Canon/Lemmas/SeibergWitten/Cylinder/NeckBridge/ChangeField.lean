/-
Fields with one direction over a region flat up to rotation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecayAlgebra
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.RotatedFlat

/-!
# Change of the field over a region flat up to rotation

The equations at a point and the reading in the turned frame depend on the field only through
its direction near the point, so a monopole of a field is on a region where this has the direction
of another field a monopole of that one.  The reading keeps the square of a configuration.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.mono`: open subsets of a region.
* `SeibergWitten.Cylinder.seibergWittenAt_congr_direction`: the equations.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.pairing_flatReading`: the square.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u u' : (x : M) → TangentSpace I x} {U V : Set M}

/-- Open subsets of a region flat up to rotation are such regions. -/
theorem IsRotatedFlatRegion.mono (h : IsRotatedFlatRegion he u U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsRotatedFlatRegion he u V where
  isOpen := hV
  contMDiffOn_direction := h.contMDiffOn_direction.mono hVU
  direction_two x hx := h.direction_two x (hVU hx)
  sum_direction_sq x hx := h.sum_direction_sq x (hVU hx)
  frameDeriv_direction x hx := h.frameDeriv_direction x (hVU hx)
  mlieBracket_flatField x hx := h.mlieBracket_flatField x (hVU hx)

/-- The reading keeps the square of a configuration. -/
theorem IsRotatedFlatRegion.pairing_flatReading (h : IsRotatedFlatRegion he u U)
    (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) {x : M} (hx : x ∈ U) :
    pairing (flatReading he u w x) (flatReading he u w x) = pairing (w x) (w x) := by
  have h1 := h.sum_direction_sq x hx
  rw [Fin.sum_univ_three, h.direction_two x hx] at h1
  simp [flatReading, pairing, rotQ, axisTurn, imVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  linear_combination ((w x).1.imI ^ 2 + (w x).1.imJ ^ 2 + (w x).2 0 ^ 2 + (w x).2 1 ^ 2) * h1

/-- The reading depends on the field only through its direction. -/
theorem flatReading_congr {x : M} (h : direction he u x = direction he u' x)
    (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) : flatReading he u w x = flatReading he u' w x := by
  simp only [flatReading, h]

/-- The equations at a point depend on the field only through its direction near the point. -/
theorem seibergWittenAt_congr_direction [FiniteDimensional ℝ E] {x : M}
    (h : direction he u =ᶠ[𝓝 x] direction he u')
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u η x J = seibergWittenAt he u' η x J := by
  have hq : (fun y => imQ (direction he u y)) =ᶠ[𝓝 x] fun y => imQ (direction he u' y) :=
    h.fun_comp imQ
  simp only [seibergWittenAt, dirac, spinorDeriv, curvature, frameDeriv, hq.mfderiv_eq,
    h.mfderiv_eq, h.eq_of_nhds]
  rfl

end SeibergWitten.Cylinder
