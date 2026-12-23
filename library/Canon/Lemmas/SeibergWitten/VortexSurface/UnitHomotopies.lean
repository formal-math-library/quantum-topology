/-
Maps to the unit quaternions that are homotopic to a constant map.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath

/-!
# Maps to the unit quaternions that are homotopic to a constant map

They are smooth, and form a group.

## Main results

* `SeibergWitten.VortexSurface.IsUnitHomotopic.contMDiff`, `.norm_eq`
* `SeibergWitten.VortexSurface.IsUnitHomotopic.mul`, `.star`
-/

open Manifold
open scoped ContDiff Quaternion

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {g k : Y → ℍ[ℝ]}

theorem IsUnitHomotopic.contMDiff (hk : IsUnitHomotopic k) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k := by
  obtain ⟨K, hK, -, -, h⟩ := hk
  exact (hK.comp (contMDiff_const.prodMk contMDiff_id)).congr fun y => (h y).symm

theorem IsUnitHomotopic.norm_eq (hk : IsUnitHomotopic k) (y : Y) : ‖k y‖ = 1 := by
  obtain ⟨K, -, h1, -, h⟩ := hk
  rw [← h, h1]

theorem IsUnitHomotopic.mul (hk : IsUnitHomotopic k) (hg : IsUnitHomotopic g) :
    IsUnitHomotopic fun y => k y * g y := by
  obtain ⟨K, hK, hK1, hK0, hK'⟩ := hk
  obtain ⟨G, hG, hG1, hG0, hG'⟩ := hg
  exact ⟨fun p => K p * G p, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hK hG,
    fun p => by rw [norm_mul, hK1, hG1, one_mul], fun y => by simp [hK0, hG0],
    fun y => by simp [hK', hG']⟩

theorem IsUnitHomotopic.star (hk : IsUnitHomotopic k) : IsUnitHomotopic fun y => star (k y) := by
  obtain ⟨K, hK, hK1, hK0, hK'⟩ := hk
  exact ⟨fun p => Star.star (K p), contMDiff_star_quaternion hK,
    fun p => (norm_star _).trans (hK1 p), fun y => by simp [hK0], fun y => by simp [hK']⟩

end SeibergWitten.VortexSurface
