/-
Explicit approximate solutions of the Seiberg-Witten equations, with a weaker bound.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LinePairs
import Canon.Lemmas.SeibergWitten.ZeroLine.RayEstimate

/-!
# Explicit pairs with a weaker bound

The explicit pairs near exact solutions are near the solutions on the planes in the flat
coordinates, up to a bound `ε`. The same pairs serve for each larger bound.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.LineStart.mono`
-/

open Set SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {n : ℕ} {N : StillSet he u J} {f : ℂ → ℝ}
  {ε ε' : ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  {σ₀ : ℝ → Y → ℍ[ℝ]} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ}
  {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
  {z : ℝ → ℝ → MonopoleFloer.Field Y}

/-- The same pairs for a larger bound. -/
def StillSet.LineStart.mono (X : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z)
    (hε : ε ≤ ε') : N.LineStart f ε' v μ T k m m' ν a a' σ₀ b η w x y z :=
  { X with
    eventually_isStart := X.eventually_isStart.mono fun _ h => ⟨h.1, { h.2.1 with
      exists_isNearSlices := fun j => (h.2.1.exists_isNearSlices j).imp fun _ h =>
        h.mono_set h.isFlatRegion.isOpen subset_rfl hε }, h.2.2⟩ }

end SeibergWitten.VortexEnd
