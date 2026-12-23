/-
Moving fields of directions whose imaginary spinors have ends come to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentZeros

/-!
# Unit fields that come to rest

The unit field of a moving curve has bounded derivatives. If, read as a field of imaginary spinors,
it has an end for early times and one for late times, then it comes to rest, with these limits.

## Main results

* `SeibergWitten.VortexSurface.isSteady_of_hasEnd`: moving fields with two ends.
* `SeibergWitten.VortexSurface.IsCurveSetting.isSteady`: the unit field of a curve.
-/

open Filter Manifold Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {v : ℝ → Y → Fin 3 → ℝ} {x x' : Y → Fin 3 → ℝ}

/-- **Fields with two ends come to rest**, and they tend to their ends. -/
theorem isSteady_of_hasEnd (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hv : HasBoundedDerivs e fun t y => imQ (v t y))
    (hx : HasEnd e (fun y => imQ (x y)) fun t y => imQ (v (-t) y))
    (hx' : HasEnd e (fun y => imQ (x' y)) fun t y => imQ (v t y)) :
    IsSteady e v ∧ (∀ y, Tendsto (fun t => v t y) atBot (𝓝 (x y))) ∧
      ∀ y, Tendsto (fun t => v t y) atTop (𝓝 (x' y)) := by
  let L : ℍ[ℝ] →L[ℝ] Fin 3 → ℝ := .pi fun k => innerSL ℝ (imQ (Pi.single k 1))
  have hL (w : Fin 3 → ℝ) : L (imQ w) = w := by
    funext k
    change ⟪imQ (Pi.single k 1), imQ w⟫ = w k
    fin_cases k <;> simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine ⟨by simpa only [hL] using (hv.isSteady he hx hx').clm he L, fun y => ?_, fun y => ?_⟩
  · have h1 := (L.continuous.tendsto _).comp (hx.tendstoUniformly.tendsto_at y)
    simp only [Function.comp_def, hL] at h1
    simpa only [Function.comp_def, neg_neg] using h1.comp tendsto_neg_atBot_atTop
  · have h1 := (L.continuous.tendsto _).comp (hx'.tendstoUniformly.tendsto_at y)
    simpa only [Function.comp_def, hL] using h1

/-- **The unit field of a curve** with two ends comes to rest, and it tends to its ends. -/
theorem IsCurveSetting.isSteady {u : (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hx : HasEnd e (fun y => imQ (x y)) fun t y => imQ (v (-t) y))
    (hx' : HasEnd e (fun y => imQ (x' y)) fun t y => imQ (v t y)) :
    IsSteady e v ∧ (∀ y, Tendsto (fun t => v t y) atBot (𝓝 (x y))) ∧
      ∀ y, Tendsto (fun t => v t y) atTop (𝓝 (x' y)) :=
  isSteady_of_hasEnd he
    (.comp he ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩ imQCLM.contDiff) hx hx'

end SeibergWitten.VortexSurface
