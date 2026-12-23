/-
Frames that are carried by charts.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Frames carried by charts

* `SeibergWitten.HeegaardPlug.pushedFrame φ w`: the vector fields `w`, carried by `φ`.
* `SeibergWitten.HeegaardPlug.IsSmoothChart.isLocalFrameOn_pushedFrame`: a frame is carried to one.
-/

open Manifold Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {E H E' H' A B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B]
  [ChartedSpace H' B]

/-- The vector fields `w`, carried by the chart `φ`. -/
def pushedFrame (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (φ : OpenPartialHomeomorph A B) (w : ι → (x : A) → TangentSpace I x) (i : ι) (y : B) :
    TangentSpace I' y :=
  mfderiv I I' φ (φ.symm y) (w i (φ.symm y))

variable {φ : OpenPartialHomeomorph A B} {w : ι → (x : A) → TangentSpace I x} {U : Set A} {x : A}

theorem pushedFrame_apply (hx : x ∈ φ.source) (i : ι) :
    pushedFrame I I' φ w i (φ x) = mfderiv I I' φ x (w i x) := by
  have h : φ.symm (φ x) = x := φ.left_inv hx
  unfold pushedFrame
  rw [h]

/-- **A frame is carried to a frame.** -/
theorem IsSmoothChart.isLocalFrameOn_pushedFrame [IsManifold I ∞ A] [IsManifold I' ∞ B]
    (hφ : IsSmoothChart I I' φ) (hw : IsLocalFrameOn I E ∞ w U) (hU : U ⊆ φ.source) :
    IsLocalFrameOn I' E' ∞ (pushedFrame I I' φ w) (φ '' U) where
  linearIndependent {y} hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [pushedFrame_apply (hU hx)]
    exact (hw.linearIndependent hx).map' (mfderiv I I' φ x).toLinearMap
      (LinearMap.ker_eq_bot.2 (hφ.mdifferentiable.mfderiv_injective (hU hx)))
  generating {y} hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [pushedFrame_apply (hU hx)]
    let D : E →ₗ[ℝ] E' := (mfderiv I I' φ x).toLinearMap
    let v (i : ι) : E := w i x
    have h1 : Submodule.span ℝ (range v) = ⊤ := top_le_iff.1 (hw.generating hx)
    have h2 : ⊤ ≤ Submodule.span ℝ (range fun i => D (v i)) := by
      rw [range_comp' D v, ← Submodule.map_span, h1, Submodule.map_top]
      exact (LinearMap.range_eq_top.2 (hφ.mdifferentiable.mfderiv_surjective (hU hx))).ge
    exact h2
  contMDiffOn i := by
    have h1 := hφ.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      φ.open_source.uniqueMDiffOn
    have h2 := (h1.comp (hw.contMDiffOn i) hU).comp (s := φ '' U)
      (hφ.contMDiffOn_symm.mono (φ.image_source_eq_target ▸ image_mono hU)) (by
        rintro _ ⟨x, hx, rfl⟩
        rwa [mem_preimage, φ.left_inv (hU hx)])
    refine h2.congr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [pushedFrame_apply (hU hx), Function.comp_apply, Function.comp_apply, φ.left_inv (hU hx),
      tangentMapWithin, mfderivWithin_of_isOpen φ.open_source (hU hx)]

end SeibergWitten.HeegaardPlug
