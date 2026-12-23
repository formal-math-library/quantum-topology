/-
The weight of a frame that depends on a parameter.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume

/-!
# The weight of a family of frames

Let frames with positive determinant in a fixed frame depend smoothly on a parameter in a normed
space. Then their weight is a smooth function of the parameter and the point.

## Main result

* `SeibergWitten.contMDiff_frameRatio_family`
-/

open Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e' : V → Fin 3 → (x : M) → TangentSpace I x}

/-- **The weight of a frame** of positive determinant is a smooth function of the parameter and the
point. -/
theorem contMDiff_frameRatio_family (he : IsLocalFrameOn I E ∞ e univ)
    (hdet : ∀ t x, 0 < (frameMatrix he (e' t) x).det)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ) ∞
      fun p : V × M => frameMatrix he (e' p.1) p.2 i j) :
    ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ) ∞ fun p : V × M => frameRatio he (e' p.1) p.2 := by
  have hd : ContDiff ℝ ∞ fun A : Fin 3 → Fin 3 → ℝ => Matrix.det (Matrix.of A) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    fun_prop
  have h : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ) ∞
      fun p : V × M => (Matrix.of fun i j => frameMatrix he (e' p.1) p.2 i j).det :=
    hd.comp_contMDiff (f := fun p : V × M => fun i j => frameMatrix he (e' p.1) p.2 i j)
      (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hA i j)
  refine (h.inv₀ fun p => (hdet p.1 p.2).ne').congr fun p => ?_
  show |(frameMatrix he (e' p.1) p.2).det|⁻¹ = _
  rw [abs_of_pos (hdet p.1 p.2)]
  rfl

end SeibergWitten
