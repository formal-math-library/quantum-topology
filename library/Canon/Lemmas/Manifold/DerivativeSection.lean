/-
Derivatives of sections along vector fields are smooth.
-/
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Derivatives of sections along vector fields are smooth
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of a smooth function along a smooth field is smooth. -/
theorem contMDiffAt_mfderiv_section {f : M → G} {V : Π y : M, TangentSpace I y} {x : M}
    {O : Set M} (hO : IsOpen O) (hx : x ∈ O) (hf : ContMDiffOn I 𝓘(ℝ, G) ∞ f O)
    (hV : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => (mfderiv I 𝓘(ℝ, G) f y (V y) : G)) x := by
  have hT := hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hO.uniqueMDiffOn
  have h1 : ContMDiffAt I 𝓘(ℝ, G).tangent ∞
      (fun y => tangentMapWithin I 𝓘(ℝ, G) f O (⟨y, V y⟩ : TangentBundle I M)) x :=
    (hT.contMDiffAt ((hO.preimage (FiberBundle.continuous_proj E _)).mem_nhds hx)).comp x hV
  refine ((contMDiff_snd_tangentBundle_modelSpace G 𝓘(ℝ, G)).contMDiffAt.comp x
    h1).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hx] with y hy
  change mfderiv I 𝓘(ℝ, G) f y (V y) = mfderivWithin I 𝓘(ℝ, G) f O y (V y)
  rw [mfderivWithin_of_isOpen hO hy]

end Manifold
