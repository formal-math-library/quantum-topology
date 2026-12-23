import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The pullback of the tangent bundle of a normed space

For a continuous map `ι : V → F` to a real normed space, the total space of the pullback
`ι*(TF)` of the tangent bundle of `F` consists of the pairs of a point of `V` and a vector of
`F`. A map into it is continuous when its two entries are, and the vector of a point depends
continuously on the point.
-/

namespace Manifold

open Bundle
open scoped Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Type*} [TopologicalSpace V]
  (ι : V → F)

/-- A map to the total space of the pullback along `ι` of the tangent bundle of a normed space
`F` is continuous when its point of `V` and its vector of `F` are. -/
theorem continuous_pullback_tangentSpace_mk {Z : Type*} [TopologicalSpace Z] (hι : Continuous ι)
    {a : Z → V} {b : Z → F} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z =>
      (⟨a z, b z⟩ : TotalSpace F (ι *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _)))) := by
  rw [(inducing_pullbackTotalSpaceEmbedding F (TangentSpace 𝓘(ℝ, F)) ι).continuous_iff]
  exact ha.prodMk ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
    ((hι.comp ha).prodMk hb))

/-- The vector of `F` of a point of the total space of the pullback along `ι` of the tangent
bundle of a normed space `F` depends continuously on the point. -/
theorem continuous_pullback_tangentSpace_snd :
    Continuous (fun p : TotalSpace F (ι *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _)) => (p.2 : F)) :=
  continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
    (Pullback.continuous_lift (F := F) (E := (TangentSpace 𝓘(ℝ, F) : F → Type _)) ι))

end Manifold
