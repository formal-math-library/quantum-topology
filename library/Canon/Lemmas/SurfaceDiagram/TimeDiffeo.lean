/-
The diffeomorphisms of the levels of a cylinder.
-/
import Canon.Lemmas.SurfaceDiagram.Basic

/-!
# The diffeomorphisms of the levels of a cylinder
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-! ### The time-`t` map of an isotopy -/

/-- The time-`t` map of a diffeomorphism of `ℝ × F` that preserves the first coordinate, as a
diffeomorphism of `F`. -/
noncomputable def timeDiffeo (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F where
  toEquiv := (timeMap Φ.toHomeomorph hΦ t).toEquiv
  contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  contMDiff_invFun :=
    contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))

end SurfaceDiagram

end Skein
