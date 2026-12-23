/-
The value of a stated web of the half-plane under the change of the sign of the parameter.
-/
import Canon.Lemmas.Skein.SLnCounit.Evaluation
import Canon.Lemmas.Skein.SLnCounit.SignWeb

/-!
# The value of a web under the change of the sign of the parameter

For three colours the value of a stated web of the half-plane changes by the sign of the number of
its vertices when the parameter changes sign.

## Main results

* `Skein.SLnCounit.map_webVal`: the change of the value.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe u

namespace Skein.SLnCounit

/-- **The value of a web changes by the sign of its vertices.** -/
theorem map_webVal {R : Type u} [CommRing R] {v : Rˣ} {σ : R →+* R} (hσ : σ v = -v)
    (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 3) :
    σ (webVal v W) = (-1) ^ W.vertices.ncard * webVal v W := by
  obtain ⟨N, γ, τ, D, C, η, T, hγ, hT, h⟩ := exists_resolved_eq_webVal v W
  rw [h]
  exact hγ.map_entry_resolved hσ T hT _ _ [] (List.ofFn τ)

end Skein.SLnCounit

end
