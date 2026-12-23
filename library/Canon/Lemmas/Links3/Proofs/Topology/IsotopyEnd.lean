import Canon.Lemmas.Links3.Proofs.Topology.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SpaceDiffeo

/-!
# The end of an ambient isotopy of `ℝ³`

The diffeomorphism of space at the end of an ambient isotopy is the stage of the official isotopy at
time `1`.

## Main results

* `Published3.Links.AmbientIsotopy.toPartialHomeo_ofIsotopy`: the end is the stage at time `1`.
* `Published3.Links.AmbientIsotopy.exists_ofIsotopy_eq_iff`: the diffeomorphisms that are ends of
  isotopies.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published3.Links.AmbientIsotopy

/-- **The end of an isotopy.** The end of an ambient isotopy of `ℝ³`, as a diffeomorphism defined on
all of space, is the stage of the official isotopy at time `1`. -/
theorem toPartialHomeo_ofIsotopy (ψ : Canon.AmbientIsotopy) :
    (Canon.SpaceDiffeo.ofIsotopy ψ).toPartialHomeo =
      ((official ψ).stage 1).toHomeomorph.toOpenPartialHomeomorph :=
  rfl

/-- An orientation-preserving diffeomorphism between open sets of `ℝ³` is the end of an ambient
isotopy exactly when it is the stage at time `1` of an official isotopy. -/
theorem exists_ofIsotopy_eq_iff (φ : Canon.SpaceDiffeo) :
    (∃ ψ, Canon.SpaceDiffeo.ofIsotopy ψ = φ) ↔
      ∃ ψ : Published2.AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        (ψ.stage 1).toHomeomorph.toOpenPartialHomeomorph = φ.toPartialHomeo := by
  obtain ⟨e, h₁, h₂, h₃⟩ := φ
  refine official.exists_congr fun ψ => ?_
  rw [← toPartialHomeo_ofIsotopy, Canon.SpaceDiffeo.mk.injEq]

end Published3.Links.AmbientIsotopy
