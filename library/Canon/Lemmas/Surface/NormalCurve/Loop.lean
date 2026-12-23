/-
The curves of a curve system as parametrised simple closed curves.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Lemmas.Surface.NormalCurve

/-!
# The curves of a curve system are simple closed curves

Each curve of a curve system of a surface (`Surface.IsCurveSystem`) is a parametrised smooth
simple closed curve in the interior of the surface (`Skein.KCF.IsLoop`): the vocabulary in which
annuli round curves and crossings of two curves are built.

## Main results

* `Surface.IsCurveSystem.isLoop`: a curve of a curve system is a parametrised simple closed
  curve.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Each curve of a curve system is a parametrised smooth simple closed curve in the interior of
the surface. -/
theorem IsCurveSystem.isLoop {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (i : Fin n) :
    Skein.KCF.IsLoop (𝓡∂ 2) (γ i) :=
  ⟨hγ.contMDiff i, hγ.periodic i, hγ.mfderiv_ne_zero i, fun t t' h => (hγ.eq_imp i i t t' h).2,
    hγ.isInteriorPoint i⟩

end Surface
