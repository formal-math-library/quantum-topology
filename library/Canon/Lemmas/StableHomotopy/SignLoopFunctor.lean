import Canon.AlgebraicTopology.StableHomotopy.SignTwist

/-!
# Maps out of `S^σ` as a functor

The maps of the spectra of maps out of `S^σ` induced by equivariant maps, and the functor taking a
spectrum with the trivial action of `ℤ/2` to its spectrum of maps out of `S^σ`.
-/

open CategoryTheory

noncomputable section

namespace GSpectrum

/-- The map of spectra of maps out of `S^σ` induced by an equivariant map of `ℤ/2`-spectra. -/
def signLoopMap {Z Z' : GSpectrum.{0} ℤˣ} (j : Z ⟶ Z') : Z.signLoop ⟶ Z'.signLoop :=
  Hom.mk (X := Z.signLoop) (Y := Z'.signLoop) (SequentialSpectrum.loopMap j.hom)
    fun n g (p : Path (Z.base n) (Z.base n)) =>
      Path.ext (funext fun t => j.hom_act n g (p (signReflection g t)))

/-- The functor `X ↦ Ω^σ X` from spectra, with the trivial action of `ℤ/2`, to `ℤ/2`-spectra. -/
def signLoopFunctor : SequentialSpectrum.{0} ⥤ GSpectrum.{0} ℤˣ where
  obj X := ((trivial ℤˣ).obj X).signLoop
  map f := signLoopMap ((trivial ℤˣ).map f)
  map_id _ := rfl
  map_comp _ _ := rfl

end GSpectrum
