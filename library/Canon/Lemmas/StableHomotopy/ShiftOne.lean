import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# The spectrum of the spaces one level up

For a spectrum `X` the spectrum with `q`-th space `X_{q+1}`, a model of the suspension.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- The spectrum whose `q`-th space is `X_{q+1}`, with the structure maps of `X`. -/
def shiftOne (X : SequentialSpectrum.{u}) : SequentialSpectrum.{u} where
  space q := X.space (q + 1)
  base q := X.base (q + 1)
  structMap q := X.structMap (q + 1)
  structMap_zero q := X.structMap_zero (q + 1)
  structMap_one q := X.structMap_one (q + 1)
  structMap_base q := X.structMap_base (q + 1)

/-- The map induced on the spectra of the spaces one level up. -/
def shiftOneMap {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) : X.shiftOne ⟶ Y.shiftOne where
  app q := Hom.app f (q + 1)
  app_base q := f.app_base (q + 1)
  app_structMap q := f.app_structMap (q + 1)

end SequentialSpectrum
