import Canon.RingTheory.Henselian.Strict
import Canon.RingTheory.Henselian.Strict.Sanity

namespace NT.Witnesses.RingTheory.Henselian.Strict

/-- `ℂ⟦X⟧` is a strictly Henselian local ring that is not a field. -/
theorem complexPowerSeries_strictlyHenselian_not_isField :
    StrictlyHenselianLocalRing (PowerSeries ℂ) ∧ ¬ IsField (PowerSeries ℂ) :=
  ⟨complexPowerSeries_strictlyHenselian, complexPowerSeries_not_isField⟩

end NT.Witnesses.RingTheory.Henselian.Strict
