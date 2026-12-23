import Canon.Bridge.Proofs.WRT.StarSurgery.Brieskorn
import Canon.Lemmas.Links3.Proofs.NumberTheory.PeriodicSign
import Canon.Lemmas.Links3.QuantumModular.BrieskornEichler

/-!
# The radial values of the Eichler integral of a Brieskorn sphere

The surgery formula for a Brieskorn sphere gives the value at `1/r` of its Eichler integral as a
Gauss sum over a full period.  This is the official value at `1/r` for the triple `(1, 1, 1)`.

## Main result

* `Published3.Links.brieskornEichlerValue_one_eq_brieskornRadialSum`
-/

namespace Published3.Links

/-- The official value at `1/r` of the Eichler integral of the triple `(1, 1, 1)` is the radial sum
of the surgery formula. -/
theorem brieskornEichlerValue_one_eq_brieskornRadialSum {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) {r : ℕ}
    (hr : 0 < r) :
    brieskornEichlerValue p 1 r = WRT.brieskornRadialSum (p 0) (p 1) (p 2) r := by
  rw [brieskornEichlerValue_eq 1 hp hr, WRT.brieskornRadialSum]
  congr 2
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [phase, brieskornSign_one_eq_brieskornChi, mul_div_assoc]
  push_cast
  rfl

end Published3.Links
