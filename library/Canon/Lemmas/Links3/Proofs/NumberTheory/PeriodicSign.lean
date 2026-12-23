import Canon.Lemmas.EichlerIntegral.BrieskornSign
import Canon.QuantumModular.PeriodicSign

/-!
# The sign of a Brieskorn sphere

The official sign `QuantumModular.brieskornSign p ℓ` depends on a triple `ℓ` of labels. The periodic
function `EichlerIntegral.brieskornChi` of the proofs is the sign of the triple `(1, 1, 1)`, read as
a complex number.

## Main result

* `Published3.Links.brieskornSign_one_eq_brieskornChi`
-/

namespace Published3.Links

/-- The official sign of the triple `(1, 1, 1)` is the periodic function of the proofs. -/
theorem brieskornSign_one_eq_brieskornChi (p : Fin 3 → ℕ) (n : ℤ) :
    (QuantumModular.brieskornSign p 1 n : ℂ) =
      EichlerIntegral.brieskornChi (p 0) (p 1) (p 2) n := by
  rw [← EichlerIntegral.sum_signs_eq_brieskornChi, QuantumModular.brieskornSign, Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, Int.cast_neg]
  simp only [Pi.one_apply, one_mul]

end Published3.Links
