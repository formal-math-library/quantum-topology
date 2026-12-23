import Canon.Lemmas.EichlerIntegral.EtaFourier
import Canon.QuantumModular.PeriodicSign

/-!
# The character of the eta function as a periodic sign

The character modulo `12` of the eta function is the periodic sign of the label `(1, 1)` of the
minimal model `M(2, 3)`.

## Main result

* `Published3.Links.EtaSign.etaSign_intCast`: the two functions agree.
-/

open EichlerIntegral QuantumModular

namespace Published3.Links.EtaSign

/-- The sign of a label of a minimal model depends only on the class modulo the period. -/
theorem minimalModelSign_congr {s t a b : ℕ} {m n : ℤ} (h : m ≡ n [ZMOD 2 * s * t]) :
    minimalModelSign s t a b m = minimalModelSign s t a b n :=
  Finset.sum_congr rfl fun _ _ => if_congr ⟨h.symm.trans, h.trans⟩ rfl rfl

/-- **The character of the eta function** is the sign of the minimal model `M(2, 3)`. -/
theorem etaSign_intCast (n : ℤ) : etaSign (n : ZMod 12) = minimalModelSign 2 3 1 1 n := by
  have key : ∀ r : ZMod 12, sign12 r.val = minimalModelSign 2 3 1 1 r.val := by decide +kernel
  rw [etaSign, key, ZMod.val_intCast]
  exact congrArg _ (minimalModelSign_congr (Int.mod_modEq n 12))

end Published3.Links.EtaSign
