/-
The homotopy sums of the proofs on p-DG modules.
-/
import Canon.Lemmas.PDG.Derived.Split
import Canon.Published3.PDG.HomotopySum

/-!
# Homotopy sums

The proofs on p-DG modules write the map given by a homotopy `h` as `∑ i < p, ∂ⁱ h ∂^(p-1-i)`, for
any function `h`.  For a linear `h` it is the official map.

## Main results

* `Published3.Links.PDG.HomotopySum.homotopySum_eq`
-/

namespace Published3.Links.PDG.HomotopySum

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : _root_.PDG.Alg k p δ}
  {M N : _root_.PDG.Mod A}

/-- The maps given by a linear homotopy agree. -/
theorem homotopySum_eq (h : M.carrier →ₗ[k] N.carrier) (m : M.carrier) :
    _root_.PDG.Mod.homotopySum h m = Published3.PDG.homotopySum M N h m := by
  rw [_root_.PDG.Mod.homotopySum, Published3.PDG.homotopySum, LinearMap.sum_apply,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
  rfl

end Published3.Links.PDG.HomotopySum
