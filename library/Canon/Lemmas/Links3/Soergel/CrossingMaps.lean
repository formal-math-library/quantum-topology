import Canon.Lemmas.Links3.Soergel.TwoTermCone
import Canon.Published3.Soergel.CrossingChange

/-!
# The maps of the two Rouquier complexes of a crossing
-/

noncomputable section

open Soergel Soergel.BimoduleComplex

namespace Published3.Soergel

variable (k : Type) [CommRing k] (n : ℕ)

/-- The maps `B_i → R(1)` and `R(-1) → B_i` of the two Rouquier complexes, and their composite, the
multiplication by `x_i - x_(i+1)`. -/
def crossingMaps (i : Fin (n - 1)) : TwoTermMaps (regular k n) (soergel k n i) where
  μ := mulMap k n i
  ν := unitMap k n i
  δ := (regular k n).xl (lo n i) - (regular k n).xl (hi n i)
  hμ := ⟨fun j => LinearMap.congr_fun (mulMap_comp_xl k n i j),
    fun j => LinearMap.congr_fun (mulMap_comp_xr k n i j), fun p q m hm => by
      rw [add_zero]
      exact mulMap_mem k n i p q m hm⟩
  hν := ⟨fun j => LinearMap.congr_fun (unitMap_comp_xl k n i j),
    fun j => LinearMap.congr_fun (unitMap_comp_xr k n i j), fun p q m hm => by
      rw [add_zero]
      exact unitMap_mem k n i p q m hm⟩
  hδ (f : MvPolynomial (Fin n) k) := by
    change mulMap k n i (unitMap k n i f) =
      MvPolynomial.X (lo n i) * f - MvPolynomial.X (hi n i) * f
    rw [unitMap_apply, mulMap_mul, mulMap_tmul, unitElement, map_sub, mulMap_tmul, mulMap_tmul]
    ring
  hR := rfl
  hB := rfl

end Published3.Soergel
