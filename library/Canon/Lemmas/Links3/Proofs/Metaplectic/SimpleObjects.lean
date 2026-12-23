import Canon.Lemmas.Links3.Proofs.RootSystem.TypeB
import Canon.Lemmas.Metaplectic.RankOne
import Canon.Lemmas.Metaplectic.TypeB
import Canon.Published3.Metaplectic.SimpleObjects

/-!
# The simple objects of `SO(N)₂`

The proof that `SO(N)₂` has property F works with a parity and a dimension of the labels of its
simple objects, which are the official ones, and with their highest weights, given by coefficients
on the fundamental weights.  In orthonormal coordinates these are the official weights.

## Main results

In the namespace `Published3.Links.SimpleObjects`:

* `isSpinorial_iff`, `labelDim_eq`: the parity and the dimension.
* `weightCoordinates_typeBWeight`, `weightCoordinates_rankOneWeight`: the weights for `N ≥ 5` and
  for `N = 3`.
-/

namespace Published3.Links.SimpleObjects

open Metaplectic

/-- The odd labels of the proof are the spinor objects. -/
theorem isSpinorial_iff {N : ℕ} {hN : Odd N} (x : Label N hN) :
    IsSpinorial x ↔ IsSpinorObject x := by
  cases x <;> simp [IsSpinorObject]

/-- The dimensions of the labels are the official ones. -/
theorem labelDim_eq {N : ℕ} {hN : Odd N} : labelDim (hN := hN) = metaplecticDimension := by
  funext x
  cases x <;> rfl

/-- **The weights of type `B`.**  For `N = 2 n + 5` the proof gives the highest weight of a simple
object by its coefficients on the fundamental weights of type `B`.  Its orthonormal coordinates are
those of the official weight. -/
theorem weightCoordinates_typeBWeight {n : ℕ} {hN : Odd (2 * n + 5)} (x : Label (2 * n + 5) hN)
    (l : Fin (n + 2)) : TypeB.weightCoordinates (n + 2) (typeBWeight x) l =
      metaplecticWeight x (Fin.cast (by omega) l) := by
  have h := Links.TypeB.weightCoord_eq (typeBWeight x) l
  rw [weightCoord_typeBWeight] at h
  refine mul_left_cancel₀ two_ne_zero (h.symm.trans ?_)
  cases x with
  | one => simp [metaplecticWeight]
  | _ =>
    simp only [metaplecticWeight, Fin.val_cast]
    split_ifs <;> push_cast <;> ring

/-- **The weights of `SO(3)₂`.**  For `N = 3` the proof gives the highest weight of a simple object
by its coefficient on the fundamental weight of `sl₂`, which is that of type `B₁`.  Its coordinate
is that of the official weight. -/
theorem weightCoordinates_rankOneWeight {hN : Odd 3} (x : Label 3 hN) :
    TypeB.weightCoordinates 1 (rankOneWeight x) = metaplecticWeight x := by
  funext l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  change ∑ i, (rankOneWeight x i : ℚ) * TypeB.fundamentalWeight 1 i 0 = _
  cases x with
  | one => simp [rankOneWeight, metaplecticWeight]
  | Z => norm_num [rankOneWeight, metaplecticWeight, TypeB.fundamentalWeight]
  | Y i hi =>
    have h0 : i ≠ 0 := Nat.one_le_iff_ne_zero.1 hi.1
    simp [rankOneWeight, metaplecticWeight, TypeB.fundamentalWeight, h0]
  | X a =>
    simp only [rankOneWeight, metaplecticWeight, TypeB.fundamentalWeight, Finset.univ_unique,
      Finset.sum_singleton]
    norm_num
    ring

end Published3.Links.SimpleObjects
