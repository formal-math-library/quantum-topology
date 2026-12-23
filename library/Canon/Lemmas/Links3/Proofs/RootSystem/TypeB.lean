import Canon.Lemmas.Links3.Proofs.QuantumGroup.SineWeylProduct
import Canon.Lemmas.Links3.Proofs.RootSystem.PositiveRootsB
import Canon.Lemmas.Metaplectic.SineProducts
import Canon.Lemmas.RootSystem.TypeB.Coordinates
import Canon.Published3.RootSystem.TypeB

/-!
# Type `B` in orthogonal coordinates

The proofs about quantum groups of type `B_n` read the elements of the root lattice and the weights
in orthogonal coordinates.  These are the official orthonormal coordinates, and twice these for the
weights.  The product of sines runs through the official positive roots.

## Main results

In the namespace `Published3.Links.TypeB`:

* `epsCoord_eq`, `epsRoot_eq`: the root lattice.
* `weightCoord_eq`: the weights.
* `typeBSineProduct_eq`, `typeBSineProduct_weightCoord`: the product of sines.
-/

open QuantumGroup.CartanDatum.FiniteTypes

namespace Published3.Links.TypeB

variable {n : ℕ}

/-- **The root lattice.** The coordinates of an element of the root lattice are the official
ones. -/
theorem epsCoord_eq (β : Fin n → ℤ) : epsCoord β = Published3.TypeB.rootLatticeEquiv n β := by
  refine funext fun a => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 1
  have := i.2
  have := a.2
  simp only [coordB, stdVec, ClassicalSeries.simpleRoot]
  split_ifs <;> first | rfl | omega

/-- The element of the root lattice with given coordinates is the official one. -/
theorem epsRoot_eq (v : Fin n → ℤ) : epsRoot v = (Published3.TypeB.rootLatticeEquiv n).symm v := by
  rw [← AddEquiv.symm_apply_apply (Published3.TypeB.rootLatticeEquiv n) (epsRoot v), ← epsCoord_eq,
    epsCoord_epsRoot]

/-- **The weights.** The proofs use twice the official coordinates of a weight. -/
theorem weightCoord_eq (x : Fin n → ℤ) (a : Fin n) :
    (weightCoord x a : ℚ) = 2 * Published3.TypeB.weightCoordinates n x a := by
  change _ = 2 * ∑ i, (x i : ℚ) * Published3.TypeB.fundamentalWeight n i a
  rw [weightCoord, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d_typeB, Published3.TypeB.fundamentalWeight]
  by_cases hi : i.val + 1 = n
  · rw [if_pos (Fin.le_def.2 (by omega)), if_pos hi, if_pos hi]
    push_cast
    ring
  · rw [if_neg hi, if_neg hi]
    split_ifs <;> push_cast <;> ring

/-- **The product of sines** runs through the official positive roots. -/
theorem typeBSineProduct_eq (m : ℕ) (L : Fin n → ℤ) :
    Metaplectic.typeBSineProduct m L = ∏ᶠ β ∈ positiveRootsB n,
      Real.sin (Real.pi * inner ℝ β (PositiveRootsB.toSpace L) / (2 * m)) := by
  have h (i : Fin n) : inner ℝ (EuclideanSpace.single i 1) (PositiveRootsB.toSpace L) = L i := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  rw [← finprod_mem_eq_of_bijOn _ (PositiveRootsB.bijOn_posRootVec n) fun _ _ => rfl,
    finprod_mem_coe_finset, posRootIndex, Finset.prod_disjSum, Finset.prod_product,
    Finset.prod_sigma, mul_comm, Metaplectic.typeBSineProduct]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    rw [Fintype.prod_bool, PositiveRootsB.toSpace_long, PositiveRootsB.toSpace_long, mul_comm]
    simp [Metaplectic.halfSin, h, inner_add_left, inner_sub_left]
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [PositiveRootsB.toSpace_short, h, Metaplectic.halfSin]

/-- At the coordinates of a weight it is the official product of sines of the Cartan datum. -/
theorem typeBSineProduct_weightCoord (m : ℕ) (y : Fin n → ℤ) :
    Metaplectic.typeBSineProduct m (weightCoord y) =
      Published3.QuantumGroup.sineWeylProduct (typeB n) ((2 * m : ℕ) : ℝ) y := by
  refine Eq.trans ?_ ((sinWeylProduct_typeB (2 * m) y).symm.trans
    (SineWeylProduct.sinWeylProduct_eq _ _ y))
  rw [Nat.cast_mul, Nat.cast_ofNat]
  rfl

end Published3.Links.TypeB
