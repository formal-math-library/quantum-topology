import Canon.Tangle.Longitude
import Canon.Lemmas.Tangle.LongitudeWinding
import Canon.GroupTheory.FreeGroup.MilnorMap
import Canon.Lemmas.GroupTheory.LieClass
import Canon.Lemmas.GroupTheory.ExponentSum

/-!
# The Milnor map of degree one of the full twists

In degree one the class of an element of a free group in the free Lie algebra is the combination
of the generators with its exponent sums (`FreeGroup.lieClass_one_eq_sum`), so the Milnor map of
degree one of a family of words only sees exponent sums (`FreeGroup.milnorMap_one_eq_sum`). For
words that represent the longitudes of the two strings of `TangleB.twoHelix` with `m` full turns
these are known: zero for the own letter, the framing, and `-m` for the other letter, the linking
number. So the Milnor map of degree one of these string links is `-m` times the symmetric tensor
`a_0 ⊗ a_1 + a_1 ⊗ a_0` (`TangleB.milnorMap_one_twoHelix`).
-/

open TensorProduct

namespace FreeGroup

variable {K : Type*} [Field K] [CharZero K] {X : Type*} [Fintype X] [DecidableEq X]

omit [CharZero K] in
/-- In degree one every element of a free group leads with the combination of the generators
of the free Lie algebra whose coefficients are its exponent sums. -/
theorem leadsIn_one_sum (g : FreeGroup X) :
    LeadsIn K X 1 g (∑ i, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) g) •
      FreeLieAlgebra.of K i) := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    have h : (∑ i : X, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0)
        (1 : FreeGroup X)) • FreeLieAlgebra.of K i) = 0 := by
      simp
    rw [h]
    exact leadsIn_one 1
  | of x =>
    have h : (∑ i : X, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0)
        (of x)) • FreeLieAlgebra.of K i) = FreeLieAlgebra.of K x := by
      have h1 : ∀ i : X, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0)
          (of x)) = if x = i then 1 else 0 := fun i => by
        simp
      simp only [h1, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq]
      simp
    rw [h]
    exact leadsIn_of x
  | inv_of x ih =>
    have h : (∑ i : X, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0)
        (of x)⁻¹) • FreeLieAlgebra.of K i) =
        -∑ i : X, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0)
          (of x)) • FreeLieAlgebra.of K i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_inv, FreeGroup.sum.map_inv, neg_smul]
    rw [h]
    exact ih.inv Nat.one_pos
  | mul g h hg hh =>
    have h' : (∑ i : X, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0)
        (g * h)) • FreeLieAlgebra.of K i) =
        (∑ i : X, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) g) •
          FreeLieAlgebra.of K i) +
        ∑ i : X, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) h) •
          FreeLieAlgebra.of K i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_mul, FreeGroup.sum.map_mul, add_smul]
    rw [h']
    exact hg.mul Nat.one_pos hh

/-- The class of degree one of an element of a free group is the combination of the generators
of the free Lie algebra whose coefficients are its exponent sums. -/
theorem lieClass_one_eq_sum (g : FreeGroup X) :
    lieClass K 1 g = ∑ i, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) g) •
      FreeLieAlgebra.of K i :=
  (leadsIn_one_sum g).lieClass_eq

/-- The Milnor map of degree one of a family of words is the combination of the tensors
`a_j ⊗ a_i` whose coefficients are the exponent sums of `x_i` in the `j`-th word. -/
theorem milnorMap_one_eq_sum (w : X → FreeGroup X) :
    milnorMap K 1 w = ∑ j, ∑ i,
      FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) (w j)) •
        (Finsupp.single j (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K i) := by
  rw [milnorMap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lieClass_one_eq_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_smul]

end FreeGroup

namespace TangleB

open Real

/-- The Milnor map of degree one of the full twist of two strings with `m` turns: for every
family of words that represent the longitudes of the two strings modulo the second term of the
lower central series, it is `-m` times the symmetric tensor `a_0 ⊗ a_1 + a_1 ⊗ a_0`. -/
theorem milnorMap_one_twoHelix {K : Type*} [Field K] [CharZero K] {h : ℝ} {hh : 0 < h} {a : ℝ}
    {ha : Real.sin a = 0} {m : ℤ} (ham : a = m * (2 * π)) {p : Fin 2 → ℝ}
    (hL : (twoHelix h hh a ha).IsStringLink p) {w : Fin 2 → FreeGroup (Fin 2)}
    (hw : ∀ j, hL.IsZeroFramedLongitudeWord 1 j (w j)) :
    FreeGroup.milnorMap K 1 w =
      -(m : K) • (Finsupp.single (0 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (1 : Fin 2) +
        Finsupp.single (1 : Fin 2) (1 : K) ⊗ₜ[K] FreeLieAlgebra.of K (0 : Fin 2)) := by
  have hown : ∀ j : Fin 2,
      FreeGroup.sum (FreeGroup.map (fun l => if l = j then (1 : ℤ) else 0) (w j)) = 0 := fun j => by
    have h1 := (hw j).1
    rwa [FreeGroup.lift_ofAdd_eq] at h1
  have hother : ∀ i j : Fin 2, i ≠ j →
      FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) (w j)) = -m :=
    fun i j hij => by
      have h1 := twoHelix_lift_of_isZeroFramedLongitudeWord ham hL hij le_rfl (hw j)
      rw [FreeGroup.lift_ofAdd_eq] at h1
      exact Multiplicative.ofAdd.injective h1
  rw [FreeGroup.milnorMap_one_eq_sum]
  simp only [Fin.sum_univ_two]
  rw [hown 0, hown 1, hother 1 0 (by decide), hother 0 1 (by decide)]
  simp only [zero_smul, zero_add, add_zero, smul_add]
  rw [← Int.cast_smul_eq_zsmul K (-m), ← Int.cast_smul_eq_zsmul K (-m)]
  push_cast
  rfl

end TangleB
