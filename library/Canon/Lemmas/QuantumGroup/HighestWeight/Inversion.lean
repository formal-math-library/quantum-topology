/-
Inversion of the matrix of multiplicities of the simple modules on a linkage class.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Convolution
import Canon.Lemmas.RootSystem.FiniteType
import Canon.RootSystem.Highest
import Mathlib.Data.Set.Card

/-!
# Inversion of the multiplicity matrix on a linkage class

Let `C` be a Cartan datum of finite type, with weight lattice `I → ℤ`. For a weight `y` write
`C.linkedBelow y` for the set of the weights `y - ν` with `ν` a nonnegative element of the root
lattice whose defect against `y + ρ` is zero; these are the weights below `y` at which the
Casimir element takes the same value as at `y`.

Think of `Lc y z` as the multiplicity of the weight `z` in the simple module of highest weight
`y`, and of `Pb (z - y)` as the multiplicity of `z` in the Verma module of highest weight `y`.
The character of a Verma module is a finite combination of characters of simple modules with
highest weights in `C.linkedBelow y`, the one of highest weight `y` occurring once. The theorem
`QuantumGroup.CartanDatum.exists_conv_eq_of_linked` inverts this unitriangular system: every
`Lc x` is the convolution of `Pb` with an element of the group ring of the weight lattice which
is supported on `C.linkedBelow x` and has coefficient one at `x`.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.finite_linkedBelow`: the set `C.linkedBelow y` is
  finite.
* `QuantumGroup.CartanDatum.linkedBelow_subset`: if `y'` lies in `C.linkedBelow y`, then
  `C.linkedBelow y'` is contained in `C.linkedBelow y`.
* `QuantumGroup.CartanDatum.exists_conv_eq_of_linked`: the inversion.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The weights below `y` that are linked to it: the weights `y - ν` with `ν` a nonnegative
element of the root lattice whose defect against `y + ρ` is zero. -/
def linkedBelow (y : I → ℤ) : Set (I → ℤ) :=
  {z | ∃ ν : I → ℤ, 0 ≤ ν ∧ z = y - C.toWeight ν ∧ C.defect (y + C.rho) ν = 0}

variable {C}

variable (C) in
/-- Every weight is linked to itself. -/
theorem self_mem_linkedBelow (y : I → ℤ) : y ∈ C.linkedBelow y :=
  ⟨0, le_rfl, by rw [toWeight_zero, sub_zero], C.defect_zero _⟩

/-- Being linked from below is transitive. -/
theorem linkedBelow_subset {y y' : I → ℤ} (h : y' ∈ C.linkedBelow y) :
    C.linkedBelow y' ⊆ C.linkedBelow y := by
  obtain ⟨ν, hν, rfl, hd⟩ := h
  rintro z ⟨ν', hν', rfl, hd'⟩
  refine ⟨ν + ν', add_nonneg hν hν', by rw [toWeight_add, sub_sub], ?_⟩
  rw [defect_add, hd, zero_add, ← hd']
  congr 1
  abel

/-- For a datum of finite type, only finitely many weights are linked to a given one from
below. -/
theorem IsFiniteType.finite_linkedBelow (hC : C.IsFiniteType) (y : I → ℤ) :
    (C.linkedBelow y).Finite := by
  refine ((hC.finite_setOf_defect_eq (y + C.rho) 0).image fun ν => y - C.toWeight ν).subset ?_
  rintro z ⟨ν, -, rfl, hν⟩
  exact ⟨ν, hν, rfl⟩

/-- For a datum of finite type, two weights each of which is obtained from the other one by
subtracting a nonnegative element of the root lattice are equal. -/
theorem IsFiniteType.eq_of_sub_toWeight (hC : C.IsFiniteType) {y y' ν ν' : I → ℤ} (hν : 0 ≤ ν)
    (hν' : 0 ≤ ν') (h : y' = y - C.toWeight ν) (h' : y = y' - C.toWeight ν') : y' = y := by
  have h0 : C.toWeight (ν + ν') = C.toWeight 0 := by
    rw [toWeight_add, toWeight_zero]
    have h1 : y = y - C.toWeight ν - C.toWeight ν' := by rw [← h]; exact h'
    have h2 : y - (C.toWeight ν + C.toWeight ν') = y - 0 := by rw [← sub_sub, ← h1, sub_zero]
    exact sub_right_injective h2
  have h1 : ν = 0 := ((add_eq_zero_iff_of_nonneg hν hν').mp (hC.toWeight_injective h0)).1
  rw [h, h1, toWeight_zero, sub_zero]

/-- Inversion of a unitriangular system on a linkage class. Suppose that `Pb 0 = 1`, that
`Lc y y = 1` and `Lc y` vanishes outside the weights `y - ν` with `ν` nonnegative in the root
lattice, and that for every weight `y` the translate `z ↦ Pb (z - y)` is a finite combination of
functions `Lc y'` with `y'` of the form `y - ν`, `ν` nonnegative of defect zero against `y + ρ`.
Then every `Lc x` is the convolution of `Pb` with an element of the group ring that has
coefficient one at `x` and is supported on the weights `x - ν` with `ν` nonnegative of defect zero
against `x + ρ`. -/
theorem exists_conv_eq_of_linked (hC : C.IsFiniteType) (Lc : (I → ℤ) → (I → ℤ) → ℤ)
    (Pb : (I → ℤ) → ℤ) (hPb0 : Pb 0 = 1)
    (hL1 : ∀ y, Lc y y = 1)
    (hL : ∀ y z, Lc y z ≠ 0 → ∃ ν : I → ℤ, 0 ≤ ν ∧ z = y - C.toWeight ν)
    (hM : ∀ y : I → ℤ, ∃ (T : Finset (I → ℤ)) (a : (I → ℤ) → ℤ),
      (∀ y' ∈ T, ∃ ν : I → ℤ, 0 ≤ ν ∧ y' = y - C.toWeight ν ∧ C.defect (y + C.rho) ν = 0) ∧
      ∀ z, Pb (z - y) = ∑ y' ∈ T, a y' * Lc y' z)
    (x : I → ℤ) :
    ∃ N : AddMonoidAlgebra ℤ (I → ℤ), N.coeff x = 1 ∧
      (∀ z ∈ N.coeff.support, ∃ ν : I → ℤ, 0 ≤ ν ∧ z = x - C.toWeight ν ∧
        C.defect (x + C.rho) ν = 0) ∧
      conv N Pb = Lc x := by
  classical
  induction h : (C.linkedBelow x).ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  subst h
  obtain ⟨T, a, hT, hPb⟩ := hM x
  -- the weight `x` is not linked from below to another element of `T`
  have hxy : ∀ y' ∈ T.erase x, ∀ ν' : I → ℤ, 0 ≤ ν' → x ≠ y' - C.toWeight ν' := by
    intro y' hy' ν' hν' hx
    obtain ⟨ν, hν, hy, -⟩ := hT y' (Finset.mem_of_mem_erase hy')
    exact Finset.ne_of_mem_erase hy' (hC.eq_of_sub_toWeight hν hν' hy hx)
  -- so `Lc y' x = 0` for these `y'`, and `x` occurs in `T` with coefficient one
  have hx1 : x ∈ T ∧ a x = 1 := by
    have hLx : ∀ y' ∈ T, y' ≠ x → a y' * Lc y' x = 0 := by
      intro y' hy' hne
      by_contra h0
      obtain ⟨ν', hν', hx⟩ := hL y' x (right_ne_zero_of_mul h0)
      exact hxy y' (Finset.mem_erase.mpr ⟨hne, hy'⟩) ν' hν' hx
    have h1 := hPb x
    rw [sub_self, hPb0] at h1
    by_cases hxT : x ∈ T
    · rw [Finset.sum_eq_single_of_mem x hxT hLx, hL1, mul_one] at h1
      exact ⟨hxT, h1.symm⟩
    · rw [Finset.sum_eq_zero fun y' hy' => hLx y' hy' fun h => hxT (h ▸ hy')] at h1
      exact absurd h1 one_ne_zero
  -- the induction hypothesis applies to the other elements of `T`
  have hrec : ∀ y', ∃ N : AddMonoidAlgebra ℤ (I → ℤ), y' ∈ T.erase x →
      (∀ z ∈ N.coeff.support, z ∈ C.linkedBelow y') ∧ conv N Pb = Lc y' := by
    intro y'
    by_cases hy' : y' ∈ T.erase x
    · have hlt : (C.linkedBelow y').ncard < (C.linkedBelow x).ncard := by
        refine Set.ncard_lt_ncard ⟨linkedBelow_subset (hT y' (Finset.mem_of_mem_erase hy')),
          fun hsub => ?_⟩ (hC.finite_linkedBelow x)
        obtain ⟨ν', hν', hx, -⟩ := hsub (C.self_mem_linkedBelow x)
        exact hxy y' hy' ν' hν' hx
      obtain ⟨N, -, hN, hconv⟩ := ih _ hlt y' rfl
      exact ⟨N, fun _ => ⟨hN, hconv⟩⟩
    · exact ⟨0, fun h => absurd h hy'⟩
  choose N' hN' using hrec
  -- the coefficient at a weight outside the sets `linkedBelow y'`
  have hcoeff : ∀ z : I → ℤ, (∀ y' ∈ T.erase x, z ∉ C.linkedBelow y') →
      (AddMonoidAlgebra.single x (1 : ℤ) - ∑ y' ∈ T.erase x, a y' • N' y').coeff z =
        (Finsupp.single x (1 : ℤ) : (I → ℤ) →₀ ℤ) z := by
    intro z hz
    rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sum, Finsupp.sub_apply,
      Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finset.sum_eq_zero, sub_zero]
    intro y' hy'
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      Finsupp.notMem_support_iff.mp fun h => hz y' hy' ((hN' y' hy').1 z h), smul_zero]
  refine ⟨AddMonoidAlgebra.single x 1 - ∑ y' ∈ T.erase x, a y' • N' y', ?_, ?_, ?_⟩
  · rw [hcoeff x fun y' hy' ⟨ν', hν', hx, _⟩ => hxy y' hy' ν' hν' hx, Finsupp.single_eq_same]
  · intro z hz
    by_contra hzx
    refine Finsupp.mem_support_iff.mp hz ?_
    rw [hcoeff z fun y' hy' h =>
      hzx (linkedBelow_subset (hT y' (Finset.mem_of_mem_erase hy')) h)]
    exact Finsupp.single_eq_of_ne fun h => hzx (h ▸ C.self_mem_linkedBelow x)
  · funext z
    have hsum : ∀ y' ∈ T.erase x, conv (a y' • N' y') Pb z = a y' * Lc y' z := by
      intro y' hy'
      rw [conv.smul_left, (hN' y' hy').2, Pi.smul_apply, smul_eq_mul]
    rw [conv.sub_left, conv.sum_left, Pi.sub_apply, Finset.sum_apply, conv.single_apply, one_mul,
      hPb z, ← Finset.add_sum_erase T _ hx1.1, hx1.2, one_mul, Finset.sum_congr rfl hsum,
      add_sub_cancel_right]

end CartanDatum

end QuantumGroup
