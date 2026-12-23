/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.QuantumTorusLeading

/-!
# Top exponents of products in a quantum torus

In the quantum torus of a lattice `ι → ℤ`, `ι` finite, an exponent of an element is its top
exponent when its coefficient is a unit and all the exponents of the element are at most it.
The quantum trace of a plus normal tangle has its edge numbers as top exponent, so the edge
numbers of a product of two such tangles which is again such a tangle, up to a unit, add up.

## Main statements

* `Skein.QuantumTorus.hasLeading_sum_of_le`: a top exponent is leading for the total degree.
* `Skein.QuantumTorus.eq_add_of_mul_eq_smul`: top exponents of products add up.
-/

namespace Skein

namespace QuantumTorus

variable {R ι : Type*} [CommRing R] [Fintype ι] {q : Rˣ} {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ}

/-- The total degree of an exponent. -/
def totalDegree : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

/-- A top exponent is leading for the total degree. -/
theorem hasLeading_sum_of_le {x : QuantumTorus R q ω} {a : ι → ℤ}
    (ha : IsUnit ((basis q ω).repr x a)) (hle : ∀ l, (basis q ω).repr x l ≠ 0 → l ≤ a) :
    HasLeading totalDegree x a := by
  classical
  refine ⟨_, ha, ?_⟩
  have hx : x = ∑ l ∈ insert a ((basis q ω).repr x).support, (basis q ω).repr x l • e q ω l := by
    conv_lhs => rw [← (basis q ω).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_insert a _) (fun l d => d • basis q ω l) fun _ _ => zero_smul _ _]
    simp only [basis_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_insert_self a _)] at hx
  rw [sub_eq_of_eq_add hx]
  refine Submodule.sum_mem _ fun l hl => ?_
  obtain ⟨hla, hl⟩ := Finset.mem_erase.1 hl
  have hl' := hle l (Finsupp.mem_support_iff.1 ((Finset.mem_insert.1 hl).resolve_left hla))
  refine Submodule.smul_mem _ _ (e_mem_degreeLE (Int.le_sub_one_iff.2 ?_))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hla
  exact Finset.sum_lt_sum (fun j _ => hl' j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hl' i) hi⟩

/-- An element has one leading exponent. -/
theorem HasLeading.unique [Nontrivial R] {ℓ : (ι → ℤ) →+ ℤ} {x : QuantumTorus R q ω}
    {a b : ι → ℤ} (ha : HasLeading ℓ x a) (hb : HasLeading ℓ x b) : a = b := by
  by_contra hne
  rcases le_total (ℓ a) (ℓ b) with h | h
  · exact hb.isUnit_repr.ne_zero (ha.repr_eq_zero h (Ne.symm hne))
  · exact ha.isUnit_repr.ne_zero (hb.repr_eq_zero h hne)

/-- **The top exponents of a product add up.** -/
theorem eq_add_of_mul_eq_smul [Nontrivial R] {x y z : QuantumTorus R q ω} {a b c : ι → ℤ}
    (hx : IsUnit ((basis q ω).repr x a)) (hx' : ∀ l, (basis q ω).repr x l ≠ 0 → l ≤ a)
    (hy : IsUnit ((basis q ω).repr y b)) (hy' : ∀ l, (basis q ω).repr y l ≠ 0 → l ≤ b)
    (hz : IsUnit ((basis q ω).repr z c)) (hz' : ∀ l, (basis q ω).repr z l ≠ 0 → l ≤ c)
    {u : Rˣ} (h : x * y = u • z) : c = a + b := by
  refine HasLeading.unique (x := z) (hasLeading_sum_of_le hz hz') ?_
  obtain ⟨d, hd, hd'⟩ := (hasLeading_sum_of_le hx hx').mul (hasLeading_sum_of_le hy hy')
  refine ⟨((u⁻¹ : Rˣ) : R) * d, (Units.isUnit _).mul hd, ?_⟩
  have e : z - (((u⁻¹ : Rˣ) : R) * d) • e q ω (a + b) =
      ((u⁻¹ : Rˣ) : R) • (x * y - d • e q ω (a + b)) := by
    rw [h, smul_sub, smul_smul, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ hd'

end QuantumTorus

end Skein
