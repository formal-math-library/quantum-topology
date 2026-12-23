import Canon.Lemmas.Soergel.EulerFinite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.LaurentSeries

/-!
# Dimension series of triply graded homology up to the Poincaré polynomials of blocks

For a Hochschild and a homological degree the dimensions of the triply graded homology of a
complex form a Laurent series in `q`, the internal degree being the exponent
(`Soergel.hhhSeries`).  The Poincaré polynomial of the coinvariants of the symmetric groups of the
blocks, the variables having degree two, is `Soergel.blockPoincare`.  Two families of series,
each with a Laurent series to divide by, are related (`Soergel.SeriesRel`) if their quotients
agree after a shift of the three degrees; as Laurent series over `ℤ` have no zero divisors, this
is an equivalence relation on the pairs whose divisor is not zero.

## Main results

* `Soergel.hhhSeries_coeff`: the coefficients are the dimensions.
* `Soergel.blockPoincare_ne_zero`, `Soergel.blockPoincare_comp`, `Soergel.blockPoincare_snoc`.
* `Soergel.SeriesRel.refl`, `Soergel.SeriesRel.symm`, `Soergel.SeriesRel.trans`.
* `Soergel.nonempty_linearEquiv_HHH_of_hhhSeries`: series determine the homology up to
  isomorphism.
-/

noncomputable section

namespace Soergel

section Series

variable {K : Type} [Field K] {n : ℕ}

open Classical in
/-- The dimensions of the triply graded homology in Hochschild degree `j` and homological degree
`b`, as a Laurent series in the internal degree; zero if they are not bounded below. -/
def hhhSeries (M : BimoduleComplex K n) (j b : ℤ) : LaurentSeries ℤ :=
  if h : BddBelow (Function.support fun a : ℤ => (Module.finrank K (HHH M a j b) : ℤ)) then
    HahnSeries.ofSuppBddBelow _ h
  else 0

/-- The coefficients of the series are the dimensions. -/
theorem hhhSeries_coeff {M : BimoduleComplex K n} {j b : ℤ}
    (h : BddBelow (Function.support fun a : ℤ => Module.finrank K (HHH M a j b))) (a : ℤ) :
    (hhhSeries M j b).coeff a = Module.finrank K (HHH M a j b) := by
  have h' : BddBelow (Function.support fun a : ℤ => (Module.finrank K (HHH M a j b) : ℤ)) := by
    simpa [Function.support] using h
  rw [hhhSeries, dif_pos h']
  rfl

/-- Complexes with isomorphic triply graded homology have the same series. -/
theorem hhhSeries_congr {m : ℕ} {M : BimoduleComplex K n} {N : BimoduleComplex K m} {j b j' b' : ℤ}
    (e : ∀ a, Nonempty (HHH M a j b ≃ₗ[K] HHH N a j' b')) :
    hhhSeries M j b = hhhSeries N j' b' := by
  have h : (fun a : ℤ => (Module.finrank K (HHH M a j b) : ℤ)) =
      fun a => (Module.finrank K (HHH N a j' b') : ℤ) :=
    funext fun a => congrArg Nat.cast (e a).some.finrank_eq
  unfold hhhSeries
  split_ifs with h₁ h₂ h₂
  · ext a
    exact congrFun h a
  · exact absurd (h ▸ h₁) h₂
  · exact absurd (h.symm ▸ h₂) h₁
  · rfl

/-- If the series of two complexes agree up to a shift of the internal degree, so do the
homologies. -/
theorem nonempty_linearEquiv_HHH_of_hhhSeries {m : ℕ} {M : BimoduleComplex K n}
    {N : BimoduleComplex K m} {j b j' b' d : ℤ}
    (hM : BddBelow (Function.support fun a : ℤ => Module.finrank K (HHH M a j b)))
    (hN : BddBelow (Function.support fun a : ℤ => Module.finrank K (HHH N a j' b')))
    [∀ a, Module.Finite K (HHH M a j b)] [∀ a, Module.Finite K (HHH N a j' b')]
    (h : hhhSeries M j b = HahnSeries.single d 1 * hhhSeries N j' b') (a : ℤ) :
    Nonempty (HHH M (a + d) j b ≃ₗ[K] HHH N a j' b') := by
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  have := congrArg (fun f => HahnSeries.coeff f (a + d)) h
  simp only [HahnSeries.coeff_single_mul_add, one_mul, hhhSeries_coeff hM, hhhSeries_coeff hN]
    at this
  exact_mod_cast this

end Series

section Poincare

variable {n : ℕ}

/-- The Poincaré polynomial of the coinvariants of the symmetric groups of blocks of sizes `s`,
the variables having degree two, as a Laurent series. -/
def blockPoincare (s : Fin n → ℕ) : LaurentSeries ℤ :=
  ∏ a, ∏ r ∈ Finset.range (s a), ∑ t ∈ Finset.range (r + 1), HahnSeries.single (2 * (t : ℤ)) 1

/-- The Poincaré polynomial is not zero. -/
theorem blockPoincare_ne_zero (s : Fin n → ℕ) : blockPoincare s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun r _ h => ?_
  have h0 := congrArg (fun f => HahnSeries.coeff f 0) h
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
  rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht =>
    HahnSeries.coeff_single_of_ne (by omega)] at h0
  simp at h0

/-- The Poincaré polynomial does not depend on the order of the blocks. -/
theorem blockPoincare_comp (s : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    blockPoincare (s ∘ e) = blockPoincare s :=
  Equiv.prod_comp e fun a => ∏ r ∈ Finset.range (s a),
    ∑ t ∈ Finset.range (r + 1), HahnSeries.single (2 * (t : ℤ)) (1 : ℤ)

/-- A further block multiplies the Poincaré polynomial by that of the block. -/
theorem blockPoincare_snoc (s : Fin n → ℕ) (r : ℕ) :
    blockPoincare (Fin.snoc (α := fun _ => ℕ) s r) =
      blockPoincare s * blockPoincare fun _ : Fin 1 => r := by
  simp [blockPoincare, Fin.prod_univ_castSucc]

end Poincare

section Rel

/-- The quotients `F / P` and `G / Q` of two families of series agree after a shift of the three
degrees. -/
def SeriesRel (F : ℤ → ℤ → LaurentSeries ℤ) (P : LaurentSeries ℤ)
    (G : ℤ → ℤ → LaurentSeries ℤ) (Q : LaurentSeries ℤ) : Prop :=
  ∃ d u v : ℤ, ∀ j b, F j b * Q = HahnSeries.single d 1 * G (j + u) (b + v) * P

variable {F G H : ℤ → ℤ → LaurentSeries ℤ} {P Q R : LaurentSeries ℤ}

/-- A family is related to itself. -/
theorem SeriesRel.refl (F : ℤ → ℤ → LaurentSeries ℤ) (P : LaurentSeries ℤ) :
    SeriesRel F P F P :=
  ⟨0, 0, 0, fun j b => by simp [HahnSeries.single_zero_one]⟩

/-- The relation is symmetric. -/
theorem SeriesRel.symm (h : SeriesRel F P G Q) : SeriesRel G Q F P := by
  obtain ⟨d, u, v, h⟩ := h
  refine ⟨-d, -u, -v, fun j b => ?_⟩
  have := congrArg (HahnSeries.single (-d) (1 : ℤ) * ·) (h (j + -u) (b + -v))
  simp only [neg_add_cancel_right, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel,
    mul_one, HahnSeries.single_zero_one, one_mul] at this
  exact this.symm

/-- The relation is transitive if the middle divisor is not zero. -/
theorem SeriesRel.trans (hQ : Q ≠ 0) (h : SeriesRel F P G Q) (h' : SeriesRel G Q H R) :
    SeriesRel F P H R := by
  obtain ⟨d, u, v, h⟩ := h
  obtain ⟨d', u', v', h'⟩ := h'
  refine ⟨d + d', u + u', v + v', fun j b => mul_right_cancel₀ hQ ?_⟩
  rw [← add_assoc j, ← add_assoc b,
    show HahnSeries.single (d + d') (1 : ℤ) = HahnSeries.single d 1 * HahnSeries.single d' 1 by
      simp [HahnSeries.single_mul_single]]
  calc F j b * R * Q = HahnSeries.single d 1 * G (j + u) (b + v) * P * R := by
        rw [mul_right_comm, h]
    _ = HahnSeries.single d 1 * (G (j + u) (b + v) * R) * P := by ring
    _ = _ := by rw [h']; ring

end Rel

end Soergel
