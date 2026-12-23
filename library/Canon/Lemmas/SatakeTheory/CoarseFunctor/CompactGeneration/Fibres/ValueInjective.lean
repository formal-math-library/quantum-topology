import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Comparison

/-!
# Polynomials with value zero

Let a Lie ring act on polynomials with coefficients in `N`, in variables whose derivatives are the
cocycles `c j`, and let `y j` be elements of an algebra `C` with the same derivatives.  If the
variables have dual elements of the Lie ring that kill `N`, and `N` is contained in `C ⊗ N`, then a
polynomial is determined by its value at the `y j`.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension.value_injective`
-/

open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension

/-- Polynomials have a degree. -/
theorem exists_degree {A L S ι N : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S]
    [Module A S] [LieRingModule L S] {c : ι → oneCocycles A L S} [AddCommGroup N]
    (p : PolynomialExtension c N) : ∃ d : ℕ, ∀ m : ι →₀ ℕ, d < m.degree → coeff m p = 0 := by
  classical
  induction p using induction_on with
  | hm m n =>
    refine ⟨m.degree, fun m' hm => ?_⟩
    rw [coeff_monomial, if_neg]
    rintro rfl
    exact lt_irrefl _ hm
  | ha p q hp hq =>
    obtain ⟨d, hp⟩ := hp
    obtain ⟨d', hq⟩ := hq
    exact ⟨max d d', fun m hm => by
      rw [map_add, hp m (lt_of_le_of_lt (le_max_left _ _) hm),
        hq m (lt_of_le_of_lt (le_max_right _ _) hm), add_zero]⟩

/-- **Taking values is injective** if the variables have dual elements that kill the
coefficients. -/
theorem value_injective {A L S C ι N : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S]
    [Module A S] [LieRingModule L S] [CommRing C] [Algebra S C] [LieRingModule L C]
    [IsEquivariantModule C L C] [IsEquivariantModule S L C] [AddCommGroup N] [IsAddTorsionFree N]
    [Module S N] [LieRingModule L N] [IsEquivariantModule S L N] [Fintype ι] [DecidableEq ι]
    {c : ι → oneCocycles A L S} {y : ι → C}
    (hy : ∀ (x : L) j, ⁅x, y j⁆ = algebraMap S C ((c j).1 x)) {z : ι → L}
    (hc : ∀ i j, (c i).1 (z j) = if i = j then 1 else 0) (hN : ∀ i (n : N), ⁅z i, n⁆ = 0)
    (hinj : Function.Injective fun n : N => (1 : C) ⊗ₜ[S] n) :
    Function.Injective (value c y N) := by
  have hlie (i : ι) (p : PolynomialExtension c N) : ⁅z i, p⁆ = deriv c N i p := by
    ext m
    rw [coeff_lie, hN, zero_add, coeff_deriv, Finset.sum_eq_single i, hc, if_pos rfl, one_smul]
    · intro j _ hj
      rw [hc, if_neg hj, zero_smul, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have h₀ (p : PolynomialExtension c N) (hp : value c y N p = 0) (h : ∀ i, deriv c N i p = 0) :
      p = 0 := by
    rw [deriv_eq_zero_iff] at h
    rw [← h, value_monomial, Finsupp.prod_zero_index] at hp
    rw [← h, hinj (hp.trans (TensorProduct.tmul_zero N (1 : C)).symm), map_zero]
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨d, hd⟩ := exists_degree p
  induction d generalizing p with
  | zero =>
    refine h₀ p hp fun i => ext fun m => ?_
    rw [coeff_deriv, hd, smul_zero, map_zero]
    simp
  | succ d ih =>
    refine h₀ p hp fun i => ih _ ?_ fun m hm => ?_
    · rw [← hlie, value_lie c y hy, hp, lie_zero]
    · rw [coeff_deriv, hd, smul_zero]
      simpa using hm

end SatakeTheory.CoarseFunctor.Fibres.PolynomialExtension
