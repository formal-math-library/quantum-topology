/-
The Weyl denominator identity.
-/
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.RootSystem.WeylMultiplicity

/-!
# The Weyl denominator identity

For a Cartan datum of finite type the alternant of the Weyl vector `ρ` in the group ring
`ℤ[I → ℤ]` of the weight lattice is the product

`∑ w, sgn(w) e^(w ρ) = e^ρ ∏ β > 0, (1 - e^(-β))`

over the positive roots.

The product is skew under every simple reflection `s_i`, which permutes the positive roots other
than `α_i`, reverses `α_i` and sends `ρ` to `ρ - α_i`.  A skew element is the combination of the
alternants of the strictly dominant weights with its coefficients at these weights, and the
exponents of the product are the weights `ρ - ∑ β ∈ t, β` for sets `t` of positive roots, of
which only `ρ` is strictly dominant, the form being positive definite.

## Main results

* `CartanDatum.weylDenominator`: the product `e^ρ ∏ β > 0, (1 - e^(-β))`.
* `CartanDatum.IsFiniteType.mapDomain_simpleReflection_weylDenominator`: the product is skew
  under the simple reflections.
* `CartanDatum.IsFiniteType.coeff_weylDenominator_of_pos`: its coefficients at the strictly
  dominant weights.
* `CartanDatum.IsFiniteType.weylAlternant_rho_eq_weylDenominator`,
  `CartanDatum.IsFiniteType.weylAlternant_rho_eq_prod`: the denominator identity.
-/

namespace QuantumGroup

namespace CartanDatum

open AddMonoidAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The Weyl denominator `e^ρ ∏ β > 0, (1 - e^(-β))`, the product over the positive roots, in
the group ring `ℤ[I → ℤ]` of the weight lattice.  (The product is `1` when there are infinitely
many positive roots.) -/
noncomputable def weylDenominator (C : CartanDatum I) : AddMonoidAlgebra ℤ (I → ℤ) :=
  single C.rho 1 * ∏ᶠ β ∈ C.positiveRoots, (1 - single (-C.toWeight β) (1 : ℤ))

omit [DecidableEq I] in
/-- In finite type the Weyl denominator is a product over the finite set of the positive
roots. -/
theorem IsFiniteType.weylDenominator_eq_prod (hC : C.IsFiniteType) :
    C.weylDenominator = single C.rho 1 *
      ∏ β ∈ hC.finite_positiveRoots.toFinset, (1 - single (-C.toWeight β) (1 : ℤ)) := by
  rw [weylDenominator, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots]

omit [DecidableEq I] in
/-- The sum of a finite set of positive roots of a datum of finite type whose weight has no
positive coordinate is zero, and the set is empty: the form is positive definite. -/
theorem IsFiniteType.eq_empty_of_toWeight_sum_nonpos (hC : C.IsFiniteType)
    {t : Finset (I → ℤ)} (ht : ∀ β ∈ t, β ∈ C.positiveRoots)
    (h : ∀ i, C.toWeight (∑ β ∈ t, β) i ≤ 0) : t = ∅ := by
  have hnonneg : ∀ β ∈ t, (0 : I → ℤ) ≤ β := fun β hβ => (ht β hβ).2
  have hγ : (0 : I → ℤ) ≤ ∑ β ∈ t, β := Finset.sum_nonneg hnonneg
  have hnorm : C.rootNorm (∑ β ∈ t, β) ≤ 0 := by
    rw [rootNorm, form]
    refine Finset.sum_nonpos fun i _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hγ i)
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h i))
  have h0 : ∑ β ∈ t, β = 0 := by
    by_contra hne
    exact absurd (hC _ hne) (not_lt.2 hnorm)
  refine Finset.eq_empty_of_forall_notMem fun β hβ => ?_
  exact ne_zero_of_mem_roots (ht β hβ).1 ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h0 β hβ)

/-- In finite type the Weyl denominator is skew under the simple reflections: `s_i` permutes
the positive roots other than `α_i`, reverses `α_i` and sends `ρ` to `ρ - α_i`. -/
theorem IsFiniteType.mapDomain_simpleReflection_weylDenominator (hC : C.IsFiniteType) (i : I) :
    mapDomain (C.simpleReflection i) C.weylDenominator = -C.weylDenominator := by
  obtain ⟨φ, hφ⟩ := C.exists_ringHom_mapDomain_simpleReflection i
  have hfin := hC.finite_positiveRoots
  have hi : Pi.single i 1 ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨C.single_mem_roots i, fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]⟩
  have hmem : ∀ β ∈ hfin.toFinset.erase (Pi.single i 1),
      C.rootReflection i β ∈ hfin.toFinset.erase (Pi.single i 1) := by
    intro β hβ
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hβ ⊢
    refine ⟨fun h => ?_, hC.rootReflection_mem_positiveRoots hβ.2 hβ.1⟩
    have h1 : β = -Pi.single i 1 := by
      rw [← C.rootReflection_rootReflection i β, h, rootReflection_single]
    have h2 := hβ.2.2 i
    rw [h1] at h2
    simp at h2
  -- the image of a factor
  have hfac : ∀ β : I → ℤ, φ (1 - single (-C.toWeight β) (1 : ℤ)) =
      1 - single (-C.toWeight (C.rootReflection i β)) (1 : ℤ) := by
    intro β
    rw [map_sub, map_one, hφ, mapDomain_single, toWeight_rootReflection,
      ← simpleReflectionEquiv_apply, map_neg, simpleReflectionEquiv_apply]
  have hρ : φ (single C.rho (1 : ℤ)) = single (C.rho - C.simpleRoot i) (1 : ℤ) := by
    rw [hφ, mapDomain_single, simpleReflection_rho]
  have hprod : ∏ β ∈ hfin.toFinset.erase (Pi.single i 1),
        (1 - single (-C.toWeight (C.rootReflection i β)) (1 : ℤ)) =
      ∏ β ∈ hfin.toFinset.erase (Pi.single i 1), (1 - single (-C.toWeight β) (1 : ℤ)) :=
    Finset.prod_nbij' (C.rootReflection i) (C.rootReflection i) hmem hmem
      (fun β _ => C.rootReflection_rootReflection i β)
      (fun β _ => C.rootReflection_rootReflection i β) fun _ _ => rfl
  rw [← hφ, hC.weylDenominator_eq_prod, map_mul, map_prod, hρ,
    Finset.prod_congr rfl fun β _ => hfac β, ← Finset.mul_prod_erase _ _ hi,
    ← Finset.mul_prod_erase _ (fun β => 1 - single (-C.toWeight β) (1 : ℤ)) hi, hprod,
    rootReflection_single, toWeight_neg, neg_neg, toWeight_single, ← mul_assoc, ← mul_assoc,
    ← neg_mul]
  congr 1
  rw [mul_sub, mul_sub, mul_one, mul_one, single_mul_single, single_mul_single, mul_one,
    sub_add_cancel, ← sub_eq_add_neg, neg_sub]

omit [DecidableEq I] in
/-- In finite type the Weyl denominator has coefficient `1` at `ρ` and `0` at every other
strictly dominant weight: its exponents are the weights `ρ - ∑ β ∈ t, β` for the sets `t` of
positive roots, and only the empty set gives a strictly dominant weight. -/
theorem IsFiniteType.coeff_weylDenominator_of_pos (hC : C.IsFiniteType) {ν : I → ℤ}
    (hν : ∀ i, 0 < ν i) : C.weylDenominator.coeff ν = if ν = C.rho then 1 else 0 := by
  have hfin := hC.finite_positiveRoots
  rw [hC.weylDenominator_eq_prod, Finset.prod_sub, Finset.mul_sum, coeff_sum,
    Finsupp.finsetSum_apply,
    Finset.sum_eq_single (∅ : Finset (I → ℤ)) ?_ fun h => absurd (Finset.empty_mem_powerset _) h]
  · rw [Finset.card_empty, pow_zero, Finset.prod_const_one, Finset.prod_empty, mul_one, mul_one,
      mul_one, coeff_single, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  · intro t ht hne
    rw [Finset.mem_powerset] at ht
    have hsum : C.toWeight (∑ β ∈ t, β) = ∑ β ∈ t, C.toWeight β :=
      map_sum (AddMonoidHom.mk' C.toWeight C.toWeight_add) _ _
    have hx : C.rho + ∑ β ∈ t, -C.toWeight β ≠ ν := by
      intro h
      refine hne (hC.eq_empty_of_toWeight_sum_nonpos
        (fun β hβ => hfin.mem_toFinset.1 (ht hβ)) fun i => ?_)
      have h1 := congrFun h i
      have h2 := hν i
      rw [Finset.sum_neg_distrib, ← hsum] at h1
      simp only [Pi.add_apply, Pi.neg_apply, rho] at h1
      omega
    rw [Finset.prod_const_one, mul_one, prod_single, Finset.prod_const_one]
    rcases neg_one_pow_eq_or (AddMonoidAlgebra ℤ (I → ℤ)) t.card with h | h
    · rw [h, one_mul, single_mul_single, mul_one, coeff_single, Finsupp.single_apply,
        if_neg hx]
    · rw [h, neg_one_mul, mul_neg, single_mul_single, mul_one, coeff_neg, Finsupp.neg_apply,
        coeff_single, Finsupp.single_apply, if_neg hx, neg_zero]

/-- **The Weyl denominator identity.** For a Cartan datum of finite type the alternant of the
Weyl vector is the Weyl denominator: `∑ w, sgn(w) e^(w ρ) = e^ρ ∏ β > 0, (1 - e^(-β))`. -/
theorem IsFiniteType.weylAlternant_rho_eq_weylDenominator (hC : C.IsFiniteType) :
    C.weylAlternant C.rho = C.weylDenominator := by
  have h := hC.eq_sum_coeff_smul_weylAlternant (E := C.weylDenominator)
    (fun w μ => C.coeff_apply_of_skew hC.mapDomain_simpleReflection_weylDenominator w.2 μ)
    {C.rho} (fun ν hν i => by rw [Finset.mem_singleton.1 hν]; exact Int.one_pos)
    (fun ν hν hνT => by
      rw [hC.coeff_weylDenominator_of_pos hν, if_neg fun h => hνT (Finset.mem_singleton.2 h)])
  rw [Finset.sum_singleton, hC.coeff_weylDenominator_of_pos (ν := C.rho) fun _ => Int.one_pos,
    if_pos rfl, one_smul] at h
  exact h.symm

/-- The Weyl denominator identity, as a product over the finite set of the positive roots. -/
theorem IsFiniteType.weylAlternant_rho_eq_prod (hC : C.IsFiniteType) :
    C.weylAlternant C.rho = single C.rho 1 *
      ∏ β ∈ hC.finite_positiveRoots.toFinset, (1 - single (-C.toWeight β) (1 : ℤ)) := by
  rw [hC.weylAlternant_rho_eq_weylDenominator, hC.weylDenominator_eq_prod]

end CartanDatum

end QuantumGroup
