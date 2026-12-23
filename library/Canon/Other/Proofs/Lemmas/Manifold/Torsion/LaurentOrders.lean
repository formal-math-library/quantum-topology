import Canon.Other.Proofs.Lemmas.KnotPolynomial.FittingCharpoly
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GrowthBridge
import Canon.Other.Proofs.Lemmas.FiniteType.WKnot.Normalised
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyOrders
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

/-!
# Torsion over `ℚ(t)` from the orders of the homology over `ℤ[t, t⁻¹]`

A based complex over `ℤ[T;T⁻¹]` whose homology has principal non-zero Fitting ideals is acyclic
over `ℚ(t)`, and its torsion there is `± t ^ k` times the alternating product of the generators.
-/

noncomputable section

open scoped LaurentPolynomial nonZeroDivisors
open LaurentPolynomial Finset

namespace Canon

open QHolonomicity (intLaurentToRatFunc_injective)

/-- The rational functions over `ℚ` are the fractions of integral Laurent polynomials. -/
theorem exists_intLaurentToRatFunc_div (x : RatFunc ℚ) :
    ∃ a b, x = intLaurentToRatFunc a / intLaurentToRatFunc b := by
  have hpoly : ∀ f : Polynomial ℤ, intLaurentToRatFunc (Polynomial.toLaurent f) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.map (Int.castRingHom ℚ)) := fun f => by
    refine RingHom.congr_fun (g := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℚ))) (f := intLaurentToRatFunc.comp
      (Polynomial.toLaurent (R := ℤ))) (Polynomial.ringHom_ext (fun n => by simp) ?_) f
    simp [intLaurentToRatFunc]
  obtain ⟨m, hm, hm'⟩ := IsLocalization.integerNormalization_spec ℤ⁰ x.num
  obtain ⟨n, hn, hn'⟩ := IsLocalization.integerNormalization_spec ℤ⁰ x.denom
  rw [algebraMap_int_eq] at hm' hn'
  refine ⟨C n * Polynomial.toLaurent (IsLocalization.integerNormalization ℤ⁰ x.num),
    C m * Polynomial.toLaurent (IsLocalization.integerNormalization ℤ⁰ x.denom), ?_⟩
  have hC : ∀ c : ℤ, intLaurentToRatFunc (C c) = (c : RatFunc ℚ) := fun c => by
    simp [intLaurentToRatFunc]
  rw [map_mul, map_mul, hC, hC, hpoly, hpoly, hm', hn', map_zsmul, map_zsmul, zsmul_eq_mul,
    zsmul_eq_mul, mul_left_comm (n : RatFunc ℚ), mul_div_mul_left _ _
      (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hm)),
    mul_div_mul_left _ _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)), RatFunc.num_div_denom]

namespace BasedChainComplex

/-- A based complex over `ℤ[T;T⁻¹]` whose homology has non-zero principal Fitting ideals is
acyclic over `ℚ(t)`, with torsion `± t ^ k` times the alternating product of their generators,
the exponent in degree `i` being `(-1) ^ (i + 1)`. -/
theorem exists_sign_torsion_eq_prod_orders (C : BasedChainComplex ℤ[T;T⁻¹]) (d : ℕ → ℤ[T;T⁻¹])
    (hd : ∀ i ≤ C.length, fittingIdeal ℤ[T;T⁻¹] (C.Homology i) = Ideal.span {d i})
    (hd0 : ∀ i ≤ C.length, d i ≠ 0) :
    ∃ (h : (C.baseChange intLaurentToRatFunc).IsAcyclic) (ε : ℤˣ) (k : ℤ),
      h.torsion = ((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ k *
        ∏ i ∈ range (C.length + 1), intLaurentToRatFunc (d i) ^ ((-1 : ℤ) ^ (i + 1)) := by
  let : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) := intLaurentToRatFunc.toAlgebra
  have : FaithfulSMul ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 intLaurentToRatFunc_injective
  have : IsFractionRing ℤ[T;T⁻¹] (RatFunc ℚ) :=
    IsFractionRing.of_field _ _ exists_intLaurentToRatFunc_div
  have : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
  have hacyc : (C.baseChange intLaurentToRatFunc).IsAcyclic := fun i => by
    by_cases hi : i ≤ C.length
    · refine ⟨fun a b => sub_eq_zero.1 ?_⟩
      have hmem : intLaurentToRatFunc (d i) ∈ fittingIdeal (RatFunc ℚ)
          ((C.baseChange (algebraMap ℤ[T;T⁻¹] (RatFunc ℚ))).Homology i) := by
        rw [fittingIdeal_homology_baseChange ℤ[T;T⁻¹]⁰ C le_rfl i, hd i hi]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
      exact (smul_eq_zero.1 (smul_eq_zero_of_mem_fittingIdeal hmem (a - b))).resolve_left
        ((map_ne_zero_iff _ intLaurentToRatFunc_injective).2 (hd0 i hi))
    · have : IsEmpty (Fin ((C.baseChange intLaurentToRatFunc).rank i)) := by
        rw [show (C.baseChange intLaurentToRatFunc).rank i = 0 from
          C.rank_eq_zero i (Nat.lt_of_not_le hi)]
        infer_instance
      infer_instance
  obtain ⟨u, hu⟩ := exists_unit_torsion_eq_prod_orders (K := RatFunc ℚ) C hacyc d
    fun i hi => ⟨(hd i hi).le, fun e he => hd i hi ▸ he⟩
  obtain ⟨r, k, hk⟩ := FiniteType.WKnot.exists_eq_C_mul_T_of_isUnit u.isUnit
  have hr : IsUnit r := by
    simpa [LaurentPolynomial.eval₂_C_mul_T] using
      (hk ▸ u.isUnit : IsUnit (LaurentPolynomial.C r * LaurentPolynomial.T k)).map
        (eval₂ (RingHom.id ℤ) 1)
  refine ⟨hacyc, hr.unit, k, hu.trans ?_⟩
  rw [hk]
  congr 1
  show intLaurentToRatFunc (LaurentPolynomial.C r * LaurentPolynomial.T k) = _
  rw [intLaurentToRatFunc, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
  simp

/-- A complex over `ℤ[T;T⁻¹]` whose homology has orders `T - 1`, `Δ ≠ 0`, `1`, `1`, … is acyclic
over `ℚ(t)`, with torsion `± t ^ k * Δ / (t - 1)`. -/
theorem exists_sign_torsion_eq_div (C : BasedChainComplex ℤ[T;T⁻¹]) {Δ : ℤ[T;T⁻¹]} (hΔ : Δ ≠ 0)
    (h0 : fittingIdeal ℤ[T;T⁻¹] (C.Homology 0) = Ideal.span {T 1 - 1})
    (h1 : fittingIdeal ℤ[T;T⁻¹] (C.Homology 1) = Ideal.span {Δ})
    (h2 : ∀ i, 2 ≤ i → fittingIdeal ℤ[T;T⁻¹] (C.Homology i) = ⊤) :
    ∃ (h : (C.baseChange intLaurentToRatFunc).IsAcyclic) (ε : ℤˣ) (k : ℤ),
      h.torsion = ((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ k *
        (intLaurentToRatFunc Δ / (RatFunc.X - 1)) := by
  let δ : ℕ → ℤ[T;T⁻¹] := fun i => if i = 0 then T 1 - 1 else if i = 1 then Δ else 1
  have hδ : ∀ i, fittingIdeal ℤ[T;T⁻¹] (C.Homology i) = Ideal.span {δ i} := fun i => by
    rcases i with _ | _ | i
    · exact h0
    · exact h1
    · rw [h2 _ (by omega)]
      simp [δ]
  have hT : (T 1 : ℤ[T;T⁻¹]) - 1 ≠ 0 := fun h => by
    simpa using congrArg (eval₂ (RingHom.id ℤ) (-1)) h
  obtain ⟨h, ε, k, htor⟩ := exists_sign_torsion_eq_prod_orders C δ (fun i _ => hδ i)
    fun i _ => by rcases i with _ | _ | i <;> simp [δ, hT, hΔ]
  have hX : intLaurentToRatFunc (δ 0) = RatFunc.X - 1 := by
    simp [δ, intLaurentToRatFunc]
  refine ⟨h, ?_⟩
  rw [htor]
  rcases Nat.eq_zero_or_pos C.length with hlen | hlen
  · -- without a module in degree one `Δ` is a unit
    have : IsEmpty (Fin (C.rank 1)) := by
      rw [C.rank_eq_zero 1 (by omega)]
      infer_instance
    have hu : IsUnit Δ := by
      rw [← Ideal.span_singleton_eq_top, ← h1, fittingIdeal_of_subsingleton]
    obtain ⟨r, j, hrj⟩ := FiniteType.WKnot.exists_eq_C_mul_T_of_isUnit hu
    have hr : IsUnit r := by
      have h1 := ((hrj ▸ hu : IsUnit (LaurentPolynomial.C r * LaurentPolynomial.T j))).map
        (eval₂ (RingHom.id ℤ) 1)
      simpa [LaurentPolynomial.eval₂_C_mul_T] using h1
    obtain ⟨η, rfl⟩ := hr
    refine ⟨ε * η⁻¹, k - j, ?_⟩
    rw [hlen, zero_add, Finset.prod_range_one, hX, hrj, intLaurentToRatFunc, eval₂_C_mul_T,
      Units.val_zpow_eq_zpow_val, zero_add, pow_one, zpow_neg_one, Units.val_mul, Int.cast_mul,
      zpow_sub₀ RatFunc.X_ne_zero]
    rcases Int.units_eq_one_or η with rfl | rfl <;>
      simp [div_eq_mul_inv, mul_assoc, zpow_ne_zero, RatFunc.X_ne_zero]
  · refine ⟨ε, k, ?_⟩
    rw [← Finset.prod_subset (s₁ := Finset.range 2)
      (Finset.range_mono (by omega : 2 ≤ C.length + 1))
      (fun i _ hi => by
        have hi2 : 2 ≤ i := by simp at hi; omega
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        simp [δ]), Finset.prod_range_succ, Finset.prod_range_one, hX]
    simp [δ, div_eq_mul_inv, mul_comm]

end BasedChainComplex

end Canon
