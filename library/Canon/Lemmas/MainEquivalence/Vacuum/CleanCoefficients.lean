import Canon.Lemmas.MainEquivalence.Frame.ClosedPoints
import Canon.Lemmas.MainEquivalence.Frame.IsotropicPoints
import Canon.Lemmas.MainEquivalence.Frame.WeightedCoefficients
import Canon.Lemmas.MainEquivalence.Vacuum.Clean

/-!
# Operators that meet a characteristic variety with coefficients

Let a field act on a module over the operators of weighted coordinates, and let the canonical form
vanish on its characteristic variety. Then the points with values in the ground field determine
where the operators meet the characteristic variety.

## Main results

* `WeightedCoordinates.partnerSymbol_withCoefficients_mem`
-/

noncomputable section

open MvPolynomial TensorProduct

universe u

/-- A homomorphism of polynomials after a change of coefficients. -/
theorem MvPolynomial.eval₂_comp_C_comp {σ R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : MvPolynomial σ S →+* T) (ι : R →+* S) (p : MvPolynomial σ R) :
    eval₂ ((f.comp C).comp ι) (fun i => f (X i)) p = f (map ι p) := by
  rw [← eval₂_map, eval₂_comp_C_X]

namespace DifferentialFrame

/-- The covector at the generic point of a component of the characteristic variety. -/
theorem isCharacteristic_mk {R D : Type*} [CommRing R] [Ring D] {n : ℕ}
    {Φ : DifferentialFrame R D n} {M : Type*} [AddCommGroup M] [Module D M]
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)} (hP : P ∈ Φ.characteristicPrimes M) :
    Φ.IsCharacteristic M ((Ideal.Quotient.mk P.asIdeal).comp C)
      fun i => Ideal.Quotient.mk P.asIdeal (X i) :=
  mem_characteristicPrimes_of_le hP fun t ht =>
    (eval₂_comp_C_X (Ideal.Quotient.mk P.asIdeal) t).trans (Ideal.Quotient.eq_zero_iff_mem.2 ht)

namespace WeightedCoordinates

section Values

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A} {B : Type*} [CommRing B] (q : R →+* B)
  (η : Fin n → B) {i : Fin n}

theorem eval₂_symbol_of_pos (hi : 0 < W.weight i) :
    eval₂ q η (W.symbol i) = η i - q (algebraMap A R (W.value i)) := by
  simp [symbol, hi]

theorem eval₂_symbol_of_nonpos (hi : ¬0 < W.weight i) :
    eval₂ q η (W.symbol i) = q (W.coord i) := by
  simp [symbol, hi]

theorem eval₂_partnerSymbol_of_pos (hi : 0 < W.weight i) :
    eval₂ q η (W.partnerSymbol i) = q (W.coord i) := by
  simp [partnerSymbol, hi]

theorem eval₂_partnerSymbol_of_nonpos (hi : ¬0 < W.weight i) :
    eval₂ q η (W.partnerSymbol i) = η i := by
  simp [partnerSymbol, hi]

end Values

variable {k R A : Type u} {D : Type*} [Field k] [CommRing R] [Algebra k R] [Field A] [Algebra k A]
  [Ring D] [Algebra k D] {n : ℕ} {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k)

theorem symbol_withCoefficients (i : Fin n) : (W.withCoefficients A).symbol i =
    map (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toRingHom (W.symbol i) := by
  have hw : (W.withCoefficients A).weight i = W.weight i := rfl
  have hv : (W.withCoefficients A).value i = algebraMap k A (W.value i) := rfl
  have hx : (W.withCoefficients A).coord i = 1 ⊗ₜ W.coord i := rfl
  by_cases hi : 0 < W.weight i
  · have h : algebraMap A (A ⊗[k] R) (algebraMap k A (W.value i)) =
        1 ⊗ₜ algebraMap k R (W.value i) := by
      rw [← IsScalarTower.algebraMap_apply]
      exact ((Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).commutes _).symm
    rw [symbol, symbol, hw, hv, if_pos hi, if_pos hi, map_sub, map_X, map_C, h]
    rfl
  · rw [symbol, symbol, hw, hx, if_neg hi, if_neg hi, map_C]
    rfl

theorem partnerSymbol_withCoefficients (i : Fin n) : (W.withCoefficients A).partnerSymbol i =
    map (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toRingHom (W.partnerSymbol i) := by
  have hw : (W.withCoefficients A).weight i = W.weight i := rfl
  have hx : (W.withCoefficients A).coord i = 1 ⊗ₜ W.coord i := rfl
  by_cases hi : 0 < W.weight i
  · rw [partnerSymbol, partnerSymbol, hw, hx, if_pos hi, if_pos hi, map_C]
    rfl
  · rw [partnerSymbol, partnerSymbol, hw, if_neg hi, if_neg hi, map_X]

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k R]
  (c : DerivedGeometry.CoordinateSystem k R (Fin n)) (hc : ∀ i r, Φ.der i r = c.deriv i r)
  {M : Type*} [AddCommGroup M] [Module (A ⊗[k] D) M]

include hc in
/-- **The intersection with coefficients in a field** is determined by the points with values in the
ground field. -/
theorem partnerSymbol_withCoefficients_mem
    (hM : ∀ (L : Type u) [Field L] [Algebra k L] (q : A ⊗[k] R →ₐ[k] L) (η : Fin n → L),
      (Φ.withCoefficients W.coeff_algebraMap A).IsCharacteristic M q.toRingHom η →
        ∀ δ : Derivation k L L, ∑ i, η i * δ (q (1 ⊗ₜ c.coord i)) = 0)
    {J : Finset (Fin n)} (hJ : ∀ j ∈ J, W.weight j ≤ 0)
    (h : ∀ (q : R →ₐ[k] k) (η : Fin n → k),
      (Φ.withCoefficients W.coeff_algebraMap A).IsCharacteristic M
        (Algebra.TensorProduct.productMap (AlgHom.id k A) ((Algebra.ofId k A).comp q)).toRingHom
          (fun i => algebraMap k A (η i)) →
      (∀ i, 0 < W.weight i → η i = W.value i) → (∀ i, W.weight i ≤ 0 → q (W.coord i) = 0) →
        (∀ j ∈ J, η j = 0) →
          (∀ i, 0 < W.weight i → q (W.coord i) = 0) ∧ ∀ i, W.weight i ≤ 0 → η i = 0)
    {P : PrimeSpectrum (MvPolynomial (Fin n) (A ⊗[k] R))}
    (hP : P ∈ (Φ.withCoefficients W.coeff_algebraMap A).characteristicPrimes M)
    (h0 : ∀ i, (W.withCoefficients A).symbol i ∈ P.asIdeal)
    (h1 : ∀ j ∈ J, (W.withCoefficients A).partnerSymbol j ∈ P.asIdeal) (i : Fin n) :
    (W.withCoefficients A).partnerSymbol i ∈ P.asIdeal := by
  let ι : R →ₐ[k] A ⊗[k] R := Algebra.TensorProduct.includeRight
  let Q := P.asIdeal.comap (map (σ := Fin n) ι.toRingHom)
  have hs (i) : W.symbol i ∈ Q := (congrArg (· ∈ P.asIdeal) (W.symbol_withCoefficients i)).mp (h0 i)
  have hp (i) : W.partnerSymbol i ∈ Q ↔ (W.withCoefficients A).partnerSymbol i ∈ P.asIdeal :=
    (congrArg (· ∈ P.asIdeal) (W.partnerSymbol_withCoefficients i)).to_iff.symm
  by_contra hi
  obtain ⟨q, η, hq, hqi⟩ := exists_eval₂_ne_zero (K := k) (P.isPrime.comap _) (mt (hp i).1 hi)
  have hη : (Φ.withCoefficients W.coeff_algebraMap A).IsCharacteristic M
      (Algebra.TensorProduct.productMap (AlgHom.id k A) ((Algebra.ofId k A).comp q)).toRingHom
        fun i => algebraMap k A (η i) := by
    refine IsCharacteristic.of_forall c hc hM (isCharacteristic_mk hP) fun t ht => ?_
    have h2 : map ι.toRingHom t ∈ P.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.1 ((eval₂_comp_C_comp _ _ t).symm.trans ht)
    have h3 := congrArg (algebraMap k A) (hq t h2)
    rw [map_zero, hom_eval₂] at h3
    refine Eq.trans ?_ h3
    congr 1
    exact RingHom.ext fun r => by simp
  obtain ⟨h2, h3⟩ := h q η hη (fun i hi => (sub_eq_zero.1
      ((eval₂_symbol_of_pos q.toRingHom η hi).symm.trans (hq _ (hs i)))).trans (q.commutes _))
    (fun i hi => (eval₂_symbol_of_nonpos q.toRingHom η hi.not_gt).symm.trans (hq _ (hs i)))
    fun j hj => (eval₂_partnerSymbol_of_nonpos q.toRingHom η (hJ j hj).not_gt).symm.trans
      (hq _ ((hp j).2 (h1 j hj)))
  by_cases hw : 0 < W.weight i
  · exact hqi ((eval₂_partnerSymbol_of_pos _ _ hw).trans (h2 i hw))
  · exact hqi ((eval₂_partnerSymbol_of_nonpos _ _ hw).trans (h3 i (not_lt.1 hw)))

end WeightedCoordinates

end DifferentialFrame

end
