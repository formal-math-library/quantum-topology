import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.BaseValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.TransmutedPairs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenCartanConjugation

/-!
# The factors of the clasp and their expansions

With `D` the Cartan part of the R-matrix `R = D Θ⁻¹`, a full twist `R₂₁ R` of two legs is
`A D² B` for `A = R₂₁ D⁻¹ = D Θ₂₁⁻¹ D⁻¹` and `B = D⁻¹ R = Θ⁻¹`. Both factors and their inverses
are sums over the exponent vectors of transmuted pairs of the even monomials, of weight `μ` for `A`
and `-μ` for `B`, and each pair lies in the square of the mixed form.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main definitions

* `Canon.FormalQuantumGroup.upperClaspFactor`, `lowerClaspFactor`: the factors `A` and `B`.

## Main results

* `Canon.FormalQuantumGroup.claspBead_eq`: the clasp in these factors.
* `Canon.FormalQuantumGroup.IsStandardData.exists_isPairExpansion_lowerClaspFactor`,
  `exists_isPairExpansion_lowerClaspFactor_inv`, `exists_isPairExpansion_upperClaspFactor`,
  `exists_isPairExpansion_upperClaspFactor_inv`: the expansions.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open PowerSeries (X)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

section Factors

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {n : ℕ}

variable (h : IsStandardData D d w)

/-- The factor `R₂₁ D⁻¹` of the clasp. -/
def upperClaspFactor : (RootPower D.a d 2)ˣ :=
  Units.map (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toMonoidHom
    (rootRMatrix h) * (cartanUnit D d)⁻¹

/-- The factor `D⁻¹ R` of the clasp. -/
def lowerClaspFactor : (RootPower D.a d 2)ˣ :=
  (cartanUnit D d)⁻¹ * rootRMatrix h

/-- A clasp is the product of the square of the Cartan part with the two factors. -/
theorem claspBead_eq {p q : Fin n} (hpq : p ≠ q) :
    claspBead h p q = Units.map (rootPlace D.a d (pairLeg hpq)).toMonoidHom
      (upperClaspFactor h * cartanUnit D d ^ 2 * lowerClaspFactor h) := by
  rw [show upperClaspFactor h * cartanUnit D d ^ 2 * lowerClaspFactor h =
      Units.map (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toMonoidHom
        (rootRMatrix h) * rootRMatrix h by
    rw [upperClaspFactor, lowerClaspFactor, sq]; group]
  refine Units.ext ?_
  rw [claspBead, map_mul, Units.val_mul, Units.val_mul, coe_legBead_of_ne h hpq.symm,
    coe_legBead_of_ne h hpq]
  simp only [Units.coe_map, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, RingHom.coe_coe, rootPlace_rootPlace]
  congr 3
  ext i
  fin_cases i <;> rfl

/-- The lower factor is the inverse of the quasi-R-matrix. -/
theorem coe_lowerClaspFactor :
    (lowerClaspFactor h : RootPower D.a d 2) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k)
        (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1)) := by
  rw [lowerClaspFactor, Units.val_mul, coe_rootRMatrix, rMatrixSeries, map_mul, map_mul,
    ← mul_assoc]
  exact (congrArg (· * _) (cartanUnit D d).inv_val).trans (one_mul _)

/-- The inverse of the lower factor is the quasi-R-matrix. -/
theorem coe_lowerClaspFactor_inv :
    ((lowerClaspFactor h)⁻¹ : (RootPower D.a d 2)ˣ).val =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRMatrix D.a d w)) := by
  rw [lowerClaspFactor, mul_inv_rev, inv_inv, Units.val_mul, coe_rootRMatrix_inv, rMatrixInvSeries,
    map_mul, map_mul, mul_assoc]
  exact (congrArg (_ * ·) (cartanUnit D d).inv_val).trans (mul_one _)

end Factors

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w)

/-- The upper factor is the lower one with the legs exchanged, conjugated by the Cartan part. -/
theorem upperClaspFactor_eq :
    upperClaspFactor h = cartanUnit D d *
      Units.map (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toMonoidHom
        (lowerClaspFactor h) * (cartanUnit D d)⁻¹ := by
  have hD : Units.map (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toMonoidHom
      (cartanUnit D d) = cartanUnit D d :=
    Units.ext h.rootPlace_swap_cartanUnit
  rw [lowerClaspFactor, map_mul, map_inv, hD, upperClaspFactor]
  group

include h in
/-- Elements of the parts of the positive half at the weights of the exponent vectors tend to
zero. -/
theorem finite_not_X_pow_smul {c : (Fin w.length → ℕ) → FormalQuantumGroup D.a d}
    (hc : ∀ n, c n ∈ positiveHalfPart D d w (∑ r, n r • D.wordRoot w r)) (N : ℕ) :
    {n | ¬ ∃ y, rootLeg D.a d (0 : Fin 1) (c n) = (X : PowerSeries ℂ) ^ N • y}.Finite := by
  refine (finite_termIndex_le (D := D) (w := w) N).subset fun n hn ↦
    show termIndex D w n ≤ N from not_lt.1 fun hlt ↦ hn ?_
  obtain ⟨y, -, ey⟩ := exists_rootLeg_eq_rootPochhammer_smul h n (hc n)
  obtain ⟨u, hu⟩ := (pow_dvd_pow (X : PowerSeries ℂ)
    (show N ≤ 2 * termIndex D w n by omega)).trans (X_pow_dvd_rootPochhammer ℂ _)
  exact ⟨u • y, by rw [ey, hu, smul_smul]⟩

namespace IsStandardData


include h in
/-- The monomials of opposite weights of an exponent vector form a transmuted pair. -/
theorem isTransmutedPair_monomial (n : Fin w.length → ℕ) :
    IsTransmutedPair (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
      (-∑ r, n r • D.wordRoot w r)
      (rootLeg D.a d 0 (pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)))
      (rootLeg D.a d 0 (formalParameterHom (halfScale D n) • pbwMonomial D d w 0 0 n)) := by
  set μ := ∑ r, n r • D.wordRoot w r with hμ
  set F : PBWIndex w := (n, 0, 0)
  set E : PBWIndex w := (0, 0, n)
  have hF : evenMonomial D d w F = pbwMonomial D d w n 0 0 := evenMonomial_cartan_zero D d w n 0
  have hE : evenMonomial D d w E = pbwMonomial D d w 0 0 n := evenMonomial_cartan_zero D d w 0 n
  have wF : pbwWeight D F = -μ := by simp [F, pbwWeight, hμ]
  have wE : pbwWeight D E = - -μ := by simp [E, pbwWeight, hμ]
  have h0 : ∀ e, qFactorialRoot e 0 = 1 := fun e ↦ Finset.prod_range_zero _
  have hS : pbwScaleRoot D F = pbwScaleRoot D E := by simp [F, E, pbwScaleRoot, h0]
  have hc : parameterHom (halfScale D n) = pbwScaleRoot D F * pbwScaleRoot D E := by
    rw [hS, ← sq, pbwScaleRoot_sq]
    simp [E, pbwScale, halfScale, qPochhammer]
  have hlK : rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w n 0 0 * K D.a d (-μ)) *
      rootLeg D.a d 0 (K D.a d (-μ)) =
        rootLeg D.a d 0 (evenMonomial D d w F) * rootLeg D.a d 0 (K D.a d (-μ + -μ)) := by
    rw [← map_mul, mul_assoc, K_mul_K, map_mul, hF]
  have hr : rootLeg D.a d (0 : Fin 1) (formalParameterHom (halfScale D n) •
      pbwMonomial D d w 0 0 n) =
        parameterHom (halfScale D n) • rootLeg D.a d 0 (evenMonomial D d w E) := by
    rw [rootLeg_smul, hE]; rfl
  refine ⟨?_, ?_, pbwScaleRoot D F • rootLeg D.a d 0 (pbwMonomial D d w n 0 0 * K D.a d (-μ)),
    pbwScaleRoot D E • rootLeg D.a d 0 (evenMonomial D d w E), ?_, ?_, fun m β ↦ ?_⟩
  · rw [hlK, ← add_zero (-μ), ← wF]
    exact mul_mem_weightSpan_of_gen h.rootLeg_evenMonomial_mul_mem
      (Submodule.subset_span ⟨⟨F, rfl⟩, rfl⟩) (h.K_add_self_mem_weightSpan _)
  · rw [hr, ← wE]
    exact (weightSpan _ _ _).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range)
      (Submodule.subset_span ⟨⟨E, rfl⟩, rfl⟩)
  · rw [smul_mul_assoc, hlK, ← smul_mul_assoc, ← add_zero (-μ), ← wF]
    exact mul_mem_weightLattice_of_gen h.smul_rootLeg_evenMonomial_mul_mem
      (Submodule.subset_span ⟨⟨F, rfl⟩, rfl⟩) (h.K_add_self_mem_weightLattice _)
  · rw [← wE]
    exact Submodule.subset_span ⟨⟨E, rfl⟩, rfl⟩
  · simp only [hr, map_smul, LinearMap.smul_apply, smul_smul, hc]
    rw [mul_comm]

include h in
/-- The product over roots of signed divided and scaled divided root vectors is a transmuted
pair. -/
theorem isTransmutedPair_prod_map (c : Fin w.length → ℤ[T;T⁻¹]) (n : Fin w.length → ℕ) :
    ∀ L : List (Fin w.length),
      IsTransmutedPair (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
        (-(L.map fun r ↦ n r • D.wordRoot w r).sum)
        (rootLeg D.a d 0 (L.map fun r ↦
          formalParameterHom (c r) • dividedRootF D d w r (n r)).prod)
        (rootLeg D.a d 0 (L.map fun r ↦ scaledRootE D d w r (n r)).prod)
  | [] => by
    have := h.isTransmutedPair_monomial 0
    simpa [pbwMonomial_zero, formalParameterHom_halfScale_zero, K_zero_eq_one] using this
  | r :: L => by
    have hr := (h.isTransmutedPair_monomial (Pi.single r (n r))).smul (c r)
    rw [pbwMonomial_single_F, mul_assoc, K_mul_K, sum_single_smul_wordRoot, add_neg_cancel,
      K_zero_eq_one, mul_one, smul_pbwMonomial_single_E] at hr
    have := hr.mul h.coe_scaling (isRootWeight_evenMonomial h) h.rootLeg_evenMonomial_mul_mem
      h.smul_rootLeg_evenMonomial_mul_mem (isTransmutedPair_prod_map c n L)
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, neg_add, map_mul, rootLeg_smul,
      parameterHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this

variable {g : (Fin w.length → ℕ) → I →₀ ℤ} {l r : (Fin w.length → ℕ) → FormalQuantumGroup D.a d}
  {x : RootPower D.a d 2}

include h in
/-- Exchanging the legs and conjugating by the Cartan part takes an expansion in transmuted pairs
to one of opposite weights. -/
theorem isPairExpansion_swap_conj
    (hx : IsPairExpansion (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) g
      (fun n ↦ rootLeg D.a d 0 (l n)) (fun n ↦ rootLeg D.a d 0 (r n)) x) :
    IsPairExpansion (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) (fun n ↦ -g n)
      (fun n ↦ rootLeg D.a d 0 (r n * K D.a d (g n)))
      (fun n ↦ rootLeg D.a d 0 (K D.a d (-g n) * l n))
      (cartanUnit D d * rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) x *
        (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2)) := by
  refine ⟨fun n ↦ ?_, fun N ↦ ?_, ?_⟩
  · simpa only [map_mul] using (hx.pair n).swap h.coe_scaling (isRootWeight_evenMonomial h)
      h.rootLeg_evenMonomial_mul_mem h.smul_rootLeg_evenMonomial_mul_mem
      h.K_add_self_mem_weightSpan h.K_add_self_mem_weightLattice
  · refine (hx.null N).subset fun n hn ↦ ⟨fun ⟨y, hy⟩ ↦ hn.2 ?_, fun ⟨y, hy⟩ ↦ hn.1 ?_⟩
    · exact ⟨rootLeg D.a d 0 (K D.a d (-g n)) * y, by rw [map_mul, hy, mul_smul_comm]⟩
    · exact ⟨y * rootLeg D.a d 0 (K D.a d (g n)), by rw [map_mul, hy, smul_mul_assoc]⟩
  · have hm := hx.hasAdicSum.map
      (LinearMap.mulLeft (PowerSeries ℂ) (cartanUnit D d : RootPower D.a d 2) ∘ₗ
        LinearMap.mulRight (PowerSeries ℂ) (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) ∘ₗ
          (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap)
    convert hm using 1
    · funext n
      obtain ⟨hl, hr⟩ := (hx.pair n).isRootWeight (isRootWeight_evenMonomial h)
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply, map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero,
        rootPlace_swap_one]
      rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq,
        ← mul_assoc]
      exact (h.cartanFactor_conj_pair hr hl).symm
    · simp [mul_assoc]

include h in
/-- The lower factor is a sum of transmuted pairs of weights `-μ` of the mixed form. -/
theorem exists_isPairExpansion_lowerClaspFactor :
    ∃ l r : (Fin w.length → ℕ) → FormalQuantumGroup D.a d,
      (∀ n, l n ∈ mixedLattice D d w ∧ r n ∈ mixedLattice D d w) ∧
      IsPairExpansion (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
        (fun n ↦ -∑ i, n i • D.wordRoot w i)
        (fun n ↦ rootLeg D.a d 0 (l n)) (fun n ↦ rootLeg D.a d 0 (r n))
        (lowerClaspFactor h) := by
  set L := List.finRange w.length with hL
  have hμ : ∀ n : Fin w.length → ℕ,
      (L.map fun r ↦ n r • D.wordRoot w r).sum = ∑ r, n r • D.wordRoot w r := fun n ↦ by
    rw [hL, ← List.ofFn_eq_map, List.sum_ofFn]
  set c : (Fin w.length → ℕ) → Fin w.length → ℤ[T;T⁻¹] := fun n r ↦ (-1) ^ n r *
    T ((D.d (w.get r) : ℤ) * (((n r).choose 2 : ℤ) - ((n r + 1).choose 2 : ℤ)))
  have hc : ∀ n r, formalParameterHom (c n r) = (-1 : PowerSeries ℂ) ^ n r *
      ((q d (w.get r) ^ (((n r).choose 2 : ℤ) - ((n r + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) :
        PowerSeries ℂ) := fun n r ↦ by
    simp only [c, map_mul, map_pow, map_neg, map_one, formalParameterHom_T_mul h.coe_scaling]
  refine ⟨fun n ↦ (L.map fun r ↦ formalParameterHom (c n r) • dividedRootF D d w r (n r)).prod,
    fun n ↦ (L.map fun r ↦ scaledRootE D d w r (n r)).prod, fun n ↦ ⟨?_, ?_⟩, fun n ↦
      ?_, fun N ↦ ?_, ?_⟩
  · simpa only [hc] using (prod_map_dividedRootF_mem h (fun _ m ↦ m)
      (fun _ m ↦ (m.choose 2 : ℤ) - ((m + 1).choose 2 : ℤ)) n L).1
  · exact positiveHalfPart_le_mixedLattice _ (prod_map_scaledRootE_mem h n L)
  · have := h.isTransmutedPair_prod_map (c n) n L
    rwa [hμ] at this
  · refine (finite_not_X_pow_smul h (fun n ↦ ?_) N).subset fun n hn ↦ hn.2
    rw [← hμ]
    exact prod_map_scaledRootE_mem h n L
  · rw [coe_lowerClaspFactor]
    have := h.hasAdicSum_quasiRMatrix_inv.2
    simp only [List.ofFn_eq_map, prod_map_rootLeg_mul, ← hc] at this
    simpa only [rootPlace_singleLeg_rootLeg] using this

include h in
/-- The inverse of the lower factor is a sum of transmuted pairs of weights `-μ` of the mixed
form. -/
theorem exists_isPairExpansion_lowerClaspFactor_inv :
    ∃ l r : (Fin w.length → ℕ) → FormalQuantumGroup D.a d,
      (∀ n, l n ∈ mixedLattice D d w ∧ r n ∈ mixedLattice D d w) ∧
      IsPairExpansion (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
        (fun n ↦ -∑ i, n i • D.wordRoot w i)
        (fun n ↦ rootLeg D.a d 0 (l n)) (fun n ↦ rootLeg D.a d 0 (r n))
        (↑(lowerClaspFactor h)⁻¹ : RootPower D.a d 2) := by
  obtain ⟨z, hz⟩ := h.exists_quasiRMatrix_monomial_expansion
  refine ⟨fun n ↦ formalParameterHom (z n) •
      (pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)),
    fun n ↦ formalParameterHom (halfScale D n) • pbwMonomial D d w 0 0 n,
    fun n ↦ ⟨?_, ?_⟩, fun n ↦ ?_, fun N ↦ ?_, ?_⟩
  · exact Submodule.smul_mem _ (⟨_, z n, rfl⟩ : ↥formalParameterHom.range)
      (h.mul_K_mem_mixedLattice _ (pbwMonomial_mem_mixedLattice n))
  · exact positiveHalf_le_mixedLattice (Submodule.subset_span ⟨n, rfl⟩)
  · rw [rootLeg_smul]
    exact (h.isTransmutedPair_monomial n).smul (z n)
  · exact (finite_not_X_pow_smul h smul_pbwMonomial_mem_positiveHalfPart N).subset fun n hn ↦ hn.2
  · rw [coe_lowerClaspFactor_inv]
    simpa only [rootPlace_singleLeg_rootLeg] using hz

include h in
/-- The upper factor is a sum of transmuted pairs of weights `μ` of the mixed form. -/
theorem exists_isPairExpansion_upperClaspFactor :
    ∃ l r : (Fin w.length → ℕ) → FormalQuantumGroup D.a d,
      (∀ n, l n ∈ mixedLattice D d w ∧ r n ∈ mixedLattice D d w) ∧
      IsPairExpansion (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
        (fun n ↦ ∑ i, n i • D.wordRoot w i)
        (fun n ↦ rootLeg D.a d 0 (l n)) (fun n ↦ rootLeg D.a d 0 (r n))
        (upperClaspFactor h) := by
  obtain ⟨l, r, hm, hx⟩ := h.exists_isPairExpansion_lowerClaspFactor
  have := h.isPairExpansion_swap_conj hx
  simp only [neg_neg] at this
  rw [upperClaspFactor_eq]
  exact ⟨_, _, fun n ↦ ⟨h.mul_K_mem_mixedLattice _ (hm n).2,
    h.K_mul_mem_mixedLattice _ (hm n).1⟩, this⟩

include h in
/-- The inverse of the upper factor is a sum of transmuted pairs of weights `μ` of the mixed
form. -/
theorem exists_isPairExpansion_upperClaspFactor_inv :
    ∃ l r : (Fin w.length → ℕ) → FormalQuantumGroup D.a d,
      (∀ n, l n ∈ mixedLattice D d w ∧ r n ∈ mixedLattice D d w) ∧
      IsPairExpansion (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
        (fun n ↦ ∑ i, n i • D.wordRoot w i)
        (fun n ↦ rootLeg D.a d 0 (l n)) (fun n ↦ rootLeg D.a d 0 (r n))
        (↑(upperClaspFactor h)⁻¹ : RootPower D.a d 2) := by
  obtain ⟨l, r, hm, hx⟩ := h.exists_isPairExpansion_lowerClaspFactor_inv
  have := h.isPairExpansion_swap_conj hx
  simp only [neg_neg] at this
  rw [upperClaspFactor_eq, mul_inv_rev, mul_inv_rev, inv_inv, ← map_inv, ← mul_assoc]
  exact ⟨_, _, fun n ↦ ⟨h.mul_K_mem_mixedLattice _ (hm n).2,
    h.K_mul_mem_mixedLattice _ (hm n).1⟩, this⟩

end IsStandardData

end Canon.FormalQuantumGroup

end
