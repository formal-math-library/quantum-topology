/-
Degrees of symmetric functions and stable families of symmetric polynomials.
-/
import Canon.Lemmas.SkeinStructure.Macdonald.SymmetricVariables
import Canon.Lemmas.SkeinStructure.SchurDegree
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldExpansion
import Canon.Lemmas.DAHA.TypeA.Stable.TorusExistence

/-!
# Degrees, dominance and stable families

The expansion in power sums keeps the degree, and the parts of different degrees are orthogonal.
A stable family of symmetric homogeneous Laurent polynomials is the family of values of one
homogeneous symmetric function.

## Main definitions

* `SkeinStructure.Macdonald.rowPotential ν`: a number that grows strictly in the dominance order.

## Main results

* `SkeinStructure.Macdonald.exists_projection_eq`: the lift of a stable family.
-/

noncomputable section

open MvPolynomial SymmetricFunction DAHA.TypeA

open SkeinStructure.Deformation (projection)

namespace SkeinStructure.Macdonald

variable {K : Type*} [Field K] {n : ℕ}

variable [CharZero K]

/-- The expansion of a Schur function keeps its degree. -/
theorem isWeightedHomogeneous_powerSumCoords_schur (a : YoungDiagram) :
    IsWeightedHomogeneous partWeight (powerSumCoords K (schur K a)) a.card := by
  rw [powerSumCoords_schur]
  exact fun α hα => isWeightedHomogeneous_powerSumExpansion a fun h => hα (by
    rw [rationalMap, coeff_map, h, map_zero])

/-- The expansion in power sums keeps the degree. -/
theorem isWeightedHomogeneous_powerSumCoords {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) :
    IsWeightedHomogeneous partWeight (powerSumCoords K f) d := by
  rw [← (schurBasis K).linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [map_smul, schurBasis_apply, smul_eq_C_mul, ← card_eq_of_repr_ne_zero hf
    (Finsupp.mem_support_iff.1 ha)]
  exact (isWeightedHomogeneous_powerSumCoords_schur a).C_mul _

/-- The inverse of the expansion keeps the degree. -/
theorem isWeightedHomogeneous_powerSumCoords_symm {g : MvPolynomial ℕ K} {d : ℕ}
    (hg : IsWeightedHomogeneous partWeight g d) :
    IsWeightedHomogeneous partWeight ((powerSumCoords K).symm g) d := by
  classical
  set f := (powerSumCoords K).symm g with hfg
  have hL : (powerSumCoords K).toLinearMap ∘ₗ weightedHomogeneousComponent partWeight d =
      weightedHomogeneousComponent partWeight d ∘ₗ (powerSumCoords K).toLinearMap := by
    refine (schurBasis K).ext fun a => ?_
    simp only [LinearMap.comp_apply, schurBasis_apply, AlgEquiv.toLinearMap_apply]
    rcases eq_or_ne a.card d with rfl | ha
    · rw [(isWeightedHomogeneous_schur K a).weightedHomogeneousComponent_same,
        (isWeightedHomogeneous_powerSumCoords_schur a).weightedHomogeneousComponent_same]
    · rw [(isWeightedHomogeneous_schur K a).weightedHomogeneousComponent_ne d ha.symm, map_zero,
        (isWeightedHomogeneous_powerSumCoords_schur a).weightedHomogeneousComponent_ne d ha.symm]
  have key : powerSumCoords K (weightedHomogeneousComponent partWeight d f) = g :=
    (LinearMap.congr_fun hL f).trans <| (congrArg (weightedHomogeneousComponent partWeight d)
      ((powerSumCoords K).apply_symm_apply g)).trans hg.weightedHomogeneousComponent_same
  rw [hfg, ← key, AlgEquiv.symm_apply_apply]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

omit [CharZero K] in
/-- Parts of different degrees are orthogonal. -/
theorem pairing_eq_zero_of_ne (q t : K) {f g : MvPolynomial ℕ K} {d e : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) (hg : IsWeightedHomogeneous partWeight g e)
    (h : d ≠ e) : pairing q t f g = 0 := by
  rw [pairing_apply]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [hg.coeff_eq_zero α fun e' => h ((hf (mem_support_iff.1 hα)).symm.trans e'), mul_zero]

omit [CharZero K] in
/-- The values of homogeneous polynomials in the power sums are homogeneous. -/
theorem powerVariables_mem_degreePart {g : MvPolynomial ℕ K} {d : ℕ}
    (hg : IsWeightedHomogeneous partWeight g d) :
    powerVariables K n g ∈ degreePart K n d := by
  have hX : ∀ (m k : ℕ), powerVariables K n (X m ^ k) ∈ degreePart K n ((k * (m + 1) : ℕ) : ℤ) := by
    intro m k
    induction k with
    | zero =>
      rw [pow_zero, map_one, Nat.zero_mul, Nat.cast_zero, ← map_one (algebraMap K (Laurent K n))]
      exact algebraMap_mem_degreePart 1
    | succ k ih =>
      rw [pow_succ, map_mul, Nat.add_mul, Nat.one_mul, Nat.cast_add]
      refine mul_mem_degreePart ih ?_
      rw [powerVariables, aeval_X]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mon, AddMonoidAlgebra.single_pow, one_pow]
      refine mon_mem_degreePart ?_
      simp [eps, ← Finset.mul_sum]
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [monomial_eq, map_mul, ← hg (mem_support_iff.1 hα), Finsupp.weight_apply,
    show powerVariables K n (C (coeff α g)) = algebraMap K _ (coeff α g) from
      (powerVariables K n).commutes _, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [Finsupp.prod, Finsupp.sum, map_prod]
  induction α.support using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero,
      ← map_one (algebraMap K (Laurent K n))]
    exact algebraMap_mem_degreePart 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add]
    exact mul_mem_degreePart (hX a _) ih

/-- The values of homogeneous symmetric functions are homogeneous. -/
theorem projection_mem_degreePart {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) :
    projection K n f ∈ degreePart K n d :=
  powerVariables_powerSumCoords (n := n) f ▸
    powerVariables_mem_degreePart (isWeightedHomogeneous_powerSumCoords hf)

/-- A symmetric homogeneous stable family comes from one symmetric function. -/
theorem exists_projection_eq {v : Kˣ} {ℓ d : ℕ} {φ : Family K}
    (h : IsStable ⊤ v ℓ 0 φ) (hd : ∀ n, ℓ ≤ n + 1 → φ n ∈ degreePart K n d) :
    ∃ F, IsWeightedHomogeneous partWeight F d ∧
      ∀ n, ℓ ≤ n + 1 → φ n = projection K n F := by
  classical
  obtain ⟨ψ, hψ, hφ⟩ := h
  have hlift : ∃ G, ∀ n, ψ n = projection K n G := by
    let S : Subring (Family K) :=
      (RingHom.pi fun n => (projection K n).toRingHom :
        MvPolynomial ℕ K →+* Family K).range
    have hle : stableFamilies ⊤ v 0 ≤ S := by
      refine Subring.closure_le.2 ?_
      rintro ψ ((⟨c, -, rfl⟩ | ⟨l, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact ⟨C c, funext fun n => (projection K n).commutes c⟩
      · refine ⟨(powerSumCoords K).symm (multiplier ((v : K) ^ 2)⁻¹ l), funext fun n => ?_⟩
        show projection K n _ = familySeries v l n
        rw [familySeries, coeff_symmetricSeries, ← powerVariables_powerSumCoords,
          AlgEquiv.apply_symm_apply]
      · exact absurd hj (Nat.not_lt_zero j)
    obtain ⟨G, hG⟩ := hle hψ
    exact ⟨G, fun n => (congrFun hG n).symm⟩
  obtain ⟨G, hG⟩ := hlift
  refine ⟨weightedHomogeneousComponent partWeight d G,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, fun n hn => ?_⟩
  have hφG : φ n = projection K n G := (hφ n hn).trans (hG n)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  by_cases ha : ∑ j, a j = (d : ℤ)
  · rw [hφG]
    conv_lhs => rw [← sum_weightedHomogeneousComponent partWeight G,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G)]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single d]
    · intro e _ he
      by_contra hne
      exact he (Nat.cast_injective ((sum_eq_of_mem_degreePart (projection_mem_degreePart
        (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) hne).symm.trans ha))
    · intro hmem
      rw [show weightedHomogeneousComponent partWeight d G = 0 by
        by_contra hne; exact hmem ((Set.Finite.mem_toFinset _).2 hne), map_zero]
      rfl
  · have h1 : (φ n).coeff a = 0 := by_contra fun hne =>
      ha (sum_eq_of_mem_degreePart (hd n hn) hne)
    have h2 : (projection K n (weightedHomogeneousComponent partWeight d G)).coeff a = 0 :=
      by_contra fun hne => ha (sum_eq_of_mem_degreePart (projection_mem_degreePart
        (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) hne)
    rw [h1, h2]

/-- The sum of the sums of the first rows. -/
def rowPotential (ν : YoungDiagram) : ℕ :=
  ∑ k ∈ Finset.range (ν.card + 1), ∑ i ∈ Finset.range k, ν.rowLen i

/-- Below a diagram in the dominance order the potential is at most its own, with equality only
at itself. -/
theorem rowPotential_le {ν μ : YoungDiagram} (h : DominanceLE ν μ) :
    rowPotential ν ≤ rowPotential μ ∧ (rowPotential μ ≤ rowPotential ν → ν = μ) := by
  obtain ⟨hc, hle⟩ := h
  have hc' : ν.card = μ.card := hc
  unfold rowPotential
  rw [hc']
  refine ⟨Finset.sum_le_sum fun k _ => hle k, fun hge => ?_⟩
  have heq := (Finset.sum_eq_sum_iff_of_le fun k _ => hle k).1
    (le_antisymm (Finset.sum_le_sum fun k _ => hle k) hge)
  have hrow : ∀ i < μ.card, ν.rowLen i = μ.rowLen i := fun i hi => by
    have h1 := heq i (Finset.mem_range.2 (by omega))
    have h2 := heq (i + 1) (Finset.mem_range.2 (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2
    omega
  have hlen : ∀ ρ : YoungDiagram, ρ.colLen 0 ≤ ρ.card := fun ρ => by
    rw [YoungDiagram.colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  refine TopologicalVertex.rowLen_injOn (n := μ.card) (hc' ▸ hlen ν) (hlen μ)
    fun i => hrow i i.2

/-- The dominance order is transitive. -/
theorem dominanceLE_trans {a b c : YoungDiagram} (h : DominanceLE a b) (h' : DominanceLE b c) :
    DominanceLE a c :=
  ⟨h.1.trans h'.1, fun k => (h.2 k).trans (h'.2 k)⟩

end SkeinStructure.Macdonald

end
