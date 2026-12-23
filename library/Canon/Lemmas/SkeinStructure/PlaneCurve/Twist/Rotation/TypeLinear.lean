/-
Series of the cuts of given types from the series of symmetric functions.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Homogeneous
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Rotation
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.ShrinkInverse

/-!
# The series of the cuts are linear in the series of symmetric functions

For a nilpotent operator the type of a cut below gives its dimension, and a function of the
operator invariant under conjugation is additive in the type.  So the swap and the rotation make
the series of the cuts of given types combinations of the Schur coefficients of the series of
symmetric functions, with coefficients depending only on the degree and the types.

## Main results

* `SkeinStructure.PlaneCurve.exists_addMonoidHom_blockProd`
* `SkeinStructure.PlaneCurve.exists_orbitSeries_typeCut_eq`
-/

open Set Module Polynomial
open SkeinStructure.Constructible
open SymmetricFunction (complete partWeight)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The type below a nilpotent cut gives its dimension. -/
theorem exists_typeCutSet_inter_finrank_eq (n : ℕ) (x : MvPolynomial ℕ ℤ) :
    ∃ k, ∀ (a : End ℂ (Fin n → ℂ)) η y, IsNilpotent a →
      typeCutSet a η x y ∩ {U | finrank ℂ U = k} = typeCutSet a η x y := by
  classical
  refine ⟨if h : ∃ k, MvPolynomial.IsWeightedHomogeneous partWeight x k then h.choose else 0,
    fun a η y ha => inter_eq_left.2 fun U ⟨_, h2, h3, _⟩ => ?_⟩
  have hU := h3 ▸ isWeightedHomogeneous_blockProd isWeightedHomogeneous_completeFn (a.restrict h2)
  have hhom : ∃ k, MvPolynomial.IsWeightedHomogeneous partWeight x k := ⟨_, hU⟩
  obtain ⟨m, L, b, hL, hb⟩ :=
    exists_stringBasis (a.restrict h2) (Module.End.isNilpotent.restrict h2 ha)
  rw [dif_pos hhom]
  refine MvPolynomial.IsWeightedHomogeneous.inj_right ?_ hU hhom.choose_spec
  rw [← h3, blockProd_stringBasis _ hL b hb, Finset.prod_ne_zero_iff]
  intro i _
  simp [complete, (hL i).ne']

/-- A conjugation invariant function of a nilpotent operator is additive in the type. -/
theorem exists_addMonoidHom_blockProd (n : ℕ) (ψ : End ℂ (Fin n → ℂ) → ℤ)
    (hψ : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ) a,
      ψ (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) = ψ a) :
    ∃ L : MvPolynomial ℕ ℤ →+ ℤ, ∀ a, IsNilpotent a →
      L (blockProd (fun k => complete ℤ k) a) = ψ a := by
  classical
  let v : (ℕ →₀ ℕ) → ℤ := fun m =>
    if h : ∃ a, IsNilpotent a ∧ blockProd (fun k => complete ℤ k) a = MvPolynomial.monomial m 1
    then ψ h.choose else 0
  refine ⟨((MvPolynomial.basisMonomials ℕ ℤ).constr ℤ v).toAddMonoidHom, fun a ha => ?_⟩
  obtain ⟨m, L, b, hL, hb⟩ := exists_stringBasis a ha
  have hmon : blockProd (fun k => complete ℤ k) a =
      MvPolynomial.monomial (∑ i, Finsupp.single (L i - 1) 1) 1 := by
    rw [blockProd_stringBasis _ hL b hb, MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun i _ => by simp [complete, (hL i).ne', MvPolynomial.X]
  set s := ∑ i, Finsupp.single (L i - 1) 1
  have h : ∃ a, IsNilpotent a ∧
      blockProd (fun k => complete ℤ k) a = MvPolynomial.monomial s 1 := ⟨a, ha, hmon⟩
  rw [hmon, LinearMap.toAddMonoidHom_coe,
    show (MvPolynomial.monomial s (1 : ℤ)) = MvPolynomial.basisMonomials ℕ ℤ s by simp,
    Basis.constr_basis]
  obtain ⟨hb', hc⟩ := h.choose_spec
  obtain ⟨e, he⟩ := exists_conj_of_blockProd_eq ha hb' (hmon.trans hc.symm)
  simp only [v, dif_pos h]
  rw [← hψ e a]
  congr 1
  refine LinearMap.ext fun w => ?_
  simpa using (he (e.symm w)).symm

/-- **The series of the cuts of given types are linear in the series of symmetric functions.** -/
theorem exists_orbitSeries_typeCut_eq (n k : ℕ) (x y : MvPolynomial ℕ ℤ) :
    ∃ c : YoungDiagram →₀ PowerSeries ℤ, ∀ W : Polynomial (PowerSeries ℂ), W.Monic →
      W.map PowerSeries.constantCoeff = Polynomial.X ^ n →
      orbitSeries (fun _ a η => subspaceChi (typeCutSet a η x y ∩ {U | finrank ℂ U = k})) W =
        c.sum fun μ r => r * schurSeries μ (symSeries W) := by
  let ψ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → ℤ := fun d a =>
    subspaceChi (typeCutSet a 0 y x ∩ {U | finrank ℂ U + k = d})
  have hψ : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a,
      ψ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) = ψ d a := fun d e a => by
    simpa only [ψ, LinearMap.zero_comp] using
      subspaceChi_typeCutSet_inter_conj e a 0 y x (fun r => r + k = d)
  obtain ⟨L, hL⟩ := exists_addMonoidHom_blockProd n (ψ n) (hψ n)
  obtain ⟨C, hC⟩ := exists_map_eq_sum_schurSeries_shrinkSeries n L
  refine ⟨(PowerSeries.X ^ k : PowerSeries ℤ) • C, fun W hW h0 => ?_⟩
  have hn : W.natDegree = n := by
    rw [← hW.natDegree_map PowerSeries.constantCoeff, h0, natDegree_X_pow]
  subst hn
  have hsym := symSeries_eq_shrinkSeries W hW
  rw [orbitSeries_lowerCut_eq W hW, Finsupp.sum_smul_index' (by simp)]
  simp only [smul_eq_mul, mul_assoc]
  rw [← Finsupp.mul_sum, hsym, ← hC (typeSeries W) fun l μ hμ => by
    rw [← hsym]
    exact repr_coeff_symSeries_eq_zero W hW l μ hμ]
  congr 1
  ext l
  obtain ⟨N, m, a, η, hchar, hsum⟩ := exists_coeff_orbitSeries_eq_sum W hW l
  rw [PowerSeries.coeff_mk, typeSeries, hsum (fun d a _ => ψ d a) fun d e a _ => hψ d e a,
    hsum (fun _ a _ => blockProd (fun j => complete ℤ j) a)
      (fun d e a _ => blockProd_of_linearEquiv _ e fun v => by simp), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hL _ ⟨W.natDegree, ?_⟩]
  simpa [hchar i, h0] using LinearMap.aeval_self_charpoly (a i)

end SkeinStructure.PlaneCurve

end
