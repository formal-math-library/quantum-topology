/-
Macdonald functions as the orthogonal family that is unitriangular in the monomial functions.
-/
import Canon.Lemmas.DAHA.TypeA.MacdonaldFamily
import Canon.Lemmas.Homfly.TorusKnot.FramingOperator
import Canon.Lemmas.SymmetricFunction.HomogeneousPolynomials

/-!
# Macdonald's definition of the Macdonald functions

The symmetric functions are the polynomials in `h₁, h₂, …`, and their values in `N` variables are
symmetric polynomials.  Macdonald defines his functions as the family that is orthogonal for the
scalar product with parameters and unitriangular in the monomial functions; for algebraically
independent parameters these are the Macdonald functions of the library.

## Main results

* `SymmetricFunction.forall_isMacdonaldFunction_iff`: Macdonald's definition.
-/

noncomputable section

open MvPolynomial SkeinStructure.Macdonald DAHA.TypeA
open Homfly.TorusKnot (powerSumVariables)

namespace SymmetricFunction

variable {K : Type*} [Field K] [CharZero K]

/-- The value of a symmetric function in finitely many variables, through power sums. -/
theorem powerSumVariables_powerSumCoords (N : ℕ) (F : MvPolynomial ℕ K) :
    powerSumVariables K N (powerSumCoords K F) = aeval (fun i => hsymm (Fin N) K (i + 1)) F := by
  refine AlgHom.congr_fun (φ₁ := (powerSumVariables K N).comp (powerSumCoords K).toAlgHom)
    (φ₂ := aeval fun i => hsymm (Fin N) K (i + 1)) (algHom_ext fun m => ?_) F
  have h : powerSumEquiv (X m) =
      completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) (m + 1) := by
    simp [powerSumEquiv, specializePowerSum]
  have hp : powerSumCoords K (X m) = rationalMap (powerSumEquiv (X m)) := by
    simp [powerSumCoords]
  rw [AlgHom.comp_apply, aeval_X, ← JacobiTrudi.completeHom_X_eq_hsymm,
    completeHom_eq_completeOfPowerSum]
  show powerSumVariables K N (powerSumCoords K (X m)) = _
  rw [hp, h]
  refine (ringHom_completeOfPowerSum
    ((powerSumVariables K N).toRingHom.comp rationalMap) _ _).trans ?_
  refine completeOfPowerSum_congr (fun j hj => ?_) _
  simp [powerSumVariables, Nat.sub_add_cancel hj]

/-- **Macdonald's definition.**  Let `q` and `t` be algebraically independent, let `p m` be the
power sum `p_(m+1)` written in `h₁, h₂, …`, and let `B` be the scalar product of the symmetric
functions with `⟨p_α, p_β⟩ = δ_(α,β) z_α ∏ (1 - q^(α_i)) / (1 - t^(α_i))`.  The symmetric functions
`P_μ` are the Macdonald functions of all diagrams `μ` if and only if they are orthogonal to each
other for `B` and `P_μ` is the monomial function `m_μ` plus a combination of `m_ν` with `ν < μ` in
the dominance order, in any number of variables. -/
theorem forall_isMacdonaldFunction_iff {q t : K} (h : AlgebraicIndependent ℚ ![q, t])
    {p : ℕ → MvPolynomial ℕ K}
    (hp : ∀ m N, aeval (fun i => hsymm (Fin N) K (i + 1)) (p m) = psum (Fin N) K (m + 1))
    {B : LinearMap.BilinForm K (MvPolynomial ℕ K)}
    (hB : ∀ α β : ℕ →₀ ℕ, B (α.prod fun m e => p m ^ e) (β.prod fun m e => p m ^ e) =
      if α = β then α.prod fun m e =>
        ((m + 1) ^ e * e.factorial : K) * ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e else 0)
    {P : YoungDiagram → MvPolynomial ℕ K} :
    (∀ μ, IsMacdonaldFunction q t μ (P μ)) ↔
      (∀ μ ν, μ ≠ ν → B (P μ) (P ν) = 0) ∧ ∀ μ, ∃ d : YoungDiagram →₀ K,
        (∀ ν ∈ d.support, ν ≠ μ ∧ ν.card = μ.card ∧
          ∀ k, ∑ i ∈ Finset.range k, ν.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i) ∧
        ∀ N, aeval (fun i => hsymm (Fin N) K (i + 1)) (P μ) =
          msymm _ K (YoungDiagram.toPartition ⟨μ, rfl⟩) +
            d.sum fun ν c => c • msymm _ K (YoungDiagram.toPartition ⟨ν, rfl⟩) := by
  have hpX : ∀ m, powerSumCoords K (p m) = X m := fun m =>
    Homfly.TorusKnot.eq_of_powerSumVariables_mul_alternant fun N => by
      rw [powerSumVariables_powerSumCoords, hp, powerSumVariables, aeval_X]
      rfl
  have hpair : ∀ F G, B F G = pairing q t (powerSumCoords K F) (powerSumCoords K G) := by
    have hprod : ∀ α : ℕ →₀ ℕ, (powerSumCoords K).symm (monomial α 1) =
        α.prod fun m e => p m ^ e := fun α => by
      rw [AlgEquiv.symm_apply_eq, Finsupp.prod, map_prod, monomial_eq, C_1, one_mul]
      exact Finset.prod_congr rfl fun m _ => by rw [map_pow, hpX]
    have hBp : B.compl₁₂ (powerSumCoords K).symm.toLinearMap (powerSumCoords K).symm.toLinearMap =
        pairing q t := by
      refine (basisMonomials ℕ K).ext fun α => (basisMonomials ℕ K).ext fun β => ?_
      rw [LinearMap.compl₁₂_apply, coe_basisMonomials, AlgEquiv.toLinearMap_apply,
        AlgEquiv.toLinearMap_apply, hprod, hprod, hB, pairing_monomial, coeff_monomial, one_mul]
      by_cases hαβ : α = β
      · rw [if_pos hαβ, if_pos hαβ.symm, mul_one, pairingWeight, cycleTypeCentralizer, Finsupp.prod,
          Finsupp.prod, Nat.cast_prod, Finsupp.prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun m _ => by simp [partRatio]
      · rw [if_neg hαβ, if_neg (Ne.symm hαβ), mul_zero]
    intro F G
    rw [← hBp, LinearMap.compl₁₂_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  constructor
  · refine fun hP => ⟨fun μ ν hne => ?_, fun μ => ?_⟩
    · rw [hpair]
      exact pairing_eq_zero_of_isMacdonaldFunction h hne (hP μ) (hP ν)
    · obtain ⟨d, hd, h'⟩ := exists_monomialSymmetric_expansion (F := powerSumCoords K (P μ))
        (μ := μ) fun n hn => by
          rw [powerVariables_powerSumCoords]
          exact coeff_projection_of_isMacdonaldFunction h (hP μ) hn
      exact ⟨d, fun ν hν => ⟨(hd ν hν).2, (hd ν hν).1⟩, fun N =>
        (powerSumVariables_powerSumCoords N (P μ)).symm.trans (h' N)⟩
  · rintro ⟨horth, hmon⟩ μ
    have hF : IsMacdonaldFamily q t fun μ => powerSumCoords K (P μ) := by
      refine ⟨fun μ ν hne => hpair _ _ ▸ horth μ ν hne, fun μ => ?_⟩
      obtain ⟨d, hd, h'⟩ := hmon μ
      exact ⟨d, fun ν hν => ⟨(hd ν hν).2, (hd ν hν).1⟩, fun N =>
        (powerSumVariables_powerSumCoords N (P μ)).trans (h' N)⟩
    simpa only [AlgEquiv.symm_apply_apply] using hF.isMacdonaldFunction h μ

end SymmetricFunction

end
