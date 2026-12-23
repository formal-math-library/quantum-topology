/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.ResidueRank
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.TruncationData

/-!
# Truncated characters of the simple modules of `C_1`

The ℓ-weight space of `m ∏ A (k, q ^ (ξ k + 1))^(-β k)` in the simple module with highest
monomial `m` has the dimension of the rank of a residue pairing: the weight is the geometric one
of the bipartite diagram, the exponents are those of `m`.

## Main statements

* `QuantumGroup.QuantumAffine.finrank_lWeightSpace_truncation`.
-/

open Cluster.ResidueRank

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ}

/-- **Truncated characters as residue ranks.** -/
theorem finrank_lWeightSpace_truncation (hC : C.IsFiniteType) (hd : C.IsSymmetric)
    {I₀ : Finset (Fin n)} (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q) (L : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) L]
    {m : Fin n × ℂˣ →₀ ℤ} (hm : HasTopMonomial C q (qCharacter C q L) m)
    (hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1) (β : Fin n → ℕ) :
    Module.finrank ℂ (lWeightSpace C q L
        (m - ∑ k, β k • aExponent C q k (q ^ (bipartiteHeight I₀ k + 1)))) =
      rank ℂ (geometricExponent (bipartiteEdges C I₀) (Finset.univ \ I₀)
          (truncationExponents q I₀ m) β) β
        (geometricWeight ℂ (truncationExponents q I₀ m) (bipartiteEdges C I₀) β) := by
  have hnn := nonneg_of_hasTopMonomial hC hq L hm
  set S := truncationData hC hd hI₀ hq hnn hsupp with hS
  have hl : ((variableList β S.targets).map Sigma.fst).Pairwise
      fun b a => a ∉ I₀ → b ∉ I₀ :=
    (pairwise_variableList β S.targets).imp fun {u v} h => by
      simpa [hS, truncationData] using h
  obtain ⟨eM, eP, hM, hP, h⟩ := finrank_lWeightSpace_eq_pairingRank hC hd hI₀ hq L hm β
    (D := fun i => S.den i * (Polynomial.X - Polynomial.C (S.ratio * S.point i)) ^ S.bound β)
    (fun i => by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      refine mul_ne_zero (S.den_eval i) (pow_ne_zero _ ?_)
      change S.point i - S.ratio * S.point i ≠ 0
      rw [← one_sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr S.ratio_ne_one.symm) (S.point_ne_zero i))
    (S.bound β) (nodup_variableList β S.targets) (mem_variableList β S.targets) hl
  refine h.trans (Eq.trans ?_ (S.finrank_range_pairingValue (γ := truncationExponents q I₀ m)
    (fun k => ?_) (fun k => (hM k).2) (fun k => (hP k).1) fun k => (hP k).2))
  · have hlist : LoopAction.listProjector Sigma.fst eM (variableList β S.targets) =
        ∏ v : Var β, Polynomial.aeval (MvPolynomial.X v) (eM v.1) := by
      rw [LoopAction.listProjector, ← List.prod_toFinset _ (nodup_variableList β S.targets),
        Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr
          (mem_variableList β S.targets v)]
    rw [hlist]
    rfl
  · rw [hS, truncationData_order]
    simp [truncationData]

end QuantumGroup.QuantumAffine
