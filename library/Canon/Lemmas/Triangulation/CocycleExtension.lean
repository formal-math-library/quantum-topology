/-
Simplicial cocycles of a triangulation extend to singular cocycles.
-/
import Canon.Lemmas.Triangulation.SimplicialCycle
import Canon.Lemmas.SingularCohomology.RealFinite
import Canon.Triangulation.FundamentalClass

/-!
# Extending simplicial cocycles to singular cocycles

A simplicial cocycle with values in a divisible group is the restriction to the simplices of a
singular cocycle.  The condition that a singular cochain restrict to the simplicial cochain `a`
and vanish on singular boundaries prescribes it on the sum of the simplicial chains and the
singular boundaries; it is well defined there, since a simplicial chain that is a singular
boundary is a simplicial boundary, on which `a` vanishes.

## Main results

* `TriangulationB.exists_singularCocycle_apply_toSSet_eq`: the extension.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X) {A : Type} [AddCommGroup A]
  [DivisibleBy A ℤ]

/-- **A simplicial cocycle with values in a divisible group extends to a singular cocycle.** -/
theorem exists_singularCocycle_apply_toSSet_eq {n : ℕ} (a : T.Simplex (n + 1) → A)
    (ha : ∀ s : T.Simplex (n + 2), ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • a (s.face i) = 0) :
    ∃ φ : singularCochain X A (n + 1),
      singularCoboundary ℤ X A (n + 1) φ = 0 ∧ ∀ q : T.Simplex (n + 1), φ q.toSSet = a q := by
  classical
  let j : (T.Simplex (n + 1) →₀ ℤ) →ₗ[ℤ] (singularChainComplexB ℤ X).X (n + 1) :=
    Finsupp.linearCombination ℤ fun q => singularSimplexChain ℤ q.toSSet
  let d := ((singularChainComplexB ℤ X).d (n + 2) (n + 1)).hom
  obtain ⟨θ, hθ⟩ := (Module.Baer.of_divisible A).exists_comp_eq (j.coprod d)
    ((Finsupp.linearCombination ℤ a).coprod 0) (by
      rintro ⟨c, w⟩ h
      have h' : j c + d w = 0 := h
      have hc : c = ∑ q : T.Simplex (n + 1), c q • Finsupp.single q (1 : ℤ) := by
        ext q
        simp
      have hjc : j c = ∑ q : T.Simplex (n + 1), c q • singularSimplexChain ℤ q.toSSet := by
        conv_lhs => rw [hc]
        simp only [j, map_sum, map_zsmul, Finsupp.linearCombination_single]
        exact Finset.sum_congr rfl fun q _ => congrArg _ (@one_smul ℤ _ _ (_) _)
      obtain ⟨m, hm⟩ := T.exists_boundary_eq_of_d_eq c (-w)
        ((map_neg d w).trans ((eq_neg_of_add_eq_zero_left h').symm.trans hjc))
      have hcA : Finsupp.linearCombination ℤ a c = 0 := by
        rw [hc, hm]
        simp only [map_sum, map_zsmul, Finsupp.linearCombination_single, one_smul, ha, smul_zero,
          Finset.sum_const_zero]
      simpa using hcA)
  obtain ⟨φ, hφ⟩ := (singularChainEval_bijective (X := X) (A := A) ℤ (n + 1)).2 θ
  refine ⟨φ, (singularChainEval_bijective ℤ (n + 2)).1 (LinearMap.ext fun w => ?_), fun q => ?_⟩
  · rw [← singularChainEval_d, hφ, map_zero, LinearMap.zero_apply]
    simpa [d] using DFunLike.congr_fun hθ (0, w)
  · rw [← singularChainEval_singularSimplexChain ℤ φ q.toSSet, hφ]
    simpa [j] using DFunLike.congr_fun hθ (Finsupp.single q 1, 0)

end TriangulationB
