/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SemifieldGroupRing
import Canon.Lemmas.Cluster.SemifieldSeed.Transport

/-!
# Seeds in a series of cluster algebras

Every skew-symmetrizable matrix is the exchange matrix of a seed over every semifield, and a
matrix of the same exchange type as that of a seed is the exchange matrix of a seed in the same
field whose cluster algebra has the same seeds up to renumbering of the labels.

## Main results

* `StandardForms.ClusterType.exists_seed`: seeds exist for all matrices and coefficients.
* `StandardForms.ClusterType.exists_transports_of_sameExchangeType`: seeds of equal exchange type.
-/

namespace StandardForms.ClusterType

open Cluster ClusterAlgebra Cluster.SemifieldSeed

attribute [local instance] CoefficientSemifield.isDomain_groupRing

section Existence

variable {P : Type*} [CoefficientSemifield P] {ι : Type*}

/-- A coefficient tuple and a skew-symmetrizable matrix, together with the variables of the field
of rational functions, make a seed. -/
theorem exists_seed (y : ι → P) (B : Matrix ι ι ℤ) (hB : B.IsSkewSymmetrizable) :
    ∃ S : SemifieldSeed P (AmbientField P ι) ι, S.y = y ∧ S.B = B := by
  refine ⟨⟨AmbientField.var, y, B, ?_, ?_, hB⟩, rfl, rfl⟩
  · exact (MvPolynomial.algebraicIndependent_X ι (MonoidAlgebra ℤ P)).map'
      (f := IsScalarTower.toAlgHom (MonoidAlgebra ℤ P) (MvPolynomial ι (MonoidAlgebra ℤ P))
        (AmbientField P ι))
      (IsFractionRing.injective (MvPolynomial ι (MonoidAlgebra ℤ P)) (AmbientField P ι))
  · refine eq_top_iff.2 fun z _ => ?_
    set K := Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) (AmbientField P ι)) ∪
        Set.range (AmbientField.var : ι → AmbientField P ι))
    have h : ∀ p : MvPolynomial ι (MonoidAlgebra ℤ P),
        algebraMap _ (AmbientField P ι) p ∈ K := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => exact Subfield.subset_closure (.inl ⟨a, rfl⟩)
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (Subfield.subset_closure (.inr ⟨i, rfl⟩))
    obtain ⟨a, b, -, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial ι (MonoidAlgebra ℤ P)) z
    exact div_mem (h a) (h b)

end Existence

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι κ : Type*}

/-- Renumbering the labels of a seed gives a seed. -/
theorem exists_transports_reindex (S : SemifieldSeed P F ι) (e : ι ≃ κ) :
    ∃ T : SemifieldSeed P F κ, Transports (AlgHom.id (MonoidAlgebra ℤ P) F) e S T := by
  refine ⟨⟨S.x ∘ e.symm, S.y ∘ e.symm, Matrix.reindex e e S.B,
    S.algebraicIndependent.comp _ e.symm.injective, ?_, ?_⟩, fun i => ?_, fun i => ?_, rfl⟩
  · rw [e.symm.surjective.range_comp]
    exact S.generates
  · obtain ⟨d, hd, h⟩ := S.skewSymmetrizable
    exact ⟨d ∘ e.symm, fun i => hd _, fun i j => h _ _⟩
  · simp
  · simp

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix of the exchange type of that of a seed is the exchange matrix of a seed in the same
field that is reached from the seed after a renumbering of the labels. -/
theorem exists_transports_of_sameExchangeType (S : SemifieldSeed P F ι) {C : Matrix κ κ ℤ}
    (h : SameExchangeType S.B C) :
    ∃ (e : ι ≃ κ) (T U : SemifieldSeed P F κ),
      Transports (AlgHom.id (MonoidAlgebra ℤ P) F) e S T ∧ Reachable T U ∧ U.B = C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨T, hT⟩ := exists_transports_reindex S e
  obtain ⟨U, hU, hUC⟩ := exists_reachable_B (S := T) (hT.B_eq ▸ he)
  exact ⟨e, T, U, hT, hU, hUC⟩

end StandardForms.ClusterType
