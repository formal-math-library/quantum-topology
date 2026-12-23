/-
The decomposition of the tensor product of two irreducible representations of `U_h(sl₂)`.
-/
import Canon.Lemmas.RepresentationRing.Character
import Canon.Lemmas.RepresentationRing.Decomposition

/-!
# The Clebsch–Gordan decomposition

The multiplicities of a decomposition of a representation of `U_h(sl₂)` into modules `V_k` are
determined by the ranks of its weight spaces.  For `V_m ⊗ V_n` they give the factors `V_|m - n|`,
`V_(|m - n| + 2)`, …, `V_(m + n)`.

## Main results

* `ComparisonTheorems.RepresentationRing.multiplicities_unique`: uniqueness of the multiplicities.
* `ComparisonTheorems.RepresentationRing.clebschGordan`: the decomposition of `V_m ⊗ V_n`.
-/

open PowerSeries TensorProduct QuantumSl2 QuantumSl2.UhRibbon

open scoped DirectSum

noncomputable section

namespace ComparisonTheorems.RepresentationRing

/-- The operator of `H` in the coordinates of a finite product of modules `V_n`. -/
theorem apply_op_H {M : FinRep} {ι : Type*} {n : ι → ℕ} (Φ : M ≃ₗ[Uh] ((i : ι) → irrep (n i)))
    (x : M) (i : ι) : Φ (op M .H x) i = (repGen (n i) (0, .H)).mulVec (Φ x i) :=
  (congrFun (map_smul Φ (gen 0 .H : Uh) x) i).trans (op_irrep (n i) .H (Φ x i))

/-- Two isomorphisms of a representation with finite products of modules `V_n` have the same factors
up to a permutation. -/
theorem exists_equiv_of_pi_irrep {M : FinRep} {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ι → ℕ}
    {m : κ → ℕ} (Φ : M ≃ₗ[Uh] ((i : ι) → irrep (n i))) (Ψ : M ≃ₗ[Uh] ((i : κ) → irrep (m i))) :
    ∃ σ : ι ≃ κ, ∀ i, m (σ i) = n i :=
  exists_equiv_summands (Φ.restrictScalars ℚ⟦X⟧) (Ψ.restrictScalars ℚ⟦X⟧) (apply_op_H Φ)
    (apply_op_H Ψ)

/-- **Uniqueness of the multiplicities** of a decomposition of a representation into modules
`V_k`. -/
theorem multiplicities_unique {M : FinRep} {c c' : ℕ →₀ ℕ}
    (Φ : M ≃ₗ[Uh] ⨁ k, (Fin (c k) → irrep k)) (Ψ : M ≃ₗ[Uh] ⨁ k, (Fin (c' k) → irrep k)) :
    c = c' := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_pi_irrep (Φ.trans (directSumEquivPi Uh (fun k => irrep k) c))
    (Ψ.trans (directSumEquivPi Uh (fun k => irrep k) c'))
  ext k
  rw [← card_factors c k, ← card_factors c' k]
  exact Nat.card_congr (σ.subtypeEquiv fun i => by rw [hσ])

/-- The factors of a decomposition of `V_m ⊗ V_n` into modules `V_k` are `V_|m - n|`,
`V_(|m - n| + 2)`, …, `V_(m + n)`. -/
theorem exists_equiv_of_tensor_irrep {m n : ℕ} {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (Φ : tensor (irrep m) (irrep n) ≃ₗ[Uh] ((i : ι) → irrep (k i))) :
    ∃ σ : Fin (min m n + 1) ≃ ι, ∀ j, k (σ j) = Nat.dist m n + 2 * j := by
  let b (l : ℕ) : Module.Basis (Fin (l + 1)) ℚ⟦X⟧ (irrep l) := Pi.basisFun ℚ⟦X⟧ (Fin (l + 1))
  have hb : ∀ l (i : Fin (l + 1)), b l i ∈ weightSpace (op (irrep l) .H) ((l : ℤ) - 2 * (i : ℕ)) :=
    fun l i => mem_weightSpace.2 ((op_irrep l .H _).trans (repGen_H_mulVec_basisFun l i))
  have hbb := tensorProduct_mem_weightSpace (b m) (b n) (hb m) (hb n)
  rw [← op_tensor_H] at hbb
  exact exists_equiv_of_basis_prod ((b m).tensorProduct (b n)) hbb (Φ.restrictScalars ℚ⟦X⟧)
    (apply_op_H Φ)

/-- **The Clebsch–Gordan decomposition** of `V_m ⊗ V_n`. -/
theorem clebschGordan (m n : ℕ) : Nonempty (tensor (irrep m) (irrep n) ≃ₗ[Uh]
    ⨁ j : Fin (min m n + 1), irrep (Nat.dist m n + 2 * j)) := by
  obtain ⟨c, ⟨Φ⟩⟩ := exists_equiv_directSum (tensor (irrep m) (irrep n))
  have Ψ := Φ.trans (directSumEquivPi Uh (fun k => irrep k) c)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_tensor_irrep Ψ
  have key : ∀ d : Fin (min m n + 1) → ℕ, (∀ j, ((σ j).1 : ℕ) = d j) →
      Nonempty (tensor (irrep m) (irrep n) ≃ₗ[Uh] ⨁ j, irrep (d j)) := by
    intro d hd
    obtain rfl : (fun j => ((σ j).1 : ℕ)) = d := funext hd
    exact ⟨Ψ.trans ((LinearEquiv.piCongrLeft Uh (fun i : Σ k : c.support, Fin (c k) => irrep i.1)
      σ).symm.trans (DirectSum.linearEquivFunOnFintype Uh _ _).symm)⟩
  exact key _ hσ

end ComparisonTheorems.RepresentationRing

end
