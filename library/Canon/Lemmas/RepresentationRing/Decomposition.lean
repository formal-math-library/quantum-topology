/-
Every finite-dimensional representation of `U_h(sl₂)` is a direct sum of modules `V_k`.
-/
import Canon.Lemmas.RepresentationRing.Operators
import Canon.Lemmas.RepresentationRing.Regroup

/-!
# Decompositions into irreducible representations

We show that every finite-dimensional representation of `U_h(sl₂)` is isomorphic to a finite direct
sum of modules `V_k` with multiplicities.

## Main results

* `ComparisonTheorems.RepresentationRing.exists_equiv_directSum`: the decomposition.
-/

open PowerSeries QuantumSl2

open scoped DirectSum

noncomputable section

namespace ComparisonTheorems.RepresentationRing

/-- **Complete reducibility**: a finite-dimensional representation is a direct sum of modules
`V_k ^ c k`. -/
theorem exists_equiv_directSum (V : FinRep) :
    ∃ c : ℕ →₀ ℕ, Nonempty (V ≃ₗ[Uh] ⨁ k, (Fin (c k) → irrep k)) := by
  obtain ⟨ι, _, m, Φ, hΦ⟩ := decomposes (isTriple_op V)
  obtain ⟨c, -, ⟨Ψ⟩⟩ := exists_pi_equiv_directSum Uh (fun k => irrep k) m
  let Φ' : V ≃ₗ[ℚ⟦X⟧] ((i : ι) → irrep (m i)) := Φ
  exact ⟨c, ⟨(equivOfOperators Φ' fun g x => funext fun i =>
    (hΦ g x i).trans (op_irrep (m i) g (Φ x i)).symm).trans Ψ⟩⟩

end ComparisonTheorems.RepresentationRing

end
