/-
The Teichmüller TQFT on admissible triangulations.
-/
import Canon.Lemmas.StatementNotions.TeichmullerFunctor.Exists
import Canon.Lemmas.StatementNotions.TeichmullerFunctor.Unique
import Canon.QuantumTeichmuller.TeichmullerTQFT.Proofs

/-!
# The Teichmüller TQFT on admissible triangulations

The partition functions of admissible triangulations, times the phases of the levels, form the
functor of Andersen and Kashaev, and it is the only one.

## Main results

* `StatementNotions.teichmullerTQFT_functor`
-/

noncomputable section

open Complex Filter Topology QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped Real SchwartzMap ComplexConjugate

namespace StatementNotions

/-- **The Teichmüller TQFT** of Andersen and Kashaev.  Let `0 < ℏ` and `0 < re b` with
`(b + b⁻¹) ^ (-2) = ℏ`.  The quantum dilogarithm of `b` is meromorphic and symmetric in `b` and
`b⁻¹`, every admissible shaped triangulation has a partition function, a tempered distribution in
the variables of the boundary faces, and these, times the phases `exp (πiℓ/(4ℏ))` of the levels
`ℓ`, are the only `*`-functor with the given value on one tetrahedron.

`QuantumTeichmuller.teichmullerTQFT_functor` is the same theorem for the values of the partition
function.

Route: the partition functions exist by `exists_isPartitionDistribution`.  With their phases, gauge
equivalences preserve them (`IsPartitionDistribution.smul_eq_smul`, an imaginary translation of the
face variables), and so do 3-2 moves (`IsPartitionDistribution.mul_apply_eq_mul_apply`, the integral
five-term identity of the quantum dilogarithm).  A gluing goes to the integral over the identified
variables as the limit does not depend on the damping
(`IsPartitionDistribution.tendsto_of_isGluing`).  Uniqueness is `IsTeichmullerFunctor.unique`: every
triangulation is glued from its tetrahedra, and products of functions of the coordinates are
dense. -/
theorem teichmullerTQFT_functor (ħ : ℝ) (_hħ : 0 < ħ) (b : ℂ) (hb : 0 < b.re)
    (hbħ : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) :
    (Meromorphic (Complex.faddeevPhiC b) ∧
      ∀ z, Complex.faddeevPhiC b⁻¹ z = Complex.faddeevPhiC b z) ∧
    (∀ (X : OrderedTriangulation) (α : X.Shape), IsAdmissibleTriangulation X →
      ∃! Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, IsPartitionDistribution b α Z) ∧
    ∃ G, IsTeichmullerFunctor b G ∧
      (∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ) (Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ),
        IsAdmissibleTriangulation X → IsPartitionDistribution b α Z →
        G X α ℓ = exp (π * I * ℓ / (4 * ħ)) • Z) ∧
      ∀ G', IsTeichmullerFunctor b G' → ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
        IsAdmissibleTriangulation X → G' X α ℓ = G X α ℓ := by
  obtain ⟨Q, hQ, hbQ⟩ := exists_pos_eq_add_inv hb hbħ
  obtain ⟨-, -, hr⟩ := AndersenKashaev.parameter_cases hQ hbQ
  obtain ⟨G, hG, hGZ⟩ := exists_isTeichmullerFunctor hQ hbQ
  refine ⟨⟨AndersenKashaev.meromorphic_faddeevPhiC hb hr,
      AndersenKashaev.faddeevPhiC_inv_apply hb hr⟩, fun X α hX => ?_,
    G, hG, fun X α ℓ Z hX hZ => ?_, fun G' hG' X α ℓ hX => hG'.unique hG hQ hbQ hX α ℓ⟩
  · obtain ⟨Z, hZ⟩ := exists_isPartitionDistribution hQ hbQ (fun w => hX.eq_zero) α
    exact ⟨Z, hZ, fun Z' h => h.eq hZ⟩
  · rw [hGZ X α ℓ Z hX hZ, ← hbħ, hbQ]
    congr 2
    push_cast
    field_simp

end StatementNotions

end
