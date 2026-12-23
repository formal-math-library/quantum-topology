import Canon.ToricCode
import Canon.Lemmas.ToricCode.CodeSpace

/-!
# The toric code operators as Pauli strings

The vertex operator of the toric code is the `x`-string of the star of its vertex and the face
operator is the `z`-string of the boundary of its face. This carries the description of the common
fixed vectors of these strings, and of the ground space of the Hamiltonian they build, over to the
toric code.
-/

namespace ToricCode

open Quantum

variable (L : ℕ) [NeZero L]

/-- The vertex operator is the `x`-string of the star of the vertex. -/
theorem vertexOp_eq_pauliXString (s : ZMod L × ZMod L) :
    vertexOp L s = pauliXString (starVec L s) := by
  simp only [vertexOp, pauliX_eq_pauliXString, pauliXString_mul, starVec]

/-- The face operator is the `z`-string of the boundary of the face. -/
theorem plaquetteOp_eq_pauliZString (p : ZMod L × ZMod L) :
    plaquetteOp L p = pauliZString (faceVec L p) := by
  simp only [plaquetteOp, pauliZ_eq_pauliZString, pauliZString_mul, faceVec]

/-- For positive couplings, the ground space of the toric code Hamiltonian is the set of vectors
fixed by all vertex and face operators. -/
theorem coe_groundSpace_hamiltonian (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    (groundSpace (hamiltonian L Je Jm) :
        Set (EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2))) =
      {ψ | (∀ s, vertexOp L s ψ = ψ) ∧ ∀ p, plaquetteOp L p ψ = ψ} := by
  simp only [hamiltonian, vertexOp_eq_pauliXString, plaquetteOp_eq_pauliZString]
  exact coe_groundSpace_neg_smul_sum_strings L Je Jm hJe hJm

/-- For positive couplings, the ground space of the toric code Hamiltonian is spanned by the
indicator vectors of the four cohomology classes of cocycles. -/
theorem groundSpace_hamiltonian_eq_span (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundSpace (hamiltonian L Je Jm) = Submodule.span ℂ (Set.range (classVec L)) := by
  simp only [hamiltonian, vertexOp_eq_pauliXString, plaquetteOp_eq_pauliZString]
  exact groundSpace_neg_smul_sum_strings_eq_span L Je Jm hJe hJm

end ToricCode
