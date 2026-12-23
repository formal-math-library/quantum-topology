import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Lattice

/-!
# Products of the even monomials, graded

When the lattices of the even monomials are closed under products, the product of two monomials
lies in the parts of those lattices of the sum of the two weights, as the braided core needs.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.12 and 7.1.

## Main results

* `Canon.FormalQuantumGroup.rootLeg_evenMonomial_mul_mem_weightSpan`,
  `smul_rootLeg_evenMonomial_mul_mem_weightLattice`: products of the monomials, graded.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w)
  (h1 : ∀ J K, evenMonomial D d w J * evenMonomial D d w K ∈ integralSpan D d (evenMonomial D d w))
  (h2 : ∀ J K, formalParameterHom (pbwScale D J * pbwScale D K) •
    (evenMonomial D d w J * evenMonomial D d w K) ∈ scaledSpan D d (evenMonomial D d w))

include h h1 in
/-- The product of two monomials is in the integral lattice of the sum of their weights. -/
theorem rootLeg_evenMonomial_mul_mem_weightSpan (J K : PBWIndex w) :
    rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J * evenMonomial D d w K) ∈
      weightSpan (evenMonomial D d w) (pbwWeight D) (pbwWeight D J + pbwWeight D K) := by
  refine mem_weightSpan_of_isRootWeight h.isFiniteType (linearIndependent_rootLeg_evenMonomial h)
    (isRootWeight_evenMonomial h) (rootLeg_mem_parameterSpan (h1 J K)) ?_
  rw [map_mul]
  exact (isRootWeight_evenMonomial h J).mul (isRootWeight_evenMonomial h K)

include h h1 h2 in
/-- The product of two monomials scaled by their square roots is in the lattice of the sum of
their weights. -/
theorem smul_rootLeg_evenMonomial_mul_mem_weightLattice (J K : PBWIndex w) :
    (pbwScaleRoot D J * pbwScaleRoot D K) •
        rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J * evenMonomial D d w K) ∈
      weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
        (pbwWeight D J + pbwWeight D K) := by
  refine mem_weightLattice_of_isRootWeight h.isFiniteType
    (linearIndependent_rootLeg_evenMonomial h) (isRootWeight_evenMonomial h) ?_ ?_
  · rw [map_mul, ← smul_mul_smul_comm]
    exact legLattice_mul_mem (linearIndependent_rootLeg_evenMonomial h) h1 h2
      (smul_mem_dilatation _ _ J) (smul_mem_dilatation _ _ K)
  · rw [map_mul]
    exact ((isRootWeight_evenMonomial h J).mul (isRootWeight_evenMonomial h K)).smul _

end Canon.FormalQuantumGroup

end
