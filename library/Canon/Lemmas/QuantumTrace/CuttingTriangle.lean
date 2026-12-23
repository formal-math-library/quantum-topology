/-
The algebra map on the opposite of the stated skein algebra of a triangle with prescribed values
on the corner arcs.
-/
import Canon.Lemmas.QuantumTrace.TriangleTraceExists

/-!
# The triangle map on the opposite stated skein algebra

On the opposite of the stated skein algebra of a smooth ideal triangle at the parameter `w⁻¹`
there is exactly one algebra map to the Chekhov–Fock algebra at `w` with the corner values on
the twelve corner arcs.
-/

open MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Surface

variable {R : Type*} [CommRing R] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- On the opposite of the stated skein algebra of a smooth ideal triangle at the parameter
`w⁻¹` there is exactly one algebra map to the Chekhov–Fock algebra at `w` that sends every
vertical arc from the side `k + 1`, with the state `ε`, to the side `k`, with the state `ε'`,
to its corner value. -/
theorem existsUnique_algHom_op_cornerValue (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o) :
    ∃! φ : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ.side,
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        φ (op (StatedSkein.mk o R w⁻¹ K)) = IsQuantumTrace.cornerValue w τ.side () k ε ε' := by
  obtain ⟨ψ, hψ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o τ hτ ()
    (IdealTriangulation.side_unit_injective τ) R w⁻¹
  refine ⟨(ChekhovFock.balanced (R := R) w τ.side).val.comp
    ((TriangleAlgebra.cornerHom w τ.side () (IdealTriangulation.side_unit_injective τ)).comp
      (AlgEquiv.op ψ.symm).toAlgHom),
    fun k ε ε' K p₁ p₂ hK h₁ h₂ => coe_cornerHom_op_symm_mk w ψ (hψ k ε ε' K p₁ p₂ hK h₁ h₂),
    fun f hf => ?_⟩
  refine AlgHom.opComm.symm.injective ?_
  refine algHom_ext_of_cornerArcs hτ fun i K p₁ p₂ ε h₁ h₂ => ?_
  have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
  refine ⟨fun hK => unop_injective ?_, fun hK => unop_injective ?_⟩
  · exact (hf _ _ _ K p₁ p₂ hK h₁' h₂).trans
      (coe_cornerHom_op_symm_mk w ψ (hψ _ _ _ K p₁ p₂ hK h₁' h₂)).symm
  · exact (hf _ _ _ K p₁ p₂ hK h₁' h₂).trans
      (coe_cornerHom_op_symm_mk w ψ (hψ _ _ _ K p₁ p₂ hK h₁' h₂)).symm

end Skein
