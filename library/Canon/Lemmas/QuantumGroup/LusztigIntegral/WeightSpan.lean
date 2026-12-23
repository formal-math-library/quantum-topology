import Canon.Lemmas.QuantumGroup.LusztigIntegralWords

/-!
# The integral form of `f` is spanned by weight vectors

Every element of Lusztig's integral form `A_f` of the algebra `f` of a Cartan datum is a sum of
elements of `A_f` that lie in weight spaces of `f`
(`QuantumGroup.LusztigAlgebraB.mem_closure_integralHomogeneous`).  Here this is put in the form
that a grading of `A_f` needs: the parts of `A_f` in the weight spaces, submodules over
`ℤ[q, q⁻¹]`, span `A_f` (`QuantumGroup.LusztigAlgebraB.iSup_comap_weightSpace_integralForm`).
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The integral form `A_f` is spanned by its elements that lie in a weight space of `f`. -/
theorem iSup_comap_weightSpace_integralForm :
    ⨆ μ : I →₀ ℕ, Submodule.comap (integralForm C).val.toLinearMap
      ((weightSpace C μ).restrictScalars (laurentSubalgebra ℤ ℚ)) = ⊤ := by
  have key : ∀ y : LusztigAlgebraB C, y ∈ AddSubgroup.closure (integralHomogeneous C) →
      ∃ hy : y ∈ integralForm C, (⟨y, hy⟩ : integralForm C) ∈
        ⨆ μ : I →₀ ℕ, Submodule.comap (integralForm C).val.toLinearMap
          ((weightSpace C μ).restrictScalars (laurentSubalgebra ℤ ℚ)) := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨hy, μ, hμ⟩ := hy
      exact ⟨hy, Submodule.mem_iSup_of_mem μ hμ⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨hy, hy'⟩ := ihy
      obtain ⟨hz, hz'⟩ := ihz
      exact ⟨add_mem hy hz, add_mem hy' hz'⟩
    | neg y _ ihy =>
      obtain ⟨hy, hy'⟩ := ihy
      exact ⟨neg_mem hy, neg_mem hy'⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨_, h⟩ := key x (mem_closure_integralHomogeneous C x.2)
  exact h

end LusztigAlgebraB

end QuantumGroup
