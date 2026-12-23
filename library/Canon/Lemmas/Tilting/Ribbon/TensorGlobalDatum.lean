/-
The global datum of `V(n) ⊗ V(m)` for a Cartan datum of finite type.
-/
import Canon.Lemmas.Tilting.Ribbon.TensorDatum
import Canon.Lemmas.Tilting.Ribbon.GlobalFamily
import Canon.Lemmas.Tilting.Ribbon.TensorTriangular
import Canon.Lemmas.Tilting.Ribbon.TensorRule

/-!
# The global datum of `V(n) ⊗ V(m)`

For a Cartan datum of finite type, the tensor product `V(n) ⊗ V(m)` of two integrable highest
weight modules of the generic quantum group, with the action through Kashiwara's coproduct,
carries a global datum whose lattice is `V_A'(n) ⊗ V_A'(m)`, the tensor product of the rational
forms over `A' = ℚ[q, q⁻¹]`: `Tilting.exists_globalDatum_tensorMinus`.  Its basis is the
triangular basis of the tensors of two global families, fixed by the bar map
`Ψ = Θ ∘ (c ⊗ c)`.
-/

namespace Tilting

open QuantumGroup IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I}

/-- **The global datum of `V(n) ⊗ V(m)`**, with lattice `V_A'(n) ⊗ V_A'(m)`: the triangular
basis of the tensors of the global bases of the two factors, with the bar map
`Ψ = Θ ∘ (c ⊗ c)`. -/
theorem exists_globalDatum_tensorMinus [Fintype I] (hC : C.IsFiniteType) (n m : I → ℕ) :
    ∃ D : GlobalDatum C (TensorMinus C n m),
      ∀ t, t ∈ D.lattice ↔ t ∈ tensorRationalForm C n m := by
  obtain ⟨β, _, g, hg⟩ := exists_isGlobalFamily hC n
  obtain ⟨β', _, g', hg'⟩ := exists_isGlobalFamily hC m
  obtain ⟨Ψ, hΨ⟩ := exists_isTensorBar C n m
  obtain ⟨G, hΨG, hG, hspan, hli, htop, hL, hwt⟩ := hΨ.exists_triangularBasis hg hg'
  obtain ⟨D, hD⟩ := hΨ.exists_globalDatum hΨG hG hli htop hL hwt
    (fun u hu p => by
      rw [hspan]
      exact smul_mem_tensorRationalForm hu (hspan ▸ Submodule.subset_span (Set.mem_range_self p)))
    (fun i p => tensorKashiwaraF_tmul_globalFamily hg hg' i p)
  exact ⟨D, fun t => by rw [hD, hspan]⟩

end Tilting
