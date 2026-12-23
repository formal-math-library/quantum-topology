/-
The triangular basis of `V(n) ⊗ V(m)` with Kashiwara's coproduct.
-/
import Canon.Lemmas.Tilting.Ribbon.TriangularBasis
import Canon.Lemmas.Tilting.Ribbon.TensorRational
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum

/-!
# The triangular basis of `V(n) ⊗ V(m)` as a module over the generic quantum group

Let `TensorMinus C n m` be the tensor product `V(n) ⊗ V(m)` of two integrable highest weight
modules of the generic quantum group, with the action through Kashiwara's coproduct, and let `Ψ`
be a bar map of it.

* `Tilting.IsTensorBar.exists_triangularBasis`: for global families `g` of `V(n)` and `g'` of
  `V(m)` there is a family `G` indexed by the pairs, fixed by `Ψ` and congruent to `g ⊗ g'` modulo
  `q (L(n) ⊗ L(m))`, that is a basis of `V(n) ⊗ V(m)`, spans the lattice `V_A'(n) ⊗ V_A'(m)` over
  `A' = ℚ[q, q⁻¹]` and the lattice `L(n) ⊗ L(m)` over the functions regular at `q = 0`, and
  consists of weight vectors.  It is `Tilting.exists_triangularBasis_tensor` for the module.
-/

namespace Tilting

open QuantumGroup IntegrableModule.RootForm
open scoped TensorProduct Pointwise

variable {I : Type*} {C : CartanDatum I} {n m : I → ℕ}

/-- (T-E) **The triangular basis**: for global families `g` of `V(n)` and `g'` of `V(m)` there is
a family `G` indexed by the pairs, fixed by the bar map, congruent to `g ⊗ g'` modulo
`q (L(n) ⊗ L(m))`, with the span `V_A'(n) ⊗ V_A'(m)` over `ℚ[q, q⁻¹]`, a basis of `V(n) ⊗ V(m)`,
spanning `L(n) ⊗ L(m)` over the functions regular at `0`, each member a weight vector. -/
theorem IsTensorBar.exists_triangularBasis {Ψ : TensorMinus C n m →+ TensorMinus C n m}
    (hΨ : IsTensorBar C n m Ψ) {β β' : Type} [Fintype β] [Fintype β']
    {g : β → IntegrableModule.RootForm C n} {g' : β' → IntegrableModule.RootForm C m}
    (hg : IsGlobalFamily C n g) (hg' : IsGlobalFamily C m g') :
    ∃ G : β × β' → TensorMinus C n m,
      (∀ p, Ψ (G p) = G p) ∧
      (∀ p, G p - TensorMinus.mk C n m (g p.1 ⊗ₜ g' p.2) ∈
        ((RatFunc.X : RatFunc ℚ) • tensorLattice C n m).map
          ((TensorMinus.mk C n m).toLinearMap.restrictScalars Crystal.regularAtZero)) ∧
      Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G) = tensorRationalForm C n m ∧
      LinearIndependent (RatFunc ℚ) G ∧ Submodule.span (RatFunc ℚ) (Set.range G) = ⊤ ∧
      Submodule.span Crystal.regularAtZero (Set.range G) =
        (tensorLattice C n m).map
          ((TensorMinus.mk C n m).toLinearMap.restrictScalars Crystal.regularAtZero) ∧
      ∀ p, ∃ ξ, G p ∈ (tensorTotalWeightSpace C n m ξ).map (TensorMinus.mk C n m).toLinearMap := by
  obtain ⟨G, h1, h2, h3, h4, h5, h6, h7⟩ := exists_triangularBasis_tensor
    (((TensorMinus.mk C n m).symm.toLinearMap.toAddMonoidHom.comp Ψ).comp
      (TensorMinus.mk C n m).toLinearMap.toAddMonoidHom)
    (fun a z => hΨ.map_smul a z) hΨ.involutive (fun z hz => hΨ.map_mem_tensorRationalForm hz)
    (fun ξ' ξ'' x y hx hy => by
      obtain ⟨z, hz, hzeq⟩ := Submodule.mem_map.mp (hΨ.map_tmul_sub_mem ξ' ξ'' x y hx hy)
      exact hzeq ▸ hz)
    hg.linearIndependent hg.span_eq_top hg.span_eq_rationalForm hg.span_eq_crystalLattice
    hg.exists_mem_weightSpace hg.bar_eq
    hg'.linearIndependent hg'.span_eq_top hg'.span_eq_rationalForm hg'.span_eq_crystalLattice
    hg'.exists_mem_weightSpace hg'.bar_eq
  refine ⟨fun p => TensorMinus.mk C n m (G p), h1, fun p => Submodule.mem_map.mpr ⟨_, h2 p, rfl⟩,
    h3, h4, h5, h6.trans (Submodule.map_id _).symm, fun p => ?_⟩
  obtain ⟨ξ', hξ'⟩ := hg.exists_mem_weightSpace p.1
  obtain ⟨ξ'', hξ''⟩ := hg'.exists_mem_weightSpace p.2
  exact ⟨ξ' + ξ'', Submodule.mem_map.mpr ⟨_, h7 p ξ' ξ'' hξ' hξ'', rfl⟩⟩

end Tilting
