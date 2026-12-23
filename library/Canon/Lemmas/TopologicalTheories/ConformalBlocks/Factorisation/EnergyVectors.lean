/-
Eigenvectors of the energy span the integrable modules.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Existence

/-!
# Vectors of definite energy

The module of a weight `λ` is spanned by eigenvectors of `L 0` with the eigenvalues `Δ λ + d`,
`d` a natural number, so a form on a tensor product of such modules is known from its values on
tensors of eigenvectors.

## Main results

* `FarTopology.ConformalBlocks.span_energyVectors`: the eigenvectors span.
* `FarTopology.ConformalBlocks.ext_energyVectors`: they determine forms.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

variable (hN) in
/-- **The vectors of definite energy span** the module of a weight. -/
theorem span_energyVectors (w : Weight N K) :
    ⊤ ≤ Submodule.span ℂ {u : slModule hN w |
      ∃ d : ℕ, sugawaraOperator hN w 0 u = ((conformalWeight w : ℂ) + d) • u} := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨a, rfl⟩ := (labelEquiv n K).surjective w
  have h := isIntegrableModule_slRep hN a
  obtain ⟨hρ, G, -, -, -, -, hgen⟩ := exists_grading_sl (slRep hN (labelEquiv n K a))
    (fun _ _ => rfl) (level_add_ne_zero K n) h.ne_zero h.pos h.upper
    (irreducible_of_isIntegrableModule (fun _ _ => rfl) h) h.nil fun i => ⟨_, h.weight i⟩
  obtain ⟨Δ, hv, -, hlev⟩ := exists_sugawara_zero_eigenvalue
    (Module.finBasis ℂ (sl (Fin (n + 2)) ℂ)) (fun _ _ => rfl) traceForm_nondegenerate h hρ
  have hΔ : Δ = (conformalWeight (labelEquiv n K a) : ℂ) :=
    smul_left_injective ℂ h.ne_zero (hv.symm.trans (sugawaraOperator_zero_slHighestVector hN _))
  rw [← G.iSup_level]
  refine iSup_le fun d => ?_
  rcases lt_or_ge d 0 with hd | hd
  · rw [G.level_neg d hd]
    exact bot_le
  · lift d to ℕ using hd
    exact fun u hu => Submodule.subset_span
      ⟨d, (hlev G hgen d u hu).trans (by rw [hΔ, Int.cast_natCast])⟩

/-- **Forms which agree on tensors of vectors of definite energy are equal.** -/
theorem ext_energyVectors {ι : Type*} [Finite ι] {w : ι → Weight N K}
    {f g : Module.Dual ℂ (⨂[ℂ] i, slModule hN (w i))}
    (h : ∀ (u : ∀ i, slModule hN (w i)) (d : ι → ℕ),
      (∀ i, sugawaraOperator hN (w i) 0 (u i) = ((conformalWeight (w i) : ℂ) + d i) • u i) →
        f (PiTensorProduct.tprod ℂ u) = g (PiTensorProduct.tprod ℂ u)) :
    f = g := by
  refine PiTensorProduct.ext (Module.Basis.ext_multilinear
    (fun i => Module.Basis.ofSpan (span_energyVectors hN (w i))) fun v => ?_)
  choose d hd using fun i => Module.Basis.ofSpan_subset (span_energyVectors hN (w i))
    (Set.mem_range_self (v i))
  exact h _ d hd

end FarTopology.ConformalBlocks

end
