import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormMap
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralTwistedBialgebra

/-!
# The weights under the isomorphism of `_A f` with `K₀(R)`

The isomorphism `γ` carries the component of weight `ν` of `_A f` onto `K₀(R(ν))`.

## Main statements

* `Canon.KLR.map_integralWeightSpace`
-/

noncomputable section

namespace Canon.KLR

open NegativeHalf

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  (hS : StrandsSatisfySerre P) (hB : FormAgreesOnWords P)

open scoped Classical in
/-- `γ` carries the component of weight `ν` of `_A f` onto `K₀(R(ν))`. -/
lemma map_integralWeightSpace (ν : I →₀ ℕ) :
    (integralWeightSpace D ν).map (integralFormEquiv hS hB).toLinearMap =
      LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
        (fun μ => GradedProjective.K0 (degreePiece P μ)) ν) := by
  set γ := (integralFormEquiv hS hB).toLinearMap
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => integralFormEquiv_mem hS hB hx) ?_
  intro z hz
  obtain ⟨x, rfl⟩ : ∃ x, γ x = z := (integralFormEquiv hS hB).surjective z
  have hx : x ∈ ⨆ μ, integralWeightSpace D μ := iSup_integralWeightSpace (D := D) ▸ trivial
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ x).1 hx
  have h : ∀ μ, γ (f μ) = if μ = ν then γ x else 0 := by
    obtain ⟨w, hw⟩ := hz
    intro μ
    obtain ⟨y, hy⟩ := integralFormEquiv_mem hS hB (f μ).2
    have hsum : ∀ κ, DirectSum.component (LaurentPolynomial ℤ) (I →₀ ℕ)
        (fun μ => GradedProjective.K0 (degreePiece P μ)) κ (γ x) =
        DirectSum.component (LaurentPolynomial ℤ) _ _ κ (γ (f κ)) := fun κ => by
      rw [← hf, DFinsupp.sum, map_sum, map_sum]
      refine Finset.sum_eq_single κ (fun b _ hb => ?_) fun hκ => ?_
      · obtain ⟨y, hy⟩ := integralFormEquiv_mem hS hB (f b).2
        show DirectSum.component _ _ _ κ (integralFormEquiv hS hB _) = _
        rw [← hy, DirectSum.component.of, dif_neg hb]
      · rw [DFinsupp.notMem_support_iff.1 hκ]
        simp
    have hμ := hsum μ
    rw [← hw] at hμ ⊢
    rw [show γ (f μ) = integralFormEquiv hS hB (f μ) from rfl, ← hy] at hμ ⊢
    rw [DirectSum.component.of, DirectSum.component.of, dif_pos rfl] at hμ
    split_ifs with h
    · subst h
      rw [dif_pos rfl] at hμ
      exact congrArg _ hμ.symm
    · rw [dif_neg (Ne.symm h)] at hμ
      rw [show y = 0 from hμ.symm, map_zero]
  exact ⟨f ν, (f ν).2, by simpa using h ν⟩

end Canon.KLR

end
