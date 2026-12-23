/-
The Euler characteristic of a product of constructible sets.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Integral
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ProductValue
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Regular

/-!
# Products of constructible sets

The Euler characteristic of constructible sets is multiplicative on products: it is so on closed
algebraic sets, and both sides are additive in each factor.

## Main results

* `SkeinStructure.Constructible.chi_coordProd`: multiplicativity.
-/

open Set

noncomputable section

namespace SkeinStructure.Constructible

variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- The product with a fixed algebraic set is additive in the other factor. -/
theorem chi_coordProd_of_isAlgebraic {S : Set (σ → ℝ)} {B : Set (τ → ℝ)} (hS : IsConstructible S)
    (hB : IsAlgebraic B) : chi (coordProd S B) = chi S * chi B := by
  classical
  obtain ⟨J, hJ, hJd, rfl⟩ := hS.exists_locallyClosed_cover
  have hc : ∀ D ∈ J, IsConstructible D := fun D hD => by
    obtain ⟨A, A', hA, hA', rfl⟩ := hJ D hD
    exact hA.isConstructible.diff hA'.isConstructible
  have hval : ∀ D ∈ J, chi (coordProd D B) = chi D * chi B := by
    intro D hD
    obtain ⟨A, A', hA, hA', rfl⟩ := hJ D hD
    have e₁ : A \ A' = A \ (A ∩ A') := sdiff_self_inter.symm
    have e₂ : coordProd (A \ (A ∩ A')) B = coordProd A B \ coordProd (A ∩ A') B := by
      ext z
      simp only [coordProd, mem_ofPred_eq, mem_sdiff, mem_inter_iff]
      tauto
    rw [e₁, e₂, chi_diff (hA.coordProd hB).isConstructible
        ((hA.inter hA').coordProd hB).isConstructible (fun z hz => ⟨hz.1.1, hz.2⟩),
      chi_diff hA.isConstructible (hA.inter hA').isConstructible inter_subset_left,
      chi_eq_closedValue (hA.coordProd hB), chi_eq_closedValue ((hA.inter hA').coordProd hB),
      closedValue_coordProd hA hB, closedValue_coordProd (hA.inter hA') hB,
      chi_eq_closedValue hA, chi_eq_closedValue (hA.inter hA'), chi_eq_closedValue hB]
    ring
  have e : coordProd (⋃ D ∈ J, D) B = ⋃ D ∈ J, coordProd D B := by
    ext z
    simp only [coordProd, mem_ofPred_eq, mem_iUnion₂, exists_prop]
    exact ⟨fun ⟨⟨D, hD, hz⟩, hzB⟩ => ⟨D, hD, hz, hzB⟩,
      fun ⟨D, hD, hz, hzB⟩ => ⟨⟨D, hD, hz⟩, hzB⟩⟩
  rw [e, chi_iUnion_finset J (fun D hD => (hc D hD).coordProd hB.isConstructible)
      (fun D hD D' hD' hne => disjoint_left.2 fun z hz hz' =>
        disjoint_left.1 (hJd hD hD' hne) hz.1 hz'.1),
    Finset.sum_congr rfl hval, ← Finset.sum_mul, chi_iUnion_finset J hc hJd]

/-- The Euler characteristic of constructible sets is multiplicative on products. -/
theorem chi_coordProd {S : Set (σ → ℝ)} {T : Set (τ → ℝ)} (hS : IsConstructible S)
    (hT : IsConstructible T) : chi (coordProd S T) = chi S * chi T := by
  classical
  obtain ⟨J, hJ, hJd, rfl⟩ := hT.exists_locallyClosed_cover
  have hc : ∀ D ∈ J, IsConstructible D := fun D hD => by
    obtain ⟨A, A', hA, hA', rfl⟩ := hJ D hD
    exact hA.isConstructible.diff hA'.isConstructible
  have hval : ∀ D ∈ J, chi (coordProd S D) = chi S * chi D := by
    intro D hD
    obtain ⟨A, A', hA, hA', rfl⟩ := hJ D hD
    have e₁ : A \ A' = A \ (A ∩ A') := sdiff_self_inter.symm
    have e₂ : coordProd S (A \ (A ∩ A')) = coordProd S A \ coordProd S (A ∩ A') := by
      ext z
      simp only [coordProd, mem_ofPred_eq, mem_sdiff, mem_inter_iff]
      tauto
    rw [e₁, e₂, chi_diff (hS.coordProd hA.isConstructible)
        (hS.coordProd (hA.inter hA').isConstructible) (fun z hz => ⟨hz.1, hz.2.1⟩),
      chi_diff hA.isConstructible (hA.inter hA').isConstructible inter_subset_left,
      chi_coordProd_of_isAlgebraic hS hA, chi_coordProd_of_isAlgebraic hS (hA.inter hA')]
    ring
  have e : coordProd S (⋃ D ∈ J, D) = ⋃ D ∈ J, coordProd S D := by
    ext z
    simp only [coordProd, mem_ofPred_eq, mem_iUnion₂, exists_prop]
    exact ⟨fun ⟨hzS, D, hD, hz⟩ => ⟨D, hD, hzS, hz⟩, fun ⟨D, hD, hzS, hz⟩ => ⟨hzS, D, hD, hz⟩⟩
  rw [e, chi_iUnion_finset J (fun D hD => hS.coordProd (hc D hD))
      (fun D hD D' hD' hne => disjoint_left.2 fun z hz hz' =>
        disjoint_left.1 (hJd hD hD' hne) hz.2 hz'.2),
    Finset.sum_congr rfl hval, ← Finset.mul_sum, chi_iUnion_finset J hc hJd]

end SkeinStructure.Constructible

end
