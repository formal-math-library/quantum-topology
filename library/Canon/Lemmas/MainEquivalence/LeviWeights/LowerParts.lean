import Canon.Lemmas.MainEquivalence.LeviWeights.WeightParts

/-!
# The parts of smaller weight

Let a direct summand of a representation have one weight under a central one-parameter group, and
contain all vectors of at least this weight.  Then its complement is a sum of parts of smaller
weights.

## Main results

* `MainEquivalence.exists_lowerParts`: the parts.
-/

universe u

open CategoryTheory HopfAlgebra FDComod SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ)

include hζ

/-- **The parts of smaller weight** of a representation, beside a summand with all vectors of higher
weights. -/
theorem exists_lowerParts {U U₀ : FDComod k L} {i : U₀ ⟶ U} {p : U ⟶ U₀} (hp : i ≫ p = 𝟙 U₀)
    {b : ℤ} (h₀ : HasWeight ζ b U₀)
    (hU : ∀ c, b ≤ c → weightSpace ζ U c ≤ LinearMap.range (Hom.toLinearMap i)) :
    ∃ (S : Type) (_ : Fintype S) (V : Option S → FDComod k L) (u : ∀ o, V o ⟶ U)
      (r : ∀ o, U ⟶ V o) (w : Option S → ℤ), (∀ o, HasWeight ζ (w o) (V o)) ∧ w none = b ∧
        (∀ c, w (some c) < b) ∧ r none ≫ u none = p ≫ i ∧ ∑ o, r o ≫ u o = 𝟙 U := by
  obtain ⟨S, V, u, r, hV, -, h⟩ := exists_weightParts
    (fun V n => act_weightFunctional_mem_homSubmodule hζ n V) U
  have hu {c : ℤ} (hc : b ≤ c) : u c ≫ (𝟙 U - p ≫ i) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
    refine hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨x, hx⟩ := hU c hc (map_mem_weightSpace ζ (u c) (hV c v))
    have h' := LinearMap.congr_fun (congrArg Hom.toLinearMap hp) x
    exact hx.symm.trans ((congrArg (Hom.toLinearMap i) h'.symm).trans
      (congrArg (fun y => Hom.toLinearMap i (Hom.toLinearMap p y)) hx))
  refine ⟨{ c // c ∈ S.filter (· < b) }, inferInstance, fun o => o.elim U₀ fun c => V c.1,
    fun | none => i | some c => u c.1 ≫ (𝟙 U - p ≫ i), fun | none => p | some c => r c.1,
    fun o => o.elim b fun c => c.1, fun | none => h₀ | some c => hV c.1, rfl,
    fun c => (Finset.mem_filter.1 c.2).2, rfl, ?_⟩
  rw [Fintype.sum_option]
  have h₁ : ∑ c ∈ S.filter (· < b), r c ≫ u c ≫ (𝟙 U - p ≫ i) = 𝟙 U - p ≫ i := by
    rw [Finset.sum_filter_of_ne fun c _ hc => not_le.1 fun h => hc (by rw [hu h, Limits.comp_zero])]
    simp only [← Category.assoc, ← Preadditive.sum_comp, h, Category.id_comp]
  exact (congrArg (p ≫ i + ·) ((Finset.sum_coe_sort _ fun c => r c ≫ u c ≫ (𝟙 U - p ≫ i)).trans
    h₁)).trans (add_sub_cancel _ _)

end MainEquivalence

end
