import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Joint eigenspaces of two diagonal maps

If two maps multiply each of as many independent vectors as the dimension by scalars, the joint
eigenspace of two values is spanned by the vectors with these two scalars.

## Main results

* `Module.End.finrank_inf_eigenspace`
-/

namespace Module.End

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι]

/-- The joint eigenspace has as its dimension the number of vectors with the two values. -/
theorem finrank_inf_eigenspace {f₁ f₂ : End K V} {e : ι → V} (hli : LinearIndependent K e)
    (hcard : finrank K V ≤ Fintype.card ι) {c₁ c₂ : ι → K} (h₁ : ∀ x, f₁ (e x) = c₁ x • e x)
    (h₂ : ∀ x, f₂ (e x) = c₂ x • e x) (μ ν : K) :
    finrank K ↥(f₁.eigenspace μ ⊓ f₂.eigenspace ν) =
      Nat.card {x : ι // c₁ x = μ ∧ c₂ x = ν} := by
  classical
  let b := Basis.mk hli ((hli.span_eq_top_of_card_eq_finrank'
    (hcard.antisymm' hli.fintype_card_le_finrank)).ge)
  have hb : ∀ x, b x = e x := fun x => Basis.mk_apply _ _ x
  have hrepr : ∀ (f : End K V) (c : ι → K), (∀ x, f (e x) = c x • e x) →
      ∀ v x, b.repr (f v) x = c x * b.repr v x := fun f c hf v x => by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, hb, hf, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [← hb, hy]) (by simp)]
    simp [← hb, mul_comm]
  have hmem : f₁.eigenspace μ ⊓ f₂.eigenspace ν =
      Submodule.span K (Set.range fun x : {x : ι // c₁ x = μ ∧ c₂ x = ν} => e x) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨hv₁, hv₂⟩ := hv
      rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun x _ => ?_
      by_cases hx : c₁ x = μ ∧ c₂ x = ν
      · exact Submodule.smul_mem _ _ (hb x ▸ Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
      · have k₁ := hrepr f₁ c₁ h₁ v x
        have k₂ := hrepr f₂ c₂ h₂ v x
        rw [mem_eigenspace_iff.1 hv₁, map_smul, Finsupp.smul_apply, smul_eq_mul] at k₁
        rw [mem_eigenspace_iff.1 hv₂, map_smul, Finsupp.smul_apply, smul_eq_mul] at k₂
        have h0 : b.repr v x = 0 := by
          by_contra h0
          exact hx ⟨(mul_right_cancel₀ h0 k₁).symm, (mul_right_cancel₀ h0 k₂).symm⟩
        simp [h0]
    · rintro _ ⟨⟨x, hx₁, hx₂⟩, rfl⟩
      exact ⟨mem_eigenspace_iff.2 (hx₁ ▸ h₁ x), mem_eigenspace_iff.2 (hx₂ ▸ h₂ x)⟩
  rw [hmem, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (hli.comp _ Subtype.val_injective)

end Module.End
