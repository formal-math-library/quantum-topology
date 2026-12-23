import Canon.Lemmas.MainEquivalence.LeviWeights.WeightParts

/-!
# Summands with all vectors of higher weights

Let a summand of a representation contain all vectors of at least a given weight.  Then so does its
product with a representation of one weight.  If the summand has this one weight, maps to
representations of the same weight factor through it.

## Main results

* `MainEquivalence.HasWeight.weightSpace_tensorObj_le`: products.
* `MainEquivalence.HasWeight.comp_comp_eq`: maps to representations of the same weight.
-/

universe u

open CategoryTheory HopfAlgebra FDComod SatakeTheory.MainEquivalence MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} {K M N U : FDComod k L} {i : N ⟶ M}

/-- Products with a representation of one weight. -/
theorem HasWeight.weightSpace_tensorObj_le {a b : ℤ} (hK : HasWeight ζ a K)
    (h : ∀ c, b ≤ c → weightSpace ζ M c ≤ LinearMap.range (Hom.toLinearMap i)) {c : ℤ}
    (hc : a + b ≤ c) :
    weightSpace ζ (K ⊗ M) c ≤ LinearMap.range (Hom.toLinearMap (K ◁ i)) := by
  classical
  have key (v : K ⊗[k] M) : act (weightFunctional ζ c) (K ⊗ M) v ∈
      LinearMap.range (Hom.toLinearMap (K ◁ i)) := by
    induction v using TensorProduct.induction_on with
    | zero => exact (map_zero (act (weightFunctional ζ c) (K ⊗ M))).symm ▸ Submodule.zero_mem _
    | add v w hv hw =>
      exact (map_add (act (weightFunctional ζ c) (K ⊗ M)) v w).symm ▸ Submodule.add_mem _ hv hw
    | tmul u m =>
      obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight ζ M m
      simp only [Finsupp.sum, TensorProduct.tmul_sum]
      refine (map_sum (act (weightFunctional ζ c) (K ⊗ M)) _ _).symm ▸
        Submodule.sum_mem _ fun n _ => ?_
      refine (act_weightFunctional_eq ζ (K ⊗ M)
        (tmul_mem_weightSpace_tensorObj ζ (hK u) (hf n)) c).symm ▸ ?_
      split_ifs with hn
      · obtain ⟨y, hy⟩ := h n (by omega) (hf n)
        exact ⟨u ⊗ₜ[k] y, congrArg (u ⊗ₜ[k] ·) hy⟩
      · exact Submodule.zero_mem _
  intro v hv
  have := key v
  rwa [act_weightFunctional_eq ζ _ hv, if_pos rfl] at this

/-- **Maps to a representation of one weight** factor through a summand of this weight with all
vectors of this weight. -/
theorem HasWeight.comp_comp_eq {p : M ⟶ N} (hp : i ≫ p = 𝟙 N) {n : ℤ} (hN : HasWeight ζ n N)
    (hM : weightSpace ζ M n ≤ LinearMap.range (Hom.toLinearMap i)) (hU : HasWeight ζ n U)
    (g : M ⟶ U) : p ≫ i ≫ g = g := by
  have h {V : FDComod k L} (hV : HasWeight ζ n V) (v : V) : act (weightFunctional ζ n) V v = v :=
    (act_weightFunctional_eq ζ V (hV v) n).trans (if_pos rfl)
  refine hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨x, hx⟩ := hM (act_weightFunctional_mem ζ M n v)
  have h₁ : Hom.toLinearMap p v = x :=
    (h hN _).symm.trans ((LinearMap.congr_fun (act_comm (weightFunctional ζ n) p) v).symm.trans
      ((congrArg (Hom.toLinearMap p) hx.symm).trans
        (LinearMap.congr_fun (congrArg Hom.toLinearMap hp) x)))
  exact (congrArg (fun y => Hom.toLinearMap g (Hom.toLinearMap i y)) h₁).trans
    ((congrArg (Hom.toLinearMap g) hx).trans
      ((LinearMap.congr_fun (act_comm (weightFunctional ζ n) g) v).trans (h hU _)))

end MainEquivalence

end
