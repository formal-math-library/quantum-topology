import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.Comodule.Retract
import Canon.Lemmas.MainEquivalence.LeviWeights.CentralWeights
import Canon.MainEquivalence.ParabolicLevel

/-!
# The parts of one weight of a representation

If the projections of a representation to its weight spaces under a one-parameter group are maps of
representations, the representation is the sum of its parts of one weight.  For a reductive group
these are sums of irreducible representations of the same weight.

## Main results

* `MainEquivalence.HasWeight.tensor`: weights add.
* `MainEquivalence.exists_weightParts`: the parts of one weight.
* `MainEquivalence.HasWeight.exists_simpleParts`: irreducible parts.
-/

universe u

open CategoryTheory HopfAlgebra FDComod SatakeTheory.MainEquivalence MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Weights add** under tensor products. -/
theorem HasWeight.tensor {V W : FDComod k L} {a b : ℤ} (hV : HasWeight ζ a V)
    (hW : HasWeight ζ b W) : HasWeight ζ (a + b) (V ⊗ W) := fun t => by
  have h : t ∈ weightSpace ζ (V ⊗ W) (a + b) := by
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul v w => exact tmul_mem_weightSpace_tensorObj ζ (hV v) (hW w)
    | add s t hs ht => exact add_mem hs ht
  exact h

/-- **The parts of one weight**, if the projections to the weight spaces are maps of
representations. -/
theorem exists_weightParts (hζ : ∀ (V : FDComod k L) n, act (weightFunctional ζ n) V ∈
    homSubmodule V V) (V : FDComod k L) :
    ∃ (S : Finset ℤ) (W : ℤ → FDComod k L) (i : ∀ n, W n ⟶ V) (p : ∀ n, V ⟶ W n),
      (∀ n, HasWeight ζ n (W n)) ∧ (∀ n, i n ≫ p n = 𝟙 _) ∧ ∑ n ∈ S, p n ≫ i n = 𝟙 V := by
  classical
  let e (n : ℤ) : V ⟶ V := ⟨act (weightFunctional ζ n) V, hζ V n⟩
  have he (n : ℤ) : e n ≫ e n = e n := hom_ext <| by
    change act (weightFunctional ζ n) V ∘ₗ act (weightFunctional ζ n) V = _
    rw [act_comp_act, mul'_map_weightFunctional, if_pos rfl]
    rfl
  refine ⟨(finite_setOf_weightSpace_ne_bot ζ V).toFinset, fun n => image (e n) (he n),
    fun n => imageι (e n) (he n), fun n => imageπ (e n) (he n), fun n v => ?_,
    fun n => imageι_π _ _, ?_⟩
  · have h : Hom.toLinearMap (imageι (e n) (he n)) v ∈ weightSpace ζ V n := by
      have h₁ := LinearMap.congr_fun (congrArg Hom.toLinearMap (imageι_comp (e n) (he n))) v
      exact h₁ ▸ act_weightFunctional_mem ζ V n (Hom.toLinearMap (imageι (e n) (he n)) v)
    have h₂ := map_mem_weightSpace ζ (imageπ (e n) (he n)) h
    have h₃ := LinearMap.congr_fun (congrArg Hom.toLinearMap (imageι_π (e n) (he n))) v
    exact (congrArg (· ∈ weightSpace ζ (image (e n) (he n)) n) h₃).mp h₂
  · simp only [imageπ_ι]
    refine hom_ext (LinearMap.ext fun v => ?_)
    rw [toLinearMap_sum]
    refine Submodule.iSup_induction (weightSpace ζ V) (motive := fun v =>
      (∑ n ∈ (finite_setOf_weightSpace_ne_bot ζ V).toFinset, Hom.toLinearMap (e n)) v = v)
        (iSup_weightSpace ζ V ▸ trivial : v ∈ _) (fun χ v hv => ?_) (map_zero _) fun v w hv hw => ?_
    · rw [LinearMap.sum_apply]
      refine (Finset.sum_congr rfl fun n _ => act_weightFunctional_eq ζ V hv n).trans ?_
      rw [Finset.sum_ite_eq]
      refine ite_eq_left_iff.2 fun h => ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
      exact ((Submodule.mem_bot k).1 (h ▸ hv)).symm
    · rw [map_add, hv, hw]

/-- A representation of one weight of a reductive group is a **sum of irreducible
representations** of this weight. -/
theorem HasWeight.exists_simpleParts [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k L]
    [ConnectedSpace (PrimeSpectrum L)] (hL : IsReductive k L) {w : ℤ} {V : FDComod k L}
    (hV : HasWeight ζ w V) :
    ∃ (n : ℕ) (S : Fin n → FDComod k L) (i : ∀ j, S j ⟶ V) (p : ∀ j, V ⟶ S j),
      (∀ j, Simple (S j) ∧ HasWeight ζ w (S j)) ∧ ∑ j, p j ≫ i j = 𝟙 V := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := (hL.isActSemisimple V).isSemisimpleObject
  refine ⟨n, S, fun j => b.ι j ≫ e.inv, fun j => e.hom ≫ b.π j, fun j => ⟨hS j, fun x => ?_⟩, ?_⟩
  · have h₁ := map_mem_weightSpace ζ (e.hom ≫ b.π j) (hV (Hom.toLinearMap (b.ι j ≫ e.inv) x))
    have h₂ : (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j = 𝟙 _ := by simp
    have h₃ := LinearMap.congr_fun (congrArg Hom.toLinearMap h₂) x
    exact (congrArg (· ∈ weightSpace ζ (S j) w) h₃).mp h₁
  · have h₁ := congrArg (fun x => e.hom ≫ x ≫ e.inv) (Limits.IsBilimit.total hb)
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h₁

end MainEquivalence

end
