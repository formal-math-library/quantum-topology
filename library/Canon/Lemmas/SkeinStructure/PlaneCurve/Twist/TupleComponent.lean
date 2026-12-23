/-
The components of a product of subspaces.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair

/-!
# The components of a product of subspaces

A product of subspaces is read factor by factor, and each factor is its image under the projection
to that factor.  A map on each factor carries products to products.

## Main definitions

* `SkeinStructure.PlaneCurve.eachFactor`, `SkeinStructure.PlaneCurve.tupleEquiv`: a map, an
  equivalence on each factor.
* `SkeinStructure.PlaneCurve.flagMember`: one member of a tuple.

## Main results

* `SkeinStructure.PlaneCurve.mem_tupleSubspace`.
* `SkeinStructure.PlaneCurve.map_funLeft_tupleSubspace`.
* `SkeinStructure.PlaneCurve.map_eachFactor_tupleSubspace`: products go to products under a map
  on each factor.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type}

/-- A product of subspaces is read factor by factor. -/
theorem mem_tupleSubspace {β : Type} {F : β → Submodule ℂ (ι → ℂ)} {v : β × ι → ℂ} :
    v ∈ tupleSubspace F ↔ ∀ q, (fun i => v (q, i)) ∈ F q := by
  simp [tupleSubspace, Submodule.mem_iInf]
  rfl

/-- A component of a product of subspaces. -/
theorem map_funLeft_tupleSubspace {γ : Type} (F : γ → Submodule ℂ (ι → ℂ)) (u : γ) :
    (tupleSubspace F).map (LinearMap.funLeft ℂ ℂ (Prod.mk u)) = F u := by
  classical
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_tupleSubspace.1 hv u
  · refine ⟨fun z => if z.1 = u then x z.2 else 0, mem_tupleSubspace.2 fun u' => ?_, ?_⟩
    · by_cases hu : u' = u
      · subst hu
        simpa using hx
      · simp only [if_neg hu]
        exact zero_mem _
    · funext i
      simp [LinearMap.funLeft_apply]

/-- The map `T` on each factor of a product of coordinates. -/
def eachFactor {κ' : Type} (β : Type) (T : (ι → ℂ) →ₗ[ℂ] κ' → ℂ) :
    (β × ι → ℂ) →ₗ[ℂ] β × κ' → ℂ :=
  LinearMap.pi fun z => LinearMap.proj z.2 ∘ₗ T ∘ₗ LinearMap.funLeft ℂ ℂ (Prod.mk z.1)

/-- A map on each factor, factor by factor. -/
theorem eachFactor_apply {κ' β : Type} (T : (ι → ℂ) →ₗ[ℂ] κ' → ℂ) (v : β × ι → ℂ) (q : β) :
    (fun k => eachFactor β T v (q, k)) = T fun i => v (q, i) :=
  rfl

/-- The image of a product under a map on each factor. -/
theorem map_eachFactor_tupleSubspace {κ' β : Type} (T : (ι → ℂ) →ₗ[ℂ] κ' → ℂ)
    (F : β → Submodule ℂ (ι → ℂ)) :
    (tupleSubspace F).map (eachFactor β T) = tupleSubspace fun q => (F q).map T := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact mem_tupleSubspace.2 fun q => ⟨_, mem_tupleSubspace.1 hu q, (eachFactor_apply T u q).symm⟩
  · intro hv
    choose u hu hu' using fun q => mem_tupleSubspace.1 hv q
    exact ⟨fun z => u z.1 z.2, mem_tupleSubspace.2 hu, funext fun z => congrFun (hu' z.1) z.2⟩

/-- An equivalence on each factor of a product of coordinates. -/
def tupleEquiv {κ' : Type} (β : Type) (g : (ι → ℂ) ≃ₗ[ℂ] κ' → ℂ) :
    (β × ι → ℂ) ≃ₗ[ℂ] β × κ' → ℂ :=
  LinearEquiv.ofLinearMap (eachFactor β g.toLinearMap) (eachFactor β g.symm.toLinearMap)
    (LinearMap.ext fun v => funext fun z =>
      congrFun (g.apply_symm_apply fun k => v (z.1, k)) z.2)
    (LinearMap.ext fun v => funext fun z =>
      congrFun (g.symm_apply_apply fun i => v (z.1, i)) z.2)

variable {β : Type}

/-- The member `i` of a tuple of subspaces. -/
def flagMember (i : β) (P : Submodule ℂ (β × ι → ℂ)) : Submodule ℂ (ι → ℂ) :=
  P.map (LinearMap.funLeft ℂ ℂ (Prod.mk i))

/-- The member of a product of subspaces is the factor. -/
theorem flagMember_tupleSubspace (F : β → Submodule ℂ (ι → ℂ)) (i : β) :
    flagMember i (tupleSubspace F) = F i :=
  map_funLeft_tupleSubspace F i

end SkeinStructure.PlaneCurve

end
