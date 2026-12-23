import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleSupport
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PlaneTurn
import Mathlib.LinearAlgebra.Projection

/-!
# Finitely many relative classes

Coboundaries that vanish on the boundary are in the radical of the cup form, and
finitely many relative cycles of a filling detect all others. So a finite-dimensional space of
relative cocycles exhausts them modulo the radical.
-/

noncomputable section

open Set Module
open scoped Manifold

namespace Canon

variable {X : Type} [TopologicalSpace X] {A : Set X}

/-- The coboundary of a one-cochain is its evaluation on the boundary. -/
theorem coboundaryOne_eq_evalChain (β : SingularSimplex X 1 → ℝ) (σ : SingularSimplex X 2) :
    coboundaryOne β σ = evalChain β (singularBoundary X 1 σ.toChain) := by
  simp [coboundaryOne, singularBoundary_toChain, Fin.sum_univ_three, sub_eq_add_neg]

/-- A coboundary pairs to zero, on either side, with every relative cocycle on a chain with boundary
in `A`, as the latter vanishes there. -/
theorem cupEvaluation_eq_zero_of_coboundary {β : SingularSimplex X 1 → ℝ}
    {a b : SingularSimplex X 2 → ℝ}
    (ha : ∀ σ, a σ = evalChain β (singularBoundary X 1 σ.toChain))
    (hb : b ∈ relativeTwoCocycles A) {c : singularChains X 4}
    (hc : singularBoundary X 3 c ∈ chainsWithin A 3) :
    cupEvaluation c a b = 0 ∧ cupEvaluation c b a = 0 := by
  have e : a = coboundaryOne β := funext fun σ ↦ (ha σ).trans (coboundaryOne_eq_evalChain β σ).symm
  subst e
  constructor
  · rw [cupEvaluation_coboundary_left β hb c]
    refine evalChain_eq_zero_of_mem (P := fun σ : SingularSimplex X 3 ↦ range σ ⊆ A)
      (fun σ hσ ↦ ?_) hc
    rw [cupOneTwo, hb.2 _ ((range_comp_subset_range _ σ).trans hσ), mul_zero]
  · rw [cupEvaluation_coboundary_right hb β c]
    refine evalChain_eq_zero_of_mem (P := fun σ : SingularSimplex X 3 ↦ range σ ⊆ A)
      (fun σ hσ ↦ ?_) hc
    rw [cupTwoOne, hb.2 _ ((range_comp_subset_range _ σ).trans hσ), zero_mul]

namespace Bordism

variable {M : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))
  {f : W.carrier → ℝ}

/-- A finite-dimensional space of relative cocycles exhausts them modulo the radical. -/
theorem exists_finiteDimensional_exhausting
    (hf : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary) {c : singularChains W.carrier 4}
    (hc : singularBoundary W.carrier 3 c ∈ chainsWithin ((collarModel 3).boundary W.carrier) 3) :
    ∃ V : Submodule ℝ (relativeTwoCocycles ((collarModel 3).boundary W.carrier)),
      FiniteDimensional ℝ V ∧ ∀ a, ∃ v ∈ V, ∀ b,
        relativeCupForm ((collarModel 3).boundary W.carrier) c (a - v) b = 0 ∧
        relativeCupForm ((collarModel 3).boundary W.carrier) c b (a - v) = 0 := by
  obtain ⟨𝒟, h𝒟⟩ := W.exists_relCycles_univ hf
  let T : relativeTwoCocycles ((collarModel 3).boundary W.carrier) →ₗ[ℝ] (𝒟 → ℝ) :=
    { toFun := fun a D ↦ evalChain a.1 D.1
      map_add' := fun a a' ↦ funext fun D ↦ DFunLike.congr_fun (singularChains_addHom_ext
        (f := evalChain (a + a').1) (g := evalChain a.1 + evalChain a'.1) fun σ ↦ by simp) D.1
      map_smul' := fun t a ↦ funext fun D ↦ DFunLike.congr_fun (singularChains_addHom_ext
        (f := evalChain (t • a).1) (g := (AddMonoidHom.mulLeft t).comp (evalChain a.1))
        fun σ ↦ by simp) D.1 }
  obtain ⟨V, hV⟩ := (LinearMap.ker T).exists_isCompl
  refine ⟨V, Module.Finite.of_injective (T.comp V.subtype) fun x y hxy ↦ ?_, fun a ↦ ?_⟩
  · have hker : (x - y : V).1 ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, AddSubgroupClass.coe_sub, map_sub]
      exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (Subtype.ext ((Submodule.disjoint_def.1 hV.disjoint) _ hker (x - y).2))
  obtain ⟨k, hk, v, hv, hkv⟩ := Submodule.mem_sup.1
    (show a ∈ LinearMap.ker T ⊔ V by rw [hV.sup_eq_top]; trivial)
  refine ⟨v, hv, fun b ↦ ?_⟩
  obtain ⟨β, -, hkβ⟩ := (h𝒟 k.1 (fun z _ ↦ DFunLike.congr_fun (singularChains_addHom_ext
      (f := (evalChain k.1).comp (singularBoundary W.carrier 2)) (g := 0) fun τ ↦ by
        rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, AddMonoidHom.zero_apply,
          ← k.2.1 τ]
        exact Finset.sum_congr rfl fun i _ ↦ by simp) z)
    k.2.2 fun D hD ↦ congrFun hk ⟨D, hD⟩).exists_primitive
  rw [show a - v = k from sub_eq_of_eq_add hkv.symm]
  exact cupEvaluation_eq_zero_of_coboundary (fun σ ↦ (hkβ σ (subset_univ _)).symm) b.2 hc

end Bordism

end Canon

end
