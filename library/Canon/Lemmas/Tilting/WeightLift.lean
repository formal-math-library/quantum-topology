/-
Weight vectors in the range of a homomorphism.
-/
import Canon.Lemmas.Tilting.WeightSeparation

/-!
# Weight vectors in the range of a homomorphism

A homomorphism from a representation of type 1 that hits a weight vector hits it by a vector of
the same weight.

## Main results

* `Tilting.exists_mem_weightSpace_of_mem_range`: a homomorphism from a module of type 1 that
  hits a weight vector hits it by a vector of the same weight.
-/

namespace Tilting

open QuantumGroup Module

section Lift

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}

/-- Over a field, a homomorphism from a representation of type 1 that hits a vector of weight
`x` hits it by a vector of weight `x`. -/
theorem exists_mem_weightSpace_of_mem_range {g : V →ₗ[k] W} (hg : Hopf.IsRepHom ρ σ g)
    (hρ : RestrictedUq.IsTypeOne ρ) {x : I → ℤ} {w : W} (hw : w ∈ RestrictedUq.weightSpace σ x)
    (hwg : w ∈ LinearMap.range g) :
    ∃ v ∈ RestrictedUq.weightSpace ρ x, g v = w := by
  classical
  obtain ⟨p, rfl⟩ := hwg
  have hp : p ∈ ⨆ z : I → ℤ, RestrictedUq.weightSpace ρ z := by
    unfold RestrictedUq.IsTypeOne at hρ
    rw [hρ]
    exact Submodule.mem_top
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hp
  have hsum' : ∑ z ∈ insert x c.support, c z = p := by
    rw [← hsum]
    refine (Finset.sum_subset (Finset.subset_insert x c.support) fun z _ hz => ?_).symm
    exact Finsupp.notMem_support_iff.1 hz
  have key := RestrictedUq.mem_of_sum_weightSpace_mem σ ⊥
    (fun j u hu => by
      rw [Submodule.mem_bot] at hu ⊢
      rw [hu, map_zero])
    (insert x c.support) (fun z => g (c z) - if z = x then g p else 0)
    (fun z _ => by
      refine Submodule.sub_mem _ (RestrictedUq.map_weightSpace_le hg z ⟨_, hc z, rfl⟩) ?_
      split_ifs with hz
      · rw [hz]
        exact hw
      · exact Submodule.zero_mem _)
    (by
      rw [Finset.sum_sub_distrib, ← map_sum, hsum', Finset.sum_ite_eq',
        if_pos (Finset.mem_insert_self x c.support), sub_self]
      exact Submodule.zero_mem _)
    x (Finset.mem_insert_self x c.support)
  rw [Submodule.mem_bot, if_pos rfl, sub_eq_zero] at key
  exact ⟨c x, hc x, key⟩

end Lift

end Tilting
