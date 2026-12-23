/-
Surjections onto Weyl modules of the restricted quantum group of rank one split when the
highest weight is maximal.
-/
import Canon.Lemmas.Tilting.RankOneHighest

/-!
# Splitting of surjections onto Weyl modules, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field.

* `Tilting.exists_mem_weightSpace_of_mem_range`: a homomorphism from a module of type 1 that
  hits a weight vector hits it by a vector of the same weight.
* `Tilting.exists_section_of_surjective_weylModule`: let `X` be a finite-dimensional module of
  type 1 none of whose weights is greater than `x`.  Every surjective homomorphism from `X` onto
  the Weyl module of highest weight `x` has a section.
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

section Splitting

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
variable {X : Type*} [AddCommGroup X] [Module k X]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X]

/-- In rank one, let `X` be a finite-dimensional module of type 1 none of whose weights is
greater than `x`.  Then every surjective homomorphism from `X` onto the Weyl module of highest
weight `x` has a section: a vector of weight `x` over the highest weight vector is a vector of
maximal weight, and the Weyl module maps to `X` by sending its generator to it. -/
theorem exists_section_of_surjective_weylModule [Module.Finite k X]
    (hX : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k X : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    {x : I → ℤ}
    (hmax : ∀ z : I → ℤ, x default < z default →
      RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z = ⊥)
    (g : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ x)
    (hg : Function.Surjective g) :
    ∃ s : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
      g ∘ₗ s = LinearMap.id := by
  have hrep : Hopf.IsRepHom (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
      (WeylModule.action C k ζ x) (g.restrictScalars k) :=
    fun a => LinearMap.ext fun w => g.map_smul a w
  obtain ⟨v, hv, hgv⟩ := exists_mem_weightSpace_of_mem_range hrep hX
    (WeylModule.highestWeightVector_mem_weightSpace C k ζ x)
    (hg (WeylModule.highestWeightVector C k ζ x))
  have hgv' : g v = WeylModule.highestWeightVector C k ζ x := hgv
  by_cases hv0 : v = 0
  · refine ⟨0, LinearMap.ext_on (WeylModule.span_highestWeightVector C k ζ x) ?_⟩
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, LinearMap.id_apply, ← hgv',
      hv0, map_zero]
  · obtain ⟨-, s, hs⟩ := exists_linearMap_weylModule_of_maximal C ζ hv hmax hv0
    refine ⟨s, LinearMap.ext_on (WeylModule.span_highestWeightVector C k ζ x) ?_⟩
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw, LinearMap.comp_apply, hs, hgv', LinearMap.id_apply]

end Splitting

end Tilting
