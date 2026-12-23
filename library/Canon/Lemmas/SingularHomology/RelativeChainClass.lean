/-
Relative homology classes of chains of continuous maps.
-/
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# Relative classes of chains of continuous maps

A chain of continuous maps from standard simplices to a space `Y` whose boundary lies in a subset
`B` has a class in `H_n(Y, B; ℤ)`. The class is additive and natural, it is the class of the
simplex on one simplex, and it vanishes exactly when the chain is a boundary plus a chain in `B`.

## Main definitions and results

* `SingularSubdivision.univChain`, `SingularSubdivision.relativeClass`.
* `SingularSubdivision.relativeClass_eq_zero_iff`.
* `SingularSubdivision.map_relativeClass`, `SingularSubdivision.relativeClass_single`.
-/

universe u

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp Opposite Simplicial Set

namespace SingularSubdivision

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A chain of maps into a space as a chain of the whole space, seen as a subspace. -/
def univChain (Y : Type u) [TopologicalSpace Y] (n : ℕ) :
    SChain Y n →ₗ[ℤ] (singularChainComplexB ℤ (univ : Set Y)).X n :=
  (singularChainLinearEquivFinsupp ℤ (univ : Set Y) n).symm.toLinearMap ∘ₗ
    lmapDomain ℤ ℤ fun σ => (TopCat.toSSetObjEquiv (TopCat.of (univ : Set Y)) (op ⦋n⦌)).symm
      (corestrict σ univ fun _ => mem_univ _)

/-- The chain of one simplex. -/
theorem univChain_single (σ : C(Splx n, Y)) :
    univChain Y n (single σ 1) =
      singularChainComplexB.ofSimplex ℤ n (corestrict σ univ fun _ => mem_univ _) := by
  rw [univChain, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
    singularChainLinearEquivFinsupp_ofSimplex, lmapDomain_apply, mapDomain_single]

/-- A chain of a subspace as a chain of maps into the space. -/
def ofSubspaceChain {A : Set Y} (n : ℕ) : (singularChainComplexB ℤ A).X n →ₗ[ℤ] SChain Y n :=
  lmapDomain ℤ ℤ (fun σ => (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)).comp
    (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋n⦌) σ)) ∘ₗ
    (singularChainLinearEquivFinsupp ℤ A n).toLinearMap

/-- The chain of maps of the chain of a simplex. -/
theorem ofSubspaceChain_ofSimplex {A : Set Y} (s : C(Splx n, A)) :
    ofSubspaceChain n (singularChainComplexB.ofSimplex ℤ n s) =
      single ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)).comp s) 1 := by
  rw [ofSubspaceChain, LinearMap.comp_apply, LinearEquiv.coe_coe,
    singularChainLinearEquivFinsupp_ofSimplex, lmapDomain_apply, mapDomain_single,
    Equiv.apply_symm_apply]

/-- Going to the subspace and back is the identity. -/
theorem ofSubspaceChain_univChain (c : SChain Y n) : ofSubspaceChain n (univChain Y n c) = c := by
  suffices h : ofSubspaceChain n ∘ₗ univChain Y n = LinearMap.id from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  rw [LinearMap.comp_apply, univChain_single, ofSubspaceChain_ofSimplex]
  rfl

/-- The passage to chains of maps commutes with the boundaries. -/
theorem ofSubspaceChain_d {A : Set Y} (c : (singularChainComplexB ℤ A).X (n + 1)) :
    ofSubspaceChain n (((singularChainComplexB ℤ A).d (n + 1) n).hom c) =
      sbdry Y n (ofSubspaceChain (n + 1) c) := by
  suffices h : ofSubspaceChain n ∘ₗ ((singularChainComplexB ℤ A).d (n + 1) n).hom =
      sbdry Y n ∘ₗ ofSubspaceChain (n + 1) from LinearMap.congr_fun h c
  refine singularChainComplexB.linearMap_ext ℤ fun s => ?_
  simp only [LinearMap.comp_apply, singularChainComplexB.d_ofSimplex, map_sum, map_zsmul,
    ofSubspaceChain_ofSimplex, sbdry_single]
  rfl

/-- The chain of the whole space commutes with the boundaries. -/
theorem d_univChain (c : SChain Y (n + 1)) :
    ((singularChainComplexB ℤ (univ : Set Y)).d (n + 1) n).hom (univChain Y (n + 1) c) =
      univChain Y n (sbdry Y n c) := by
  suffices h : ((singularChainComplexB ℤ (univ : Set Y)).d (n + 1) n).hom ∘ₗ
      univChain Y (n + 1) = univChain Y n ∘ₗ sbdry Y n from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [ univChain_single,
    singularChainComplexB.d_ofSimplex, sbdry_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, univChain_single]
  rfl

/-- A chain of maps into a subset is a chain of the subset. -/
theorem univChain_mem_range {B : Set Y} (e : SChain Y n)
    (he : ∀ τ ∈ e.support, range τ ⊆ B) :
    univChain Y n e ∈
      LinearMap.range ((inclusionChainMap ℤ univ B (subset_univ B)).f n).hom := by
  rw [← e.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rw [← smul_single_one, map_zsmul]
  refine zsmul_mem ?_ _
  rw [univChain_single]
  exact ⟨_, inclusionChainMap_ofSimplex ℤ univ B (subset_univ B) n τ
    fun x => he τ hτ (mem_range_self x)⟩

/-- A chain of a subset is a chain of maps into it. -/
theorem range_subset_of_mem_support_inclusion {B : Set Y}
    (b : (singularChainComplexB ℤ B).X n) {τ : C(Splx n, Y)}
    (hτ : τ ∈ (ofSubspaceChain n
      (((inclusionChainMap ℤ univ B (subset_univ B)).f n).hom b)).support) :
    range τ ⊆ B := by
  classical
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  rintro _ ⟨t, rfl⟩
  exact forall_mem_of_mem_support_inclusionChainMap ℤ n univ B (subset_univ B) b σ hσ t

/-- The class modulo `B` of a chain of maps. -/
def relativeClass (B : Set Y) (z : SChain Y n) :
    relativeHomology ℤ (univ : Set Y) B (subset_univ B) n :=
  cycleClass ℤ (relativeChainComplex ℤ univ B (subset_univ B)) n
    (((toRelativeChainComplex ℤ univ B (subset_univ B)).f n).hom (univChain Y n z))

/-- A chain with boundary in `B` is a cycle modulo `B`. -/
theorem isCycle_univChain {B : Set Y} (z : SChain Y (n + 1))
    (hz : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ B) :
    IsCycle ℤ (relativeChainComplex ℤ univ B (subset_univ B)) (n + 1)
      (((toRelativeChainComplex ℤ univ B (subset_univ B)).f (n + 1)).hom
        (univChain Y (n + 1) z)) := by
  obtain ⟨b, hb⟩ := univChain_mem_range _ hz
  rw [← d_univChain] at hb
  exact isCycle_map_of_map_eq_d ℤ (S := pairShortComplex ℤ univ B (subset_univ B)) n _ b hb

/-- The class of one simplex is the class of the simplex. -/
theorem relativeClass_single (B : Set Y) (σ : C(Splx n, Y)) :
    relativeClass B (single σ 1) =
      relativeHomology.ofSimplex ℤ univ B (subset_univ B) n σ := by
  rw [relativeClass, univChain_single,
    relativeHomology.ofSimplex_of_mem ℤ univ B (subset_univ B) n σ fun _ => mem_univ _]

/-- The class is additive on chains with boundary in `B`. -/
theorem relativeClass_sub {B : Set Y} (z z' : SChain Y (n + 1))
    (hz : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ B)
    (hz' : ∀ τ ∈ (sbdry Y n z').support, range τ ⊆ B) :
    relativeClass B (z - z') = relativeClass B z - relativeClass B z' := by
  rw [relativeClass, map_sub, map_sub, cycleClass_sub ℤ (n + 1) _ _ (isCycle_univChain z hz)
    (isCycle_univChain z' hz')]
  rfl

/-- The class is additive on chains with boundary in `B`. -/
theorem relativeClass_add {B : Set Y} (z z' : SChain Y (n + 1))
    (hz : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ B)
    (hz' : ∀ τ ∈ (sbdry Y n z').support, range τ ⊆ B) :
    relativeClass B (z + z') = relativeClass B z + relativeClass B z' := by
  rw [relativeClass, map_add, map_add, cycleClass_add ℤ (n + 1) _ _ (isCycle_univChain z hz)
    (isCycle_univChain z' hz')]
  rfl

/-- **The class vanishes exactly for a boundary plus a chain in `B`.** -/
theorem relativeClass_eq_zero_iff {B : Set Y} (z : SChain Y (n + 1))
    (hz : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ B) :
    relativeClass B z = 0 ↔ ∃ (b : SChain Y (n + 2)) (e : SChain Y (n + 1)),
      z = sbdry Y (n + 1) b + e ∧ ∀ τ ∈ e.support, range τ ⊆ B := by
  constructor
  · intro h
    obtain ⟨d, b, hdb⟩ := exists_sub_eq_d_add_inclusionChainMap ℤ (n + 1) univ B (subset_univ B)
      (univChain Y (n + 1) z) 0 (isCycle_univChain z hz)
      (by rw [map_zero]; exact IsCycle.zero ℤ (n + 1))
      (by rw [map_zero, cycleClass_zero]; exact h)
    refine ⟨ofSubspaceChain (n + 2) d,
      ofSubspaceChain (n + 1) (((inclusionChainMap ℤ univ B (subset_univ B)).f (n + 1)).hom b),
      ?_, fun τ hτ => range_subset_of_mem_support_inclusion b hτ⟩
    rw [← ofSubspaceChain_univChain z, ← ofSubspaceChain_d, ← map_add, ← hdb, sub_zero]
  · rintro ⟨b, e, rfl, he⟩
    have h0 : ((toRelativeChainComplex ℤ univ B (subset_univ B)).f (n + 1)).hom
        (univChain Y (n + 1) e) = 0 := by
      obtain ⟨e', he'⟩ := univChain_mem_range e he
      rw [← he', toRelativeChainComplex_inclusionChainMap_apply]
    rw [relativeClass, map_add, map_add, h0, add_zero, ← d_univChain]
    exact (congrArg (cycleClass ℤ _ (n + 1)) (congrArg (fun f => f.hom (univChain Y (n + 2) b))
      ((toRelativeChainComplex ℤ univ B (subset_univ B)).comm (n + 2) (n + 1)).symm)).trans
        (cycleClass_d ℤ (n + 1) _)

/-- **The class is natural.** -/
theorem map_relativeClass (f : C(X, Y)) {B : Set X} {B' : Set Y} (hB : MapsTo f B B')
    (z : SChain X (n + 1)) (hz : ∀ τ ∈ (sbdry X n z).support, range τ ⊆ B) :
    (relativeHomology.map ℤ f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hB (n + 1)).hom
        (relativeClass B z) = relativeClass B' (push f (n + 1) z) := by
  have h : ((singularChainMap ℤ (restrictPair f (mapsTo_univ f (univ : Set X)))).f (n + 1)).hom ∘ₗ
      univChain X (n + 1) = univChain Y (n + 1) ∘ₗ push f (n + 1) := by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply]
    rw [ push_single, univChain_single,
      univChain_single, singularChainComplexB.map_ofSimplex]
    rfl
  rw [relativeClass, relativeHomology.map_cycleClass ℤ (subset_univ B) (n + 1) f (subset_univ B')
    (mapsTo_univ _ _) hB _ (isCycle_univChain z hz),
    ← LinearMap.comp_apply (f := ((singularChainMap ℤ (restrictPair f
      (mapsTo_univ f (univ : Set X)))).f (n + 1)).hom), h]
  rfl

end SingularSubdivision
