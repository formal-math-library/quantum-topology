/-
Duals of finitely generated representations of type 1 of the restricted quantum group over a
commutative ring.
-/
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Canon.Lemmas.QuantumGroup.RestrictedWeightIndependence
import Canon.Lemmas.Tilting.TypeOneDecomposition

/-!
# Duals of type 1 representations over a commutative ring

Over every commutative ring the weight spaces of a representation of type 1 of the restricted
quantum group are complementary, so the weight projections exist.  A functional composed with
the projection of weight `x` is a weight vector of the dual representation, of weight `-x`; on a
finitely generated module finitely many projections add up to the identity.  Hence the dual of
a finitely generated representation of type 1 is of type 1, over every commutative ring.

* `QuantumGroup.RestrictedUq.IsTypeOne.comp_weightProj_mem_weightSpace_dualRep`: the weight of
  a functional composed with a weight projection.
* `QuantumGroup.RestrictedUq.IsTypeOne.exists_finset_sum_weightProj_eq_one`: finitely many
  weight projections add up to the identity.
* `QuantumGroup.RestrictedUq.IsTypeOne.dualRep_of_finite`: the dual is of type 1.
-/

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- In a representation of type 1 over a commutative ring, a functional composed with the
projection onto the weight space of weight `x` is a weight vector of the dual representation,
of weight `-x`. -/
theorem IsTypeOne.comp_weightProj_mem_weightSpace_dualRep (h : IsTypeOne ρ)
    (φ : Module.Dual B V) (x : I → ℤ) :
    φ ∘ₗ weightProj ρ x ∈ weightSpace (Hopf.dualRep ρ) (-x) := by
  classical
  intro i
  refine ⟨LinearMap.ext fun v => ?_, fun t => LinearMap.ext fun v => ?_⟩
  · refine h.induction (p := fun v =>
      Hopf.dualRep ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i))
          (φ ∘ₗ weightProj ρ x) v =
        ((((ζ ^ C.d i) ^ (-x) i : Bˣ) : B) • (φ ∘ₗ weightProj ρ x)) v) ?_
      (fun a b ha hb => ?_) (fun y v hv => ?_) v
    · rw [map_zero, map_zero]
    · rw [map_add, map_add, ha, hb]
    · rw [Hopf.dualRep_apply_apply, antipode_K, K_neg_root_apply_of_mem_weightSpace hv,
        map_smul, LinearMap.smul_apply, LinearMap.comp_apply, h.weightProj_apply_eq_ite hv x,
        Pi.neg_apply, zpow_neg]
      split_ifs with hyx
      · rw [hyx]
      · rw [map_zero, smul_zero, smul_zero]
  · refine h.induction (p := fun v =>
      Hopf.dualRep ρ (kBinomial (RootDatum.rootLattice C) B ζ i 0 t) (φ ∘ₗ weightProj ρ x) v =
        (qBinomialInt (ζ ^ C.d i) ((-x) i) t • (φ ∘ₗ weightProj ρ x)) v) ?_
      (fun a b ha hb => ?_) (fun y v hv => ?_) v
    · rw [map_zero, map_zero]
    · rw [map_add, map_add, ha, hb]
    · rw [Hopf.dualRep_apply_apply, antipode_kBinomial_zero_apply_of_mem_weightSpace hv,
        map_smul, LinearMap.smul_apply, LinearMap.comp_apply, h.weightProj_apply_eq_ite hv x,
        Pi.neg_apply]
      split_ifs with hyx
      · rw [hyx]
      · rw [map_zero, smul_zero, smul_zero]

omit [Algebra ℚ B] in
/-- In a finitely generated representation of type 1 over a commutative ring, finitely many
weight projections add up to the identity. -/
theorem IsTypeOne.exists_finset_sum_weightProj_eq_one [Module.Finite B V] (h : IsTypeOne ρ) :
    ∃ S : Finset (I → ℤ), ∑ x ∈ S, weightProj ρ x = 1 := by
  classical
  obtain ⟨G, hG⟩ := (Module.finite_def (R := B) (M := V)).1 inferInstance
  have hv : ∀ v : V, ∃ S : Finset (I → ℤ), v ∈ ⨆ x ∈ S, weightSpace ρ x := by
    intro v
    have hv : v ∈ ⨆ x : I → ℤ, weightSpace ρ x := by rw [h]; exact Submodule.mem_top
    exact Submodule.exists_finset_of_mem_iSup _ hv
  choose S hS using hv
  refine ⟨G.biUnion S, ?_⟩
  have key : ∀ (T : Finset (I → ℤ)) (v : V), v ∈ ⨆ x ∈ T, weightSpace ρ x →
      ∀ T' : Finset (I → ℤ), T ⊆ T' → (∑ x ∈ T', weightProj ρ x) v = v := by
    intro T v hv T' hT
    refine Submodule.iSup_induction _ (motive := fun v => (∑ x ∈ T', weightProj ρ x) v = v) hv
      (fun y w hw => ?_) (map_zero _) (fun a b ha hb => by rw [map_add, ha, hb])
    by_cases hy : y ∈ T
    · rw [iSup_pos hy] at hw
      rw [LinearMap.sum_apply, Finset.sum_eq_single y, h.weightProj_apply_of_mem hw]
      · intro z _ hzy
        rw [h.weightProj_apply_eq_ite hw z, if_neg (Ne.symm hzy)]
      · intro hy'
        exact absurd (hT hy) hy'
    · rw [iSup_neg hy, Submodule.mem_bot] at hw
      rw [hw, map_zero]
  refine LinearMap.ext_on hG fun g hg => ?_
  rw [Module.End.one_apply]
  exact key (S g) g (hS g) _ (Finset.subset_biUnion_of_mem S hg)

/-- The dual of a finitely generated representation of type 1 of the restricted quantum group
over a commutative ring is of type 1: a functional is the sum of its composites with the weight
projections. -/
theorem IsTypeOne.dualRep_of_finite [Module.Finite B V] (h : IsTypeOne ρ) :
    IsTypeOne (Hopf.dualRep ρ) := by
  obtain ⟨S, hS⟩ := h.exists_finset_sum_weightProj_eq_one
  rw [IsTypeOne, eq_top_iff]
  rintro φ -
  have hφ : φ = ∑ x ∈ S, φ ∘ₗ weightProj ρ x := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    rw [← map_sum, ← LinearMap.sum_apply, hS, Module.End.one_apply]
  rw [hφ]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.mem_iSup_of_mem (-x) (h.comp_weightProj_mem_weightSpace_dualRep φ x)

end RestrictedUq

end QuantumGroup
