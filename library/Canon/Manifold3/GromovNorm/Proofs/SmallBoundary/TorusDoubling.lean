/-
A self-map of finitely many tori that doubles their two-cycles up to boundaries.
-/
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.ChainPush
import Canon.Lemmas.SingularHomology.TorusMap
import Canon.Lemmas.SingularHomology.TorusTwoCyclic

/-!
# Doubling the two-cycles of a union of tori

The map `(z, w) ↦ (z, w ^ 2)` acts as `2` on the second homology of the torus, which is cyclic
and is detected by the cup functional of the two projections.  Since a singular simplex of a
disjoint union of tori lies in one of them, the map doubles every two-cycle of finitely many
tori up to a boundary.

## Main results

* `Manifold3.SmallBoundary.exists_sbdry_eq_push_squareSnd_sub`: one torus.
* `Manifold3.SmallBoundary.exists_sbdry_eq_push_squareTori_sub`: finitely many tori.
-/

open AlgebraicTopology CategoryTheory Finsupp Opposite Simplicial SingularSubdivision

noncomputable section

namespace Manifold3.SmallBoundary

/-- The self-map `(z, w) ↦ (z, w ^ 2)` of the torus. -/
def squareSnd : C(Circle × Circle, Circle × Circle) :=
  ⟨fun p => (p.1, p.2 ^ (2 : ℤ)),
    continuous_fst.prodMk ((continuous_zpow 2).comp continuous_snd)⟩

/-- The self-map `(z, w) ↦ (z, w ^ 2)` on each of finitely many tori. -/
def squareTori (k : ℕ) : C(Fin k × (Circle × Circle), Fin k × (Circle × Circle)) :=
  ⟨fun p => (p.1, squareSnd p.2), continuous_fst.prodMk (squareSnd.continuous.comp continuous_snd)⟩

/-- The torus map `(z, w) ↦ (z, w ^ 2)` is multiplication by `2` on the second homology. -/
theorem map_squareSnd (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom squareSnd)).hom y = y + y := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let S := (H.map (TopCat.ofHom squareSnd)).hom
  obtain ⟨e, he⟩ := SingularHomology.exists_generator_homologyTwo_torus
  obtain ⟨m, hm⟩ := he (S e)
  suffices hm2 : m = 2 by
    obtain ⟨k, rfl⟩ := he y
    show S (k • e) = _
    rw [map_zsmul, ← hm, hm2, smul_comm]
    exact two_zsmul _
  obtain ⟨z, hz, -⟩ := exists_torus_cycle
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_torus
    (ContinuousMap.fst : C(Circle × Circle, Circle)) ContinuousMap.snd
  let T : H.obj (TopCat.of (Circle × Circle)) :=
    (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × Circle))).homologyπ 2).hom z)
  have h1 := hΦ z hz (ContinuousMap.id _) (ContinuousMap.id Circle)
    (ContinuousMap.const Circle 1) (ContinuousMap.const Circle 1) (ContinuousMap.id Circle)
    (fun s t => (mul_one s).symm) (fun s t => (one_mul t).symm)
  have h2 := hΦ z hz squareSnd (ContinuousMap.id Circle)
    (ContinuousMap.const Circle 1) (ContinuousMap.const Circle 1)
    ⟨fun w : Circle => w ^ (2 : ℤ), continuous_zpow 2⟩
    (fun s t => (mul_one s).symm) (fun s t => (one_mul (t ^ (2 : ℤ))).symm)
  have hid : (H.map (TopCat.ofHom (ContinuousMap.id (Circle × Circle)))).hom T = T := by
    rw [show TopCat.ofHom (ContinuousMap.id (Circle × Circle)) = 𝟙 _ from rfl, H.map_id]
    rfl
  rw [Circle.degree_id, Circle.degree_const] at h1 h2
  rw [Circle.degree_zpow] at h2
  erw [hid] at h1
  obtain ⟨k, hk⟩ := he T
  have hST : S T = m • T := by
    rw [← hk, map_zsmul, ← hm, smul_comm]
  have h3 : Φ (S T) = (m : ℝ) * Φ T := by
    rw [hST, map_zsmul, zsmul_eq_mul]
  have h4 : Φ (S T) = 2 * Φ T := by
    rw [h1]
    refine h2.trans ?_
    push_cast
    ring
  have h5 : Φ T ≠ 0 := by
    rw [h1]
    norm_num [Real.pi_ne_zero]
  exact_mod_cast (mul_right_cancel₀ h5 (h3.symm.trans h4))

/-- The torus map `(z, w) ↦ (z, w ^ 2)` doubles every two-cycle up to a boundary. -/
theorem exists_sbdry_eq_push_squareSnd_sub (z : SChain (Circle × Circle) 2)
    (hz : sbdry (Circle × Circle) 1 z = 0) :
    ∃ u, sbdry (Circle × Circle) 2 u = push squareSnd 2 z - (2 : ℤ) • z := by
  set e := chainEquiv (TopCat.of (Circle × Circle))
  set c : singularChain (Circle × Circle) 2 := (e 2).symm z
  have hc : singularChainBoundary (Circle × Circle) 2 c = 0 := by
    apply (e 1).injective
    refine (chainEquiv_intBoundary (TopCat.of (Circle × Circle)) 1 c).trans ?_
    rw [(e 2).apply_symm_apply, hz, map_zero]
  have hpc : singularChainBoundary (Circle × Circle) 2 (singularChainPush 2 squareSnd c) = 0 := by
    apply (e 1).injective
    refine (chainEquiv_intBoundary (TopCat.of (Circle × Circle)) 1 _).trans ?_
    rw [chainEquiv_singularChainPush, (e 2).apply_symm_apply]
    refine (push_sbdry squareSnd z).symm.trans ?_
    rw [hz, map_zero, map_zero]
  have h2c : singularChainBoundary (Circle × Circle) 2 (c + c) = 0 := by
    rw [map_add, hc, add_zero]
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ _ hpc h2c).1 (by
    refine ((homologyMap_cycleClass_symm squareSnd c hc).symm.trans
      (map_squareSnd _)).trans ?_
    rw [map_add]
    exact (cycleClass_add ℤ 2 _ _ (isCycle_singularChainLinearEquivFinsupp_symm c hc)
      (isCycle_singularChainLinearEquivFinsupp_symm c hc)).symm)
  refine ⟨e 3 a, (chainEquiv_intBoundary (TopCat.of (Circle × Circle)) 2 a).symm.trans ?_⟩
  erw [ha]
  rw [map_sub, map_add, chainEquiv_singularChainPush, (e 2).apply_symm_apply, two_zsmul]

/-- The tori map `(z, w) ↦ (z, w ^ 2)` doubles every two-cycle of finitely many tori up to a
boundary. -/
theorem exists_sbdry_eq_push_squareTori_sub (k : ℕ) (z : SChain (Fin k × (Circle × Circle)) 2)
    (hz : sbdry (Fin k × (Circle × Circle)) 1 z = 0) :
    ∃ u, sbdry (Fin k × (Circle × Circle)) 2 u = push (squareTori k) 2 z - (2 : ℤ) • z := by
  classical
  -- the part in one torus, pushed to the torus
  let P : Fin k → ∀ n, SChain (Fin k × (Circle × Circle)) n →ₗ[ℤ] SChain (Circle × Circle) n :=
    fun i n => Finsupp.linearCombination ℤ fun σ =>
      if (σ (stdSimplex.vertex 0)).1 = i then single (ContinuousMap.snd.comp σ) 1 else 0
  let j : Fin k → C(Circle × Circle, Fin k × (Circle × Circle)) := fun i =>
    (ContinuousMap.const _ i).prodMk (ContinuousMap.id _)
  have hconst : ∀ {n : ℕ} (σ : C(Splx n, Fin k × (Circle × Circle))) (s t : Splx n),
      (σ s).1 = (σ t).1 := fun {n} σ s t => by
    have : PreconnectedSpace (Splx n) := isPreconnected_iff_preconnectedSpace.1
      (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    exact PreconnectedSpace.constant (f := fun x => (σ x).1) this
      (continuous_fst.comp σ.continuous)
  have hP : ∀ i, sbdry _ 1 (P i 2 z) = 0 := fun i => by
    have h : sbdry _ 1 ∘ₗ P i 2 = P i 1 ∘ₗ sbdry _ 1 := schain_hom_ext fun σ => by
      simp only [LinearMap.comp_apply, P, sbdry_single, map_sum, map_zsmul,
        linearCombination_single, one_smul, ContinuousMap.comp_apply]
      simp only [hconst σ (face 1 _ _) (stdSimplex.vertex 0)]
      split_ifs
      · rw [sbdry_single]
        rfl
      · simp
    have h' := LinearMap.congr_fun h z
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero] at h'
  have hsum : ∀ c, ∑ i, push (j i) 2 (P i 2 c) = c := fun c => by
    have h : ∑ i, push (j i) 2 ∘ₗ P i 2 = LinearMap.id := schain_hom_ext fun σ => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, P,
        linearCombination_single, one_smul]
      rw [Finset.sum_eq_single (σ (stdSimplex.vertex 0)).1 (fun i _ hi => by
        rw [if_neg (Ne.symm hi), map_zero]) (by simp), if_pos rfl, push_single]
      congr 1
      exact ContinuousMap.ext fun t => Prod.ext (hconst σ _ t) rfl
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun h c
  choose u hu using fun i => exists_sbdry_eq_push_squareSnd_sub (P i 2 z) (hP i)
  refine ⟨∑ i, push (j i) 3 (u i), ?_⟩
  have hcomm : ∀ i c, push (j i) 2 (push squareSnd 2 c) = push (squareTori k) 2 (push (j i) 2 c) :=
    fun i c => by
      have h : push (j i) 2 ∘ₗ push squareSnd 2 = push (squareTori k) 2 ∘ₗ push (j i) 2 :=
        schain_hom_ext fun σ => by
          simp only [LinearMap.comp_apply, push_single]
          rfl
      exact LinearMap.congr_fun h c
  simp only [map_sum, ← push_sbdry, hu, map_sub, map_zsmul, hcomm, Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  rw [← map_sum, hsum]

end Manifold3.SmallBoundary
