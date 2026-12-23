/-
Integrals of a form with primitives on two open sets.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Chains
import Canon.Lemmas.Manifold.LocalCohomology.Contraction

/-!
# Integrals of a form with two primitives

A form on a manifold covered by two open sets has a primitive on each of them.  Its integral over a
chain whose boundary lies where the first primitive vanishes is a period of the difference of the
primitives over a cycle in the intersection of the two sets.

## Main results

* `Manifold.DeRhamPeriods.exists_cycle_schainIntegral_eq`.
-/

open Set SingularSubdivision
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {k : ℕ}

/-- **A form with two primitives.**  For open sets `O` and `O'` covering the manifold and a smooth
chain `c` with boundary in a subset `S` of `O` there is a smooth cycle `z` in `O ∩ O'`, such that
the integral over `c` of a closed form with primitives `β` on `O` and `β'` on `O'` is the integral
of `β - β'` over `z`, if the form and `β` vanish on `S`. -/
theorem exists_cycle_schainIntegral_eq {O O' S : Set M} (hO : IsOpen O) (hO' : IsOpen O')
    (hcov : O ∪ O' = univ) (hS : S ⊆ O) {c : SChain M (k + 1 + 1)}
    (hc : c ∈ smoothChains I M (k + 1 + 1)) (hcS : sbdry M (k + 1) c ∈ chainsIn S (k + 1)) :
    ∃ z ∈ smoothChains I M (k + 1), z ∈ chainsIn (O ∩ O') (k + 1) ∧ sbdry M k z = 0 ∧
      ∀ (η : (x : M) → TangentSpace I x [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ)
        (β β' : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        IsSmoothForm I η → extDeriv I η = 0 →
        β ∈ smoothFormsOn (unrestricted (I := I) (M := M)) O (k + 1) →
        β' ∈ smoothFormsOn (unrestricted (I := I) (M := M)) O' (k + 1) →
        (∀ x ∈ O, extDeriv I β x = η x) → (∀ x ∈ O', extDeriv I β' x = η x) →
        (∀ x ∈ S, β x = 0) → (∀ x ∈ S, η x = 0) →
        schainIntegral I η c = schainIntegral I (β - β') z := by
  obtain ⟨D, hD, hDA, a, ha, b, hb, hab, hs⟩ := exists_small_decomposition hO hO' (c := c)
    (hcov ▸ fun σ _ => subset_univ _)
  obtain ⟨has, hbs⟩ := hs _ (isAffineStable_smoothMaps I M) hc
  set e := sbdry M (k + 1) c - sbdry M (k + 1) (D (k + 1) (sbdry M (k + 1) c)) with he
  have heS : e ∈ chainsIn S (k + 1) :=
    Submodule.sub_mem _ hcS (sbdry_mem_chainsIn (hD _ _ _ hcS))
  have hae : sbdry M (k + 1) a = e - sbdry M (k + 1) b := by
    have h := congrArg (sbdry M (k + 1)) hab
    rw [map_add, map_add, map_add, sbdry_sbdry, add_zero] at h
    exact eq_sub_of_add_eq (eq_sub_of_add_eq h.symm)
  have hzs : -sbdry M (k + 1) b ∈ smoothChains I M (k + 1) :=
    Submodule.neg_mem _ (sbdry_mem_smoothChains hbs)
  have hzO : -sbdry M (k + 1) b ∈ chainsIn (O ∩ O') (k + 1) := by
    rw [chainsIn_inter]
    refine ⟨?_, Submodule.neg_mem _ (sbdry_mem_chainsIn hb)⟩
    rw [show -sbdry M (k + 1) b = sbdry M (k + 1) a - e by rw [hae]; abel]
    exact Submodule.sub_mem _ (sbdry_mem_chainsIn ha) (chainsIn_mono hS heS)
  refine ⟨_, hzs, hzO, by rw [map_neg, sbdry_sbdry, neg_zero],
    fun η β β' hη hηd hβ hβ' hdβ hdβ' hβS hηS => ?_⟩
  have h1 : schainIntegral I η a = -schainIntegral I β (sbdry M (k + 1) b) := by
    rw [schainIntegral_congr ha fun y hy => (hdβ y hy).symm, schainIntegral_extDeriv hO hβ has ha,
      hae, map_sub, schainIntegral_congr heS (θ := 0) fun y hy => hβS y hy, schainIntegral_zero,
      zero_sub]
  have h2 : schainIntegral I η b = schainIntegral I β' (sbdry M (k + 1) b) := by
    rw [schainIntegral_congr hb fun y hy => (hdβ' y hy).symm,
      schainIntegral_extDeriv hO' hβ' hbs hb]
  have h3 : schainIntegral I η (sbdry M (k + 1 + 1) (D (k + 1 + 1) c)) = 0 :=
    schainIntegral_sbdry_eq_zero (P := unrestricted (I := I) (M := M)) isOpen_univ
      ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hη _, fun y _ => congrFun hηd y⟩
      (hDA _ (isAffineStable_smoothMaps I M) _ _ hc) fun σ _ => subset_univ _
  have h4 : schainIntegral I η (D (k + 1) (sbdry M (k + 1) c)) = 0 := by
    rw [schainIntegral_congr (hD _ _ _ hcS) (θ := 0) fun y hy => hηS y hy, schainIntegral_zero]
  rw [schainIntegral_sub (hO.inter hO') (smoothFormsOn_anti inter_subset_left _ hβ)
    (smoothFormsOn_anti inter_subset_right _ hβ') hzs hzO, map_neg, map_neg]
  have h := congrArg (schainIntegral I η) hab
  rw [map_add, map_add, map_add, h1, h2, h3, h4] at h
  linarith

end Manifold.DeRhamPeriods

end
