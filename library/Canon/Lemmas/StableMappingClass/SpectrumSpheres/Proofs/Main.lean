import Canon.Lemmas.StableMappingClass.RationalLoop.Spheres
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.SlantRelations
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.ThomHomology

/-!
# The spectrum of complex lines has small spheres

The homology of its spaces relative to the base point is cyclic in high degrees and zero in the odd
ones, so its infinite loop space has rationally small homotopy.

## Main results

* `StableMappingClass.hasSmallSpheres_componentMonoid_madsenTillmann`
-/

noncomputable section

namespace StableMappingClass

open Canon CobordismProgram CobordismProgram.MadsenTillmann CategoryTheory Opposite Simplicial
open RationalLoop

/-- A cycle away from a point differs from a cycle by a chain at the point. -/
theorem exists_cycle_sub_mem {X : Type} [TopologicalSpace X] (x : X) {N : ℕ} (hN : 2 ≤ N)
    {z : singularChains X N} (hz : IsCycleAway ({x}ᶜ) z) :
    ∃ y : reducedCycles X N, (y : singularChains X N) - z ∈ chainsWithin {x} N := by
  obtain ⟨N, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
  rw [isCycleAway_succ, compl_compl] at hz
  obtain ⟨c, hc⟩ := exists_pushChain_eq hz
  let cc : reducedCycles ({x} : Set X) (N + 1) := ⟨c, mem_reducedCycles_of_pushChain (by
    rw [hc]
    exact singularBoundary_mem_reducedCycles z)⟩
  have := subsingleton_reducedHomology_of_contractible (X := ({x} : Set X)) (n := N + 1)
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 (Subsingleton.elim (reducedClass cc) 0)
  refine ⟨⟨z - pushChain (subtypeInclusion {x}) (N + 2) w, ?_⟩, ?_⟩
  · show singularBoundary X (N + 1) _ = 0
    rw [map_sub, ← pushChain_singularBoundary, hw]
    exact sub_eq_zero.2 hc.symm
  · rw [sub_sub_cancel_left]
    exact neg_mem (pushChain_mem (subtypeInclusion {x}) (fun p => p.2) w)

/-- A chain near a cycle of class zero bounds away from the point. -/
theorem isNullAway_of_reducedClass_eq_zero {X : Type} [TopologicalSpace X] {x : X} {N : ℕ}
    {z : singularChains X N} {y : reducedCycles X N}
    (hy : (y : singularChains X N) - z ∈ chainsWithin {x} N) (h : reducedClass y = 0) :
    IsNullAway ({x}ᶜ) z := by
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 h
  refine ⟨w, ?_⟩
  rw [compl_compl, hw, ← neg_sub]
  exact neg_mem hy

/-- In the spaces of the spectrum the cycles away from the base point are torsion in odd
degrees. -/
theorem isTorsionAway_of_odd {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (ho : Odd N)
    {z : singularChains ((madsenTillmann complexTheta).space (2 * M)) N}
    (hz : IsCycleAway ({(madsenTillmann complexTheta).base (2 * M)}ᶜ) z) :
    IsTorsionAway ({(madsenTillmann complexTheta).base (2 * M)}ᶜ) z := by
  obtain ⟨y, hy⟩ := exists_cycle_sub_mem _ hN hz
  have := (reducedHomology_thomSpace hM (show 0 < N by omega)).2 ho
  exact .of_null (isNullAway_of_reducedClass_eq_zero hy (Subsingleton.elim _ _))

/-- In the spaces of the spectrum any two cycles away from the base point are dependent. -/
theorem exists_dependent_of_isCycleAway {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    {z z' : singularChains ((madsenTillmann complexTheta).space (2 * M)) N}
    (hz : IsCycleAway ({(madsenTillmann complexTheta).base (2 * M)}ᶜ) z)
    (hz' : IsCycleAway ({(madsenTillmann complexTheta).base (2 * M)}ᶜ) z') :
    ∃ a a' : ℤ, (a ≠ 0 ∨ a' ≠ 0) ∧
      IsTorsionAway ({(madsenTillmann complexTheta).base (2 * M)}ᶜ) (a • z + a' • z') := by
  obtain ⟨y, hy⟩ := exists_cycle_sub_mem _ hN hz
  obtain ⟨y', hy'⟩ := exists_cycle_sub_mem _ hN hz'
  obtain ⟨g, hg⟩ := (reducedHomology_thomSpace hM (show 0 < N by omega)).1.exists_zsmul_surjective
  obtain ⟨p, hp⟩ := hg (reducedClass y)
  obtain ⟨q, hq⟩ := hg (reducedClass y')
  obtain ⟨a, a', hne, h0⟩ : ∃ a a' : ℤ, (a ≠ 0 ∨ a' ≠ 0) ∧ a * p + a' * q = 0 := by
    by_cases hp0 : p = 0
    · exact ⟨1, 0, .inl one_ne_zero, by rw [hp0]; ring⟩
    · exact ⟨q, -p, .inr (neg_ne_zero.2 hp0), by ring⟩
  refine ⟨a, a', hne, .of_null ?_⟩
  refine isNullAway_of_reducedClass_eq_zero (y := a • y + a' • y') ?_ ?_
  · rw [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, add_sub_add_comm,
      ← zsmul_sub, ← zsmul_sub]
    exact add_mem (zsmul_mem hy a) (zsmul_mem hy' a')
  · rw [map_add, map_zsmul, map_zsmul, ← hp, ← hq]
    simp only [smul_smul]
    rw [← add_zsmul, h0, zero_zsmul]

/-- **The infinite loop space of the spectrum of complex lines has small spheres.** -/
theorem hasSmallSpheres_componentMonoid_madsenTillmann :
    HasSmallSpheres (componentMonoid (madsenTillmann complexTheta)) where
  edge v := nonempty_edge_component (baseVertex _) (HigherCat.mem_componentsSubcomplex_zero.2 rfl) v
  null n b hb := exists_power_extension
    (fun q => ⟨2 * (q + 2), by omega, pathConnectedSpace_thomSpace (by omega)⟩) b hb
  odd m b := mapH_eq_zero_of_torsion
    (fun q => ⟨2 * (q + 2), by omega, pathConnectedSpace_thomSpace (by omega),
      fun _ hz => isTorsionAway_of_odd (by omega) (by omega) ⟨m + (q + 2), by ring⟩ hz⟩) b
  even m := exists_span_of_dependent (n := 2 * m + 1)
    fun q => ⟨2 * (q + 2), by omega, pathConnectedSpace_thomSpace (by omega),
      fun _ _ hz hz' => exists_dependent_of_isCycleAway (by omega) (by omega) hz hz'⟩

end StableMappingClass
