/-
The cohomology of the open subsets of a compact orbifold above its dimension.
-/
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.SingularCohomology.TotallyDisconnected
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CentreCocycle

/-!
# Cohomology above the dimension

The cohomology of an open subset of a compact complex orbifold of dimension `d`, with complex
coefficients, is zero above degree `2 d`.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.subsingleton_cohomology`
-/

open AlgebraicTopology Set

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {weight : X → ℕ}
  {chart : X → OrbifoldChart d X}

/-- **An open subset of a compact orbifold has no cohomology above the dimension.** -/
theorem IsOrbifoldAtlas.subsingleton_cohomology (h : IsOrbifoldAtlas weight chart)
    {W : Set X} (hW : IsOpen W) {k : ℕ} (hk : 2 * d < k) :
    Subsingleton (singularCohomologyB ℂ W ℂ k) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 fun x => by
      rw [← show (chart x).map (chart x).centre = x from h.apply_zero x]
      exact (chart x).isClopen_centre.2
    exact subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ W ℂ (by omega)
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundariesB_of_forall fun w hw => ?_)
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
  let i : C(W, X) := (ContinuousMap.id X).restrict W
  have hi : Function.Injective i := Subtype.val_injective
  have hr := singularCochainMap_singularCochainExtend (R := ℚ) k i hi (f ∘ φ.1)
  have hψ : singularCochainExtend ℚ ℚ k i (f ∘ φ.1) ∈ cocyclesOn W k := by
    refine (mem_relativeCochains_iff_isVanishingOn (R := ℚ)).1
      (mem_relativeCochains_iff_restrict_eq_zero.2 ?_)
    rw [singularCochainMap_singularCoboundary, hr, singularCoboundary_comp_linearMap,
      mem_singularCocycles_iff.1 φ.2]
    exact funext fun _ => map_zero f
  have h0 := linearCombination_eq_zero_of_mem_coboundariesOn
    ((h.isIntegrationCycle.isCycleDualityOn hd W hW).mem_coboundariesOn hψ fun q hq => by omega)
    (singularChainPush_mem_singularChainsIn_of_forall k i (fun x => x.2) w)
    (singularChainBoundary_push_eq_zero i hw)
  rwa [← linearCombination_singularCochainMap_eq (R := ℚ), hr,
    linearCombination_comp_linearMap] at h0

end StableMappingClass.Moduli
