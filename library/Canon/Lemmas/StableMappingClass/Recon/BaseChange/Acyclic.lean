/-
Classes vanishing on open sets of an orbifold and the germs at its points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Classes
import Canon.Lemmas.StableMappingClass.Recon.Detection.Contractible
import Canon.Lemmas.StableMappingClass.Recon.Detection.Stratum
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Vanishing

/-!
# Germs of an orbifold

The points of an orbifold are centres of charts, so the germs of cohomology there are the
constants.  A class restricts to zero on an open set exactly when a cocycle representing it kills
the cycles there.

## Main results

* `StableMappingClass.Recon.isAcyclicAt_of_isOrbifoldAtlas`: all points of an orbifold.
* `StableMappingClass.Recon.map_restrict_mk_eq_zero_iff`: classes vanishing on a set.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X]

/-- A class restricts to zero on a set exactly when its cocycle kills the cycles there. -/
theorem map_restrict_mk_eq_zero_iff {k : ℕ} (φ : singularCocyclesB ℂ X ℂ k) (U : Set X) :
    singularCohomologyB.map ℂ ℂ k ((ContinuousMap.id X).restrict U)
        (Submodule.Quotient.mk φ) = 0 ↔
      KillsRelCycles univ U φ.1 := by
  refine ⟨fun h z hz hdz => ?_, fun h => ?_⟩
  · obtain ⟨φ', hφ', hU⟩ := ComplexCohomology.exists_rep_isVanishingOn h
    have hdz' := eq_zero_of_mem_sdiff_univ hdz
    have h0 := linearCombination_eq_zero_of_mem_singularCoboundariesB
      (Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 hφ'.symm)) hdz'
    rw [Submodule.coe_subtype, Submodule.coe_sub, linearCombination_sub_cochain,
      IsVanishingOn.linearCombination_eq_zero hU hz, sub_zero] at h0
    exact h0
  · rw [singularCohomologyB.map_mk]
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_singularCoboundariesB_of_forall fun w hw => ?_)
    rw [Submodule.coe_subtype, coe_singularCocycleMap, linearCombination_singularCochainMap_eq]
    refine h _ (singularChainPush_mem_singularChainsIn_of_forall k _ (fun x => x.2) w) ?_
    rw [singularChainBoundary_push_eq_zero _ hw]
    exact Submodule.zero_mem _

/-- **The points of an orbifold have no local cohomology.** -/
theorem isAcyclicAt_of_isOrbifoldAtlas {d : ℕ} {weight : X → ℕ}
    {chart : X → OrbifoldChart d X} (h : IsOrbifoldAtlas weight chart) (x : X) :
    IsAcyclicAt x :=
  h.apply_zero x ▸ (isLocallyContractibleAt_center (chart x)).isAcyclicAt

end StableMappingClass.Recon
