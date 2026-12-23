import Canon.Models.KroneckerModTwo
import Canon.Models.CircleCohomology

open CategoryTheory Opposite Limits TopPair AlgebraicTopology Simplicial

noncomputable section

namespace KroneckerModTwo

abbrev S : TopCat.{0} := TopCat.of Circle

def windClass : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) (1 : ℕ)).obj
    (op S) :=
  (SingularCup.absEquiv R S 1).symm (CircleCohomology.windClass R)

theorem windClass_ne_zero : windClass ≠ 0 := fun h =>
  CircleCohomology.windClass_ne_zero R ((SingularCup.absEquiv R S 1).symm.injective
    (h.trans (map_zero _).symm))

def fundamentalClass : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).obj S :=
  FirstHomology.cls (ZMod 2) FirstHomology.circPath

theorem fundamentalClass_unique :
    ∃! μ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj S, μ ≠ 0 := by
  refine ⟨fundamentalClass, fun h => ?_, fun μ hμ => ?_⟩
  · have e := congrArg (FirstHomology.circleEquiv (ZMod 2)) h
    rw [fundamentalClass, FirstHomology.circleEquiv_circPath, map_zero] at e
    exact one_ne_zero e
  · apply (FirstHomology.circleEquiv (ZMod 2)).injective
    rw [fundamentalClass, FirstHomology.circleEquiv_circPath]
    have : FirstHomology.circleEquiv (ZMod 2) μ ≠ 0 := fun h =>
      hμ ((FirstHomology.circleEquiv (ZMod 2)).injective (h.trans (map_zero _).symm))
    generalize FirstHomology.circleEquiv (ZMod 2) μ = t at this
    fin_cases t
    · exact absurd rfl this
    · rfl

theorem pair_windClass_fundamentalClass : pair S 1 windClass fundamentalClass = 1 := by
  have e := pair_mk S 1 ⟨CircleCohomology.wind R, CircleCohomology.wind_mem R⟩
    (FirstHomology.Singular.cyc (R := ZMod 2) (X := Circle)
      (FirstHomology.Singular.c1 (ZMod 2) Circle (FirstHomology.ch (ZMod 2)
        FirstHomology.circPath)) (FirstHomology.Singular.d_c1_zc (R := ZMod 2) (X := Circle)
          ⟨_, FirstHomology.Loops.loop_mem (R := ZMod 2) FirstHomology.circPath⟩))
  rw [fundamentalClass, FirstHomology.cls, FirstHomology.Singular.kap_apply]
  refine e.trans ?_
  rw [FirstHomology.Singular.iCycles_cyc, FirstHomology.Singular.c1, FirstHomology.ch,
    Finsupp.linearCombination_single, one_smul]
  refine (evalChain_single S 1 _ _).trans ?_
  exact congrArg ULift.down (CircleCohomology.wind_loop R)

theorem zero_not_bijective :
    ¬ Function.Bijective (0 : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R)
      (1 : ℕ)).obj (op S) →+ ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj S →+ ZMod 2) := fun h =>
  windClass_ne_zero (h.1 (by rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]))

end KroneckerModTwo
