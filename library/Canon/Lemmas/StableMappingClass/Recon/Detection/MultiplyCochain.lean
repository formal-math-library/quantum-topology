/-
Injectivity of multiplication in cohomology, on cochains.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Relative
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Cross

/-!
# Injectivity of multiplication, on cochains

If multiplication by the class of a cocycle is injective in cohomology in a degree, a cocycle of
that degree whose product with it vanishes on all cycles vanishes on all cycles; the class may be
carried over by a homeomorphism.

## Main results

* `StableMappingClass.Recon.killsRelCycles_of_mul_injective`.
* `StableMappingClass.Recon.mul_injective_of_homeomorph`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]

/-- **On cochains**: the hypothesis of the step at a stratum from injectivity in cohomology. -/
theorem killsRelCycles_of_mul_injective {s j : ℕ} (N : singularCocyclesB ℂ P ℂ s)
    (h : ∀ x : singularCohomologyB ℂ P ℂ j, ComplexCohomology.of s (Submodule.Quotient.mk N) *
      ComplexCohomology.of j x = 0 → x = 0) {b : singularCochain P ℂ j}
    (hb : singularCoboundary ℂ P ℂ j b = 0)
    (hk : KillsRelCycles univ univ (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) N.1 b)) :
    KillsRelCycles univ univ b := by
  have hx := h (Submodule.Quotient.mk ⟨b, LinearMap.mem_ker.2 hb⟩)
    (eq_zero_of_forall_evalCycle fun n z hz => ?_)
  · intro z _ hdz
    have hmem := (Submodule.Quotient.mk_eq_zero _).1 hx
    refine linearCombination_eq_zero_of_mem_singularCoboundariesB
      hmem (Finsupp.support_eq_empty.1
        (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_))
    exact ((mem_singularChainsIn_iff _).1 hdz σ hσ (Classical.arbitrary _)).2 trivial
  · rcases eq_or_ne (s + j) n with rfl | hne
    · rw [evalCycle_mul_of z hz rfl]
      exact hk z ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _)
        (by rw [hz]; exact Submodule.zero_mem _)
    · exact evalCycle_mul_of_ne z hz hne _ _

/-- Injectivity of multiplication passes along a homeomorphism. -/
theorem mul_injective_of_homeomorph (e : P ≃ₜ Q) {j : ℕ} {a : ComplexCohomology Q}
    (h : ∀ x : singularCohomologyB ℂ Q ℂ j, a * ComplexCohomology.of j x = 0 → x = 0)
    (x : singularCohomologyB ℂ P ℂ j)
    (hx : ComplexCohomology.pullback (e : C(P, Q)) a * ComplexCohomology.of j x = 0) : x = 0 := by
  have hid : ((e : C(P, Q))).comp (e.symm : C(Q, P)) = ContinuousMap.id Q :=
    ContinuousMap.ext e.apply_symm_apply
  have h1 := h (singularCohomologyB.map ℂ ℂ j (e.symm : C(Q, P)) x) (by
    have hx' := congrArg (ComplexCohomology.pullback (e.symm : C(Q, P))) hx
    rw [map_mul, map_zero, ← AlgHom.comp_apply, ← singularCohomologyRingMap_comp, hid,
      singularCohomologyRingMap_id, AlgHom.id_apply] at hx'
    exact (congrArg (a * ·) (singularCohomologyRingMap_of ℂ _ j x)).symm.trans hx')
  have hid' : ((e.symm : C(Q, P))).comp (e : C(P, Q)) = ContinuousMap.id P :=
    ContinuousMap.ext e.symm_apply_apply
  have h2 := congrArg (singularCohomologyB.map ℂ ℂ j (e : C(P, Q))) h1
  rwa [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hid',
    singularCohomologyB.map_id, LinearMap.id_apply] at h2

end StableMappingClass.Recon
