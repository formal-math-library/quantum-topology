/-
Evaluation of complex cohomology on integral cycles.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.Lemmas.Bordism.Lagrangian

/-!
# The value of complex cohomology on an integral cycle

An integral cycle `z` of degree `n` gives a linear functional on `H^*(X; ℂ)`: the value of the
component of degree `n` on `z`, and zero on the other degrees.

## Main definition and results

* `StableMappingClass.Moduli.evalCycle`: the functional.
* `evalCycle_of_mk`, `evalCycle_of_ne`: its values on homogeneous classes.
* `evalCycle_pullback`: pullback is adjoint to the push forward of cycles.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite DirectSum

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The value of cochains on a chain, a linear functional on cochains. -/
def evalChainCochain (z : singularChain X n) : singularCochain X ℂ n →ₗ[ℂ] ℂ where
  toFun φ := Finsupp.linearCombination ℤ φ z
  map_add' φ ψ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' r φ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum, smul_comm r]

/-- A cycle kills coboundaries. -/
theorem linearCombination_eq_zero_of_mem_singularCoboundariesB {φ : singularCochain X ℂ n}
    (hφ : φ ∈ singularCoboundariesB ℂ X ℂ n) {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0) : Finsupp.linearCombination ℤ φ z = 0 := by
  cases n with
  | zero =>
    simp only [singularCoboundariesB, Submodule.mem_bot] at hφ
    subst hφ
    exact (evalChainCochain z).map_zero
  | succ k =>
    simp only [singularCoboundariesB, LinearMap.mem_range] at hφ
    obtain ⟨ψ, rfl⟩ := hφ
    rw [linearCombination_singularCoboundary_eq, hz, map_zero]

/-- The value of a class of degree `n` on an integral cycle. -/
def evalClass (z : singularChain X n) (hz : singularChainBoundary X n z = 0) :
    singularCohomologyB ℂ X ℂ n →ₗ[ℂ] ℂ :=
  Submodule.liftQ _ ((evalChainCochain z).comp (singularCocyclesB ℂ X ℂ n).subtype) fun _ hφ =>
    linearCombination_eq_zero_of_mem_singularCoboundariesB hφ hz

/-- The class of a cocycle takes the value of the cocycle on a cycle. -/
theorem evalClass_mk (z : singularChain X n) (hz : singularChainBoundary X n z = 0)
    (φ : singularCocyclesB ℂ X ℂ n) :
    evalClass z hz (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ φ.1 z :=
  rfl

/-- **Evaluation on a cycle**: the value of the component of degree `n` on the cycle. -/
def evalCycle (z : singularChain X n) (hz : singularChainBoundary X n z = 0) :
    ComplexCohomology X →ₗ[ℂ] ℂ :=
  (evalClass z hz).comp (DirectSum.component ℂ ℕ (fun k => singularCohomologyB ℂ X ℂ k) n)

/-- The value on the class of a cocycle of the degree of the cycle. -/
theorem evalCycle_of_mk (z : singularChain X n) (hz : singularChainBoundary X n z = 0)
    (φ : singularCocyclesB ℂ X ℂ n) :
    evalCycle z hz (ComplexCohomology.of n (Submodule.Quotient.mk φ)) =
      Finsupp.linearCombination ℤ φ.1 z := by
  exact (congrArg (evalClass z hz) (DirectSum.component.lof_self ℂ n _)).trans
    (evalClass_mk z hz φ)

/-- Classes of the other degrees have the value zero. -/
theorem evalCycle_of_ne (z : singularChain X n) (hz : singularChainBoundary X n z = 0) {k : ℕ}
    (hk : k ≠ n) (a : singularCohomologyB ℂ X ℂ k) :
    evalCycle z hz (ComplexCohomology.of k a) = 0 := by
  rw [evalCycle, LinearMap.comp_apply, DirectSum.component.of, dif_neg hk, map_zero]

/-- The push forward of a cycle is a cycle. -/
theorem singularChainBoundary_push_eq_zero (f : C(X, Y)) {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0) :
    singularChainBoundary Y n (singularChainPush n f z) = 0 := by
  rw [singularChainBoundary_singularChainPush, hz, map_zero]

/-- Pullback is adjoint to the push forward of cycles. -/
theorem evalCycle_pullback (f : C(X, Y)) (z : singularChain X n)
    (hz : singularChainBoundary X n z = 0) (a : ComplexCohomology Y) :
    evalCycle z hz (ComplexCohomology.pullback f a) =
      evalCycle (singularChainPush n f z) (singularChainBoundary_push_eq_zero f hz) a := by
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | of k a =>
    rw [singularCohomologyRingMap_of, ← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ]
    by_cases hk : k = n
    · subst hk
      obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
      rw [evalCycle_of_mk, show singularCohomologyB.map ℂ ℂ k f (Submodule.Quotient.mk φ) =
        Submodule.Quotient.mk (singularCocycleMap ℂ ℂ k f φ) from rfl, evalCycle_of_mk,
        linearCombination_singularChainPush]
      rfl
    · rw [evalCycle_of_ne z hz hk, evalCycle_of_ne _ _ hk]

end StableMappingClass.Moduli
