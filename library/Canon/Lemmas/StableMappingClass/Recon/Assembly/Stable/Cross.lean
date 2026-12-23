/-
Cross products of classes over a field are independent.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ComplexDuality
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Cycle
import Canon.Lemmas.StableMappingClass.Recon.Assembly.DegreePart

/-!
# Cross products are independent

A class is detected by its values on cycles, and a cross product takes on a cross product of
cycles the product of the values.  Hence cross products with linearly independent classes on one
factor vanish together only if the other factors do.

## Main results

* `StableMappingClass.Recon.eq_zero_of_forall_evalCycle`: detection by cycles.
* `StableMappingClass.Recon.eq_zero_of_sum_cross_eq_zero`: independence.
-/

open DirectSum AlgebraicTopology StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The value on a cycle sees only the part of its degree. -/
theorem evalCycle_degreePart {n : ℕ} (z : singularChain X n)
    (hz : singularChainBoundary X n z = 0) (x : ComplexCohomology X) :
    evalCycle z hz (degreePart X n x) = evalCycle z hz x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of i a =>
    have hp : IsPureDegree i (DirectSum.of (singularCohomologyB ℂ X ℂ) i a) := ⟨a, rfl⟩
    rw [hp.degreePart_eq]
    split_ifs with h
    · rfl
    · rw [map_zero]
      exact (evalCycle_of_ne z hz (Ne.symm h) a).symm

/-- **A class is detected by its values on cycles.** -/
theorem eq_zero_of_forall_evalCycle {x : ComplexCohomology X}
    (h : ∀ n (z : singularChain X n) (hz : singularChainBoundary X n z = 0),
      evalCycle z hz x = 0) : x = 0 := by
  refine ext_degreePart fun n => ?_
  rw [map_zero]
  obtain ⟨a, ha⟩ := isPureDegree_degreePart n x
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [ha, show (Submodule.Quotient.mk φ : singularCohomologyB ℂ X ℂ n) = 0 from
    (Submodule.Quotient.mk_eq_zero _).2 (mem_singularCoboundariesB_of_forall fun w hw => ?_)]
  · exact map_zero _
  · rw [Submodule.subtype_apply, ← evalCycle_of_mk w hw φ, ← ha, evalCycle_degreePart, h n w hw]

/-- **Cross products are independent**: if `∑ a_i × b_i = 0` and the `b_i` are linearly
independent, all `a_i` vanish. -/
theorem eq_zero_of_sum_cross_eq_zero {ι : Type*} [Fintype ι] {a : ι → ComplexCohomology X}
    {b : ι → ComplexCohomology Y} (hb : LinearIndependent ℂ b)
    (h : ∑ i, ComplexCohomology.pullback (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (a i) *
      ComplexCohomology.pullback (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (b i) = 0) (i : ι) :
    a i = 0 := by
  refine eq_zero_of_forall_evalCycle fun m z hz =>
    Fintype.linearIndependent_iff.1 hb (fun i => evalCycle z hz (a i))
      (eq_zero_of_forall_evalCycle fun n w hw => ?_) i
  have h' := congrArg (evalCycle (crossChain (m + n) z w)
    (singularChainBoundary_crossChain rfl hz hw)) h
  rw [map_sum, map_zero] at h'
  rw [map_sum, ← h']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalCycle_crossChain rfl hz hw, map_smul, smul_eq_mul]

end StableMappingClass.Recon
