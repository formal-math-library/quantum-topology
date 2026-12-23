/-
A filtered complex with two generators and one arrow.
-/
import Canon.GridConcordance.FilteredComplex

/-!
# The interval

`intervalComplex m a b` is the complex with two generators, `0` in Maslov grading `m + 1` and
level `a` and `1` in grading `m` and level `b ≤ a`, whose differential sends `0` to `1`.
-/

namespace GridConcordance

/-- The differential of the interval: it sends the generator `0` to the generator `1`. -/
noncomputable def intervalD : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![Finsupp.single 1 1, 0]

/-- The values of the differential of the interval on generators. -/
theorem intervalD_single (i : Fin 2) :
    intervalD (Finsupp.single i 1) = ![Finsupp.single 1 1, 0] i := by
  rw [intervalD, Finsupp.linearCombination_single, one_smul]

/-- The interval: generators `0` and `1` of gradings `m + 1`, `m` and levels `a`, `b`, with
`∂0 = 1`. -/
noncomputable abbrev intervalComplex (m a b : ℤ) (h : b ≤ a) : FilteredComplex where
  Generator := Fin 2
  finite_generator := inferInstance
  maslov := ![m + 1, m]
  level := ![a, b]
  d := intervalD
  d_comp_d := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    fin_cases i <;> simp [intervalD_single]
  maslov_of_mem_support i j hj := by
    fin_cases i <;> simp [intervalD_single] at hj
    simp [hj]
  level_le_of_mem_support i j hj := by
    fin_cases i <;> simp [intervalD_single] at hj
    simpa [hj] using h

end GridConcordance
