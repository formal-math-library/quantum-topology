/-
The filtered hat complexes of the trefoil and of the figure eight knot, as models.
-/
import Canon.GridConcordance.FilteredComplex

/-!
# Models of the trefoil and of the figure eight knot

* `trefoilComplex`: the staircase of the right-handed trefoil with the variable set to zero,
  three generators in Maslov gradings `0, -1, -2` and levels `1, 0, -1`, with `∂1 = 2`.
* `figureEightComplex`: five generators, one in grading and level `0` and the two arrows
  `1 ↦ 2` from level `1` to level `0` and `3 ↦ 4` from level `0` to level `-1`.
-/

namespace GridConcordance

/-- The differential of the model of the right-handed trefoil: it sends the generator `1` to the
generator `2`. -/
noncomputable def trefoilD : (Fin 3 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 3 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![0, Finsupp.single 2 1, 0]

/-- The values of the differential of the trefoil's model on generators. -/
theorem trefoilD_single (i : Fin 3) :
    trefoilD (Finsupp.single i 1) = ![0, Finsupp.single 2 1, 0] i := by
  rw [trefoilD, Finsupp.linearCombination_single, one_smul]

/-- The differential of the staircase at a vector: its coefficient at the second generator,
placed at the third. -/
theorem trefoilD_apply (v : Fin 3 →₀ ZMod 2) : trefoilD v = Finsupp.single 2 (v 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, hv, hw, Finsupp.add_apply, Finsupp.single_add]
  | single x r =>
    rw [trefoilD, Finsupp.linearCombination_single]
    fin_cases x <;> simp [Finsupp.smul_single]

/-- The model of the right-handed trefoil. -/
noncomputable abbrev trefoilComplex : FilteredComplex where
  Generator := Fin 3
  finite_generator := inferInstance
  maslov := ![0, -1, -2]
  level := ![1, 0, -1]
  d := trefoilD
  d_comp_d := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    fin_cases i <;> simp [trefoilD_single]
  maslov_of_mem_support i j hj := by
    fin_cases i <;> simp [trefoilD_single] at hj
    simp [hj]
  level_le_of_mem_support i j hj := by
    fin_cases i <;> simp [trefoilD_single] at hj
    simp [hj]

/-- The differential of the model of the figure eight knot: `1 ↦ 2` and `3 ↦ 4`. -/
noncomputable def figureEightD : (Fin 5 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 5 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![0, Finsupp.single 2 1, 0, Finsupp.single 4 1, 0]

/-- The values of the differential of the figure eight's model on generators. -/
theorem figureEightD_single (i : Fin 5) :
    figureEightD (Finsupp.single i 1) =
      ![0, Finsupp.single 2 1, 0, Finsupp.single 4 1, 0] i := by
  rw [figureEightD, Finsupp.linearCombination_single, one_smul]

/-- The model of the figure eight knot. -/
noncomputable abbrev figureEightComplex : FilteredComplex where
  Generator := Fin 5
  finite_generator := inferInstance
  maslov := ![0, 1, 0, 0, -1]
  level := ![0, 1, 0, 0, -1]
  d := figureEightD
  d_comp_d := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    fin_cases i <;> simp [figureEightD_single]
  maslov_of_mem_support i j hj := by
    fin_cases i <;> simp [figureEightD_single] at hj <;> simp [hj]
  level_le_of_mem_support i j hj := by
    fin_cases i <;> simp [figureEightD_single] at hj <;> simp [hj]

end GridConcordance
