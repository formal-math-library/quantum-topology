import Canon.Lemmas.Analysis.InnerProductSpace.FramePath
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# The times of the second homotopy and the frames along it

The homotopy from the identity to the composite of the map to framed bordisms with its inverse
runs in two stages: first the points move and their frames are carried along, then the frames
detour through spare coordinates.  Both times are functions of one affine function of the
parameter, so that they restrict along the maps of extended simplices.

## Main definitions

* `HigherTangle.Bridge.moveTime c`, `HigherTangle.Bridge.frameTime c`: the two times.
-/

open ProjectionPath

open scoped Topology

namespace HigherTangle.Bridge

open HigherBord

variable {l l' : ℕ} (c : Fin (l + 1) → ℝ) (s : ExtSimplex l)

/-- The time of the motion of the points: it runs while the affine function is at most `1/2`. -/
noncomputable def moveTime : ℝ :=
  Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j) s)

/-- The time of the motion of the frames: it runs while the affine function is at least `1/2`. -/
noncomputable def frameTime : unitInterval :=
  ⟨Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j - 1) s),
    Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The time of the points lies in `[0, 1]`. -/
theorem moveTime_mem : moveTime c s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The time of the points is smooth. -/
theorem isSmooth_moveTime : ExtSimplex.IsSmooth (moveTime c) :=
  (ExtSimplex.isSmooth_affine _).comp_contDiff Real.smoothTransition.contDiff

/-- Where the frames move the points have arrived. -/
theorem moveTime_eq_one_of_frameTime_ne_zero (h : frameTime c s ≠ 0) : moveTime c s = 1 := by
  have e : ExtSimplex.affine (fun j => 2 * c j - 1) s =
      ExtSimplex.affine (fun j => 2 * c j) s - 1 := by
    simp only [ExtSimplex.affine, mul_sub, mul_one, Finset.sum_sub_distrib,
      ExtSimplex.sum_eq_one]
  refine Real.smoothTransition.one_of_one_le (not_lt.1 fun hlt => h (Subtype.ext ?_))
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The time of the points restricts along the maps of extended simplices. -/
theorem moveTime_map (f : Fin (l' + 1) → Fin (l + 1)) (s : ExtSimplex l') :
    moveTime c (ExtSimplex.map f s) = moveTime (c ∘ f) s := by
  simp only [moveTime, ExtSimplex.affine_map]
  rfl

/-- The time of the frames restricts along the maps of extended simplices. -/
theorem frameTime_map (f : Fin (l' + 1) → Fin (l + 1)) (s : ExtSimplex l') :
    frameTime c (ExtSimplex.map f s) = frameTime (c ∘ f) s := by
  simp only [frameTime, ExtSimplex.affine_map]
  rfl

variable {c}

/-- At the beginning nothing has moved. -/
theorem moveTime_frameTime_of_zero (hc : ∀ j, c j = 0) :
    moveTime c s = 0 ∧ frameTime c s = 0 := by
  obtain rfl : c = fun _ => 0 := funext hc
  refine ⟨?_, Subtype.ext ?_⟩
  · simp [moveTime, ExtSimplex.affine_zero]
  · refine Real.smoothTransition.zero_of_nonpos ?_
    simp [ExtSimplex.affine, ExtSimplex.sum_eq_one]

/-- At the end everything has moved. -/
theorem moveTime_frameTime_of_one (hc : ∀ j, c j = 1) :
    moveTime c s = 1 ∧ frameTime c s = 1 := by
  obtain rfl : c = fun _ => 1 := funext hc
  refine ⟨Real.smoothTransition.one_of_one_le ?_, Subtype.ext ?_⟩
  · simp only [ExtSimplex.affine, ← Finset.sum_mul, mul_one, ExtSimplex.sum_eq_one]
    norm_num
  · norm_num [frameTime, ExtSimplex.affine, ExtSimplex.sum_eq_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

end HigherTangle.Bridge
