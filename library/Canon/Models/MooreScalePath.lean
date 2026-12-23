import Canon.Topology.Stratified.VariFraming

open unitInterval

namespace MooreLiftData

open VectInj.Framed

/-- The path `s ↦ (1 + s) • id` of injections `ℝ¹ ↪ ℝ¹`, `s ∈ [0, 1]`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def scalePath : C(I, Inj 1 1) :=
  ⟨fun s => ⟨(1 + s.1) • ContinuousLinearMap.id ℝ _, fun x y h => by
      have hs : (1 + s.1 : ℝ) ≠ 0 := by linarith [s.2.1]
      simpa [smul_right_inj hs] using h⟩,
    ((continuous_const.add continuous_subtype_val).smul continuous_const).subtype_mk _⟩

/-- The path starts at the end point of the identity of `(1, id)`, the identity of `ℝ¹`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem endpoint_idPath_eq_scalePath_zero :
    endpoint (idPath (unitTop.obj ⟨1⟩)) = scalePath 0 := by
  apply Subtype.ext
  change ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
    (1 + 0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  rw [add_zero, one_smul]

end MooreLiftData
