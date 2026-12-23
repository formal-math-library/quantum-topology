/-
Isometries between two frames that change nothing over an open set.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedDerivatives

/-!
# Isometries that are trivial over an open set

If an isometry from one frame of a three-manifold to another one is the identity over an open set,
then the frames agree there, and pairs stay the same, also over the closure of this set.

## Main results

* `SeibergWitten.VortexSurface.FrameTurn.Carries.isSameOn`: the frames agree.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.eq_of_mem_closure`: **pairs stay the same.**
-/

open Filter Manifold SeibergWitten.LargeField Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface.FrameTurn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y}

/-- Spinors do not change where an isometry is trivial. -/
private theorem turn_eq {y : Y} (h1 : T.matrix y = 1) (h2 : T.unit y = 1) (p : ℍ[ℝ]) :
    T.turn y p = p := by
  change rotQ (T.matrix y) p * T.unit y = p
  rw [h1, h2, rotQ_one, mul_one]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} (hT : T.Carries he u he' u') {U : Set Y} (hU : IsOpen U)
  (h : ∀ y ∈ U, T.map y = y ∧ T.matrix y = 1 ∧ T.unit y = 1)
include hT hU h

/-- The frames and the unit fields agree over the set. -/
theorem Carries.isSameOn : IsSameOn he he' u u' 0 0 U where
  isOpen := hU
  frame_eq y hy k := by
    obtain ⟨h1, h2, -⟩ := h y hy
    have h3 := hT.mfderiv_frame y k
    have h4 : T.map =ᶠ[𝓝 y] id := eventually_of_mem (hU.mem_nhds hy) fun z hz => (h z hz).1
    rw [h4.mfderiv_eq, mfderiv_id, h2] at h3
    have h5 : ∑ i, (1 : Matrix (Fin 3) (Fin 3) ℝ) k i • e i (T.map y) = e k (T.map y) := by
      simp [Matrix.one_apply]
    have h6 : (e k (T.map y) : EuclideanSpace ℝ (Fin 3)) = e k y :=
      congrArg (fun z => (e k z : EuclideanSpace ℝ (Fin 3))) h1
    exact (h3.trans (h5.trans h6)).symm
  direction_eq y hy := by
    obtain ⟨h1, h2, h3⟩ := h y hy
    have h4 := hT.imQ_direction y
    rw [h1, h2, h3, Matrix.one_mulVec, star_one, one_mul, mul_one] at h4
    exact (imVec_imQ _).symm.trans ((congrArg imVec h4).symm.trans (imVec_imQ _))
  field_eq _ _ := rfl

variable (hu0' : ∀ x, u' x ≠ 0)
include hu0'

/-- The connections do not change over the set. -/
private theorem base_eq_zero {y : Y} (hy : y ∈ U) : T.base y = 0 := by
  have h1 := hT.isSameOn hU h
  have h2 (z : Y) (hz : z ∈ U) : T.turn z 1 = 1 := turn_eq (h z hz).2.1 (h z hz).2.2 1
  have h3 := hT.dirac_eq (φ := fun _ => 1) contMDiff_const y
  have h4 (i : Fin 3) : frameDeriv e' i (fun y => T.turn y 1) y = frameDeriv e i (fun _ => 1) y :=
    (h1.frameDeriv_eq hy i fun z hz => (h2 z hz).symm).symm
  simp only [h2 y hy, h4, turn_eq (h y hy).2.1 (h y hy).2.2, (h y hy).1] at h3
  rw [← zero_add (T.base y), dirac_add_form, ← h1.dirac_eq hy, sub_eq_self, smul_eq_zero_iff_right
    (by norm_num), mul_one] at h3
  have h5 : imQ (direction he' u' y) ≠ 0 := norm_ne_zero_iff.1 <| by
    simp [norm_imQ (dotProduct_direction_self he' u' (hu0' y))]
  exact (imVec_imQ _).symm.trans ((congrArg imVec ((mul_eq_zero_iff_right h5).1 h3)).trans
    (map_zero imVecCLM))

/-- **Pairs stay the same**, also over the closure of the set. -/
theorem Carries.eq_of_mem_closure [T2Space Y] {y : Y} (hy : y ∈ closure U) (P φ : ℝ → Y → ℍ[ℝ])
    (t : ℝ) : T.form P t y = P t y ∧ T.spinor φ t y = φ t y := by
  have h1 : Continuous T.matrix := continuous_matrix fun i k => (hT.contMDiff_matrix i k).continuous
  have h2 : IsClosed {y | T.map y = y ∧ T.matrix y = 1 ∧ T.unit y = 1 ∧ T.base y = 0} :=
    (isClosed_eq T.map.continuous continuous_id).inter ((isClosed_eq h1 continuous_const).inter
      ((isClosed_eq hT.contMDiff_unit.continuous continuous_const).inter
        (isClosed_eq hT.contMDiff_base.continuous continuous_const)))
  have h3 : U ⊆ {y | T.map y = y ∧ T.matrix y = 1 ∧ T.unit y = 1 ∧ T.base y = 0} := fun y hy =>
    ⟨(h y hy).1, (h y hy).2.1, (h y hy).2.2, base_eq_zero hT hU h hu0' hy⟩
  obtain ⟨h3, h4, h5, h6⟩ := closure_minimal h3 h2 hy
  constructor
  · rw [FrameTurn.form, h3, h4, h6, rotQ_one]
    exact add_eq_left.2 (map_zero imQCLM)
  · rw [FrameTurn.spinor, h3, turn_eq h4 h5]

end SeibergWitten.VortexSurface.FrameTurn
