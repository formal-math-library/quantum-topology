/-
The turned configuration of a datum against an outward field.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Segment
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Representative
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardField

/-!
# The turned configuration of a datum

An outward field is turned into the field of the ends beyond a depth at which it is the field
along the ends: the segment between the two has no zero there, for only the first has a component
along the end.  The configuration which is zero up to that depth and the constant solution
further out is turned by the direction of the field so obtained, and the defect of that direction
vanishes far out.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.PreData.turnDepth`: the depth.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.turnedField`: the field.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.turnedConfiguration`: the configuration.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.isEndField_turnedField`: the field is one of
  the structures.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.isTurnedPiece_turnedConfiguration`: turned.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.defectTerm_turnedField_eq_zero`: no defect far
  out.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)
  (Q : P.OutwardField)

/-- A depth from which on the outward field is the field along the ends. -/
def turnDepth : ℝ :=
  max Q.bound 1

/-- **The turned field**: the outward field, moved to the field of the ends beyond the depth. -/
def turnedField : P.Field := fun x =>
  (1 - Real.smoothTransition (d.exhaustion x - turnDepth Q)) • Q.toFun x +
    Real.smoothTransition (d.exhaustion x - turnDepth Q) • d.endField x

/-- **The turned configuration**: zero up to the depth and the constant solution further out. -/
def turnedConfiguration (x : P.carrier) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  (((2 * Real.sqrt d.strength * Real.smoothTransition (d.exhaustion x - turnDepth Q - 1) : ℝ) :
    ℍ[ℝ]), 0)

omit d in
/-- The depth is positive. -/
theorem turnDepth_pos : 0 < turnDepth Q :=
  zero_lt_one.trans_le (le_max_right _ _)

/-- Beyond the depth the outward field has the component one along the last field of the frame. -/
theorem coeff_two_outwardField {x : P.carrier} (hx : turnDepth Q < d.exhaustion x) :
    d.isFrame.coeff 2 x (Q.toFun x) = 1 := by
  have hx0 : 0 < d.exhaustion x := (turnDepth_pos Q).trans hx
  obtain ⟨i, p, hp, rfl⟩ := (d.exhaustion_pos_iff x).1 hx0
  rw [d.exhaustion_torusEnd i p hp] at hx
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ) d.exhaustion (P.torusEnd i p)
  have hE := (P.isLocalDiffeomorph_torusEnd i).mdifferentiable (by simp) p
  have hev : d.exhaustion ∘ P.torusEnd i =ᶠ[𝓝 p] fun q => q.2 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
    exact d.exhaustion_torusEnd i q hq
  have hcomp := (mfderiv_comp p (d.contMDiff_exhaustion.mdifferentiableAt (by simp)) hE).symm.trans
    (hev.mfderiv_eq.trans mfderiv_snd)
  have h1 : D (mfderiv endModel (𝓡 3) (P.torusEnd i) p (endDirection p)) = 1 :=
    (DFunLike.congr_fun hcomp (endDirection p)).trans rfl
  rw [← Q.apply_torusEnd i p ((le_max_left _ _).trans hx.le)] at h1
  rw [d.isFrame.coeff_sum_eq Q.toFun (mem_univ _)] at h1
  replace h1 := (Finset.sum_congr rfl fun k _ => (map_smul D _ _).trans
    (smul_eq_mul _ _)).symm.trans ((map_sum D _ _).symm.trans h1)
  have hk : ∀ k, D (d.frame k (P.torusEnd i p)) = (Pi.single 2 1 : Fin 3 → ℝ) k := fun k =>
    d.frameDeriv_exhaustion hx0 k
  simpa [hk, Fin.sum_univ_three] using h1

/-- A field with the direction of the field of the ends has no component along the last field. -/
theorem coeff_two_eq_zero {u : P.Field} {x : P.carrier} (hx : 0 < d.exhaustion x) (hu : u x ≠ 0)
    (hd : direction d.isFrame u x = direction d.isFrame d.endField x) :
    d.isFrame.coeff 2 x (u x) = 0 := by
  have h := d.direction_two x hx
  rw [← hd] at h
  simp only [direction, Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero] at h
  refine h.resolve_left fun h0 => ?_
  have h1 := sum_sq_direction d.isFrame u hu
  simp only [direction, h0, inv_zero, zero_smul, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- The field of the ends has no component along the last field. -/
theorem coeff_two_endField {x : P.carrier} (hx : 0 < d.exhaustion x) :
    d.isFrame.coeff 2 x (d.endField x) = 0 :=
  d.coeff_two_eq_zero hx (d.isEndField.ne_zero x) rfl

/-- Beyond one step past the depth it is the field of the ends. -/
theorem turnedField_eq {x : P.carrier} (hx : turnDepth Q + 1 ≤ d.exhaustion x) :
    d.turnedField Q x = d.endField x := by
  simp [turnedField, Real.smoothTransition.one_of_one_le (by linarith :
    1 ≤ d.exhaustion x - turnDepth Q)]

/-- There it has the direction of the field of the ends. -/
theorem direction_turnedField {x : P.carrier} (hx : turnDepth Q + 1 < d.exhaustion x) :
    direction d.isFrame (d.turnedField Q) x = direction d.isFrame d.endField x := by
  simp [direction, d.turnedField_eq Q hx.le]

/-- The turned field has no zero. -/
theorem turnedField_ne_zero (x : P.carrier) : d.turnedField Q x ≠ 0 := by
  intro h
  rcases le_or_gt (d.exhaustion x) (turnDepth Q) with hx | hx
  · simp [turnedField, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)] at h
    exact Q.ne_zero x h
  · have h2 := congrArg (d.isFrame.coeff 2 x) h
    simp only [turnedField, map_add, map_smul, d.coeff_two_outwardField Q hx,
      d.coeff_two_endField ((turnDepth_pos Q).trans hx), map_zero, smul_eq_mul] at h2
    refine d.isEndField.ne_zero x ?_
    have hθ : Real.smoothTransition (d.exhaustion x - turnDepth Q) = 1 := by linarith
    simpa [turnedField, hθ] using h

/-- The turned field is smooth. -/
theorem contMDiff_turnedField : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, d.turnedField Q x⟩ : TangentBundle (𝓡 3) P.carrier) := by
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x =>
      Real.smoothTransition (d.exhaustion x - turnDepth Q) :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiff
      d.contMDiff_exhaustion
  exact ((contMDiff_const.sub hθ).smul_section Q.contMDiff).add_section
    (hθ.smul_section d.isEndField.contMDiff)

/-- **The turned field is one of the structures.** -/
theorem isEndField_turnedField : IsEndField d.isFrame d.endField (d.turnedField Q) :=
  ⟨d.contMDiff_turnedField Q, d.turnedField_ne_zero Q, _, d.isCompact_le (turnDepth Q + 1),
    fun _ hx => d.direction_turnedField Q (not_le.1 hx)⟩

/-- The turned configuration is continuous. -/
theorem continuous_turnedConfiguration : Continuous (d.turnedConfiguration Q) :=
  (Quaternion.continuous_coe.comp (continuous_const.mul
    (Real.smoothTransition.continuous.comp ((d.contMDiff_exhaustion.continuous.sub
      continuous_const).sub continuous_const)))).prodMk continuous_const

/-- It tends to the constant solution. -/
theorem tendsto_turnedConfiguration : Tendsto (d.turnedConfiguration Q)
    (comap d.exhaustion atTop) (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (turnDepth Q + 2))] with x hx
  simp [turnedConfiguration, Real.smoothTransition.one_of_one_le
    (by linarith [show turnDepth Q + 2 ≤ d.exhaustion x from hx] :
      1 ≤ d.exhaustion x - turnDepth Q - 1)]

/-- **The configuration is turned by the direction of the turned field**, for fields with the
direction of the ends where the exhaustion is above one. -/
theorem isTurnedPiece_turnedConfiguration {u : P.Field}
    (hu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x) :
    IsTurnedPiece d.isFrame u (direction d.isFrame (d.turnedField Q))
      (d.turnedConfiguration Q) := by
  intro x
  rcases le_or_gt (d.exhaustion x) (turnDepth Q + 1) with hx | hx
  · refine Or.inl ?_
    simp [turnedConfiguration, Real.smoothTransition.zero_of_nonpos
      (by linarith : d.exhaustion x - turnDepth Q - 1 ≤ 0)]
  · refine Or.inr ⟨?_, Quaternion.coe_commutes _ _⟩
    rw [d.direction_turnedField Q hx, hu x (by linarith [turnDepth_pos Q])]

/-- **Far out the turn has no defect.** -/
theorem defectTerm_turnedField_eq_zero {x : P.carrier} (hx : turnDepth Q + 1 < d.exhaustion x) :
    defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x = 0 := by
  have hev : direction d.isFrame (d.turnedField Q) =ᶠ[𝓝 x] direction d.isFrame d.endField :=
    eventually_of_mem ((isOpen_lt continuous_const d.contMDiff_exhaustion.continuous).mem_nhds hx)
      fun y hy => d.direction_turnedField Q hy
  have hder : ∀ i, frameDeriv d.frame i (direction d.isFrame (d.turnedField Q)) x =
      frameDeriv d.frame i (direction d.isFrame d.endField) x := fun i => by
    unfold frameDeriv
    rw [hev.mfderiv_eq]
    rfl
  have h0 := (d.isRotatedFlatRegion.isParallelRegion.isParallelAt x
    (show 0 < d.exhaustion x by linarith [turnDepth_pos Q])).turnDefect_eq_zero
  have h : turnDefect d.isFrame (direction d.isFrame (d.turnedField Q)) x = 0 := by
    rw [← h0]
    exact ContinuousLinearMap.ext fun v => by simp only [turnDefect_apply, hev.eq_of_nhds, hder]
  simp [defectTerm, h]

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
