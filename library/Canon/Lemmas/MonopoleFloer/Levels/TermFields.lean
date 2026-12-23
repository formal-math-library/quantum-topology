/-
The part of order zero of an extended Hessian is a field of linear maps.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Transfer
import Canon.Lemmas.MonopoleFloer.Signs.CarriedSlices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# The part of order zero as a field of linear maps

If the perturbation is constant, then the part of order zero of the extended Hessian at a pair is
the multiplication with a field of linear maps.  For a family of data it is the same field for all
data.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.limitTerm_eq_fieldTerm`: the field of linear maps.
* `FurtherProofs.MonopoleKnot.DataPath.exists_limitTerm_eq`: families of data.
-/

open FarTopology.InstantonClosed (FrameFields systemApply)
open Manifold MonopoleFloer SeibergWitten SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The part of order zero of the linearised equations at a pair. -/
private theorem sliceTerm_sub_apply {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {x : MonopoleFloer.Field Y} (y : Y) (v : SpinorPair) :
    (sliceTerm u x he y - sliceTerm u 0 he y) v =
      fieldTerm 1 (SeibergWitten.direction he u y) (imQ (x.1 y)) (x.2 y) v := by
  have h1 : (imQ (x.1 y)).im - ((1 * (imQ (x.1 y)).re : ℝ) : ℍ[ℝ]) = imQ (x.1 y) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [fieldTerm, h1]
  exact sub_eq_iff_eq_add'.2 (VortexLine.sliceTerm_eq_add v y)

/-- **The part of order zero at a pair** is a field of linear maps. -/
theorem SliceDatum.limitTerm_eq_fieldTerm {D : SliceDatum} {a x : MonopoleFloer.Field D.Slice}
    (ha : D.perturbation = fun _ => a) (hx : IsSmoothField x)
    {T : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hT : ∀ y v, T y v = VortexSurface.fieldTerm 1
      (SeibergWitten.direction D.isLocalFrameOn D.field y) (imQ (x.1 y)) (x.2 y) v) :
    D.limitTerm hx = D.fieldTerm T := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  refine ContinuousLinearMap.ext fun w => Completion.induction_on w
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) fun w => ?_
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective w
  have h1 : D.hessian hx (D.sectionEquiv v) =
      D.sectionEquiv (sliceOperator hn D.isTame.smooth hx v) :=
    congrArg (fun v => D.sectionEquiv (sliceOperator _ _ hx v)) (D.sectionEquiv.symm_apply_apply v)
  rw [limitTerm_coe, h1, operator_sectionEquiv (coe_sliceOperator_zero hn h0 v), ← map_sub]
  refine (fieldTerm_coe fun y => ?_).symm
  refine (congrArg₂ (· - ·) (congrFun (coe_sliceOperator_of_eq_const ha hn D.isTame.smooth hx v) y)
    (congrFun (coe_sliceOperator_zero hn h0 v) y)).trans ?_
  rw [systemApply, systemApply, add_sub_add_left_eq_sub, hT]
  exact sliceTerm_sub_apply y (v y)

/-- **The part of order zero at a pair** is the same field of linear maps for all data. -/
theorem DataPath.exists_limitTerm_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    ∃ T : C(Y, SpinorPair →L[ℝ] SpinorPair),
      (∀ t, (P.datum t).limitTerm hx = (P.datum t).fieldTerm T) ∧
        ∀ t y v, T y v = fieldTerm 1 (SeibergWitten.direction (P.isLocalFrameOn t)
          (P.datum t).field y) (imQ (x.1 y)) (x.2 y) v := by
  have hn := SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  let T : C(Y, SpinorPair →L[ℝ] SpinorPair) :=
    ⟨fun y => sliceTerm (P.datum 0).field x (P.isLocalFrameOn 0) y -
      sliceTerm (P.datum 0).field 0 (P.isLocalFrameOn 0) y,
      ((VortexLine.contMDiff_sliceTerm_of_direction hn hx).sub
        (VortexLine.contMDiff_sliceTerm_of_direction hn
          ⟨contMDiff_const, contMDiff_const⟩)).continuous⟩
  have h1 (t : V) (y v) : T y v = fieldTerm 1 (SeibergWitten.direction (P.isLocalFrameOn t)
      (P.datum t).field y) (imQ (x.1 y)) (x.2 y) v := by
    rw [P.direction_datum t, ← P.direction_datum 0]
    exact sliceTerm_sub_apply y v
  exact ⟨T, fun t => SliceDatum.limitTerm_eq_fieldTerm (D := P.datum t) rfl hx (h1 t), h1⟩

end FurtherProofs.MonopoleKnot
