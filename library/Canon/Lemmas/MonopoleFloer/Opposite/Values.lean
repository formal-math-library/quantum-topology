/-
Values and small perturbations for the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.MonopoleFloer.Opposite.Datum

/-!
# Values for the opposite orientation

The functional of the slice with the opposite orientation is the opposite one.  So the values of
pairs change their signs, and small changes of the perturbation stay small.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.value_opposite`: the values.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsSmallChange.opposite`: the small changes.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

private theorem isSmoothField_oppositeField (hx : IsSmoothField x) :
    IsSmoothField (oppositeField x) :=
  ⟨hx.1.neg, hx.2⟩

/-- The derivatives of the functionals along opposite lines. -/
private theorem fieldInner_gradient_opposite (z : MonopoleFloer.Field D.Slice) :
    fieldInner D.opposite.frame (gradient D.opposite.isLocalFrameOn D.opposite.field
      D.opposite.perturbation (oppositeField z)) (oppositeField x) =
        -fieldInner D.frame (gradient D.isLocalFrameOn D.field D.perturbation z) x := by
  rw [D.areOpposite.gradient D.isLocalFrameOn D.opposite.isLocalFrameOn,
    ← D.areOpposite.fieldInner D.isLocalFrameOn]
  simp only [fieldInner, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, inner_neg_left, neg_mul,
    Finset.sum_neg_distrib, mul_neg, ← neg_add, integral_neg]

/-- **The value of a pair** changes its sign with the orientation. -/
theorem value_opposite (hx : IsSmoothField x) (m : ℤ) :
    D.opposite.value (oppositeField x) m = -D.value x (-m) := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => D.opposite.functional (0 + s • oppositeField x) +
      D.functional (0 + s • x)) 0 s := by
    refine ((D.opposite.isGradientOf_functional.hasDerivAt_line h0
      (isSmoothField_oppositeField hx) s).add
        (D.isGradientOf_functional.hasDerivAt_line h0 hx s)).congr_deriv ?_
    have h2 : 0 + s • oppositeField x = oppositeField (0 + s • x) :=
      Prod.ext (by simp [oppositeField]) rfl
    rw [h2, fieldInner_gradient_opposite, neg_add_cancel]
  have h2 :=
    is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) 1 0
  simp only [one_smul, zero_smul, zero_add] at h2
  simp only [value]
  push_cast
  linarith

/-- **Small changes of the opposite perturbation.** -/
theorem IsSmallChange.opposite {δ : ℝ}
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.IsSmallChange δ q) :
    D.opposite.IsSmallChange δ fun x => -oppositeField (q (oppositeField x)) := by
  have he := D.isLocalFrameOn
  have he' := D.opposite.isLocalFrameOn
  have ho := areOpposite_neg D.frame D.field q
  have hs (x : MonopoleFloer.Field D.Slice) :
      (-oppositeField (q (oppositeField x)) - D.opposite.perturbation x) =
        -oppositeField (q (oppositeField x) - D.perturbation (oppositeField x)) := by
    rw [oppositeField_sub, neg_sub']
  have hst {x : MonopoleFloer.Field D.Slice} (hx : IsStationary he' D.opposite.field
      (fun x => -oppositeField (q (oppositeField x))) x) :
      IsStationary he D.field q (oppositeField x) := by
    refine ⟨isSmoothField_oppositeField hx.1, ?_⟩
    rw [ho.symm.gradient he' he, hx.2]
    simp [oppositeField]
  refine ⟨?_, fun hx => ?_, fun {x} hx => ?_⟩
  · obtain ⟨c, hc, h⟩ := hq.exists_fieldNorm_sub_le
    refine ⟨c, hc, fun x hx => ?_⟩
    rw [hs, fieldNorm_neg, D.areOpposite.fieldNorm he, D.areOpposite.frameVolume he]
    exact h _ (isSmoothField_oppositeField hx)
  · obtain ⟨x₀, h0, g, hg, h⟩ := hq.exists_isStationary (hst hx)
    refine ⟨oppositeField x₀, ⟨isSmoothField_oppositeField h0.1, ?_⟩, g, hg, fun y => ?_⟩
    · rw [D.areOpposite.gradient he he', h0.2]
      simp [oppositeField]
    · have h1 := h y
      rw [ho.symm.gaugeField he' he, ← oppositeField_oppositeField x₀, ← oppositeField_sub] at h1
      exact ⟨(norm_neg _).symm.trans_lt h1.1, h1.2⟩
  · obtain ⟨c, hc, h⟩ := hq.exists_fieldDerivative_le (hst hx)
    refine ⟨c, hc, fun w hw => ?_⟩
    have h1 := areOpposite_neg D.frame D.field (q - D.perturbation)
    have h2 : (fun x => -oppositeField (q (oppositeField x))) - D.opposite.perturbation =
        fun x => -oppositeField ((q - D.perturbation) (oppositeField x)) := funext hs
    rw [h2, h1.fieldDerivative_one, fieldNorm_neg, h1.fieldNorm he]
    refine (h _ (isSmoothField_oppositeField hw)).trans_eq ?_
    rw [← h1.fieldNorm he, oppositeField_oppositeField]

end FurtherProofs.MonopoleKnot.SliceDatum
