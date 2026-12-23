/-
Regular data from monopoles with small values.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.MonopoleFloer.Push.Datum

/-!
# Data of small values

The functional falls along trajectories.  So if all reducible zeros of a perturbation have large
values, then the monopoles of smaller values are the generators of a regular datum.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.lowChange D hq a`: the datum with the perturbation `q`,
  where the pairs of values less than `a` are allowed.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isRegular_lowChange`: regular data.
-/

open Manifold MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}

/-- The perturbation `q`.  If the first Chern class is torsion, the pairs of values less than `a`
are allowed, up to gauge transformations, and otherwise all pairs. -/
def lowChange (D : SliceDatum)
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) (a : ℝ) : D.Change where
  perturbation := q
  isTame := hq
  allowed := {x | HasFlatConnection D.isLocalFrameOn D.field → ∃ g ∈ gaugeGroup D.Slice,
    (D.perturb hq).value (gaugeField D.isLocalFrameOn D.field g x) 0 < a}
  gaugeField_mem g x hg hx hf := by
    obtain ⟨h, hh, hv⟩ := hx hf
    refine ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hh, ?_⟩
    rwa [← gaugeField_gaugeField D.field_ne_zero hh (inv_mem_gaugeGroup hg),
      gaugeField_inv_gaugeField D.field_ne_zero hg]

/-- **Data of small values are regular** if the values of the reducible zeros are larger. -/
theorem isRegular_lowChange (hq : IsTame D.isLocalFrameOn D.field q)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field q) {a : ℝ}
    (h : HasFlatConnection D.isLocalFrameOn D.field → ∀ x,
      IsStationary D.isLocalFrameOn D.field q x → x.2 = 0 → a ≤ (D.perturb hq).value x 0) :
    (D.lowChange hq a).datum.IsRegular where
  isMorse := isMorse_of_isNondegenerate D.contMDiff_field D.field_ne_zero hq ha.1
  spinor_ne_zero {x} hx h0 h1 := by
    have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero
    by_cases hf : HasFlatConnection D.isLocalFrameOn D.field
    · obtain ⟨g, hg, hv⟩ := hx hf
      refine (h hf _ (IsStationary.gaugeField hq D.field_ne_zero hn hg h0) ?_).not_gt hv
      funext y
      change SeibergWitten.spinorSMul _ (g y) (x.2 y) = 0
      rw [h1]
      exact zero_mul _
    · exact (IsStationary.isMonopole D.contMDiff_field D.field_ne_zero hq (ha.2.2 hf)
        h0).spinor_ne_zero h1
  isRegular a b := ha.2.1 a.1 b.1
  mem_allowed hx hz hf := by
    obtain ⟨g, hg, hv⟩ := hx hf
    have h1 := functional_gaugeField_le_of_isFlowLine (D := D.perturb hq) hz hg
    refine ⟨g, hg, lt_of_le_of_lt ?_ hv⟩
    simp only [value]
    linarith

end FurtherProofs.MonopoleKnot.SliceDatum
