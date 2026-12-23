/-
The period of the degrees for torsion classes and for others.
-/
import Canon.Lemmas.MonopoleFloer.ChernClass
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.Period
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Even

/-!
# Periods of the degrees

Gauge transformations change the degrees of pairs by even numbers.  They do not change them at all
if and only if the first Chern class is torsion.  Otherwise each pair has gauge transforms of
arbitrarily low degree.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasDegreePeriod_two`: the period two.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasDegreePeriod_zero_iff`: torsion classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.mem_allowed_upTo`: pairs of other classes.
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {g : D.Slice → ℂ} {x : MonopoleFloer.Field D.Slice}

/-- Gauge transformations change degrees by even numbers. -/
theorem hasDegreePeriod_two (D : SliceDatum) : D.HasDegreePeriod 2 := by
  intro x k l g hx hg hk hl
  rw [hk.sub_eq_flow hl hx (isSmoothField_gaugeField (contMDiff_direction D.isLocalFrameOn D.field
    D.contMDiff_field D.field_ne_zero) hg hx)]
  exact (even_flow_gaugeField hg hx).two_dvd

/-- A gauge transformation lowers all degrees if the first Chern class is not torsion. -/
private theorem exists_flow_gaugeField_pos (hf : ¬ HasFlatConnection D.isLocalFrameOn D.field) :
    ∃ g ∈ MonopoleFloer.gaugeGroup D.Slice, ∀ x, IsSmoothField x →
      0 < D.flow x (gaugeField D.isLocalFrameOn D.field g x) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨g, hg, h0⟩ : ∃ g ∈ MonopoleFloer.gaugeGroup D.Slice, ∀ x, IsSmoothField x →
      D.flow x (gaugeField D.isLocalFrameOn D.field g x) ≠ 0 := by
    contrapose! hf
    refine hasFlatConnection_of_integral_eq_zero _ D.contMDiff_field D.field_ne_zero fun g hg => ?_
    obtain ⟨x, hx, h⟩ := hf g hg
    rw [← two_pi_mul_flow_gaugeField hg hx, h, Int.cast_zero, mul_zero]
  have h1 {x y : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y) :
      D.flow x (gaugeField D.isLocalFrameOn D.field g x) =
        D.flow y (gaugeField D.isLocalFrameOn D.field g y) := by
    have h2 := (two_pi_mul_flow_gaugeField hg hx).trans (two_pi_mul_flow_gaugeField hg hy).symm
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h2
  have hs : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  obtain h2 | h2 := lt_or_gt_of_ne (h0 0 hs)
  · refine ⟨_, inv_mem_gaugeGroup hg, fun x hx => ?_⟩
    have hx' := isSmoothField_gaugeField hn (inv_mem_gaugeGroup hg) hx
    have h3 := flow_add hx hx' hx
    have h4 : gaugeField D.isLocalFrameOn D.field g
        (gaugeField D.isLocalFrameOn D.field (fun y => (g y)⁻¹) x) = x := by
      simpa using gaugeField_inv_gaugeField D.field_ne_zero (inv_mem_gaugeGroup hg) (x := x)
    have h5 := h1 hx' hs
    rw [h4] at h5
    rw [flow_self hx, h5] at h3
    linarith
  · exact ⟨g, hg, fun x hx => (h1 hx hs).symm ▸ h2⟩

/-- **Gauge transformations do not change degrees** if and only if the first Chern class is
torsion. -/
theorem hasDegreePeriod_zero_iff :
    D.HasDegreePeriod 0 ↔ HasFlatConnection D.isLocalFrameOn D.field := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  refine ⟨fun h => ?_, fun hf x k l g hx hg hk hl => ?_⟩
  · by_contra hf
    obtain ⟨g, hg, h0⟩ := exists_flow_gaugeField_pos hf
    have hx : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
    obtain ⟨k, hk⟩ := D.exists_hasFlow (zeroPart_mem_symmOps hx)
    obtain ⟨l, hl, -⟩ := HasDegree.gaugeField hk hx hg
    have h1 := HasDegree.sub_eq_flow hk hl hx (isSmoothField_gaugeField hn hg hx)
    have h2 := zero_dvd_iff.1 (h _ k l g hx hg hk hl)
    have h3 := h0 _ hx
    omega
  · have h := flow_gaugeField hg hx
    rw [functional, functional, D.isTame.exists_gradient.choose_spec.1 g hg x hx,
      chernSimonsDirac_gaugeField_of_hasFlatConnection D.contMDiff_field D.field_ne_zero hf hg hx,
      sub_self, mul_eq_zero, or_iff_right (by positivity), Int.cast_eq_zero] at h
    rw [hk.sub_eq_flow hl hx (isSmoothField_gaugeField hn hg hx), h]
    exact dvd_zero _

/-- **Each pair has gauge transforms of low degree** if the first Chern class is not torsion. -/
theorem mem_allowed_upTo (hf : ¬ HasFlatConnection D.isLocalFrameOn D.field) (hx : IsSmoothField x)
    (m : ℤ) : x ∈ (D.upTo m).allowed := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨k, hk⟩ := D.exists_hasFlow (zeroPart_mem_symmOps hx)
  obtain ⟨g, hg, h0⟩ := exists_flow_gaugeField_pos hf
  have h1 (n : ℕ) : ∃ h ∈ MonopoleFloer.gaugeGroup D.Slice, ∃ l ≤ k - n,
      D.HasDegree (gaugeField D.isLocalFrameOn D.field h x) l := by
    induction n with
    | zero => exact ⟨_, const_mem_gaugeGroup norm_one, k, by simp, by rwa [gaugeField_one]⟩
    | succ n ih =>
      obtain ⟨h, hh, l, hl, hd⟩ := ih
      have hx' := isSmoothField_gaugeField hn hh hx
      obtain ⟨l', hl', -⟩ := hd.gaugeField hx' hg
      have h2 := hd.sub_eq_flow hl' hx' (isSmoothField_gaugeField hn hg hx')
      have h3 := h0 _ hx'
      rw [gaugeField_gaugeField D.field_ne_zero hg hh] at hl'
      exact ⟨_, mul_mem_gaugeGroup hh hg, l', by push_cast; omega, hl'⟩
  obtain ⟨h, hh, l, hl, hd⟩ := h1 (k - m).toNat
  exact ⟨h, hh, l, by omega, hd⟩

end FurtherProofs.MonopoleKnot.SliceDatum
