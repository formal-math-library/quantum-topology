/-
The period of the degrees depends on the spin-c structure only.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeTwoFrames
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.Period
import Canon.Lemmas.MonopoleFloer.Levels.Transfer

/-!
# The period and the spin-c structure

A gauge transformation multiplies the spinors by unit quaternions, and it changes the degree of a
pair by their degree as a map to the three-sphere. Up to a sign this is the same for all frames and
for all fields that give the same spin-c structure. So the period of the degrees depends on the
spin-c structure only.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasDegreePeriod_iff`: the period in terms of degrees.
* `SeibergWitten.VortexSurface.hasPeriod_of_conjugate`: fields with the same spin-c structure.
-/

open scoped ContDiff Manifold Quaternion
open InstantonFloer.Closed Manifold

namespace FurtherProofs.MonopoleKnot.SliceDatum

open MonopoleFloer

variable {D : SliceDatum} {o : Manifold.Orientation (𝓡 3) D.Slice} {N : ℕ}

/-- **A gauge transformation changes the degree** of a pair by its degree on spinors. -/
theorem HasDegree.sub_eq_gaugeDegree (e : OrientedFrame o) (he : e.toFun = D.frame)
    {x : MonopoleFloer.Field D.Slice} {g : D.Slice → ℂ} {k l : ℤ} (hx : IsSmoothField x)
    (hg : g ∈ MonopoleFloer.gaugeGroup D.Slice) (hk : D.HasDegree x k)
    (hl : D.HasDegree (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x) l) :
    ((l - k : ℤ) : ℝ) = gaugeDegree e (gaugeQuaternion e.isFrame D.field g) := by
  obtain ⟨f, hf, hp⟩ := e
  obtain rfl : f = D.frame := he
  obtain ⟨l', hl', hv⟩ := hk.gaugeField hx hg
  obtain rfl := hl.eq hl'
  have h := chernSimonsDirac_gaugeField_sub ⟨D.frame, hf, hp⟩ D.contMDiff_field D.field_ne_zero hg
    hx
  simp only [value, functional] at hv
  rw [D.isTame.exists_gradient.choose_spec.1 g hg x hx] at hv
  refine mul_left_cancel₀ (a := 2 * Real.pi ^ 2) (by positivity) ?_
  push_cast
  linarith

/-- **The period of the degrees** divides the degrees of the gauge transformations on spinors. -/
theorem hasDegreePeriod_iff (e : OrientedFrame o) (he : e.toFun = D.frame) :
    D.HasDegreePeriod N ↔ ∀ g ∈ MonopoleFloer.gaugeGroup D.Slice,
      ∃ m : ℤ, gaugeDegree e (gaugeQuaternion e.isFrame D.field g) = N * m := by
  obtain ⟨f, hf, hp⟩ := e
  obtain rfl : f = D.frame := he
  refine ⟨fun h g hg => ?_, fun h x k l g hx hg hk hl => ?_⟩
  · have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
    obtain ⟨k, hk⟩ := D.exists_hasFlow (zeroPart_mem_symmOps h0)
    obtain ⟨l, hl, -⟩ := HasDegree.gaugeField hk h0 hg
    obtain ⟨m, hm⟩ := h 0 k l g h0 hg hk hl
    refine ⟨-m, (HasDegree.sub_eq_gaugeDegree ⟨D.frame, hf, hp⟩ rfl h0 hg hk hl).symm.trans ?_⟩
    rw [← neg_sub, hm]
    push_cast
    ring
  · obtain ⟨m, hm⟩ := h g hg
    refine ⟨-m, ?_⟩
    have h1 := (HasDegree.sub_eq_gaugeDegree ⟨D.frame, hf, hp⟩ rfl hx hg hk hl).trans hm
    have h2 : l - k = N * m := by exact_mod_cast h1
    linarith

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.VortexSurface

open FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P P' : DataPath Y} {N : ℕ}
  {h : Y → ℍ[ℝ]}

/-- The unit quaternions by which a gauge transformation multiplies the spinors. -/
theorem gaugeQuaternion_datum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : DataPath Y V) (t : V) (g : Y → ℂ) :
    gaugeQuaternion (P.isLocalFrameOn t) (P.datum t).field g = fun y =>
      spinorSMul ((√(∑ j, P.direction y j ^ 2))⁻¹ • P.direction y) (g y) 1 :=
  funext fun y => congrArg (fun n => spinorSMul n (g y) 1) (P.direction_datum t y)

/-- **Gauge transformations change the degrees** by the same number in all frames of one
orientation. -/
theorem sub_eq_sub_of_hasDegree {s t : ℝ} (hd : P'.direction = P.direction)
    (h : ∀ y, 0 < (frameMatrix (P.isLocalFrameOn s) (P'.frame t) y).det) {g : Y → ℂ}
    (hg : g ∈ MonopoleFloer.gaugeGroup Y) {x x' : MonopoleFloer.Field Y}
    (hx : MonopoleFloer.IsSmoothField x) (hx' : MonopoleFloer.IsSmoothField x') {k l k' l' : ℤ}
    (hk : (P.datum s).HasDegree x k) (hl : (P.datum s).HasDegree
      (MonopoleFloer.gaugeField (Y := Y) (P.isLocalFrameOn s) (P.datum s).field g x) l)
    (hk' : (P'.datum t).HasDegree x' k') (hl' : (P'.datum t).HasDegree
      (MonopoleFloer.gaugeField (Y := Y) (P'.isLocalFrameOn t) (P'.datum t).field g x') l') :
    l' - k' = l - k := by
  borelize Y
  obtain ⟨o, ⟨f, hf, hp⟩, he⟩ := FrameHodge.exists_orientedFrame (P.isLocalFrameOn s)
  obtain rfl : f = P.frame s := he
  let e : OrientedFrame o := ⟨P.frame s, hf, hp⟩
  let e' : OrientedFrame o := ⟨P'.frame t, P'.isLocalFrameOn t, fun y =>
    (orientation_eq_of_det_frameMatrix_pos _ hf (P'.isLocalFrameOn t) (h y)).trans (hp y)⟩
  have h1 := SliceDatum.HasDegree.sub_eq_gaugeDegree (D := P.datum s) e rfl hx hg hk hl
  have h2 := SliceDatum.HasDegree.sub_eq_gaugeDegree (D := P'.datum t) e' rfl hx' hg hk' hl'
  have h3 : gaugeQuaternion (P'.isLocalFrameOn t) (P'.datum t).field g =
      gaugeQuaternion (P.isLocalFrameOn s) (P.datum s).field g := by
    rw [gaugeQuaternion_datum, gaugeQuaternion_datum, hd]
  have h4 : gaugeQuaternion (P.isLocalFrameOn s) (P.datum s).field g ∈ gaugeGroup Y :=
    gaugeQuaternion_mem (P.datum s).field_ne_zero (contMDiff_direction (P.datum s).isLocalFrameOn _
      (P.datum s).contMDiff_field (P.datum s).field_ne_zero) hg
  have h5 : gaugeDegree e' (gaugeQuaternion (P'.isLocalFrameOn t) (P'.datum t).field g) =
      gaugeDegree e (gaugeQuaternion (P.isLocalFrameOn s) (P.datum s).field g) := by
    rw [h3]
    exact FarTopology.InstantonClosed.gaugeDegree_frame_eq e' e h4
  exact Int.cast_injective (α := ℝ) (h2.trans (h5.trans h1.symm))

/-- The period of the degrees in terms of the components of the field. -/
theorem hasDegreePeriod_datum_iff [MeasurableSpace Y] [BorelSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {t : ℝ} (e : OrientedFrame o) (he : e.toFun = P.frame t) :
    (P.datum t).HasDegreePeriod N ↔ ∀ g ∈ MonopoleFloer.gaugeGroup Y, ∃ m : ℤ, gaugeDegree e
      (fun y => spinorSMul ((√(∑ j, P.direction y j ^ 2))⁻¹ • P.direction y) (g y) 1) = N * m := by
  obtain ⟨f, hf, hp⟩ := e
  obtain rfl : f = P.frame t := he
  borelize Y
  refine (SliceDatum.hasDegreePeriod_iff (D := P.datum t) ⟨P.frame t, hf, hp⟩ rfl).trans
    (forall₂_congr fun g _ => exists_congr fun m => ?_)
  exact Eq.congr_left (congrArg (gaugeDegree (⟨P.frame t, hf, hp⟩ : OrientedFrame o))
    (gaugeQuaternion_datum P t g))

/-- **The periods of the degrees** do not depend on the frame, nor on the field within its spin-c
structure. -/
theorem hasPeriod_of_conjugate {s t : ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    (h1 : ∀ y, ‖h y‖ = 1)
    (hd : ∀ y, imQ (P'.direction y) = star (h y) * imQ (P.direction y) * h y)
    (hN : (P.datum s).HasDegreePeriod N) : (P'.datum t).HasDegreePeriod N := by
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame (P.isLocalFrameOn s)
  obtain ⟨o', e', he'⟩ := FrameHodge.exists_orientedFrame (P'.isLocalFrameOn t)
  borelize Y
  obtain ⟨ε, hε⟩ := FarTopology.InstantonClosed.exists_gaugeDegree_eq_mul e e'
  refine (hasDegreePeriod_datum_iff e' he').2 fun g hg => ?_
  obtain ⟨m, hm⟩ := (hasDegreePeriod_datum_iff e he).1 hN g hg
  have hh' : h ∈ gaugeGroup Y := ⟨hh, h1⟩
  set q : Y → ℍ[ℝ] := fun y =>
    spinorSMul ((√(∑ j, P.direction y j ^ 2))⁻¹ • P.direction y) (g y) 1
  have hg' : q ∈ gaugeGroup Y := (congrArg (· ∈ gaugeGroup Y) (gaugeQuaternion_datum P s g)).mp
    (gaugeQuaternion_mem (P.datum s).field_ne_zero (contMDiff_direction (P.datum s).isLocalFrameOn _
      (P.datum s).contMDiff_field (P.datum s).field_ne_zero) hg)
  have hq : (fun y => spinorSMul ((√(∑ j, P'.direction y j ^ 2))⁻¹ • P'.direction y) (g y) 1) =
      fun y => star (h y) * (q * h) y := by
    funext y
    have hs : star (h y) * h y = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1, one_mul,
        Quaternion.coe_one]
    have hc : ∑ j, P'.direction y j ^ 2 = ∑ j, P.direction y j ^ 2 := by
      rw [← norm_sq_imQ, ← norm_sq_imQ, hd, norm_mul, norm_mul, norm_star, h1, one_mul, mul_one]
    simp only [q, spinorSMul, hc, imQ_smul, hd, Pi.mul_apply, one_mul, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    rw [← Quaternion.coe_commutes, mul_assoc ((g y).re : ℍ[ℝ]), hs, mul_one]
  refine ⟨ε * m, ?_⟩
  rw [hq, FarTopology.InstantonClosed.gaugeDegree_star_mul hh' (mul_mem hg' hh'),
    FarTopology.InstantonClosed.gaugeDegree_mul _ hg' hh', add_sub_cancel_right, hε _ hg', hm]
  push_cast
  ring

end SeibergWitten.VortexSurface
