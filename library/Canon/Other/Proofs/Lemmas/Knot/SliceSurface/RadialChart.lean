import Canon.Other.Proofs.Lemmas.Analysis.BallGauge
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Radial coordinates of the four-ball about an inner point

For a point `c` of the open unit ball, every point other than `c` lies on exactly one half-line
from `c` through a point `u` of the unit sphere, as `c + r (u - c)` with `r > 0`. Reading `u` by
stereographic projection gives a diffeomorphism from `ℝ³ × (0, ∞)` onto the complement of the
half-line towards the north pole, under which the closed ball is the part `r ≤ 1`.
-/

noncomputable section

open Set Filter
open scoped ContDiff RealInnerProductSpace

namespace Canon

open SphereThree

variable {c x : EuclideanSpace ℝ (Fin 4)}

/-- The point at the height `w.2` on the half-line from `c` through the image of `w.1` in the
sphere. -/
def centredPoint (c : EuclideanSpace ℝ (Fin 4)) (w : SpaceTime) : EuclideanSpace ℝ (Fin 4) :=
  c + w.2 • ((toSphereThree w.1).1 - c)

lemma centredPoint_sub_centre (c : EuclideanSpace ℝ (Fin 4)) (w : SpaceTime) :
    centredPoint c w - c = w.2 • ((toSphereThree w.1).1 - c) :=
  add_sub_cancel_left _ _

lemma centredPoint_ne_centre (hc : ‖c‖ < 1) {w : SpaceTime} (hw : 0 < w.2) :
    centredPoint c w ≠ c := by
  have hu : (toSphereThree w.1).1 ≠ c := fun h => by
    have := mem_sphere_zero_iff_norm.1 (toSphereThree w.1).2
    rw [h] at this
    linarith
  intro h
  rw [centredPoint, add_eq_left, smul_eq_zero, sub_eq_zero] at h
  exact h.elim hw.ne' hu

lemma ballGauge_centredPoint (hc : ‖c‖ < 1) {w : SpaceTime} (hw : 0 < w.2) :
    ballGauge c (centredPoint c w - c) = w.2 := by
  have hu := mem_sphere_zero_iff_norm.1 (toSphereThree w.1).2
  rw [centredPoint_sub_centre, ballGauge_smul hc
    (sub_ne_zero.2 fun h => hc.ne (by rw [← h]; exact hu)) hw, ballGauge_sub hc hu, mul_one]

lemma sphereRay_centredPoint (hc : ‖c‖ < 1) {w : SpaceTime} (hw : 0 < w.2) :
    sphereRay c (centredPoint c w - c) = (toSphereThree w.1).1 := by
  rw [sphereRay, ballGauge_centredPoint hc hw, centredPoint_sub_centre, inv_smul_smul₀ hw.ne',
    add_sub_cancel]

lemma contDiff_centredPoint (c : EuclideanSpace ℝ (Fin 4)) : ContDiff ℝ ∞ (centredPoint c) :=
  contDiff_const.add
    (contDiff_snd.smul ((contDiff_coe_toSphereThree.comp contDiff_fst).sub contDiff_const))

lemma contDiffAt_ballGauge_sub (hc : ‖c‖ < 1) (hx : x ≠ c) :
    ContDiffAt ℝ ∞ (fun y => ballGauge c (y - c)) x :=
  ContDiffAt.ballGauge contDiffAt_const (contDiffAt_id.sub contDiffAt_const) hc (sub_ne_zero.2 hx)

lemma contDiffAt_sphereRay_sub (hc : ‖c‖ < 1) (hx : x ≠ c) :
    ContDiffAt ℝ ∞ (fun y => sphereRay c (y - c)) x :=
  ContDiffAt.sphereRay contDiffAt_const (contDiffAt_id.sub contDiffAt_const) hc (sub_ne_zero.2 hx)

/-- Radial coordinates about the inner point `c`, on `ℝ³ × (0, ∞)`. -/
def centredChart (c : EuclideanSpace ℝ (Fin 4)) (hc : ‖c‖ < 1) :
    OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)) where
  toFun := centredPoint c
  invFun x := (stereographicExtension (sphereRay c (x - c)), ballGauge c (x - c))
  source := {w | 0 < w.2}
  target := {x | x ≠ c ∧ sphereRay c (x - c) 3 ≠ 1}
  map_source' w hw := ⟨centredPoint_ne_centre hc hw, by
    rw [sphereRay_centredPoint hc hw]; exact coe_toSphereThree_three_ne_one _⟩
  map_target' x hx := ballGauge_pos hc (sub_ne_zero.2 hx.1)
  left_inv' w hw := by
    rw [sphereRay_centredPoint hc hw, ballGauge_centredPoint hc hw]
    exact Prod.ext (ofSphereThree_toSphereThree _) rfl
  right_inv' x hx := by
    have hv := sub_ne_zero.2 hx.1
    set u : SphereThree := ⟨sphereRay c (x - c), mem_sphere_zero_iff_norm.2 (norm_sphereRay hc hv)⟩
    have hof : stereographicExtension (sphereRay c (x - c)) = ofSphereThree u := rfl
    rw [centredPoint, hof, toSphereThree_ofSphereThree fun h => hx.2 ((eq_northPole_iff u).1 h)]
    simp only [u, sphereRay, add_sub_cancel_left, smul_inv_smul₀ (ballGauge_pos hc hv).ne',
      add_sub_cancel]
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hx3⟩
    exact Filter.inter_mem (isOpen_ne.mem_nhds hx)
      (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.continuousAt.comp
        (contDiffAt_sphereRay_sub hc hx).continuousAt).eventually_ne hx3)
  continuousOn_toFun := (contDiff_centredPoint c).continuous.continuousOn
  continuousOn_invFun x hx :=
    ((ContDiffAt.comp (g := stereographicExtension) x (contDiffAt_stereographicExtension hx.2)
      (contDiffAt_sphereRay_sub hc hx.1)).prodMk
      (contDiffAt_ballGauge_sub hc hx.1)).continuousAt.continuousWithinAt

lemma contDiffOn_centredChart (hc : ‖c‖ < 1) :
    ContDiffOn ℝ ∞ (centredChart c hc) (centredChart c hc).source :=
  (contDiff_centredPoint c).contDiffOn

lemma contDiffOn_centredChart_symm (hc : ‖c‖ < 1) :
    ContDiffOn ℝ ∞ (centredChart c hc).symm (centredChart c hc).target := fun x hx =>
  ((ContDiffAt.comp (g := stereographicExtension) x (contDiffAt_stereographicExtension hx.2)
    (contDiffAt_sphereRay_sub hc hx.1)).prodMk
    (contDiffAt_ballGauge_sub hc hx.1)).contDiffWithinAt

/-- In radial coordinates the closed ball is the part `r ≤ 1`. -/
lemma norm_centredPoint_le_one_iff (hc : ‖c‖ < 1) {w : SpaceTime} (hw : 0 < w.2) :
    ‖centredPoint c w‖ ≤ 1 ↔ w.2 ≤ 1 := by
  obtain ⟨p, r⟩ := w
  have hu : ‖(toSphereThree p).1‖ = 1 := mem_sphere_zero_iff_norm.1 (toSphereThree p).2
  simp only [centredPoint]
  refine ⟨fun h => le_of_not_gt fun hr => ?_, fun hr => ?_⟩
  · have key : r • (toSphereThree p).1 =
        (c + r • ((toSphereThree p).1 - c)) + (r - 1) • c := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hn := congrArg norm key
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hw.le] at hn
    have hle := norm_add_le (c + r • ((toSphereThree p).1 - c)) ((r - 1) • c)
    rw [← hn, norm_smul, Real.norm_of_nonneg (by linarith)] at hle
    nlinarith
  · rw [show c + r • ((toSphereThree p).1 - c) = (1 - r) • c + r • (toSphereThree p).1 by
      rw [smul_sub, sub_smul, one_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hu, Real.norm_of_nonneg hw.le, Real.norm_of_nonneg (by linarith)]
    nlinarith

/-- A point on the sphere has the radial height one. -/
lemma norm_centredPoint_eq_one_iff (hc : ‖c‖ < 1) {w : SpaceTime} (hw : 0 < w.2) :
    ‖centredPoint c w‖ = 1 ↔ w.2 = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← ballGauge_centredPoint hc hw]
    exact ballGauge_eq_of hc (sub_ne_zero.2 (centredPoint_ne_centre hc hw)) one_pos
      (by rwa [inv_one, one_smul, add_sub_cancel])
  · rw [centredPoint, h, one_smul, add_sub_cancel]
    exact mem_sphere_zero_iff_norm.1 (toSphereThree w.1).2

end Canon
