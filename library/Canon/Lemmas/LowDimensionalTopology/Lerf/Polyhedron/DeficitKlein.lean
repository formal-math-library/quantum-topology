/-
The deficit of the angle sum at a point of the Klein ball.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Klein
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Limit
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Wedge

/-!
# The deficit at a point of the Klein ball

The linear map `tangentMap x`, inverse to `dualMap x`, carries chords at `x` to Euclidean vectors
with the angles and, up to a factor, the lengths of the hyperbolic metric.  So the deficit of the
angle sum at a vertex `x` of a convex body is at most `4π` times the part of the ball filled by
the normals at `x`, measured in the tangent space.

## Main results

* `LowDimensionalTopology.Lerf.angle_tangentMap_klein`
* `LowDimensionalTopology.Lerf.two_pi_sub_sum_angle_le_normalVolume`
-/

open Real MeasureTheory InnerProductGeometry Hyperbolic Hyperbolic.UpperHalfSpace
open scoped RealInnerProductSpace
open LowDimensionalTopology.Polyhedron

noncomputable section

namespace LowDimensionalTopology.Lerf

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inverse of `dualMap`: chords at `x` as vectors of the tangent space. -/
def tangentMap (x : V) : V →ₗ[ℝ] V :=
  LinearMap.transvection
    ((√(1 - ‖x‖ ^ 2) * (1 + √(1 - ‖x‖ ^ 2)))⁻¹ • (innerₗ V x : V →ₗ[ℝ] ℝ)) x

/-- `dualMap` undoes `tangentMap`. -/
theorem dualMap_tangentMap {x : V} (hx : ‖x‖ < 1) (v : V) : dualMap x (tangentMap x v) = v := by
  have h0 : (0 : ℝ) < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set s := √(1 - ‖x‖ ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hss : ‖x‖ ^ 2 = 1 - s ^ 2 := by rw [hs, Real.sq_sqrt h0.le]; ring
  simp only [tangentMap, dualMap, LinearMap.transvection.apply, LinearMap.smul_apply,
    innerₗ_apply_apply, smul_eq_mul, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, add_assoc, ← add_smul]
  rw [← hs, hss]
  convert add_zero v
  convert zero_smul ℝ x
  field_simp
  ring

/-- `dualMap` is symmetric. -/
theorem inner_dualMap_left (x u w : V) : ⟪dualMap x u, w⟫ = ⟪u, dualMap x w⟫ := by
  simp only [dualMap, LinearMap.transvection.apply, LinearMap.smul_apply, innerₗ_apply_apply,
    smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    real_inner_comm x u]
  ring

/-- The inner product of two chords in the tangent space. -/
theorem inner_tangentMap {x : V} (hx : ‖x‖ < 1) (u v : V) :
    ⟪tangentMap x u, tangentMap x v⟫ = ⟪u, v⟫ + ⟪u, x⟫ * ⟪v, x⟫ / (1 - ‖x‖ ^ 2) := by
  have h0 : (0 : ℝ) < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set s := √(1 - ‖x‖ ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hss : ‖x‖ ^ 2 = 1 - s ^ 2 := by rw [hs, Real.sq_sqrt h0.le]; ring
  simp only [tangentMap, LinearMap.transvection.apply, LinearMap.smul_apply,
    innerₗ_apply_apply, smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm u x, real_inner_comm v x]
  rw [← hs, hss]
  field_simp
  ring

/-- Chords from one point as vectors of its tangent space, paired by distances. -/
theorem inner_tangentMap_klein (a b c : UpperHalfSpace) :
    ⟪tangentMap (klein a) (klein b - klein a), tangentMap (klein a) (klein c - klein a)⟫ =
      (cosh (dist a b) * cosh (dist a c) - cosh (dist b c)) /
        (toHyperboloid b 0 * toHyperboloid c 0) := by
  have ha := toHyperboloid_zero_pos a
  have hb := toHyperboloid_zero_pos b
  have hc := toHyperboloid_zero_pos c
  rw [inner_tangentMap (norm_klein_lt_one a)]
  simp only [inner_sub_left, inner_sub_right, inner_klein, norm_klein_sq, dist_self, cosh_zero,
    dist_comm b a, dist_comm c a]
  field_simp
  ring

/-- The length of a chord as a vector of the tangent space. -/
theorem norm_tangentMap_klein (a b : UpperHalfSpace) :
    ‖tangentMap (klein a) (klein b - klein a)‖ = sinh (dist a b) / toHyperboloid b 0 := by
  have hb := toHyperboloid_zero_pos b
  refine (pow_left_inj₀ (norm_nonneg _)
    (div_nonneg (sinh_nonneg_iff.2 dist_nonneg) hb.le) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_tangentMap_klein, dist_self, cosh_zero, div_pow,
    sinh_sq]
  ring

/-- **The angle of two chords in the tangent space is the hyperbolic angle**, by the law of
cosines. -/
theorem angle_tangentMap_klein (a b c : UpperHalfSpace) :
    angle (tangentMap (klein a) (klein b - klein a)) (tangentMap (klein a) (klein c - klein a)) =
      arccos ((cosh (dist a b) * cosh (dist a c) - cosh (dist b c)) /
        (sinh (dist a b) * sinh (dist a c))) := by
  have hb := (toHyperboloid_zero_pos b).ne'
  have hc := (toHyperboloid_zero_pos c).ne'
  rw [angle, inner_tangentMap_klein, norm_tangentMap_klein, norm_tangentMap_klein, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_ne_zero hb hc)]

/-- **The deficit at a point of the ball.**  The body `P` lies on the inner side of finitely many
planes through `x` that bound a cone with interior, and chords `p i`, `q i` span sectors covering
the frontier of the cone.  The deficit of their hyperbolic angle sum is at most the normal volume
of `P` at `x` times `4π` over the volume of the ball. -/
theorem two_pi_sub_sum_angle_le_normalVolume {x : Polyhedron.E3} (hx : ‖x‖ < 1)
    {P : Set Polyhedron.E3} {s : Finset Polyhedron.E3} (hs : s.Nonempty) {w : Polyhedron.E3}
    (hw : ∀ a ∈ s, ⟪a, w⟫ < 0) (hP : ∀ y ∈ P, ∀ a ∈ s, ⟪a, y - x⟫ ≤ 0)
    {ι : Type*} (S : Finset ι) (p q : ι → Polyhedron.E3)
    (hp : ∀ i ∈ S, p i ≠ 0) (hq : ∀ i ∈ S, q i ≠ 0)
    (hcover : ∀ y, y ≠ 0 → (∀ a ∈ s, ⟪a, y⟫ ≤ 0) → (∃ a ∈ s, ⟪a, y⟫ = 0) →
      ∃ i ∈ S, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ y = α • p i + β • q i) :
    2 * π - ∑ i ∈ S, angle (tangentMap x (p i)) (tangentMap x (q i)) ≤
      4 * π * normalVolume P x / ballVolume := by
  have hne : ∀ v : Polyhedron.E3, v ≠ 0 → tangentMap x v ≠ 0 := fun v hv h =>
    hv (by rw [← dualMap_tangentMap hx v, h, map_zero])
  have hs0 : 0 < √(1 - ‖x‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg x])
  have hdet : LinearMap.det (dualMap x) ≠ 0 := by rw [det_dualMap hx]; exact hs0.ne'
  have hinj : Function.Injective (dualMap x) :=
    ((dualMap x).equivOfDetNeZero hdet).injective
  have hinv : ∀ v, tangentMap x (dualMap x v) = v := fun v => hinj (dualMap_tangentMap hx _)
  classical
  set s' := s.image (dualMap x) with hs'
  have hw' : ∀ a ∈ s', ⟪a, tangentMap x w⟫ < 0 := fun a ha => by
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rw [inner_dualMap_left, dualMap_tangentMap hx]
    exact hw a ha'
  refine (two_pi_sub_sum_angle_le S (fun i => tangentMap x (p i)) (fun i => tangentMap x (q i))
    (fun i hi => hne _ (hp i hi)) (fun i hi => hne _ (hq i hi)) (s := s') (hs.image _)
    hw' ?_).trans ?_
  · intro y hy hle heq
    obtain ⟨i, hi, α, β, hα, hβ, he⟩ := hcover (dualMap x y) (fun h => hy (hinj (by simpa using h)))
      (fun a ha => by rw [← inner_dualMap_left]; exact hle _ (Finset.mem_image_of_mem _ ha))
      (by
        obtain ⟨a, ha, ha0⟩ := heq
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        exact ⟨a, ha', by rw [← inner_dualMap_left]; exact ha0⟩)
    refine ⟨i, hi, α, β, hα, hβ, ?_⟩
    have h := congrArg (tangentMap x) he
    simpa [hinv] using h
  set C := {y | ∀ a ∈ s', ⟪a, y⟫ ≤ 0} with hC
  have hsub : dualMap x ⁻¹' polarBall C ⊆ normalCone P x ∩ dualBall x := by
    rintro n ⟨hball, hpolar⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · have hmem : tangentMap x (y - x) ∈ C := fun a ha => by
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        rw [inner_dualMap_left, dualMap_tangentMap hx]
        exact hP y hy a ha'
      have h := hpolar _ hmem
      rw [inner_dualMap_left, dualMap_tangentMap hx, inner_sub_right] at h
      linarith
    · show ‖n‖ ^ 2 - ⟪n, x⟫ ^ 2 < 1
      rw [← norm_dualMap_sq hx]
      have : ‖dualMap x n‖ < 1 := by simpa using hball
      nlinarith [norm_nonneg (dualMap x n)]
  have hfin : volume (normalCone P x ∩ dualBall x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    intro h
    have := sqrt_mul_volume_dualBall hx
    rw [h, ENNReal.mul_top (by simpa using hs0)] at this
    exact measure_ball_lt_top.ne this.symm
  have hle : volume.real (polarBall C) ≤ normalVolume P x := by
    have h1 := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [Measure.addHaar_preimage_linearMap volume hdet, det_dualMap hx, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hs0)] at h1
    rw [normalVolume, measureReal_def, measureReal_def]
    calc (volume (polarBall C)).toReal = √(1 - ‖x‖ ^ 2) *
          ((√(1 - ‖x‖ ^ 2))⁻¹ * (volume (polarBall C)).toReal) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hs0.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) ballVolume_pos.le

end LowDimensionalTopology.Lerf
