/-
Vertical bands over a sheared semicircle in the thickened closed half-plane.
-/
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.Skein.HalfPlaneArc
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Arch bands in the thickened half-plane

The closed half-plane `EuclideanHalfSpace 2` with the two marked points `(0, -1)` and `(0, 1)` of
its boundary line is the simplest marked surface.  This file studies a family of rectangles in
the thickened half-plane whose centre lines join the two marked points: the *arch band*
`Skein.Arch.archBand σ lam h₀ r` sends `(t, s)` to the point over
`(sin (π t), -cos (π t) + σ sin (π t) + lam s)` at the height `h₀ + r s`.  For `σ = 0` the centre
line is a semicircle, which meets the boundary line at a right angle; for `σ ≠ 0` it is sheared
and meets the boundary line at another angle.  For `lam = 0` the ends are vertical segments.

## Main definitions and results

* `Skein.Arch.flatMetric`: the flat Riemannian metric of the closed half-plane.
* `Skein.Arch.archBand σ lam h₀ r`: the arch band.
* `Skein.Arch.isBandSystem_archBand`: for `r ≠ 0` the arch band is an embedded rectangle meeting
  the boundary in its two ends.
* `Skein.Arch.archBand_velocity`: the velocity of the centre line of the arch band.
* `Skein.Arch.velocity_of_subset_archBand`: a curve that stays in a sheared arch band and starts
  on the boundary has a velocity with the slope of the shear.
* `Skein.Arch.archBand_perp`: the centre line of the arch band without shear meets the boundary
  at a right angle.
* `Skein.Arch.archBand_perp_of_slope`: the centre line of the arch band with shear `σ` meets the
  boundary at a right angle for every metric in which the direction `(1, σ)` is perpendicular to
  the boundary line.
* `Skein.Arch.false_of_perp_of_subset_archBand`: no centre line that stays in a sheared arch band
  meets the boundary at a right angle.
* `Skein.Arch.image_archBand`: the set of points of an arch band without slant.
* `Skein.Arch.false_of_perp_of_slope_of_subset_archBand`: for a metric in which the direction
  `(1, σ)` is not perpendicular to the boundary line, no centre line that stays in the arch band
  with shear `σ` meets the boundary at a right angle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Arch

open Skein.HalfPlaneBand

/-! ### The flat metric of the half-plane -/

/-- The standard inner product of the plane, as a continuous bilinear map. -/
def planeInner : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ

/-- The map `planeInner` is the inner product of the plane. -/
theorem planeInner_eq_inner (v w : EuclideanSpace ℝ (Fin 2)) : planeInner v w = inner ℝ v w :=
  rfl

/-- The inner product of two vectors of the plane is the sum of the products of their
coordinates. -/
theorem planeInner_apply (v w : EuclideanSpace ℝ (Fin 2)) :
    planeInner v w = v 0 * w 0 + v 1 * w 1 := by
  simp [planeInner_eq_inner, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The inner product of the plane is symmetric. -/
theorem planeInner_comm (v w : EuclideanSpace ℝ (Fin 2)) : planeInner v w = planeInner w v := by
  rw [planeInner_eq_inner, planeInner_eq_inner, real_inner_comm]

/-- The inner product of a nonzero vector of the plane with itself is positive. -/
theorem planeInner_self_pos {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : 0 < planeInner v v := by
  rw [planeInner_eq_inner]
  exact real_inner_self_pos.2 hv

/-- The square of the length of a vector of the plane is continuous at the origin. -/
theorem continuousAt_planeInner_self :
    ContinuousAt (fun v : EuclideanSpace ℝ (Fin 2) => planeInner v v) 0 :=
  (planeInner.continuous.clm_apply continuous_id).continuousAt

/-- The vectors of the plane of length less than `1` form a bounded set. -/
theorem isVonNBounded_planeInner :
    Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin 2) | planeInner v v < 1} := by
  refine (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin 2)) 1).subset fun v hv => ?_
  rw [mem_ofPred_eq, planeInner_eq_inner, real_inner_self_eq_norm_sq] at hv
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg v]

/-- The flat Riemannian metric of the closed half-plane: on each tangent space, which is the
plane `ℝ²`, the standard inner product. -/
def flatMetric :
    Bundle.RiemannianMetric fun x : EuclideanHalfSpace 2 => TangentSpace (𝓡∂ 2) x where
  inner _ := planeInner
  symm _ v w := planeInner_comm v w
  pos _ _ hv := planeInner_self_pos hv
  continuousAt _ := continuousAt_planeInner_self
  isVonNBounded _ := isVonNBounded_planeInner

/-- The flat metric of the half-plane is the sum of the products of the coordinates. -/
theorem flatMetric_inner (x : EuclideanHalfSpace 2) (v w : EuclideanSpace ℝ (Fin 2)) :
    flatMetric.inner x v w = v 0 * w 0 + v 1 * w 1 :=
  planeInner_apply v w

/-! ### The arch band -/

variable {σ lam h₀ r : ℝ}

/-- The first coordinate of the arch band. -/
def archX (p : ℝ × ℝ) : ℝ := Real.sin (Real.pi * p.1)

/-- The second coordinate of the arch band with shear `σ` and slant `lam`. -/
def archY (σ lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.cos (Real.pi * p.1) + σ * Real.sin (Real.pi * p.1) + lam * p.2

/-- The height of the arch band with centre height `h₀` and half-width `r`. -/
def archZ (h₀ r : ℝ) (p : ℝ × ℝ) : ℝ := h₀ + r * p.2

/-- The arch band with shear `σ`, slant `lam`, centre height `h₀` and half-width `r`: the
rectangle of the thickened closed half-plane that sends `(t, s)` to the point over
`(sin (π t), -cos (π t) + σ sin (π t) + lam s)` at the height `h₀ + r s`. -/
def archBand (σ lam h₀ r : ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band archX (archY σ lam) (archZ h₀ r)

/-- The derivative of the first coordinate of the arch band. -/
def archX' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.cos (Real.pi * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ

/-- The derivative of the second coordinate of the arch band. -/
def archY' (σ lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.sin (Real.pi * p.1) + σ * (Real.pi * Real.cos (Real.pi * p.1))) •
    ContinuousLinearMap.fst ℝ ℝ ℝ + lam • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the height of the arch band. -/
def archZ' (r : ℝ) : ℝ × ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The first coordinate of the arch band has the derivative `archX'`. -/
theorem hasFDerivAt_archX (p : ℝ × ℝ) : HasFDerivAt archX (archX' p) p := by
  have h : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
      (Real.pi * Real.cos (Real.pi * p.1)) p.1 := by
    simpa using hasDerivAt_sin_pi 1 p.1
  exact h.comp_hasFDerivAt p hasFDerivAt_fst

/-- The second coordinate of the arch band has the derivative `archY'`. -/
theorem hasFDerivAt_archY (σ lam : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (archY σ lam) (archY' σ lam p) p := by
  have h1 : HasDerivAt (fun t : ℝ => -Real.cos (Real.pi * t))
      (Real.pi * Real.sin (Real.pi * p.1)) p.1 := by
    simpa using hasDerivAt_neg_cos_pi 1 p.1
  have h2 : HasDerivAt (fun t : ℝ => σ * Real.sin (Real.pi * t))
      (σ * (Real.pi * Real.cos (Real.pi * p.1))) p.1 := hasDerivAt_sin_pi σ p.1
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => lam * q.2) (lam • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.const_mul lam
  have h := ((h1.add h2).comp_hasFDerivAt p hasFDerivAt_fst).add h3
  exact h

/-- The height of the arch band has the derivative `archZ'`. -/
theorem hasFDerivAt_archZ (h₀ r : ℝ) (p : ℝ × ℝ) : HasFDerivAt (archZ h₀ r) (archZ' r) p :=
  (hasFDerivAt_snd.const_mul r).const_add h₀

/-- The first coordinate of the arch band is smooth. -/
theorem contDiff_archX {n : WithTop ℕ∞} : ContDiff ℝ n archX := by
  unfold archX; fun_prop

/-- The second coordinate of the arch band is smooth. -/
theorem contDiff_archY {n : WithTop ℕ∞} : ContDiff ℝ n (archY σ lam) := by
  unfold archY; fun_prop

/-- The height of the arch band is smooth. -/
theorem contDiff_archZ {n : WithTop ℕ∞} : ContDiff ℝ n (archZ h₀ r) := by
  unfold archZ; fun_prop

/-- The first coordinate of the arch band is nonnegative on the rectangle. -/
theorem archX_nonneg {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 ≤ archX p :=
  sin_pi_mul_nonneg (bandRect_fst hp)


/-- The point of the half-plane under a point of the arch band. -/
theorem archBand_fst (p : ℝ × ℝ) : (archBand σ lam h₀ r p).1 = pt (archX p) (archY σ lam p) := rfl

/-- The height of a point of the arch band. -/
theorem archBand_snd (p : ℝ × ℝ) : (archBand σ lam h₀ r p).2 = h₀ + r * p.2 := rfl

/-- The end `t = 0` of the arch band. -/
theorem archBand_zero (s : ℝ) :
    archBand σ lam h₀ r (0, s) = (pt 0 (-1 + lam * s), h₀ + r * s) := by
  simp [archBand, band, archX, archY, archZ]

/-- The end `t = 1` of the arch band. -/
theorem archBand_one (s : ℝ) :
    archBand σ lam h₀ r (1, s) = (pt 0 (1 + lam * s), h₀ + r * s) := by
  simp [archBand, band, archX, archY, archZ]

/-- Only the zero vector is killed by the three derivatives of the arch band, when `r ≠ 0`. -/
theorem arch_deriv_injective (hr : r ≠ 0) (p v : ℝ × ℝ) (h1 : archX' p v = 0)
    (h2 : archY' σ lam p v = 0) (h3 : archZ' r v = 0) : v = 0 := by
  simp only [archX', archY', archZ', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2 h3
  have hv2 : v.2 = 0 := (mul_eq_zero.1 h3).resolve_left hr
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have e : Real.pi * v.1 = 0 := by
    linear_combination (Real.cos (Real.pi * p.1) - σ * Real.sin (Real.pi * p.1)) * h1 +
      Real.sin (Real.pi * p.1) * h2 - Real.sin (Real.pi * p.1) * lam * hv2 -
      Real.pi * v.1 * hsc
  exact Prod.ext ((mul_eq_zero.1 e).resolve_left Real.pi_ne_zero) hv2

/-- The arch band is injective on the rectangle, when `r ≠ 0`. -/
theorem archBand_injOn (hr : r ≠ 0) : InjOn (archBand σ lam h₀ r) bandRect := by
  intro p hp q hq h
  obtain ⟨h1, h2, h3⟩ := (band_eq_iff (archX_nonneg hp) (archX_nonneg hq)).1 h
  simp only [archX, archY, archZ] at h1 h2 h3
  have hs : p.2 = q.2 := mul_left_cancel₀ hr (by linarith)
  have hcos : Real.cos (Real.pi * p.1) = Real.cos (Real.pi * q.1) := by
    rw [h1, hs] at h2
    linarith
  have ht : Real.pi * p.1 = Real.pi * q.1 := by
    apply Real.injOn_cos _ _ hcos
    · exact ⟨mul_nonneg Real.pi_pos.le (bandRect_fst hp).1,
        by nlinarith [Real.pi_pos, (bandRect_fst hp).2]⟩
    · exact ⟨mul_nonneg Real.pi_pos.le (bandRect_fst hq).1,
        by nlinarith [Real.pi_pos, (bandRect_fst hq).2]⟩
  exact Prod.ext (mul_left_cancel₀ Real.pi_ne_zero ht) hs

/-- A point of the arch band lies on the boundary exactly at the two ends of the rectangle. -/
theorem archBand_mem_boundary_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    archBand σ lam h₀ r p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔
      p.1 = 0 ∨ p.1 = 1 := by
  rw [archBand, band_mem_boundary_iff, ← sin_pi_mul_eq_zero_iff (bandRect_fst hp)]
  exact ⟨fun h => le_antisymm h (archX_nonneg hp), fun h => h.le⟩

/-- The arch band is smooth on the rectangle. -/
theorem contMDiffOn_archBand :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (archBand σ lam h₀ r) bandRect :=
  contMDiffOn_band contDiff_archX.contDiffOn contDiff_archY.contDiffOn contDiff_archZ.contDiffOn
    fun _ hq => archX_nonneg hq

/-- The differential of the arch band within the rectangle. -/
theorem mfderivWithin_archBand {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand σ lam h₀ r) bandRect p =
      (planeMap (archX' p) (archY' σ lam p)).prod (archZ' r) :=
  ((hasMFDerivWithinAt_pt hp (hasFDerivAt_archX p).hasFDerivWithinAt
    (hasFDerivAt_archY σ lam p).hasFDerivWithinAt fun _ hq => archX_nonneg hq).prodMk
      (hasFDerivAt_archZ h₀ r p).hasFDerivWithinAt.hasMFDerivWithinAt).mfderivWithin
    (uniqueMDiffOn_bandRect p hp)

/-- For `r ≠ 0` the arch band is an embedded rectangle meeting the boundary of the thickened
half-plane exactly in its two ends. -/
theorem isBandSystem_archBand (hr : r ≠ 0) :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => archBand σ lam h₀ r) := by
  refine isBandSystem_single contMDiffOn_archBand (fun p hp => ?_) (archBand_injOn hr)
    (fun p hp => archBand_mem_boundary_iff hp)
  rw [mfderivWithin_archBand hp]
  exact injective_planeMap_prod (E' := ℝ × ℝ) fun v h1 h2 h3 =>
    arch_deriv_injective hr p v h1 h2 h3



/-! ### Ends, heights and boundary points of the arch band -/

/-- The heights of the points of the arch band differ from `h₀` by at most `|r|`. -/
theorem abs_snd_sub_le_of_mem_archBand {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ archBand σ lam h₀ r '' bandRect) : |q.2 - h₀| ≤ |r| := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [archBand_snd, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg r) (abs_le.2 (bandRect_snd hp))

/-- The points of the arch band have heights of absolute value less than `b`, when
`|h₀| + |r| < b`. -/
theorem abs_snd_lt_of_mem_archBand {b : ℝ} (hb : |h₀| + |r| < b) {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ archBand σ lam h₀ r '' bandRect) : |q.2| < b := by
  have h := abs_snd_sub_le_of_mem_archBand hq
  have h' : |q.2| ≤ |q.2 - h₀| + |h₀| := by
    simpa using abs_add_le (q.2 - h₀) h₀
  linarith

/-- The two ends of the arch band without slant are vertical segments: all their points lie
over one point of the half-plane. -/
theorem archBand_end_fst {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (s : ℝ) :
    (archBand σ 0 h₀ r (t, s)).1 = (archBand σ 0 h₀ r (t, 0)).1 := by
  rcases ht with rfl | rfl
  · rw [archBand_zero, archBand_zero]
    simp
  · rw [archBand_one, archBand_one]
    simp

/-- For `r > 0` the height of the arch band increases with the variable `s` across the band:
every line `t = const` of the band is run through upwards. -/
theorem archBand_snd_strictMonoOn (hr : 0 < r) (t : ℝ) :
    StrictMonoOn (fun s : ℝ => (archBand σ lam h₀ r (t, s)).2) (Icc (-1 : ℝ) 1) := by
  intro s _ s' _ hs
  simp only [archBand_snd]
  nlinarith

/-- The end points of the centre line of the arch band are the points over `(0, -1)` and
`(0, 1)` at the height `h₀`. -/
theorem archBand_ends :
    {q | ∃ _j : Fin 1, ∃ t ∈ ({0, 1} : Set ℝ), archBand σ lam h₀ r (t, 0) = q} =
      {(pt 0 (-1), h₀), (pt 0 1, h₀)} := by
  ext q
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, t, rfl | rfl, rfl⟩
    · left
      rw [archBand_zero]
      simp
    · right
      rw [archBand_one]
      simp
  · rintro (rfl | rfl)
    · exact ⟨0, 0, Or.inl rfl, by rw [archBand_zero]; simp⟩
    · exact ⟨0, 1, Or.inr rfl, by rw [archBand_one]; simp⟩

/-- The points of the arch band on the boundary of the thickened half-plane are the points of
its two ends. -/
theorem exists_of_mem_archBand_of_mem_boundary {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ archBand σ lam h₀ r '' bandRect)
    (hb : q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) :
    ∃ s ∈ Icc (-1 : ℝ) 1, q = (pt 0 (-1 + lam * s), h₀ + r * s) ∨
      q = (pt 0 (1 + lam * s), h₀ + r * s) := by
  obtain ⟨p, hp, rfl⟩ := hq
  refine ⟨p.2, hp.2, ?_⟩
  rcases (archBand_mem_boundary_iff hp).1 hb with h | h
  · left
    rw [← archBand_zero, ← h]
  · right
    rw [← archBand_one, ← h]

/-- The points `(0, b)` of the boundary line are boundary points of the closed half-plane. -/
theorem isBoundaryPoint_pt_zero (b : ℝ) : (𝓡∂ 2).IsBoundaryPoint (pt 0 b) :=
  pt_mem_boundary_iff.2 le_rfl

/-- A vector of the plane is tangent to the boundary line of the closed half-plane at a boundary
point exactly when its first coordinate vanishes. -/
theorem mem_boundaryTangentSpace_iff {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x ↔ w 0 = 0 :=
  Manifold.mem_boundaryTangentSpace_iff hx w

/-! ### The velocity of the centre line -/

/-- The velocity of the centre line `t ↦ archBand σ lam h₀ r (t, 0)` of the arch band: its
horizontal part is `(π cos (π t), π sin (π t) + σ π cos (π t))` and its vertical part is `0`. -/
theorem archBand_velocity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand σ lam h₀ r) bandRect (t, 0)
        ((1, 0) : ℝ × ℝ) =
      ((!₂[Real.pi * Real.cos (Real.pi * t),
          Real.pi * Real.sin (Real.pi * t) + σ * (Real.pi * Real.cos (Real.pi * t))] :
        EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
  have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by simp⟩
  rw [mfderivWithin_archBand hp]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · show (planeMap (archX' (t, 0)) (archY' σ lam (t, 0)) ((1 : ℝ), (0 : ℝ))) 0 = _
      rw [planeMap_apply_zero]
      simp [archX']
    · show (planeMap (archX' (t, 0)) (archY' σ lam (t, 0)) ((1 : ℝ), (0 : ℝ))) 1 = _
      rw [planeMap_apply_one]
      simp [archY']
  · show archZ' r ((1 : ℝ), (0 : ℝ)) = 0
    simp [archZ']

/-- A point of the arch band without slant has coordinates `(x, y)` with
`x ^ 2 + (y - σ x) ^ 2 = 1`. -/
theorem sq_add_sq_of_mem_archBand {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ archBand σ 0 h₀ r '' bandRect) :
    q.1.val 0 ^ 2 + (q.1.val 1 - σ * q.1.val 0) ^ 2 = 1 := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [archBand_fst, pt_val_zero, pt_val_one, max_eq_left (archX_nonneg hp)]
  simp only [archX, archY]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * p.1)]

/-- The set of points of the arch band with shear `σ`, without slant, at the heights between
`-r` and `r`: the points over the sheared semicircle `x ^ 2 + (y - σ x) ^ 2 = 1` of the
half-plane whose height is at most `r` in absolute value. -/
theorem image_archBand (hr : 0 < r) :
    archBand σ 0 0 r '' bandRect = {q : EuclideanHalfSpace 2 × ℝ |
      q.1.val 0 ^ 2 + (q.1.val 1 - σ * q.1.val 0) ^ 2 = 1 ∧ |q.2| ≤ r} := by
  ext q
  constructor
  · intro hq
    have h2 := abs_snd_sub_le_of_mem_archBand hq
    rw [sub_zero, abs_of_pos hr] at h2
    exact ⟨sq_add_sq_of_mem_archBand hq, h2⟩
  · rintro ⟨h1, h2⟩
    have hx : 0 ≤ q.1.val 0 := q.1.property
    set y' : ℝ := q.1.val 1 - σ * q.1.val 0 with hy'
    have hy1 : -1 ≤ -y' := by nlinarith [sq_nonneg (q.1.val 0)]
    have hy2 : -y' ≤ 1 := by nlinarith [sq_nonneg (q.1.val 0)]
    have ht : Real.pi * (Real.arccos (-y') / Real.pi) = Real.arccos (-y') := by
      field_simp
    have hs : Real.sin (Real.arccos (-y')) = q.1.val 0 := by
      rw [Real.sin_arccos]
      have : 1 - (-y') ^ 2 = q.1.val 0 ^ 2 := by nlinarith
      rw [this, Real.sqrt_sq hx]
    have hc : Real.cos (Real.arccos (-y')) = -y' := Real.cos_arccos hy1 hy2
    refine ⟨(Real.arccos (-y') / Real.pi, q.2 / r), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    · exact (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
    · rw [abs_le] at h2
      constructor
      · rw [le_div_iff₀ hr]
        linarith [h2.1]
      · rw [div_le_iff₀ hr]
        linarith [h2.2]
    · refine Prod.ext ?_ ?_
      · apply EuclideanHalfSpace.ext
        rw [archBand_fst, pt_val]
        simp only [archX, archY, ht, hs, hc, max_eq_left hx]
        ext i
        fin_cases i
        · rfl
        · show -(-y') + σ * q.1.val 0 + 0 * (q.2 / r) = q.1.val 1
          rw [hy']
          ring
      · rw [archBand_snd]
        show 0 + r * (q.2 / r) = q.2
        field_simp
        ring

/-- **The slope of a curve in a sheared arch band.**  Let `a` be a rectangle in the thickened
half-plane, differentiable at the point `(t₀, 0)`, whose centre line `t ↦ a (t, 0)`, `0 ≤ t ≤ 1`,
stays in the arch band with shear `σ` and no slant, and starts on the boundary at the time
`t₀`.  Then the horizontal part `(x', y')` of the velocity of the centre line at the time `t₀`
satisfies `y' = σ x'`. -/
theorem velocity_of_subset_archBand {a : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect (t₀, 0))
    (hsub : ∀ t ∈ Icc (0 : ℝ) 1, a (t, 0) ∈ archBand σ 0 h₀ r '' bandRect)
    (hend : (a (t₀, 0)).1.val 0 = 0) {v : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect (t₀, 0)
      ((1, 0) : ℝ × ℝ) = v) :
    v.1 1 = σ * v.1 0 := by
  -- the centre line and the curve under it in the half-plane
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect (t₀, 0)
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect (t₀, 0) D :=
    ha.hasMFDerivWithinAt
  have hι : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, (0 : ℝ))) (Icc 0 1) t₀
      (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    (hasFDerivAt_prodMk_left t₀ (0 : ℝ)).hasFDerivWithinAt.hasMFDerivWithinAt
  have hmaps : Icc (0 : ℝ) 1 ⊆ (fun t : ℝ => (t, (0 : ℝ))) ⁻¹' bandRect :=
    fun t ht => ⟨ht, by simp⟩
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => a (t, 0)) (Icc 0 1)
      t₀ (D.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
    HasMFDerivWithinAt.comp t₀ h1 hι hmaps
  have h3 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => (a (t, 0)).1) (Icc 0 1) t₀
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
        (D.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) :=
    (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (a (t₀, 0))).comp_hasMFDerivWithinAt t₀ h2
  have h4 := (hasMFDerivWithinAt_halfSpace_iff (E' := ℝ)).1 h3
  have hX : HasDerivWithinAt (fun t : ℝ => (a (t, 0)).1.val 0) (v.1 0) (Icc 0 1) t₀ := by
    have h := ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt t₀ h4).hasDerivWithinAt
    have e : ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
          (D.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)))) 1 = v.1 0 := by
      rw [← hv]; rfl
    exact h.congr_deriv e
  have hY : HasDerivWithinAt (fun t : ℝ => (a (t, 0)).1.val 1) (v.1 1) (Icc 0 1) t₀ := by
    have h := ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt t₀ h4).hasDerivWithinAt
    have e : ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
          (D.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)))) 1 = v.1 1 := by
      rw [← hv]; rfl
    exact h.congr_deriv e
  -- the relation `x ^ 2 + (y - σ x) ^ 2 = 1` along the centre line, differentiated
  have hF : HasDerivWithinAt
      (fun t : ℝ => (a (t, 0)).1.val 0 ^ 2 + ((a (t, 0)).1.val 1 - σ * (a (t, 0)).1.val 0) ^ 2)
      (2 * (a (t₀, 0)).1.val 0 ^ 1 * v.1 0 +
        2 * ((a (t₀, 0)).1.val 1 - σ * (a (t₀, 0)).1.val 0) ^ 1 * (v.1 1 - σ * v.1 0))
      (Icc 0 1) t₀ :=
    (hX.pow 2).add ((hY.sub (hX.const_mul σ)).pow 2)
  have hc : HasDerivWithinAt
      (fun t : ℝ => (a (t, 0)).1.val 0 ^ 2 + ((a (t, 0)).1.val 1 - σ * (a (t, 0)).1.val 0) ^ 2)
      0 (Icc 0 1) t₀ :=
    (hasDerivWithinAt_const t₀ (Icc (0 : ℝ) 1) (1 : ℝ)).congr
      (fun t ht => sq_add_sq_of_mem_archBand (hsub t ht)) (sq_add_sq_of_mem_archBand (hsub t₀ ht₀))
  have e := (uniqueDiffOn_Icc zero_lt_one t₀ ht₀).eq_deriv _ hF hc
  have h1' := sq_add_sq_of_mem_archBand (hsub t₀ ht₀)
  rw [hend] at e h1'
  have hy : (a (t₀, 0)).1.val 1 ≠ 0 := by
    intro h0
    rw [h0] at h1'
    norm_num at h1'
  have e' : (a (t₀, 0)).1.val 1 * (v.1 1 - σ * v.1 0) = 0 := by linarith
  have := (mul_eq_zero.1 e').resolve_left hy
  linarith

/-! ### Right angles at the boundary -/

/-- The centre line of the arch band without shear meets the boundary of the thickened half-plane
at a right angle, for the flat metric: at each of its two ends its velocity `(v, λ)` satisfies
`⟨v, w⟩ + λ μ = 0` for every vector `w` tangent to the boundary line and every real number
`μ`. -/
theorem archBand_perp {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (archBand 0 lam h₀ r (t, 0)).1) (μ : ℝ) :
    flatMetric.inner (archBand 0 lam h₀ r (t, 0)).1
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand 0 lam h₀ r) bandRect (t, 0)
          ((1, 0) : ℝ × ℝ)).1 w +
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand 0 lam h₀ r) bandRect (t, 0)
          ((1, 0) : ℝ × ℝ)).2 * μ = 0 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hx : (archBand 0 lam h₀ r (t, 0)).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rcases ht with rfl | rfl
    · rw [archBand_zero]
      exact isBoundaryPoint_pt_zero _
    · rw [archBand_one]
      exact isBoundaryPoint_pt_zero _
  have hw0 : w 0 = 0 := (mem_boundaryTangentSpace_iff hx w).1 hw
  rw [archBand_velocity ht', flatMetric_inner]
  have hs : Real.sin (Real.pi * t) = 0 := by
    rcases ht with rfl | rfl <;> simp
  simp [hw0, hs]

/-- The centre line of the arch band with shear `σ` meets the boundary of the thickened
half-plane at a right angle for every metric of the half-plane in which the direction `(1, σ)` is
perpendicular to the boundary line at the end point. -/
theorem archBand_perp_of_slope
    (g : Bundle.RiemannianMetric fun x : EuclideanHalfSpace 2 => TangentSpace (𝓡∂ 2) x) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ))
    (hg : g.inner (archBand σ lam h₀ r (t, 0)).1 (!₂[1, σ] : EuclideanSpace ℝ (Fin 2))
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = 0)
    {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (archBand σ lam h₀ r (t, 0)).1) (μ : ℝ) :
    g.inner (archBand σ lam h₀ r (t, 0)).1
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand σ lam h₀ r) bandRect (t, 0)
          ((1, 0) : ℝ × ℝ)).1 w +
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand σ lam h₀ r) bandRect (t, 0)
          ((1, 0) : ℝ × ℝ)).2 * μ = 0 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hx : (archBand σ lam h₀ r (t, 0)).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rcases ht with rfl | rfl
    · rw [archBand_zero]
      exact isBoundaryPoint_pt_zero _
    · rw [archBand_one]
      exact isBoundaryPoint_pt_zero _
  have hw0 : w 0 = 0 := (mem_boundaryTangentSpace_iff hx w).1 hw
  have hs : Real.sin (Real.pi * t) = 0 := by
    rcases ht with rfl | rfl <;> simp
  have hv : (!₂[Real.pi * Real.cos (Real.pi * t),
      Real.pi * Real.sin (Real.pi * t) + σ * (Real.pi * Real.cos (Real.pi * t))] :
      EuclideanSpace ℝ (Fin 2)) = (Real.pi * Real.cos (Real.pi * t)) • !₂[1, σ] := by
    ext i
    fin_cases i
    · simp
    · simp only [hs, mul_zero, zero_add]
      simp [mul_comm]
  have hw' : w = w 1 • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · simpa using hw0
    · simp
  have key : ∀ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      B !₂[1, σ] !₂[0, 1] = 0 → ∀ (c d : ℝ) (v w' : EuclideanSpace ℝ (Fin 2)),
        v = c • !₂[1, σ] → w' = d • !₂[0, 1] → B v w' + (0 : ℝ) * μ = 0 := by
    intro B hB c d v w' ev ew
    rw [ev, ew, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, hB]
    simp
  rw [archBand_velocity ht']
  exact key (g.inner (archBand σ lam h₀ r (t, 0)).1) hg _ _ _ _ hv hw'

/-- The velocity of the centre line of a rectangle of a band system does not vanish. -/
theorem mfderivWithin_core_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (hsys : IsBandSystem J c a) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (a j) bandRect (t, 0) ((1, 0) : ℝ × ℝ) ≠ 0 := by
  intro h0
  have hinj := hsys.2.2.1 j (t, 0) ⟨ht, by simp⟩
  have e : ((1, 0) : ℝ × ℝ) = 0 := hinj (h0.trans (map_zero _).symm)
  exact one_ne_zero (Prod.ext_iff.1 e).1

/-- The height does not change along the centre line of the arch band. -/
theorem archBand_velocity_snd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand σ lam h₀ r) bandRect (t, 0)
      ((1, 0) : ℝ × ℝ)).2 = 0 := by
  rw [archBand_velocity ht]

/-- The velocity `(v, λ)` of the centre line of a rectangle of a band system in the thickened
half-plane does not satisfy `⟨v, w⟩ + λ μ = 0` for all vectors `w` of the plane and all real
numbers `μ`: a nonzero vector is not perpendicular to itself. -/
theorem false_of_perp_all {n m : ℕ} {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) (j : Fin m) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hperp : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ μ : ℝ,
      flatMetric.inner (a j (t₀, 0)).1
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
            ((1, 0) : ℝ × ℝ)).1 w +
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
            ((1, 0) : ℝ × ℝ)).2 * μ = 0) : False := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
        ((1, 0) : ℝ × ℝ) = v := ⟨_, rfl⟩
  have hne : v ≠ 0 := hv ▸ mfderivWithin_core_ne_zero hsys j ht₀
  rw [hv] at hperp
  have h : flatMetric.inner (a j (t₀, 0)).1 v.1 v.1 + v.2 * v.2 = 0 := hperp v.1 v.2
  rw [flatMetric_inner] at h
  have h0 : v.1 0 = 0 := by
    nlinarith [mul_self_nonneg (v.1 0), mul_self_nonneg (v.1 1), mul_self_nonneg v.2]
  have h1 : v.1 1 = 0 := by
    nlinarith [mul_self_nonneg (v.1 0), mul_self_nonneg (v.1 1), mul_self_nonneg v.2]
  have h2 : v.2 = 0 := by
    nlinarith [mul_self_nonneg (v.1 0), mul_self_nonneg (v.1 1), mul_self_nonneg v.2]
  apply hne
  refine Prod.ext ?_ h2
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- **No right angle in a sheared arch band.**  Let the rectangle `a j` of a band system in the
thickened half-plane have its centre line in the arch band with shear `σ ≠ 0` and no slant, and
let the centre line be on the boundary at the time `t₀`.  Then the centre line does not meet the
boundary at a right angle there, for the flat metric: its velocity `(v, λ)` does not satisfy
`⟨v, w⟩ + λ μ = 0` for all vectors `w` tangent to the boundary line and all real numbers `μ`. -/
theorem false_of_perp_of_subset_archBand (hσ : σ ≠ 0) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ} {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) (j : Fin m) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hsub : ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) ∈ archBand σ 0 h₀ r '' bandRect)
    (hb : (a j (t₀, 0)).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hperp : ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (a j (t₀, 0)).1, ∀ μ : ℝ,
      flatMetric.inner (a j (t₀, 0)).1
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
            ((1, 0) : ℝ × ℝ)).1 w +
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
            ((1, 0) : ℝ × ℝ)).2 * μ = 0) : False := by
  have hp : ((t₀, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht₀, by simp⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
        ((1, 0) : ℝ × ℝ) = v := ⟨_, rfl⟩
  have hne : v ≠ 0 := hv ▸ mfderivWithin_core_ne_zero hsys j ht₀
  have hslope : v.1 1 = σ * v.1 0 :=
    velocity_of_subset_archBand ht₀ ((hsys.2.1 j).mdifferentiableOn (by simp) (t₀, 0) hp) hsub
      ((HalfPlaneArc.mem_boundary_iff _).1 hb) hv
  rw [hv] at hperp
  -- the vertical part vanishes
  have h2 : v.2 = 0 := by
    have h := hperp 0 (Submodule.zero_mem _) 1
    simpa using h
  -- the part along the boundary line vanishes
  have h1 : v.1 1 = 0 := by
    have h : flatMetric.inner (a j (t₀, 0)).1 v.1 (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) +
        v.2 * 0 = 0 := hperp _ ((mem_boundaryTangentSpace_iff hb _).2 (by simp)) 0
    rw [flatMetric_inner] at h
    simpa using h
  have h0 : v.1 0 = 0 := by
    rw [h1] at hslope
    exact (mul_eq_zero.1 hslope.symm).resolve_left hσ
  apply hne
  refine Prod.ext ?_ h2
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- In a metric of the half-plane in which the direction `(1, τ)` is perpendicular to the
boundary line at the point `x`, no other direction `(1, σ)` is perpendicular to it there. -/
theorem inner_slope_ne_zero
    (g : Bundle.RiemannianMetric fun x : EuclideanHalfSpace 2 => TangentSpace (𝓡∂ 2) x)
    {x : EuclideanHalfSpace 2} {τ : ℝ}
    (hτ : g.inner x (!₂[1, τ] : EuclideanSpace ℝ (Fin 2))
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = 0) (hne : σ ≠ τ) :
    g.inner x (!₂[1, σ] : EuclideanSpace ℝ (Fin 2)) (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  have hdec : (!₂[1, σ] : EuclideanSpace ℝ (Fin 2)) = !₂[1, τ] + (σ - τ) • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  have he : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp at h1
  have key : ∀ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      B !₂[1, τ] !₂[0, 1] = 0 → 0 < B !₂[0, 1] !₂[0, 1] → B !₂[1, σ] !₂[0, 1] ≠ 0 := by
    intro B h1 h2
    rw [hdec, map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      h1, zero_add, smul_eq_mul]
    exact mul_ne_zero (sub_ne_zero.2 hne) h2.ne'
  exact key (g.inner x) hτ (g.pos x _ he)

/-- **No right angle in an arch band with the wrong shear.**  Let the rectangle `a j` of a band
system in the thickened half-plane have its centre line in the arch band with shear `σ` and no
slant, and let the centre line be on the boundary at the time `t₀`.  Let `g` be a metric of the
half-plane in which the direction `(1, σ)` is not perpendicular to the boundary line at that
point.  Then the centre line does not meet the boundary at a right angle there, for the metric
`g`. -/
theorem false_of_perp_of_slope_of_subset_archBand
    (g : Bundle.RiemannianMetric fun x : EuclideanHalfSpace 2 => TangentSpace (𝓡∂ 2) x) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ} {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) (j : Fin m) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hsub : ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) ∈ archBand σ 0 h₀ r '' bandRect)
    (hb : (a j (t₀, 0)).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hg : g.inner (a j (t₀, 0)).1 (!₂[1, σ] : EuclideanSpace ℝ (Fin 2))
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hperp : ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (a j (t₀, 0)).1, ∀ μ : ℝ,
      g.inner (a j (t₀, 0)).1
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
            ((1, 0) : ℝ × ℝ)).1 w +
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
            ((1, 0) : ℝ × ℝ)).2 * μ = 0) : False := by
  have hp : ((t₀, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht₀, by simp⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
        ((1, 0) : ℝ × ℝ) = v := ⟨_, rfl⟩
  have hne : v ≠ 0 := hv ▸ mfderivWithin_core_ne_zero hsys j ht₀
  have hslope : v.1 1 = σ * v.1 0 :=
    velocity_of_subset_archBand ht₀ ((hsys.2.1 j).mdifferentiableOn (by simp) (t₀, 0) hp) hsub
      ((HalfPlaneArc.mem_boundary_iff _).1 hb) hv
  rw [hv] at hperp
  -- the vertical part vanishes
  have h2 : v.2 = 0 := by
    have h := hperp 0 (Submodule.zero_mem _) 1
    simpa using h
  -- the horizontal part is a multiple of `(1, σ)`, and the multiple vanishes
  have hv1 : v.1 = v.1 0 • (!₂[1, σ] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · simp
    · simpa [mul_comm] using hslope
  have key : ∀ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      B !₂[1, σ] !₂[0, 1] ≠ 0 → ∀ u : EuclideanSpace ℝ (Fin 2), u = u 0 • !₂[1, σ] →
        B u !₂[0, 1] + v.2 * 0 = 0 → u 0 = 0 := by
    intro B hB u eu h
    rw [eu, map_smul, FunLike.coe_smul, Pi.smul_apply, mul_zero, add_zero, smul_eq_mul] at h
    simpa using (mul_eq_zero.1 h).resolve_right hB
  have h0 : v.1 0 = 0 :=
    key (g.inner (a j (t₀, 0)).1) hg v.1 hv1
      (hperp _ ((mem_boundaryTangentSpace_iff hb _).2 (by simp)) 0)
  apply hne
  refine Prod.ext ?_ h2
  rw [hv1, h0, zero_smul]
  rfl

/-! ### A sheared metric of the half-plane -/

/-- The shear `(x, y) ↦ (x, y - x)` of the plane. -/
def shearMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeMap (EuclideanSpace.proj 0) (EuclideanSpace.proj 1 - EuclideanSpace.proj 0)

/-- The inner product `⟨v, w⟩ = v₀ w₀ + (v₁ - v₀) (w₁ - w₀)` of the plane: the standard inner
product of the sheared vectors. -/
def shearInner : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  planeInner.bilinearComp shearMap shearMap

/-- The sheared inner product in coordinates. -/
theorem shearInner_apply (v w : EuclideanSpace ℝ (Fin 2)) :
    shearInner v w = v 0 * w 0 + (v 1 - v 0) * (w 1 - w 0) := by
  show planeInner (shearMap v) (shearMap w) = _
  rw [planeInner_apply]
  rfl

/-- The square of the norm of a vector of the plane is the sum of the squares of its
coordinates. -/
theorem norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 := by
  rw [← real_inner_self_eq_norm_sq, ← planeInner_eq_inner, planeInner_apply]

/-- The sheared inner product is symmetric. -/
theorem shearInner_comm (v w : EuclideanSpace ℝ (Fin 2)) : shearInner v w = shearInner w v := by
  rw [shearInner_apply, shearInner_apply]
  ring

/-- The sheared inner product of a nonzero vector of the plane with itself is positive. -/
theorem shearInner_self_pos {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : 0 < shearInner v v := by
  rw [shearInner_apply]
  by_contra h
  have h0 : v 0 = 0 := by
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1 - v 0)]
  have h1 : v 1 = 0 := by
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1 - v 0)]
  apply hv
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The sheared square of the length of a vector of the plane is continuous at the origin. -/
theorem continuousAt_shearInner_self :
    ContinuousAt (fun v : EuclideanSpace ℝ (Fin 2) => shearInner v v) 0 :=
  (shearInner.continuous.clm_apply continuous_id).continuousAt

/-- The vectors of the plane of sheared length less than `1` form a bounded set. -/
theorem isVonNBounded_shearInner :
    Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin 2) | shearInner v v < 1} := by
  refine (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin 2)) 3).subset fun v hv => ?_
  rw [mem_ofPred_eq, shearInner_apply] at hv
  rw [Metric.mem_ball, dist_zero_right]
  have hn := norm_sq_eq v
  nlinarith [norm_nonneg v, mul_self_nonneg (v 0), mul_self_nonneg (v 1 - v 0),
    mul_self_nonneg (v 1 - 2 * v 0)]

/-- The sheared Riemannian metric of the closed half-plane: on each tangent space the inner
product `⟨v, w⟩ = v₀ w₀ + (v₁ - v₀) (w₁ - w₀)`.  For this metric the lines of slope `1` are the
lines perpendicular to the boundary line `x = 0`. -/
def shearMetric :
    Bundle.RiemannianMetric fun x : EuclideanHalfSpace 2 => TangentSpace (𝓡∂ 2) x where
  inner _ := shearInner
  symm _ v w := shearInner_comm v w
  pos _ _ hv := shearInner_self_pos hv
  continuousAt _ := continuousAt_shearInner_self
  isVonNBounded _ := isVonNBounded_shearInner

/-- The sheared metric of the half-plane in coordinates. -/
theorem shearMetric_inner (x : EuclideanHalfSpace 2) (v w : EuclideanSpace ℝ (Fin 2)) :
    shearMetric.inner x v w = v 0 * w 0 + (v 1 - v 0) * (w 1 - w 0) :=
  shearInner_apply v w

/-- The centre line of the arch band with shear `1` meets the boundary of the thickened
half-plane at a right angle for the sheared metric. -/
theorem archBand_perp_shear {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (archBand 1 lam h₀ r (t, 0)).1) (μ : ℝ) :
    shearMetric.inner (archBand 1 lam h₀ r (t, 0)).1
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand 1 lam h₀ r) bandRect (t, 0)
          ((1, 0) : ℝ × ℝ)).1 w +
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (archBand 1 lam h₀ r) bandRect (t, 0)
          ((1, 0) : ℝ × ℝ)).2 * μ = 0 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hx : (archBand 1 lam h₀ r (t, 0)).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rcases ht with rfl | rfl
    · rw [archBand_zero]
      exact isBoundaryPoint_pt_zero _
    · rw [archBand_one]
      exact isBoundaryPoint_pt_zero _
  have hw0 : w 0 = 0 := (mem_boundaryTangentSpace_iff hx w).1 hw
  rw [archBand_velocity ht', shearMetric_inner]
  have hs : Real.sin (Real.pi * t) = 0 := by
    rcases ht with rfl | rfl <;> simp
  simp [hw0, hs]

/-- **No right angle for the sheared metric in the arch band without shear.**  Let the rectangle
`a j` of a band system in the thickened half-plane have its centre line in the arch band without
shear and slant, and let the centre line be on the boundary at the time `t₀`.  Then the centre
line does not meet the boundary at a right angle there, for the sheared metric. -/
theorem false_of_perp_shear_of_subset_archBand {n m : ℕ}
    {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ} {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) (j : Fin m) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hsub : ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) ∈ archBand 0 0 h₀ r '' bandRect)
    (hb : (a j (t₀, 0)).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hperp : ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (a j (t₀, 0)).1, ∀ μ : ℝ,
      shearMetric.inner (a j (t₀, 0)).1
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
            ((1, 0) : ℝ × ℝ)).1 w +
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
            ((1, 0) : ℝ × ℝ)).2 * μ = 0) : False := by
  have hp : ((t₀, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht₀, by simp⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect (t₀, 0)
        ((1, 0) : ℝ × ℝ) = v := ⟨_, rfl⟩
  have hne : v ≠ 0 := hv ▸ mfderivWithin_core_ne_zero hsys j ht₀
  have hslope : v.1 1 = 0 * v.1 0 :=
    velocity_of_subset_archBand ht₀ ((hsys.2.1 j).mdifferentiableOn (by simp) (t₀, 0) hp) hsub
      ((HalfPlaneArc.mem_boundary_iff _).1 hb) hv
  rw [hv] at hperp
  have h2 : v.2 = 0 := by
    have h := hperp 0 (Submodule.zero_mem _) 1
    simpa using h
  have h1 : v.1 1 = 0 := by
    rw [hslope, zero_mul]
  have h0 : v.1 0 = 0 := by
    have h : shearMetric.inner (a j (t₀, 0)).1 v.1 (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) +
        v.2 * 0 = 0 := hperp _ ((mem_boundaryTangentSpace_iff hb _).2 (by simp)) 0
    rw [shearMetric_inner, h1] at h
    simpa using h
  apply hne
  refine Prod.ext ?_ h2
  ext i
  fin_cases i
  · exact h0
  · exact h1

end Skein.Arch
