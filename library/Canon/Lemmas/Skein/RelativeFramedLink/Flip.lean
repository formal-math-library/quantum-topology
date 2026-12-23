/-
A half-twisted band with vertical ends in the thickened closed half-plane.
-/
import Canon.Lemmas.Skein.RelativeFramedLink.Arch
import Canon.Lemmas.Skein.TangleEndDirection

/-!
# A half-twisted band with vertical ends

The *flipped band* `Skein.Arch.flipBand` is a rectangle of the thickened closed half-plane over
the semicircle from `(0, -1)` to `(0, 1)`.  Across the semicircle it runs in a direction which
turns by half a turn along the way: vertical and upward at the first end, horizontal at the
middle, vertical and downward at the second end.  The point with the parameters `(t, s)` lies
over the point of polar radius `1 + (s / 2) sin (π t)` and polar angle `π t - π / 2`, at the
height `(s / 2) cos (π t)`.

Both ends of the flipped band are vertical segments around the marked points `(0, -1)` and
`(0, 1)` at the height `0`, and its centre line, the semicircle, meets the boundary line at a
right angle.  But the band is framed upwards at one end and downwards at the other, and this
belongs to its set of points: no rectangle inside the flipped band which joins its two ends is
run through upwards at both ends.

## Main definitions and results

* `Skein.Arch.flipBand`: the flipped band.
* `Skein.Arch.isBandSystem_flipBand`: it is an embedded rectangle meeting the boundary in its
  two ends.
* `Skein.Arch.flipBand_perp`: its centre line meets the boundary at a right angle, for the flat
  metric.
* `Skein.Arch.twT_flip`, `Skein.Arch.flipS_flip`: the two parameters of a point of the flipped
  band, as smooth functions of its coordinates.
* `Skein.Arch.false_of_upward_of_subset_flipBand`: no rectangle of a system of bands which lies
  inside the flipped band, with the end points of its centre line at the height `0`, has
  increasing heights along both of its ends.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Arch

open Skein.HalfPlaneBand

/-! ### The flipped band -/

/-- The first coordinate of the flipped band. -/
def flipX (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * p.1) + Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.1) * (p.2 / 2)

/-- The second coordinate of the flipped band. -/
def flipY (p : ℝ × ℝ) : ℝ :=
  -Real.cos (Real.pi * p.1) + -Real.sin (Real.pi * p.1) * Real.cos (Real.pi * p.1) * (p.2 / 2)

/-- The height of the flipped band. -/
def flipZ (p : ℝ × ℝ) : ℝ := Real.cos (Real.pi * p.1) * (p.2 / 2)

/-- The flipped band: the rectangle of the thickened closed half-plane that sends `(t, s)` to
the point over the point of polar radius `1 + (s / 2) sin (π t)` and polar angle `π t - π / 2`,
at the height `(s / 2) cos (π t)`.  It is a band around the semicircle from `(0, -1)` to
`(0, 1)` with a half twist: the direction across the band is vertical and upward at the end
`t = 0` and vertical and downward at the end `t = 1`. -/
def flipBand : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  HalfPlaneBand.band flipX flipY flipZ

/-- The first coordinate of the flipped band is its polar radius `1 + (s / 2) sin (π t)` times
`sin (π t)`. -/
theorem flipX_eq (p : ℝ × ℝ) :
    flipX p = (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) * Real.sin (Real.pi * p.1) := by
  unfold flipX; ring

/-- The second coordinate of the flipped band is the opposite of its polar radius
`1 + (s / 2) sin (π t)` times `cos (π t)`. -/
theorem flipY_eq (p : ℝ × ℝ) :
    flipY p = -((1 + p.2 / 2 * Real.sin (Real.pi * p.1)) * Real.cos (Real.pi * p.1)) := by
  unfold flipY; ring

/-- The polar radius of the projection of the flipped band is positive on the rectangle. -/
theorem flip_radius_pos {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    0 < 1 + p.2 / 2 * Real.sin (Real.pi * p.1) := by
  have h1 := (bandRect_snd hp).1
  have h3 := sin_pi_mul_nonneg (bandRect_fst hp)
  have h4 := Real.sin_le_one (Real.pi * p.1)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p.2 + 1) h3]

/-- The first coordinate of the flipped band is nonnegative on the rectangle. -/
theorem flipX_nonneg {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 ≤ flipX p := by
  rw [flipX_eq]
  exact mul_nonneg (flip_radius_pos hp).le (sin_pi_mul_nonneg (bandRect_fst hp))

/-- On the rectangle the first coordinate of the flipped band vanishes exactly at the two ends
`t = 0` and `t = 1`. -/
theorem flipX_eq_zero_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    flipX p = 0 ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [flipX_eq, mul_eq_zero, sin_pi_mul_eq_zero_iff (bandRect_fst hp)]
  have := (flip_radius_pos hp).ne'
  tauto

/-- The point of the half-plane under a point of the flipped band. -/
theorem flipBand_fst (p : ℝ × ℝ) : (flipBand p).1 = pt (flipX p) (flipY p) := rfl

/-- The height of a point of the flipped band. -/
theorem flipBand_snd (p : ℝ × ℝ) : (flipBand p).2 = Real.cos (Real.pi * p.1) * (p.2 / 2) := rfl

/-- The end `t = 0` of the flipped band: the vertical segment over `(0, -1)`, run through
upwards. -/
theorem flipBand_zero (s : ℝ) : flipBand (0, s) = (pt 0 (-1), s / 2) := by
  simp [flipBand, HalfPlaneBand.band, flipX, flipY, flipZ]

/-- The end `t = 1` of the flipped band: the vertical segment over `(0, 1)`, run through
downwards. -/
theorem flipBand_one (s : ℝ) : flipBand (1, s) = (pt 0 1, -(s / 2)) := by
  simp [flipBand, HalfPlaneBand.band, flipX, flipY, flipZ]

/-! ### Derivatives -/

/-- The derivative of `s / 2` is `1 / 2`. -/
theorem hasDerivAt_half (s : ℝ) : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) s := by
  simpa using (hasDerivAt_id s).div_const 2

/-- The derivative of the first coordinate of the flipped band. -/
def flipX' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.cos (Real.pi * p.1) +
      (Real.pi * Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.1) +
        Real.sin (Real.pi * p.1) * (Real.pi * Real.cos (Real.pi * p.1))) * (p.2 / 2)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.1) * (1 / 2)) •
      ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the second coordinate of the flipped band. -/
def flipY' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.sin (Real.pi * p.1) +
      (-(Real.pi * Real.cos (Real.pi * p.1)) * Real.cos (Real.pi * p.1) +
        -Real.sin (Real.pi * p.1) * -(Real.pi * Real.sin (Real.pi * p.1))) * (p.2 / 2)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-Real.sin (Real.pi * p.1) * Real.cos (Real.pi * p.1) * (1 / 2)) •
      ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the height of the flipped band. -/
def flipZ' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-(Real.pi * Real.sin (Real.pi * p.1)) * (p.2 / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Real.cos (Real.pi * p.1) * (1 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The first coordinate of the flipped band has the derivative `flipX'`. -/
theorem hasFDerivAt_flipX (p : ℝ × ℝ) : HasFDerivAt flipX (flipX' p) p :=
  hasFDerivAt_add_mul_fst_snd (hasDerivAt_sin_pi' p.1)
    ((hasDerivAt_sin_pi' p.1).mul (hasDerivAt_sin_pi' p.1)) (hasDerivAt_half p.2)

/-- The second coordinate of the flipped band has the derivative `flipY'`. -/
theorem hasFDerivAt_flipY (p : ℝ × ℝ) : HasFDerivAt flipY (flipY' p) p := by
  have h1 : HasDerivAt (fun t => -Real.cos (Real.pi * t)) (Real.pi * Real.sin (Real.pi * p.1))
      p.1 := by simpa using hasDerivAt_neg_cos_pi 1 p.1
  exact hasFDerivAt_add_mul_fst_snd h1 ((hasDerivAt_sin_pi' p.1).neg.mul (hasDerivAt_cos_pi p.1))
    (hasDerivAt_half p.2)

/-- The height of the flipped band has the derivative `flipZ'`. -/
theorem hasFDerivAt_flipZ (p : ℝ × ℝ) : HasFDerivAt flipZ (flipZ' p) p :=
  hasFDerivAt_mul_fst_snd (hasDerivAt_cos_pi p.1) (hasDerivAt_half p.2)

/-- Only the zero vector is killed by the three derivatives of the flipped band, wherever its
polar radius does not vanish. -/
theorem flip_deriv_injective {p : ℝ × ℝ} (hp : 1 + p.2 / 2 * Real.sin (Real.pi * p.1) ≠ 0)
    (v : ℝ × ℝ) (h1 : flipX' p v = 0) (h2 : flipY' p v = 0) (h3 : flipZ' p v = 0) : v = 0 := by
  simp only [flipX', flipY', flipZ', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2 h3
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have key : Real.pi * v.1 * (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) = 0 := by
    linear_combination Real.cos (Real.pi * p.1) * h1 + Real.sin (Real.pi * p.1) * h2 -
      Real.pi * v.1 * (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) * hsc
  have hv1 : v.1 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h Real.pi_ne_zero
      · exact h
    · exact absurd h hp
  rw [hv1] at h1 h3
  have hv2 : v.2 = 0 := by
    linear_combination 2 * h1 + 2 * Real.cos (Real.pi * p.1) * h3 - v.2 * hsc
  exact Prod.ext hv1 hv2

/-- The first coordinate of the flipped band is smooth. -/
theorem contDiff_flipX {n : WithTop ℕ∞} : ContDiff ℝ n flipX := by
  unfold flipX; fun_prop

/-- The second coordinate of the flipped band is smooth. -/
theorem contDiff_flipY {n : WithTop ℕ∞} : ContDiff ℝ n flipY := by
  unfold flipY; fun_prop

/-- The height of the flipped band is smooth. -/
theorem contDiff_flipZ {n : WithTop ℕ∞} : ContDiff ℝ n flipZ := by
  unfold flipZ; fun_prop

/-! ### The flipped band is an embedded rectangle -/

/-- The flipped band is smooth on the rectangle. -/
theorem contMDiffOn_flipBand :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ flipBand bandRect :=
  contMDiffOn_band contDiff_flipX.contDiffOn contDiff_flipY.contDiffOn contDiff_flipZ.contDiffOn
    fun _ hq => flipX_nonneg hq

/-- The flipped band is injective on the rectangle. -/
theorem flipBand_injOn : InjOn flipBand bandRect := by
  intro p hp q hq h
  obtain ⟨h1, h2, h3⟩ := (band_eq_iff (flipX_nonneg hp) (flipX_nonneg hq)).1 h
  rw [flipX_eq, flipX_eq] at h1
  rw [flipY_eq, flipY_eq, neg_inj] at h2
  obtain ⟨hR, ht⟩ := polar_injective (flip_radius_pos hp) (flip_radius_pos hq)
    (bandRect_fst hp) (bandRect_fst hq) h1 h2
  refine Prod.ext ht ?_
  simp only [flipZ] at h3
  rw [← ht] at hR h3
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  linear_combination 2 * Real.sin (Real.pi * p.1) * hR + 2 * Real.cos (Real.pi * p.1) * h3 -
    (p.2 - q.2) * hsc

/-- A point of the flipped band lies on the boundary exactly at the two ends of the
rectangle. -/
theorem flipBand_mem_boundary_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    flipBand p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔
      p.1 = 0 ∨ p.1 = 1 := by
  rw [flipBand, band_mem_boundary_iff, ← flipX_eq_zero_iff hp]
  exact ⟨fun h => le_antisymm h (flipX_nonneg hp), fun h => h.le⟩

/-- The differential of the flipped band within the rectangle. -/
theorem mfderivWithin_flipBand {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flipBand bandRect p =
      (planeMap (flipX' p) (flipY' p)).prod (flipZ' p) :=
  ((hasMFDerivWithinAt_pt hp (hasFDerivAt_flipX p).hasFDerivWithinAt
    (hasFDerivAt_flipY p).hasFDerivWithinAt fun _ hq => flipX_nonneg hq).prodMk
      (hasFDerivAt_flipZ p).hasFDerivWithinAt.hasMFDerivWithinAt).mfderivWithin
    (uniqueMDiffOn_bandRect p hp)

/-- The flipped band is an embedded rectangle meeting the boundary of the thickened half-plane
exactly in its two ends. -/
theorem isBandSystem_flipBand :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => flipBand) := by
  refine isBandSystem_single contMDiffOn_flipBand (fun p hp => ?_) flipBand_injOn
    (fun p hp => flipBand_mem_boundary_iff hp)
  rw [mfderivWithin_flipBand hp]
  exact injective_planeMap_prod (E' := ℝ × ℝ) fun v h1 h2 h3 =>
    flip_deriv_injective (flip_radius_pos hp).ne' v h1 h2 h3

/-! ### Heights, ends and the centre line -/

/-- The points of the flipped band have heights of absolute value less than `1`. -/
theorem abs_snd_lt_one_of_mem_flipBand {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ flipBand '' bandRect) : |q.2| < 1 := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [flipBand_snd, abs_mul]
  have h1 := Real.abs_cos_le_one (Real.pi * p.1)
  have h2 : |p.2 / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_two]
    have := abs_le.2 (bandRect_snd hp)
    linarith
  nlinarith [abs_nonneg (Real.cos (Real.pi * p.1)), abs_nonneg (p.2 / 2)]

/-- The two ends of the flipped band are vertical segments: all their points lie over one point
of the half-plane. -/
theorem flipBand_end_fst {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (s : ℝ) :
    (flipBand (t, s)).1 = (flipBand (t, 0)).1 := by
  rcases ht with rfl | rfl
  · rw [flipBand_zero, flipBand_zero]
  · rw [flipBand_one, flipBand_one]

/-- The end points of the centre line of the flipped band are the points over `(0, -1)` and
`(0, 1)` at the height `0`. -/
theorem flipBand_ends :
    {q | ∃ _j : Fin 1, ∃ t ∈ ({0, 1} : Set ℝ), flipBand (t, 0) = q} =
      {(pt 0 (-1), 0), (pt 0 1, 0)} := by
  ext q
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, t, rfl | rfl, rfl⟩
    · left
      rw [flipBand_zero]
      simp
    · right
      rw [flipBand_one]
      simp
  · rintro (rfl | rfl)
    · exact ⟨0, 0, Or.inl rfl, by rw [flipBand_zero]; simp⟩
    · exact ⟨0, 1, Or.inr rfl, by rw [flipBand_one]; simp⟩

/-- The velocity of the centre line `t ↦ flipBand (t, 0)` of the flipped band, the semicircle:
its horizontal part is `(π cos (π t), π sin (π t))` and its vertical part is `0`. -/
theorem flipBand_velocity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flipBand bandRect (t, 0)
        ((1, 0) : ℝ × ℝ) =
      ((!₂[Real.pi * Real.cos (Real.pi * t), Real.pi * Real.sin (Real.pi * t)] :
        EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
  have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by simp⟩
  rw [mfderivWithin_flipBand hp]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · show (planeMap (flipX' (t, 0)) (flipY' (t, 0)) ((1 : ℝ), (0 : ℝ))) 0 = _
      rw [planeMap_apply_zero]
      simp [flipX']
    · show (planeMap (flipX' (t, 0)) (flipY' (t, 0)) ((1 : ℝ), (0 : ℝ))) 1 = _
      rw [planeMap_apply_one]
      simp [flipY']
  · show flipZ' (t, 0) ((1 : ℝ), (0 : ℝ)) = 0
    simp [flipZ']

/-- **Perpendicularity.**  The centre line of the flipped band meets the boundary of the
thickened half-plane at a right angle, for the flat metric: at each of its two ends its velocity
`(v, λ)` satisfies `⟨v, w⟩ + λ μ = 0` for every vector `w` tangent to the boundary line and
every real number `μ`. -/
theorem flipBand_perp {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (flipBand (t, 0)).1) (μ : ℝ) :
    flatMetric.inner (flipBand (t, 0)).1
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flipBand bandRect (t, 0)
          ((1, 0) : ℝ × ℝ)).1 w +
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flipBand bandRect (t, 0)
          ((1, 0) : ℝ × ℝ)).2 * μ = 0 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hx : (flipBand (t, 0)).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rcases ht with rfl | rfl
    · rw [flipBand_zero]
      exact isBoundaryPoint_pt_zero _
    · rw [flipBand_one]
      exact isBoundaryPoint_pt_zero _
  have hw0 : w 0 = 0 := (mem_boundaryTangentSpace_iff hx w).1 hw
  rw [flipBand_velocity ht', flatMetric_inner]
  have hs : Real.sin (Real.pi * t) = 0 := by
    rcases ht with rfl | rfl <;> simp
  simp [hw0, hs]

/-! ### Coordinates on the flipped band -/

/-- The parameter across the flipped band of its point `(x, y, z)`. -/
def flipS (x y z : ℝ) : ℝ :=
  2 * (((Real.sqrt (x ^ 2 + y ^ 2) - 1) * x - z * y) / Real.sqrt (x ^ 2 + y ^ 2))

/-- The polar radius of the point of the half-plane under a point of the flipped band. -/
theorem sqrt_flipX_sq_add_flipY_sq {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Real.sqrt (flipX p ^ 2 + flipY p ^ 2) = 1 + p.2 / 2 * Real.sin (Real.pi * p.1) := by
  have hR := flip_radius_pos hp
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have : flipX p ^ 2 + flipY p ^ 2 = (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) ^ 2 := by
    rw [flipX_eq, flipY_eq]
    linear_combination (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) ^ 2 * hsc
  rw [this, Real.sqrt_sq hR.le]

/-- The parameter along the band, recovered from a point of the flipped band. -/
theorem twT_flip {p : ℝ × ℝ} (hp : p ∈ bandRect) : twT (flipX p) (flipY p) = p.1 := by
  have hR := flip_radius_pos hp
  have hsin := sin_pi_mul_nonneg (bandRect_fst hp)
  have hq : flipY p / (Real.sqrt (flipX p ^ 2 + flipY p ^ 2) + flipX p) =
      -Real.cos (Real.pi * p.1) / (1 + Real.sin (Real.pi * p.1)) := by
    rw [sqrt_flipX_sq_add_flipY_sq hp, flipX_eq, flipY_eq]
    have h1 : (1 : ℝ) + Real.sin (Real.pi * p.1) ≠ 0 := by linarith
    have h2 : 1 + p.2 / 2 * Real.sin (Real.pi * p.1) +
        (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) * Real.sin (Real.pi * p.1) ≠ 0 := by
      have e : 1 + p.2 / 2 * Real.sin (Real.pi * p.1) +
          (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) * Real.sin (Real.pi * p.1) =
          (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) * (1 + Real.sin (Real.pi * p.1)) := by ring
      rw [e]
      exact (mul_pos hR (by linarith)).ne'
    rw [div_eq_div_iff h2 h1]
    ring
  rw [twT, hq, arctan_neg_cos_div (bandRect_fst hp)]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The parameter across the band, recovered from a point of the flipped band. -/
theorem flipS_flip {p : ℝ × ℝ} (hp : p ∈ bandRect) : flipS (flipX p) (flipY p) (flipZ p) = p.2 := by
  have hR := flip_radius_pos hp
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have hnum : (1 + p.2 / 2 * Real.sin (Real.pi * p.1) - 1) * flipX p - flipZ p * flipY p =
      p.2 / 2 * (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) := by
    rw [flipX_eq, flipY_eq, flipZ]
    linear_combination p.2 / 2 * (1 + p.2 / 2 * Real.sin (Real.pi * p.1)) * hsc
  rw [flipS, sqrt_flipX_sq_add_flipY_sq hp, hnum, mul_div_assoc, div_self hR.ne', mul_one]
  ring

/-! ### Rectangles inside the flipped band -/

section Reparametrisation

variable {Φ : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}

/-- The three coordinates of a point of the flipped band. -/
theorem coord_of_eq_flipBand {q : EuclideanHalfSpace 2 × ℝ} {r : ℝ × ℝ} (hr : r ∈ bandRect)
    (h : flipBand r = q) : q.1.val 0 = flipX r ∧ q.1.val 1 = flipY r ∧ q.2 = flipZ r := by
  subst h
  rw [flipBand_fst, pt_val_zero, pt_val_one, max_eq_left (flipX_nonneg hr)]
  exact ⟨rfl, rfl, rfl⟩

/-- The parameters of a point of the flipped band are recovered from its coordinates. -/
theorem twT_flipS_of_eq_flipBand {q : EuclideanHalfSpace 2 × ℝ} {r : ℝ × ℝ} (hr : r ∈ bandRect)
    (h : flipBand r = q) :
    (twT (q.1.val 0) (q.1.val 1), flipS (q.1.val 0) (q.1.val 1) q.2) = r := by
  obtain ⟨h0, h1, h2⟩ := coord_of_eq_flipBand hr h
  rw [h0, h1, h2, twT_flip hr, flipS_flip hr]

/-- The projection of a rectangle inside the flipped band avoids the origin. -/
theorem sqrt_coord_pos_of_subset_flipBand
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, flipBand r = Φ p) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    0 < Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2) := by
  obtain ⟨r, hr, h⟩ := hsub p hp
  obtain ⟨h0, h1, -⟩ := coord_of_eq_flipBand hr h
  rw [h0, h1, sqrt_flipX_sq_add_flipY_sq hr]
  exact flip_radius_pos hr

/-- The polar radius of the projection of a smooth rectangle inside the flipped band is
continuously differentiable. -/
theorem contDiffOn_sqrt_coord_of_subset_flipBand
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, flipBand r = Φ p) :
    ContDiffOn ℝ 1 (fun p => Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2)) bandRect := by
  refine (((contDiffOn_fst_val hΦ 0).pow 2).add ((contDiffOn_fst_val hΦ 1).pow 2)).sqrt
    fun p hp h0 => ?_
  have := sqrt_coord_pos_of_subset_flipBand hsub hp
  rw [h0, Real.sqrt_zero] at this
  exact lt_irrefl _ this

/-- The parameter along the flipped band of the points of a smooth rectangle inside it is
continuously differentiable. -/
theorem contDiffOn_twT_comp_of_subset_flipBand
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, flipBand r = Φ p) :
    ContDiffOn ℝ 1 (fun p => twT ((Φ p).1.val 0) ((Φ p).1.val 1)) bandRect := by
  have hx := contDiffOn_fst_val hΦ 0
  have hy := contDiffOn_fst_val hΦ 1
  have hq : ContDiffOn ℝ 1 (fun p => (Φ p).1.val 1 /
      (Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2) + (Φ p).1.val 0)) bandRect :=
    hy.div ((contDiffOn_sqrt_coord_of_subset_flipBand hΦ hsub).add hx) fun p hp =>
      (add_pos_of_pos_of_nonneg (sqrt_coord_pos_of_subset_flipBand hsub hp)
        (Φ p).1.property).ne'
  exact contDiffOn_const.add (contDiffOn_const.mul hq.arctan)

/-- The parameter across the flipped band of the points of a smooth rectangle inside it is
continuously differentiable. -/
theorem contDiffOn_flipS_comp_of_subset_flipBand
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, flipBand r = Φ p) :
    ContDiffOn ℝ 1 (fun p => flipS ((Φ p).1.val 0) ((Φ p).1.val 1) (Φ p).2) bandRect := by
  have hx := contDiffOn_fst_val hΦ 0
  have hy := contDiffOn_fst_val hΦ 1
  have hz := contDiffOn_snd hΦ
  have hs := contDiffOn_sqrt_coord_of_subset_flipBand hΦ hsub
  have hq : ContDiffOn ℝ 1 (fun p =>
      ((Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2) - 1) * (Φ p).1.val 0 -
        (Φ p).2 * (Φ p).1.val 1) /
      Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2)) bandRect :=
    (((hs.sub contDiffOn_const).mul hx).sub (hz.mul hy)).div hs fun p hp =>
      (sqrt_coord_pos_of_subset_flipBand hsub hp).ne'
  exact contDiffOn_const.mul hq

/-- If `w = W ∘ ψ` on the rectangle and the derivative of `ψ` within the rectangle at `p` kills
the vector `v`, then so does the derivative of `w` within the rectangle at `p`. -/
private theorem fderivWithin_comp_eq_zero {W w : ℝ × ℝ → ℝ} {W' : ℝ × ℝ →L[ℝ] ℝ}
    {ψ : ℝ × ℝ → ℝ × ℝ} {ψ' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p v : ℝ × ℝ} (hp : p ∈ bandRect)
    (hψ : HasFDerivWithinAt ψ ψ' bandRect p) (hW : HasFDerivAt W W' (ψ p))
    (hw : ∀ q ∈ bandRect, w q = W (ψ q)) (hv : ψ' v = 0) :
    fderivWithin ℝ w bandRect p v = 0 := by
  have h := (hW.comp_hasFDerivWithinAt p hψ).congr hw (hw p hp)
  rw [h.fderivWithin (uniqueDiffOn_bandRect p hp), ContinuousLinearMap.comp_apply, hv, map_zero]

/-- A smooth rectangle with injective differential which lies inside the flipped band is a
reparametrisation of a part of it with nonvanishing Jacobian determinant. -/
theorem rectJac_twT_flipS_ne_zero
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, flipBand r = Φ p) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ bandRect p)) :
    rectJac (fun p => twT ((Φ p).1.val 0) ((Φ p).1.val 1))
      (fun p => flipS ((Φ p).1.val 0) ((Φ p).1.val 1) (Φ p).2) p ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hv0, hv1⟩ := exists_ne_zero_of_det_eq_zero hdet
  apply hv
  have hU := ((contDiffOn_twT_comp_of_subset_flipBand hΦ hsub).differentiableOn one_ne_zero p
    hp).hasFDerivWithinAt
  have hV := ((contDiffOn_flipS_comp_of_subset_flipBand hΦ hsub).differentiableOn one_ne_zero p
    hp).hasFDerivWithinAt
  have hψ := hU.prodMk hV
  have hψv : ((fderivWithin ℝ (fun p => twT ((Φ p).1.val 0) ((Φ p).1.val 1)) bandRect p).prod
      (fderivWithin ℝ (fun p => flipS ((Φ p).1.val 0) ((Φ p).1.val 1) (Φ p).2) bandRect p)) v =
      0 := Prod.ext hv0 hv1
  have hcoord : ∀ q ∈ bandRect,
      (Φ q).1.val 0 = flipX (twT ((Φ q).1.val 0) ((Φ q).1.val 1),
        flipS ((Φ q).1.val 0) ((Φ q).1.val 1) (Φ q).2) ∧
      (Φ q).1.val 1 = flipY (twT ((Φ q).1.val 0) ((Φ q).1.val 1),
        flipS ((Φ q).1.val 0) ((Φ q).1.val 1) (Φ q).2) ∧
      (Φ q).2 = flipZ (twT ((Φ q).1.val 0) ((Φ q).1.val 1),
        flipS ((Φ q).1.val 0) ((Φ q).1.val 1) (Φ q).2) := by
    intro q hq
    obtain ⟨r, hr, h⟩ := hsub q hq
    rw [twT_flipS_of_eq_flipBand hr h]
    exact coord_of_eq_flipBand hr h
  exact eq_zero_of_fderivWithin_coord_eq_zero hΦ hp hinj
    (fderivWithin_comp_eq_zero hp hψ (hasFDerivAt_flipX _) (fun q hq => (hcoord q hq).1) hψv)
    (fderivWithin_comp_eq_zero hp hψ (hasFDerivAt_flipY _) (fun q hq => (hcoord q hq).2.1) hψv)
    (fderivWithin_comp_eq_zero hp hψ (hasFDerivAt_flipZ _) (fun q hq => (hcoord q hq).2.2) hψv)

end Reparametrisation

/-! ### No rectangle inside the flipped band is framed upwards at both ends -/

/-- A continuous function on an interval which never takes the value `c` lies above `c` at one
end of the interval exactly when it does at the other. -/
private theorem lt_iff_lt_of_ne {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (h : ∀ t ∈ Icc a b, g t ≠ c) : c < g a ↔ c < g b := by
  constructor
  · intro h1
    by_contra h2
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc' hab hg ⟨not_lt.1 h2, h1.le⟩
    exact h t ht htc
  · intro h1
    by_contra h2
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hab hg ⟨not_lt.1 h2, h1.le⟩
    exact h t ht htc

/-- The number `1 / 2` lies in the interval `[-1, 1]`. -/
private theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- A continuous function on `[-1, 1]` whose values are `0` or `1` is constant: everywhere it
takes its value at `1 / 2`. -/
private theorem eq_half_of_zero_or_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (h01 : ∀ s ∈ Icc (-1 : ℝ) 1, f s = 0 ∨ f s = 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    f s = f (1 / 2) := by
  have hne : ∀ u ∈ Icc (-1 : ℝ) 1, f u ≠ 1 / 2 := fun u hu h => by
    rcases h01 u hu with h' | h' <;> rw [h'] at h <;> norm_num at h
  have key : (1 / 2 < f s ↔ 1 / 2 < f (1 / 2)) := by
    rcases le_total s (1 / 2) with hle | hle
    · exact lt_iff_lt_of_ne hle (hf.mono (Icc_subset_Icc hs.1 (by norm_num)))
        fun u hu => hne u ⟨hs.1.trans hu.1, hu.2.trans (by norm_num)⟩
    · exact (lt_iff_lt_of_ne hle (hf.mono (Icc_subset_Icc (by norm_num) hs.2))
        fun u hu => hne u ⟨le_trans (by norm_num) hu.1, hu.2.trans hs.2⟩).symm
  rcases h01 s hs with h | h <;> rcases h01 (1 / 2) half_mem_Icc with h' | h' <;>
    rw [h, h'] at key ⊢ <;> norm_num at key

/-- **The half twist belongs to the set.**  Let a rectangle of a system of bands in the
thickened half-plane lie inside the flipped band, the two end points of its centre line being at
the height `0`.  Then the height cannot increase with the variable across the rectangle at both
of its ends.  Indeed the rectangle is a reparametrisation of the flipped band, whose Jacobian
determinant has a constant sign, so it runs along its two ends in the same direction in the
parameter of the flipped band; and the height of the flipped band increases with that parameter
at one end and decreases at the other. -/
theorem false_of_upward_of_subset_flipBand {n m : ℕ}
    {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) (j : Fin m)
    (hsub : ∀ p ∈ bandRect, a j p ∈ flipBand '' bandRect)
    (hzero : ∀ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).2 = 0)
    (hup : ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (a j (t, s)).2) (Icc (-1 : ℝ) 1)) :
    False := by
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect := hsys.2.1 j
  have hΦd := hsys.2.2.1 j
  have hΦi := hsys.2.2.2.1 j j
  have hΦb := hsys.2.2.2.2.1 j
  have hsub' : ∀ p ∈ bandRect, ∃ r ∈ bandRect, flipBand r = a j p := fun p hp => hsub p hp
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp0 := mk_half_mem_bandRect h01
  have hp1 := mk_half_mem_bandRect h11
  -- the parameters on the flipped band of the points of the rectangle
  obtain ⟨U, hU⟩ : ∃ U : ℝ × ℝ → ℝ, U = fun p => twT ((a j p).1.val 0) ((a j p).1.val 1) :=
    ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ × ℝ → ℝ,
      V = fun p => flipS ((a j p).1.val 0) ((a j p).1.val 1) (a j p).2 := ⟨_, rfl⟩
  have hUc : ContDiffOn ℝ 1 U bandRect := hU ▸ contDiffOn_twT_comp_of_subset_flipBand hΦ hsub'
  have hVc : ContDiffOn ℝ 1 V bandRect := hV ▸ contDiffOn_flipS_comp_of_subset_flipBand hΦ hsub'
  have hψ : ∀ p ∈ bandRect, (U p, V p) ∈ bandRect ∧ flipBand (U p, V p) = a j p := by
    intro p hp
    obtain ⟨r, hr, h⟩ := hsub' p hp
    have e : (U p, V p) = r := by
      rw [hU, hV]
      exact twT_flipS_of_eq_flipBand hr h
    rw [e]
    exact ⟨hr, h⟩
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1, rectJac U V (t, 1 / 2) ≠ 0 := by
    intro t ht
    rw [hU, hV]
    exact rectJac_twT_flipS_ne_zero hΦ hsub' (mk_half_mem_bandRect ht)
      (hΦd _ (mk_half_mem_bandRect ht))
  have hUend : ∀ p ∈ bandRect, (U p = 0 ∨ U p = 1 ↔ p.1 = 0 ∨ p.1 = 1) := by
    intro p hp
    obtain ⟨hmem, heq⟩ := hψ p hp
    rw [← hΦb p hp, ← heq]
    exact (flipBand_mem_boundary_iff hmem).symm
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => U (t, s)) (Icc (-1 : ℝ) 1) :=
    fun t ht => hUc.continuousOn.comp (by fun_prop) fun s hs => ⟨ht, hs⟩
  have hconst0 : ∀ s ∈ Icc (-1 : ℝ) 1, U (0, s) = U (0, 1 / 2) := fun s hs =>
    eq_half_of_zero_or_one (hline 0 h01)
      (fun u hu => (hUend (0, u) ⟨h01, hu⟩).2 (Or.inl rfl)) hs
  have hconst1 : ∀ s ∈ Icc (-1 : ℝ) 1, U (1, s) = U (1, 1 / 2) := fun s hs =>
    eq_half_of_zero_or_one (hline 1 h11)
      (fun u hu => (hUend (1, u) ⟨h11, hu⟩).2 (Or.inr rfl)) hs
  have hτ0 := (hUend (0, 1 / 2) hp0).2 (Or.inl rfl)
  have hτ1 := (hUend (1, 1 / 2) hp1).2 (Or.inr rfl)
  have hz0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the heights along the two ends, in terms of the parameters
  have hheight : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (-1 : ℝ) 1, U (t, s) = U (t, 1 / 2)) →
      ∀ s ∈ Icc (-1 : ℝ) 1,
        (a j (t, s)).2 = Real.cos (Real.pi * U (t, 1 / 2)) / 2 * V (t, s) := by
    intro t ht hconst s hs
    have hts : (t, s) ∈ bandRect := ⟨ht, hs⟩
    rw [← (hψ _ hts).2, flipBand_snd, hconst s hs]
    ring
  have hcos : ∀ τ : ℝ, τ = 0 ∨ τ = 1 → Real.cos (Real.pi * τ) ≠ 0 := by
    rintro τ (rfl | rfl) <;> simp
  -- the two ends of the rectangle lie on different ends of the flipped band
  have hne : U (0, 1 / 2) ≠ U (1, 1 / 2) := by
    intro heq
    have hq0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨h01, hz0⟩
    have hq1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨h11, hz0⟩
    have e0 := hheight 0 h01 hconst0 0 hz0
    have e1 := hheight 1 h11 hconst1 0 hz0
    rw [hzero 0 (by simp)] at e0
    rw [hzero 1 (by simp)] at e1
    have hV0 : V (0, 0) = 0 := by
      rcases mul_eq_zero.1 e0.symm with h | h
      · exact absurd (by linarith : Real.cos (Real.pi * U (0, 1 / 2)) = 0) (hcos _ hτ0)
      · exact h
    have hV1 : V (1, 0) = 0 := by
      rcases mul_eq_zero.1 e1.symm with h | h
      · exact absurd (by linarith : Real.cos (Real.pi * U (1, 1 / 2)) = 0) (hcos _ hτ1)
      · exact h
    have e : a j (0, 0) = a j (1, 0) := by
      rw [← (hψ _ hq0).2, ← (hψ _ hq1).2, hconst0 0 hz0, hconst1 0 hz0, hV0, hV1, heq]
    have := congrArg Prod.fst (hΦi _ hq0 _ hq1 e).2
    norm_num at this
  have hτ : (U (0, 1 / 2) = 0 ∧ U (1, 1 / 2) = 1) ∨ (U (0, 1 / 2) = 1 ∧ U (1, 1 / 2) = 0) := by
    rcases hτ0 with h | h <;> rcases hτ1 with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) hne
  have hVV := snd_mul_snd_pos_of_rectJac_ne_zero hUc hVc hJ (fun p hp => (hψ p hp).1.1) hconst0
    hconst1 hτ
  -- the derivative of the height across the rectangle at the middle points of the two ends
  have hHc := contDiffOn_snd hΦ
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (-1 : ℝ) 1, U (t, s) = U (t, 1 / 2)) →
      fderivWithin ℝ (fun q => (a j q).2) bandRect (t, 1 / 2) (0, 1) =
        Real.cos (Real.pi * U (t, 1 / 2)) / 2 * fderivWithin ℝ V bandRect (t, 1 / 2) (0, 1) := by
    intro t ht hconst
    have hVd := hasDerivWithinAt_snd ht
      (hVc.differentiableOn one_ne_zero _ (mk_half_mem_bandRect ht))
    refine fderivWithin_apply_snd ht
      (hHc.differentiableOn one_ne_zero _ (mk_half_mem_bandRect ht)) ?_
    exact (hVd.const_mul (Real.cos (Real.pi * U (t, 1 / 2)) / 2)).congr
      (hheight t ht hconst) (hheight t ht hconst _ half_mem_Icc)
  have ha := fderivWithin_apply_snd_nonneg h01
    (hHc.differentiableOn one_ne_zero _ hp0) (hup 0 (by simp)).monotoneOn
  have hb := fderivWithin_apply_snd_nonneg h11
    (hHc.differentiableOn one_ne_zero _ hp1) (hup 1 (by simp)).monotoneOn
  rw [hder 0 h01 hconst0] at ha
  rw [hder 1 h11 hconst1] at hb
  rcases hτ with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0] at ha
    rw [e1] at hb
    simp only [mul_zero, Real.cos_zero, mul_one, Real.cos_pi] at ha hb
    nlinarith
  · rw [e0] at ha
    rw [e1] at hb
    simp only [mul_zero, Real.cos_zero, mul_one, Real.cos_pi] at ha hb
    nlinarith

end Skein.Arch
