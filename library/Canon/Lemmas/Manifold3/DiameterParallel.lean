/-
The diameter annulus of the solid torus is parallel into the boundary torus.
-/
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.DiameterAnnulus

/-!
# The diameter annulus is boundary-parallel

The annulus `Manifold3.BoundaryArcs.diameterAnnulus = {(z, w) | re z = 0}` of the solid torus
`D² × S¹` is parallel into the boundary torus. The product region is swept by the map
`diameterParallel`, which pushes the point `(i y, w)` of the annulus at time `t` to
`(t √(1 - y² / 2) + i y √(1 - t² / 2), w)`: on the disc factor this is the elliptical map of the
square `[0, 1] × [-1, 1]` onto the right half of the disc, which carries the three sides `t = 1`
and `y = ± 1` of the square into the unit circle.

* `isBoundaryParallel_diameterAnnulus`: the annulus is boundary-parallel.
-/

open Topology Set Metric

namespace Manifold3

namespace BoundaryArcs

/-- The product region between the annulus `{re z = 0}` and the right half of the boundary torus
of the solid torus: the point `(i y, w)` of the annulus is pushed at time `t` to
`(t √(1 - y² / 2) + i y √(1 - t² / 2), w)`. -/
noncomputable def diameterParallel (q : diameterAnnulus × unitInterval) :
    closedBall (0 : ℂ) 1 × Circle :=
  (discProj ((((q.2 : ℝ) *
      Real.sqrt (1 - ((q.1 : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 / 2) : ℝ) : ℂ) +
    (((q.1 : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im * Real.sqrt (1 - (q.2 : ℝ) ^ 2 / 2) : ℝ) *
      Complex.I), (q.1 : closedBall (0 : ℂ) 1 × Circle).2)

theorem continuous_diameterParallel : Continuous diameterParallel := by
  unfold diameterParallel
  refine (continuous_discProj.comp ?_).prodMk (by fun_prop)
  fun_prop

theorem sqrt_parallel_pos {a : ℝ} (ha : a ^ 2 ≤ 1) : 0 < Real.sqrt (1 - a ^ 2 / 2) := by
  apply Real.sqrt_pos.2
  linarith

theorem sq_sqrt_parallel {a : ℝ} (ha : a ^ 2 ≤ 1) :
    Real.sqrt (1 - a ^ 2 / 2) ^ 2 = 1 - a ^ 2 / 2 :=
  Real.sq_sqrt (Real.sqrt_pos.1 (sqrt_parallel_pos ha)).le

theorem unitInterval_sq_le_one (t : unitInterval) : (t : ℝ) ^ 2 ≤ 1 := by
  nlinarith [t.2.1, t.2.2]

theorem norm_eq_one_of_sq_add_sq_eq {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have h2 : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- The first coordinate of the product region, as a complex number. -/
theorem diameterParallel_fst (x : diameterAnnulus) (t : unitInterval) :
    ((diameterParallel (x, t)).1 : ℂ) =
      (((t : ℝ) *
        Real.sqrt (1 - ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 / 2) : ℝ) : ℂ) +
      ((((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im * Real.sqrt (1 - (t : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
        Complex.I := by
  refine discProj_of_norm_le (norm_le_one_of_sq_add_sq_le ?_)
  have h1 := im_sq_le_one x
  have h2 := unitInterval_sq_le_one t
  have h3 := sq_sqrt_parallel h1
  have h4 := sq_sqrt_parallel h2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  rw [mul_pow, mul_pow, h3, h4]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

theorem diameterParallel_re (x : diameterAnnulus) (t : unitInterval) :
    ((diameterParallel (x, t)).1 : ℂ).re =
      (t : ℝ) * Real.sqrt (1 - ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 / 2) := by
  rw [diameterParallel_fst]
  simp

theorem diameterParallel_im (x : diameterAnnulus) (t : unitInterval) :
    ((diameterParallel (x, t)).1 : ℂ).im =
      ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im * Real.sqrt (1 - (t : ℝ) ^ 2 / 2) := by
  rw [diameterParallel_fst]
  simp

theorem diameterParallel_snd (x : diameterAnnulus) (t : unitInterval) :
    (diameterParallel (x, t)).2 = (x : closedBall (0 : ℂ) 1 × Circle).2 := rfl

/-- The squared norm of a point of the product region: it is `1` exactly on the three sides
`t = 1` and `y = ± 1`. -/
theorem diameterParallel_sq (x : diameterAnnulus) (t : unitInterval) :
    ((diameterParallel (x, t)).1 : ℂ).re ^ 2 + ((diameterParallel (x, t)).1 : ℂ).im ^ 2 =
      1 - (1 - (t : ℝ) ^ 2) * (1 - ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2) := by
  rw [diameterParallel_re, diameterParallel_im, mul_pow, mul_pow,
    sq_sqrt_parallel (im_sq_le_one x), sq_sqrt_parallel (unitInterval_sq_le_one t)]
  ring

theorem injective_diameterParallel : Function.Injective diameterParallel := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  have hre := congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).re) h
  have him := congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).im) h
  have hsnd := congrArg Prod.snd h
  simp only [diameterParallel_re, diameterParallel_im] at hre him
  rw [diameterParallel_snd, diameterParallel_snd] at hsnd
  set y := ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im with hy
  set y' := ((x' : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im with hy'
  have h1 : y ^ 2 ≤ 1 := im_sq_le_one x
  have h1' : y' ^ 2 ≤ 1 := im_sq_le_one x'
  have h2 := unitInterval_sq_le_one t
  have h2' := unitInterval_sq_le_one t'
  -- the squares of the two coordinates
  have e1 : (t : ℝ) ^ 2 * (1 - y ^ 2 / 2) = (t' : ℝ) ^ 2 * (1 - y' ^ 2 / 2) := by
    have := congrArg (· ^ 2) hre
    simp only [mul_pow] at this
    rwa [sq_sqrt_parallel h1, sq_sqrt_parallel h1'] at this
  have e2 : y ^ 2 * (1 - (t : ℝ) ^ 2 / 2) = y' ^ 2 * (1 - (t' : ℝ) ^ 2 / 2) := by
    have := congrArg (· ^ 2) him
    simp only [mul_pow] at this
    rwa [sq_sqrt_parallel h2, sq_sqrt_parallel h2'] at this
  -- the squares of `t` and of `y` are determined
  have hd : (t' : ℝ) ^ 2 - (t : ℝ) ^ 2 = y' ^ 2 - y ^ 2 := by linarith
  have hprod : ((t' : ℝ) ^ 2 - (t : ℝ) ^ 2) * (2 - (t : ℝ) ^ 2 - y ^ 2 -
      ((t' : ℝ) ^ 2 - (t : ℝ) ^ 2)) = 0 := by
    linear_combination (-1 : ℝ) * e1 - e2 + (1 - (t' : ℝ) ^ 2) * hd
  have hsq : (t : ℝ) ^ 2 = (t' : ℝ) ^ 2 := by
    rcases mul_eq_zero.1 hprod with h0 | h0
    · linarith
    · linarith
  have ht : (t : ℝ) = t' := (sq_eq_sq₀ t.2.1 t'.2.1).1 hsq
  have ht' : t = t' := Subtype.ext ht
  subst ht'
  have hyy : y = y' := mul_right_cancel₀ (sqrt_parallel_pos h2).ne' him
  have hx : x = x' := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Complex.ext ?_ hyy)) hsnd
    have h3 : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
    have h4 : ((x' : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x'.2
    rw [h3, h4]
  rw [hx]

theorem isEmbedding_diameterParallel : IsEmbedding diameterParallel := by
  have hc : CompactSpace diameterAnnulus :=
    isCompact_iff_compactSpace.1 isClosed_diameterAnnulus.isCompact
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_diameterParallel injective_diameterParallel
    continuous_diameterParallel.isClosedMap).isEmbedding

/-- At time `0` the product region is the annulus itself. -/
theorem diameterParallel_zero (x : diameterAnnulus) : diameterParallel (x, 0) = x := by
  have h1 : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
  refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) rfl
  · rw [diameterParallel_re, h1]
    simp
  · rw [diameterParallel_im]
    simp

/-- At time `1` the product region lies on the boundary torus. -/
theorem norm_diameterParallel_one (x : diameterAnnulus) :
    ‖((diameterParallel (x, 1)).1 : ℂ)‖ = 1 := by
  apply norm_eq_one_of_sq_add_sq_eq
  rw [diameterParallel_sq]
  simp

/-- Over the two boundary circles of the annulus the product region stays on the boundary
torus. -/
theorem norm_diameterParallel_of_norm_eq_one (x : diameterAnnulus)
    (hx : ‖((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1) (t : unitInterval) :
    ‖((diameterParallel (x, t)).1 : ℂ)‖ = 1 := by
  have h1 : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
  have h2 : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 = 1 := by
    have h3 : ‖((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, h1] at h3
    nlinarith
  apply norm_eq_one_of_sq_add_sq_eq
  rw [diameterParallel_sq, h2]
  ring

/-- The annulus `{re z = 0}` of the solid torus is parallel into the torus `‖z‖ = 1`. -/
theorem isBoundaryParallelRel_diameterAnnulus :
    IsBoundaryParallelRel {p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1}
      diameterAnnulus :=
  ⟨diameterParallel, isEmbedding_diameterParallel, diameterParallel_zero,
    norm_diameterParallel_one, norm_diameterParallel_of_norm_eq_one⟩

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` is boundary-parallel. -/
theorem isBoundaryParallel_diameterAnnulus : IsBoundaryParallel diameterAnnulus :=
  (isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_solidTorus).2
    isBoundaryParallelRel_diameterAnnulus

end BoundaryArcs

end Manifold3
