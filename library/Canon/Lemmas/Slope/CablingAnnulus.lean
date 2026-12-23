/-
The Clifford torus in the exterior of a torus knot: the boundary slope of the cabling annulus.
-/
import Canon.Knot.TorusKnot
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Slope.BoundarySlope

/-!
# The boundary slope of the cabling annulus of a torus knot

The torus knot `T(p, q)` lies on the Clifford torus of the 3-sphere.  The part of the Clifford
torus outside a tube of the knot is an annulus, the cabling annulus of the knot, and its two
boundary circles are parallel copies of the knot pushed off along the torus.

In the coordinates of the tube `Knot.TorusKnotTube.tube p q h k`, twisted `k` times with respect
to the Clifford torus, the Clifford torus meets the boundary torus in the two lines
`t ↦ (t, e^{-ikt})` and `t ↦ (t, -e^{-ikt})`, two curves of slope `-k` there.  The zero-framed
tube is the one with `k = -(p q)`: the boundary slope of the cabling annulus of `T(p, q)` is
`p q`.

## Main results

* `Knot.TorusKnotTube.hasSlopeCurves_cliffordTorus`: the Clifford torus meets the boundary torus
  of the `k` times twisted tube in curves of slope `-k`.
* `Knot.TorusKnotTube.hasSlopeCurves_cablingAnnulus`: the boundary curves of the cabling annulus
  have slope `p q` with respect to the zero-framed tube.
* `Knot.TorusKnotTube.hasBoundarySlope_cablingAnnulus_iff`: the cabling annulus has boundary
  slope `a/b` exactly when it is properly embedded and `a/b` is `p q / 1`.
* `Knot.TorusKnotTube.isSlopeSurface_cablingAnnulus_iff`: the cabling annulus is an essential
  surface of boundary slope `a/b` exactly when it is essential and `a/b` is `p q / 1`.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot.TorusKnotTube

/-- A point of the tube of a torus knot lies on the Clifford torus exactly when its displacement
across the torus vanishes. -/
theorem apply_mem_cliffordTorus_iff (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) (x : ℝ × ℂ) :
    tube p q h k 0 x ∈ cliffordTorus ↔ (bend p q k x).im = 0 := by
  have hmem := angle_mem_Ioo p q k x
  have key : tube p q h k 0 x ∈ cliffordTorus ↔
      Real.cos (Real.pi / 4 - (bend p q k x).im) ^ 2 =
        Real.sin (Real.pi / 4 - (bend p q k x).im) ^ 2 := by
    show tubeFun p q k x 0 ^ 2 + tubeFun p q k x 1 ^ 2 =
      tubeFun p q k x 2 ^ 2 + tubeFun p q k x 3 ^ 2 ↔ _
    unfold tubeFun torusPoint
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e1 : ∀ r θ : ℝ, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := fun r θ => by
      have := Real.cos_sq_add_sin_sq θ
      nlinarith
    rw [e1, e1]
  rw [key]
  constructor
  · intro h2
    have h3 : Real.cos (Real.pi / 4 - (bend p q k x).im) =
        Real.sin (Real.pi / 4 - (bend p q k x).im) := by
      have hc := cos_angle_pos p q k x
      have hs := sin_angle_pos p q k x
      nlinarith
    rw [← Real.cos_pi_div_two_sub] at h3
    have h4 := Real.injOn_cos ⟨hmem.1.le, by linarith [hmem.2, Real.pi_pos]⟩
      ⟨by linarith [hmem.2], by linarith [hmem.1, Real.pi_pos]⟩ h3
    linarith
  · intro h2
    rw [h2, sub_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- The displacement across the Clifford torus at the point of the boundary torus with angles
`(t, θ)`: a positive multiple of `sin (k t + θ)`. -/
theorem im_bend_exp (p q k : ℤ) (t θ : ℝ) :
    (bend p q k (t, Complex.exp (θ * Complex.I))).im =
      eps p q / SphereTube.rho (t, Complex.exp (θ * Complex.I)) * Real.sin (k * t + θ) := by
  have h1 : SphereTube.twist k (t, Complex.exp (θ * Complex.I)) =
      Complex.exp (((k * t + θ : ℝ) : ℂ) * Complex.I) := by
    unfold SphereTube.twist
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold bend
  rw [h1, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- A point of the boundary torus with angles `(t, θ)` lies on the Clifford torus exactly when
`k t + θ` is an integer multiple of `π`. -/
theorem torus_apply_mem_cliffordTorus_iff (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) (t θ : ℝ) :
    tube p q h k 0 (t, Complex.exp (θ * Complex.I)) ∈ cliffordTorus ↔
      ∃ m : ℤ, (m : ℝ) * Real.pi = k * t + θ := by
  rw [apply_mem_cliffordTorus_iff, im_bend_exp, ← Real.sin_eq_zero_iff]
  constructor
  · intro h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (div_pos (eps_pos p q) (SphereTube.rho_pos _)).ne'
    · exact h0
  · intro h0
    rw [h0, mul_zero]

/-- The Clifford torus meets the boundary torus of the `k` times twisted tube of a torus knot in
the two lines `t ↦ (t, e^{-ikt})` and `t ↦ (t, -e^{-ikt})` of the tube. -/
theorem cliffordTorus_inter_boundaryTorus (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    cliffordTorus ∩ (tube p q h k).boundaryTorus 0 =
      (range fun t : ℝ => tube p q h k 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-k : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I))) ∪
      range fun t : ℝ => tube p q h k 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-k : ℤ) : ℝ) * t + Real.pi : ℝ) * Complex.I)) := by
  ext y
  constructor
  · rintro ⟨hy, hb⟩
    obtain ⟨s, θ, rfl⟩ := (tube p q h k).exists_torus_apply_eq 0 hb
    rw [torus_apply_mem_cliffordTorus_iff] at hy
    obtain ⟨m, hm⟩ := hy
    rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
    · left
      refine ⟨s, ?_⟩
      show tube p q h k 0 (_, _) = tube p q h k 0 (_, _)
      rw [(tube p q h k).torus_apply_eq_iff 0]
      refine ⟨⟨0, ?_⟩, ⟨-j, ?_⟩⟩
      · push_cast; ring
      · push_cast at hm ⊢; linarith
    · right
      refine ⟨s, ?_⟩
      show tube p q h k 0 (_, _) = tube p q h k 0 (_, _)
      rw [(tube p q h k).torus_apply_eq_iff 0]
      refine ⟨⟨0, ?_⟩, ⟨-j, ?_⟩⟩
      · push_cast; ring
      · push_cast at hm ⊢; linarith
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨?_, (tube p q h k).torus_apply_mem_boundaryTorus 0 _ _⟩
      rw [torus_apply_mem_cliffordTorus_iff]
      exact ⟨0, by push_cast; ring⟩
    · refine ⟨?_, (tube p q h k).torus_apply_mem_boundaryTorus 0 _ _⟩
      rw [torus_apply_mem_cliffordTorus_iff]
      exact ⟨1, by push_cast; ring⟩

/-- The two lines `t ↦ (t, e^{-ikt})` and `t ↦ (t, -e^{-ikt})` of the `k` times twisted tube of a
torus knot are disjoint. -/
theorem disjoint_cliffordTorus_lines (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    Disjoint
      (range fun t : ℝ => tube p q h k 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-k : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)))
      (range fun t : ℝ => tube p q h k 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-k : ℤ) : ℝ) * t + Real.pi : ℝ) * Complex.I))) := by
  rw [Set.disjoint_left]
  rintro y ⟨s, rfl⟩ ⟨t, ht⟩
  have ht' : tube p q h k 0 (((1 : ℤ) : ℝ) * t + 0,
      Complex.exp ((((-k : ℤ) : ℝ) * t + Real.pi : ℝ) * Complex.I)) =
      tube p q h k 0 (((1 : ℤ) : ℝ) * s + 0,
        Complex.exp ((((-k : ℤ) : ℝ) * s + 0 : ℝ) * Complex.I)) := ht
  rw [(tube p q h k).torus_apply_eq_iff 0] at ht'
  obtain ⟨⟨j, hj⟩, m, hm⟩ := ht'
  have hpi := Real.pi_pos
  have h1 : (1 : ℝ) - k * j * 2 = m * 2 := by
    have hts : t - s = j * (2 * Real.pi) := by
      push_cast at hj
      linarith
    have h2 : Real.pi * (1 - k * j * 2) = Real.pi * (m * 2) := by
      push_cast at hm
      have h3 : (k : ℝ) * (t - s) = k * (j * (2 * Real.pi)) := by rw [hts]
      linarith
    exact mul_left_cancel₀ hpi.ne' h2
  have h3 : (1 : ℤ) - k * j * 2 = m * 2 := by exact_mod_cast h1
  omega

/-- The Clifford torus meets the boundary torus of the `k` times twisted tube of a torus knot in
two parallel copies of the knot, each winding `-k` times around the meridian: two curves of slope
`-k` in the coordinates of that tube. -/
theorem hasSlopeCurves_cliffordTorus (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    (tube p q h k).HasSlopeCurves cliffordTorus (-k) 1 := by
  have h1 := (tube p q h k).isSlopeCurve_line 0 (p := -k) (q := 1) isCoprime_one_right 0 0
  have h2 := (tube p q h k).isSlopeCurve_line 0 (p := -k) (q := 1) isCoprime_one_right 0
    Real.pi
  exact Tube.hasSlopeCurves_of_inter_eq_union (cliffordTorus_inter_boundaryTorus p q h k) h1 h2
    h1.isClosed h2.isClosed (disjoint_cliffordTorus_lines p q h k)

/-- The curves in which the Clifford torus meets the boundary torus of the `k` times twisted
tube of a torus knot have no slope other than `-k` in the coordinates of that tube. -/
theorem hasSlopeCurves_cliffordTorus_iff (p q : ℤ) (h : Int.gcd p q = 1) (k a b : ℤ) :
    (tube p q h k).HasSlopeCurves cliffordTorus a b ↔
      (a = -k ∧ b = 1) ∨ (a = k ∧ b = -1) := by
  constructor
  · intro hab
    rcases (hasSlopeCurves_cliffordTorus p q h k).eq_or_eq_neg hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨neg_neg k, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hasSlopeCurves_cliffordTorus p q h k
    · simpa using (hasSlopeCurves_cliffordTorus p q h a).neg

/-- The cabling annulus of the torus knot `T(p, q)`, the part of the Clifford torus in the
exterior of the zero-framed tube, meets the boundary torus in curves of slope `p q`. -/
theorem hasSlopeCurves_cablingAnnulus (p q : ℤ) (h : Int.gcd p q = 1) :
    (tube p q h (-(p * q))).HasSlopeCurves
      (Subtype.val '' (Subtype.val ⁻¹' cliffordTorus :
        Set ↥(tube p q h (-(p * q))).exterior)) (p * q) 1 := by
  rw [← Tube.hasSlopeCurves_inter_iff, Subtype.image_preimage_coe, inter_comm _ cliffordTorus,
    inter_assoc,
    inter_eq_right.2 ((tube p q h (-(p * q))).boundaryTorus_subset_exterior 0),
    Tube.hasSlopeCurves_inter_iff]
  simpa using hasSlopeCurves_cliffordTorus p q h (-(p * q))

/-- The boundary curves of the cabling annulus of the torus knot `T(p, q)` have no slope other
than `p q`. -/
theorem hasSlopeCurves_cablingAnnulus_iff (p q : ℤ) (h : Int.gcd p q = 1) (a b : ℤ) :
    (tube p q h (-(p * q))).HasSlopeCurves
        (Subtype.val '' (Subtype.val ⁻¹' cliffordTorus :
          Set ↥(tube p q h (-(p * q))).exterior)) a b ↔
      (a = p * q ∧ b = 1) ∨ (a = -(p * q) ∧ b = -1) := by
  constructor
  · intro hab
    rcases (hasSlopeCurves_cablingAnnulus p q h).eq_or_eq_neg hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hasSlopeCurves_cablingAnnulus p q h
    · exact (hasSlopeCurves_cablingAnnulus p q h).neg

/-- The cabling annulus of the torus knot `T(p, q)` has boundary slope `a/b` in the exterior of
the zero-framed tube exactly when it is a properly embedded surface and `a/b` is the fraction
`p q / 1`, written with either sign. -/
theorem hasBoundarySlope_cablingAnnulus_iff (p q : ℤ) (h : Int.gcd p q = 1) (a b : ℤ) :
    (tube p q h (-(p * q))).HasBoundarySlope (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) a b ↔
      TopManifold.IsProperSubmanifold 3 2
          (Subtype.val ⁻¹' cliffordTorus : Set ↥(tube p q h (-(p * q))).exterior) ∧
        ((a = p * q ∧ b = 1) ∨ (a = -(p * q) ∧ b = -1)) := by
  rw [← hasSlopeCurves_cablingAnnulus_iff p q h a b]
  exact ⟨fun hS => ⟨hS.isProperSubmanifold, hS.hasSlopeCurves⟩, fun hS =>
    ⟨isZeroFramed_tube p q h, preservesOrientation_tube p q h _, hS.1, hS.2⟩⟩

/-- The cabling annulus of the torus knot `T(p, q)` is an essential surface of boundary slope
`a/b`, with respect to the zero-framed tube, exactly when it is an essential surface and `a/b` is
the fraction `p q / 1`, written with either sign. -/
theorem isSlopeSurface_cablingAnnulus_iff (p q : ℤ) (h : Int.gcd p q = 1) (a b : ℤ) :
    (tube p q h (-(p * q))).IsSlopeSurface (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) a b ↔
      Manifold3.IsEssentialSurface
          (Subtype.val ⁻¹' cliffordTorus : Set ↥(tube p q h (-(p * q))).exterior) ∧
        ((a = p * q ∧ b = 1) ∨ (a = -(p * q) ∧ b = -1)) := by
  rw [← hasSlopeCurves_cablingAnnulus_iff p q h a b]
  exact ⟨fun hS => ⟨hS.isEssentialSurface, hS.hasSlopeCurves⟩, fun hS =>
    Tube.isSlopeSurface_iff.2
      ⟨isZeroFramed_tube p q h, preservesOrientation_tube p q h _, hS.1, hS.2⟩⟩

/-- If the cabling annulus of the torus knot `T(p, q)` is an essential surface of the exterior of
the zero-framed tube, then `p q` is a boundary slope of `T(p, q)`. -/
theorem isBoundarySlope_torusKnot_of_isEssentialSurface (p q : ℤ) (h : Int.gcd p q = 1)
    (hS : Manifold3.IsEssentialSurface
      (Subtype.val ⁻¹' cliffordTorus : Set ↥(tube p q h (-(p * q))).exterior)) :
    IsBoundarySlope (Manifold.sphereOrientation 3) (torusKnot p q h) (p * q) 1 :=
  ((isSlopeSurface_cablingAnnulus_iff p q h (p * q) 1).2
    ⟨hS, Or.inl ⟨rfl, rfl⟩⟩).isBoundarySlope

end Knot.TorusKnotTube
