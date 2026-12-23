/-
The diameter annulus of the solid torus: a proper, two-sided, incompressible surface.
-/
import Canon.Lemmas.Manifold3.BoundaryArcs
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.MoebiusChart
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Inversion
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.TopManifold.Submanifold

/-!
# The diameter annulus of the solid torus

The annulus `Manifold3.BoundaryArcs.diameterAnnulus = {(z, w) | re z = 0}` of the solid torus
`D² × S¹`, the product of the vertical diameter of the disc with the circle, is parallel to
either half of the boundary torus. It is the standard surface that satisfies every condition of
an essential surface except boundary-incompressibility:

* `isProperSubmanifold_diameterAnnulus`: it is a proper `2`-dimensional submanifold, with flat
  charts off the boundary torus and charts into the closed half-space along its two boundary
  circles (`diameterChart`); as a surface of its own, its boundary is made of these two circles
  (`boundary_diameterAnnulus`);
* `isTwoSidedRel_diameterAnnulus`, `isTwoSided_diameterAnnulus`, `isBicollared_diameterAnnulus`:
  it has a bicollar neighbourhood compatible with the boundary torus (`diameterCollar`);
* `isLoopContractible_diameterAnnulus`, `isLoopIncompressible_diameterAnnulus`: it is
  incompressible, the solid torus retracting onto it (`diameterRetract`) and the annulus being
  the product of the circle with an interval (`diameterAnnulusHomeomorph`).

That it is not boundary-incompressible is `BoundaryArcs.homotopic_map_diameterArc_boundaryArc`
together with `BoundaryArcs.not_forall_norm_eq_one`.
-/

open Topology Set Metric

namespace Manifold3

namespace BoundaryArcs

/-- The radial retraction of the plane onto the closed unit disc: a point outside the disc is
moved to the boundary circle along its ray, a point of the disc is not moved. -/
noncomputable def discProj (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨z / ((max 1 ‖z‖ : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩

theorem continuous_discProj : Continuous discProj := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div continuous_id ?_ ?_
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · intro z
    have h : (0 : ℝ) < max 1 ‖z‖ := by positivity
    exact_mod_cast h.ne'

theorem discProj_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1) : (discProj z : ℂ) = z := by
  change z / ((max 1 ‖z‖ : ℝ) : ℂ) = z
  rw [max_eq_left h]
  simp

theorem discProj_coe (z : closedBall (0 : ℂ) 1) : discProj (z : ℂ) = z :=
  Subtype.ext (discProj_of_norm_le (mem_closedBall_zero_iff.1 z.2))

theorem re_discProj_ofReal_mul_I (y : ℝ) : (discProj ((y : ℂ) * Complex.I) : ℂ).re = 0 := by
  change (((y : ℂ) * Complex.I) / ((max 1 ‖(y : ℂ) * Complex.I‖ : ℝ) : ℂ)).re = 0
  rw [Complex.div_ofReal_re]
  simp

theorem norm_le_one_of_sq_add_sq_le {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 ≤ 1) : ‖z‖ ≤ 1 := by
  have h2 : ‖z‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h2

theorem re_sq_add_im_sq_le_one (z : closedBall (0 : ℂ) 1) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
  have h : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h2 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 h
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  nlinarith

theorem sqrt_sub_mul_im_nonneg {ε : ℝ} (hε : ε ^ 2 = 1) (z : closedBall (0 : ℂ) 1) :
    0 ≤ Real.sqrt (1 - (z : ℂ).re ^ 2) - ε * (z : ℂ).im := by
  have h := re_sq_add_im_sq_le_one z
  have h2 : (ε * (z : ℂ).im) ^ 2 ≤ 1 - (z : ℂ).re ^ 2 := by
    rw [mul_pow, hε]
    linarith
  have h3 := Real.abs_le_sqrt h2
  linarith [le_abs_self (ε * (z : ℂ).im)]

/-- The point of the plane with abscissa `b` at height `a` below the upper unit semicircle (for
`ε = 1`; above the lower one for `ε = -1`). -/
noncomputable def capPoint (ε a b : ℝ) : ℂ :=
  (b : ℂ) + ((ε * (Real.sqrt (1 - b ^ 2) - a) : ℝ) : ℂ) * Complex.I

theorem capPoint_re (ε a b : ℝ) : (capPoint ε a b).re = b := by
  simp [capPoint]

theorem capPoint_im (ε a b : ℝ) : (capPoint ε a b).im = ε * (Real.sqrt (1 - b ^ 2) - a) := by
  simp [capPoint]

theorem norm_capPoint_le {ε a b : ℝ} (hε : ε ^ 2 = 1) (ha : 0 ≤ a)
    (hab : a < 2 * Real.sqrt (1 - b ^ 2)) : ‖capPoint ε a b‖ ≤ 1 := by
  have hr : 0 < Real.sqrt (1 - b ^ 2) := by linarith
  have hb : 0 < 1 - b ^ 2 := Real.sqrt_pos.1 hr
  have hsq : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hb.le
  refine norm_le_one_of_sq_add_sq_le ?_
  rw [capPoint_re, capPoint_im, mul_pow, hε]
  nlinarith

theorem continuous_capPoint (ε : ℝ) : Continuous fun q : ℝ × ℝ => capPoint ε q.1 q.2 := by
  unfold capPoint
  fun_prop

/-- A chart of the solid torus `D² × S¹` with values in the closed half-space, defined away from
the lower (for `ε = 1`) or upper (for `ε = -1`) half of the boundary torus and from the circle
coordinate antipodal to `s²`. The coordinates of `(x + i y, w)` are the height
`√(1 - x²) - ε y` below the boundary torus, the angle of `w / s²`, and `x`. The boundary torus is
the locus where the first coordinate vanishes and the annulus `{re z = 0}` the locus where the
last one vanishes. -/
noncomputable def diameterChart (ε : ℝ) (hε : ε ^ 2 = 1) (s : Circle) :
    OpenPartialHomeomorph (closedBall (0 : ℂ) 1 × Circle) (EuclideanHalfSpace 3) where
  toFun p := ⟨!₂[Real.sqrt (1 - (p.1 : ℂ).re ^ 2) - ε * (p.1 : ℂ).im, moebiusAngle s p.2,
    (p.1 : ℂ).re], sqrt_sub_mul_im_nonneg hε p.1⟩
  invFun y := (discProj (capPoint ε (y.1 0) (y.1 2)), s ^ 2 * Circle.exp (y.1 1))
  source := {p | 0 < Real.sqrt (1 - (p.1 : ℂ).re ^ 2) + ε * (p.1 : ℂ).im ∧ p.2 / s ^ 2 ≠ -1}
  target := {y | y.1 0 < 2 * Real.sqrt (1 - y.1 2 ^ 2) ∧ y.1 1 ∈ Ioo (-Real.pi) Real.pi}
  map_source' := by
    intro p hp
    refine ⟨?_, ?_⟩
    · have h := hp.1
      change Real.sqrt (1 - (p.1 : ℂ).re ^ 2) - ε * (p.1 : ℂ).im <
        2 * Real.sqrt (1 - (p.1 : ℂ).re ^ 2)
      linarith
    · have := moebiusAngle_mem_Ioo hp.2
      simpa using this
  map_target' := by
    intro y hy
    have hn := norm_capPoint_le hε y.2 hy.1
    refine ⟨?_, ?_⟩
    · change 0 < Real.sqrt (1 - (discProj (capPoint ε (y.1 0) (y.1 2)) : ℂ).re ^ 2) +
        ε * (discProj (capPoint ε (y.1 0) (y.1 2)) : ℂ).im
      rw [discProj_of_norm_le hn, capPoint_re, capPoint_im]
      have h1 : ε * (ε * (Real.sqrt (1 - y.1 2 ^ 2) - y.1 0)) =
          ε ^ 2 * (Real.sqrt (1 - y.1 2 ^ 2) - y.1 0) := by ring
      rw [h1, hε]
      linarith [hy.1]
    · change s ^ 2 * Circle.exp (y.1 1) / s ^ 2 ≠ -1
      rw [mul_div_cancel_left]
      intro h
      have h1 : Complex.arg (Circle.exp (y.1 1) : ℂ) = y.1 1 := Circle.arg_exp hy.2.1 hy.2.2.le
      rw [h] at h1
      have h2 : Complex.arg (((-1 : Circle)) : ℂ) = Real.pi := by simp
      rw [h2] at h1
      exact hy.2.2.ne h1.symm
  left_inv' := by
    intro p hp
    refine Prod.ext ?_ ?_
    · change discProj (capPoint ε (Real.sqrt (1 - (p.1 : ℂ).re ^ 2) - ε * (p.1 : ℂ).im)
        (p.1 : ℂ).re) = p.1
      have h1 : capPoint ε (Real.sqrt (1 - (p.1 : ℂ).re ^ 2) - ε * (p.1 : ℂ).im) (p.1 : ℂ).re =
          (p.1 : ℂ) := by
        apply Complex.ext
        · rw [capPoint_re]
        · rw [capPoint_im]
          have h2 : ε * (Real.sqrt (1 - (p.1 : ℂ).re ^ 2) -
              (Real.sqrt (1 - (p.1 : ℂ).re ^ 2) - ε * (p.1 : ℂ).im)) = ε ^ 2 * (p.1 : ℂ).im := by
            ring
          rw [h2, hε, one_mul]
      rw [h1]
      exact discProj_coe p.1
    · change s ^ 2 * Circle.exp (moebiusAngle s p.2) = p.2
      rw [moebiusAngle, Circle.exp_arg]
      simp
  right_inv' := by
    intro y hy
    have hn := norm_capPoint_le hε y.2 hy.1
    apply Subtype.ext
    ext i
    fin_cases i
    · change Real.sqrt (1 - (discProj (capPoint ε (y.1 0) (y.1 2)) : ℂ).re ^ 2) -
        ε * (discProj (capPoint ε (y.1 0) (y.1 2)) : ℂ).im = y.1 0
      rw [discProj_of_norm_le hn, capPoint_re, capPoint_im]
      have h1 : ε * (ε * (Real.sqrt (1 - y.1 2 ^ 2) - y.1 0)) =
          ε ^ 2 * (Real.sqrt (1 - y.1 2 ^ 2) - y.1 0) := by ring
      rw [h1, hε]
      ring
    · change moebiusAngle s (s ^ 2 * Circle.exp (y.1 1)) = y.1 1
      exact moebiusAngle_mul_exp hy.2
    · change (discProj (capPoint ε (y.1 0) (y.1 2)) : ℂ).re = y.1 2
      rw [discProj_of_norm_le hn, capPoint_re]
  open_source := by
    have h1 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle =>
        Real.sqrt (1 - (p.1 : ℂ).re ^ 2) + ε * (p.1 : ℂ).im := by fun_prop
    have h2 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => p.2 / s ^ 2 :=
      continuous_snd.div_const _
    exact (isOpen_lt continuous_const h1).inter (isClosed_singleton.isOpen_compl.preimage h2)
  open_target := by
    have h0 : Continuous fun y : EuclideanHalfSpace 3 => y.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have h1 : Continuous fun y : EuclideanHalfSpace 3 => y.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    have h2 : Continuous fun y : EuclideanHalfSpace 3 => y.1 2 :=
      (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
    have h3 : Continuous fun y : EuclideanHalfSpace 3 => 2 * Real.sqrt (1 - y.1 2 ^ 2) := by
      fun_prop
    exact (isOpen_lt h0 h3).inter (isOpen_Ioo.preimage h1)
  continuousOn_toFun := by
    have hi : Topology.IsInducing
        (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
      Topology.IsInducing.subtypeVal
    rw [hi.continuousOn_iff]
    have hang : ContinuousOn (fun p : closedBall (0 : ℂ) 1 × Circle => moebiusAngle s p.2)
        {p | 0 < Real.sqrt (1 - (p.1 : ℂ).re ^ 2) + ε * (p.1 : ℂ).im ∧ p.2 / s ^ 2 ≠ -1} :=
      (continuousOn_moebiusAngle s).comp continuous_snd.continuousOn fun p hp => hp.2
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i => ?_
    have hc0 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle =>
        Real.sqrt (1 - (p.1 : ℂ).re ^ 2) - ε * (p.1 : ℂ).im := by fun_prop
    have hc2 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).re := by fun_prop
    fin_cases i
    · exact hc0.continuousOn
    · exact hang
    · exact hc2.continuousOn
  continuousOn_invFun := by
    have h0 : Continuous fun y : EuclideanHalfSpace 3 => y.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have h1 : Continuous fun y : EuclideanHalfSpace 3 => y.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    have h2 : Continuous fun y : EuclideanHalfSpace 3 => y.1 2 :=
      (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · exact continuous_discProj.comp ((continuous_capPoint ε).comp (h0.prodMk h2))
    · exact continuous_const.mul (Circle.exp.continuous.comp h1)

theorem diameterChart_source (ε : ℝ) (hε : ε ^ 2 = 1) (s : Circle) :
    (diameterChart ε hε s).source =
      {p | 0 < Real.sqrt (1 - (p.1 : ℂ).re ^ 2) + ε * (p.1 : ℂ).im ∧ p.2 / s ^ 2 ≠ -1} := rfl

theorem diameterChart_apply_zero (ε : ℝ) (hε : ε ^ 2 = 1) (s : Circle)
    (p : closedBall (0 : ℂ) 1 × Circle) :
    (diameterChart ε hε s p).1 0 = Real.sqrt (1 - (p.1 : ℂ).re ^ 2) - ε * (p.1 : ℂ).im := rfl

theorem diameterChart_apply_two (ε : ℝ) (hε : ε ^ 2 = 1) (s : Circle)
    (p : closedBall (0 : ℂ) 1 × Circle) : (diameterChart ε hε s p).1 2 = (p.1 : ℂ).re := rfl

/-- A vector of `ℝ³` lies in the model plane of dimension `2` exactly when its last coordinate
vanishes. -/
theorem mem_coordPlane_three_two_iff (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ TopManifold.coordPlane 3 2 ↔ y 2 = 0 := by
  constructor
  · intro h
    exact h 2 (le_refl _)
  · intro h i hi
    fin_cases i
    · simp at hi
    · simp at hi
    · exact h

/-- The chart `diameterChart` carries the part of the annulus `{re z = 0}` in its domain onto the
slice of its image by the model plane. -/
theorem diameterChart_image (ε : ℝ) (hε : ε ^ 2 = 1) (s : Circle) :
    diameterChart ε hε s '' ((diameterChart ε hε s).source ∩ diameterAnnulus) =
      (diameterChart ε hε s).target ∩ {y | y.1 ∈ TopManifold.coordPlane 3 2} :=
  TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun p _ =>
    (mem_coordPlane_three_two_iff (diameterChart ε hε s p).1).symm

theorem isClosed_diameterAnnulus : IsClosed diameterAnnulus :=
  isClosed_eq (by fun_prop) continuous_const

/-- At a point of one of its two boundary circles the annulus `{re z = 0}` of the solid torus has
a submanifold chart with values in the closed half-space. -/
theorem hasBoundaryChartAt_diameterAnnulus {ε : ℝ} (hε : ε ^ 2 = 1)
    {p : closedBall (0 : ℂ) 1 × Circle} (hp : (p.1 : ℂ) = (ε : ℂ) * Complex.I) :
    TopManifold.HasBoundaryChartAt 3 2 diameterAnnulus p := by
  obtain ⟨s, hs⟩ := exists_circle_sq_eq p.2
  have hre : (p.1 : ℂ).re = 0 := by simp [hp]
  have him : (p.1 : ℂ).im = ε := by simp [hp]
  refine ⟨by norm_num, diameterChart ε hε s, ?_, ?_, diameterChart_image ε hε s⟩
  · rw [diameterChart_source]
    refine ⟨?_, ?_⟩
    · rw [hre, him]

      have : ε * ε = 1 := by rw [← sq]; exact hε
      rw [this]
      simp
    · rw [hs, div_self']
      intro h1
      have : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
      norm_num at this
  · rw [diameterChart_apply_zero, hre, him]
    have : ε * ε = 1 := by rw [← sq]; exact hε
    rw [this]
    simp

/-- At a point off the boundary torus the annulus `{re z = 0}` of the solid torus has a flat
chart. -/
theorem hasFlatChartAt_diameterAnnulus {p : closedBall (0 : ℂ) 1 × Circle}
    (hp : p ∈ diameterAnnulus) (hlt : ‖(p.1 : ℂ)‖ < 1) :
    TopManifold.HasFlatChartAt 3 2 diameterAnnulus p := by
  obtain ⟨s, hs⟩ := exists_circle_sq_eq p.2
  have hre : (p.1 : ℂ).re = 0 := hp
  have him : |(p.1 : ℂ).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hlt
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  refine ⟨(diameterChart 1 h1 s).trans (TopManifold.halfSpaceInteriorChart 3), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hre]

      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        Real.sqrt_one, one_mul]
      linarith [(abs_lt.1 him).1]
    · rw [hs, div_self']
      intro h2
      have : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h2
      norm_num at this
    · change 0 < (diameterChart 1 h1 s p).1 0
      rw [diameterChart_apply_zero, hre]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        Real.sqrt_one, one_mul]
      linarith [(abs_lt.1 him).2]
  · exact TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun q _ =>
      (mem_coordPlane_three_two_iff (diameterChart 1 h1 s q).1).symm

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` is a proper `2`-dimensional
submanifold: it is closed, locally flat off the boundary torus, and it meets the boundary torus
in its two boundary circles, where it has submanifold charts into the closed half-space. -/
theorem isProperSubmanifold_diameterAnnulus :
    TopManifold.IsProperSubmanifold 3 2 diameterAnnulus := by
  refine ⟨by norm_num, isClosed_diameterAnnulus, fun p hp => ?_⟩
  have hre : (p.1 : ℂ).re = 0 := hp
  by_cases hlt : ‖(p.1 : ℂ)‖ < 1
  · exact Or.inl (hasFlatChartAt_diameterAnnulus hp hlt)
  · have hle : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
    have hn : ‖(p.1 : ℂ)‖ = 1 := le_antisymm hle (not_lt.1 hlt)
    have hsq : (p.1 : ℂ).im ^ 2 = 1 := by
      have h2 : ‖(p.1 : ℂ)‖ ^ 2 = 1 := by rw [hn]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply, hre] at h2
      nlinarith
    refine Or.inr (hasBoundaryChartAt_diameterAnnulus hsq ?_)
    apply Complex.ext
    · simp [hre]
    · simp

/-- The boundary of the annulus `{re z = 0}`, as a surface of its own, is made of its points on
the boundary torus of the solid torus: its two boundary circles. -/
theorem boundary_diameterAnnulus :
    TopManifold.boundary 2 diameterAnnulus =
      {x : diameterAnnulus | ‖((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1} := by
  rw [isProperSubmanifold_diameterAnnulus.boundary_subtype, TopManifold.boundary_solidTorus]
  rfl

/-- The retraction `(z, w) ↦ (i im z, w)` of the solid torus onto the annulus `{re z = 0}`. -/
noncomputable def diameterRetract (p : closedBall (0 : ℂ) 1 × Circle) :
    closedBall (0 : ℂ) 1 × Circle :=
  (discProj (((p.1 : ℂ).im : ℂ) * Complex.I), p.2)

theorem continuous_diameterRetract : Continuous diameterRetract := by
  unfold diameterRetract
  exact (continuous_discProj.comp (by fun_prop)).prodMk continuous_snd

theorem diameterRetract_mem (p : closedBall (0 : ℂ) 1 × Circle) :
    diameterRetract p ∈ diameterAnnulus :=
  re_discProj_ofReal_mul_I _

theorem diameterRetract_of_mem {p : closedBall (0 : ℂ) 1 × Circle} (hp : p ∈ diameterAnnulus) :
    diameterRetract p = p := by
  have hre : (p.1 : ℂ).re = 0 := hp
  have hz : (((p.1 : ℂ).im : ℂ) * Complex.I) = (p.1 : ℂ) := by
    apply Complex.ext
    · simp [hre]
    · simp
  refine Prod.ext ?_ rfl
  change discProj (((p.1 : ℂ).im : ℂ) * Complex.I) = p.1
  rw [hz]
  exact discProj_coe p.1

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` satisfies the loop condition in its
homotopy form: the solid torus retracts onto it, so the boundary loop of any disc that meets the
annulus in its boundary circle extends to a map of the disc into the annulus. -/
theorem isLoopContractible_diameterAnnulus : IsLoopContractible diameterAnnulus := by
  intro d hd hpre
  refine ⟨fun z => diameterRetract (d z), continuous_diameterRetract.comp hd.continuous, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact diameterRetract_mem (d z)
  · intro z hz
    have hz' : z ∈ d ⁻¹' diameterAnnulus := by
      rw [hpre]
      exact hz
    exact diameterRetract_of_mem hz'

/-- The annulus `{re z = 0}` of the solid torus is the product of the circle with the interval
`[-1, 1]`: the point `(i y, w)` corresponds to `(w, y)`. -/
noncomputable def diameterAnnulusHomeomorph : diameterAnnulus ≃ₜ Circle × Icc (-1 : ℝ) 1 where
  toFun x := ((x : closedBall (0 : ℂ) 1 × Circle).2,
    ⟨((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im, by
      have h1 := Complex.abs_im_le_norm ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)
      have h2 : ‖((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (x : closedBall (0 : ℂ) 1 × Circle).1.2
      exact abs_le.1 (h1.trans h2)⟩)
  invFun q := ⟨(discProj (((q.2 : ℝ) : ℂ) * Complex.I), q.1), re_discProj_ofReal_mul_I _⟩
  left_inv x := by
    have hx : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    have hz : ((((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im : ℝ) : ℂ) * Complex.I =
        ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ) := by
      apply Complex.ext <;> simp [hx]
    change (discProj _ : ℂ) = _
    rw [hz, discProj_coe]
  right_inv q := by
    have hq : ‖((q.2 : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 q.2.2
    refine Prod.ext rfl (Subtype.ext ?_)
    change (discProj (((q.2 : ℝ) : ℂ) * Complex.I) : ℂ).im = q.2
    rw [discProj_of_norm_le hq]
    simp
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
    exact Complex.continuous_im.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_discProj.comp ?_) continuous_fst) _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      continuous_const

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` satisfies the loop condition: the
boundary circle of a disc that meets the annulus in that circle is null-homotopic in the annulus,
so it bounds a disc there. -/
theorem isLoopIncompressible_diameterAnnulus : IsLoopIncompressible diameterAnnulus :=
  isLoopContractible_diameterAnnulus.isLoopIncompressible_of_circle_prod ordConnected_Icc
    ⟨diameterAnnulusHomeomorph⟩

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` is incompressible: it is a properly
embedded connected surface of a 3-manifold, it satisfies the loop condition, and it is neither a
sphere, nor a projective plane, nor a disc, since its circle coordinate has no continuous
logarithm on the core circle `{0} × S¹`. -/
theorem isIncompressible_diameterAnnulus : IsIncompressible diameterAnnulus := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hconn : IsConnected diameterAnnulus := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
    exact isConnected_of_homeomorph diameterAnnulusHomeomorph
  refine isLoopIncompressible_diameterAnnulus.isIncompressible_of_circle
    (IsSurfaceIn.of_isProperSubmanifold TopManifold.isTopologicalManifold_solidTorus
      isProperSubmanifold_diameterAnnulus) hconn
    (F := fun p => ((p : closedBall (0 : ℂ) 1 × Circle).2 : ℂ))
    (c := fun z => ⟨(⟨0, h0⟩, z), Complex.zero_re⟩) ?_ (fun p => Circle.coe_ne_zero _) ?_
    (fun z => rfl)
  · exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  · exact Continuous.subtype_mk (continuous_const.prodMk continuous_id) _

/-- The bicollar of the annulus `{re z = 0}` in the solid torus: the point `(i y, w)` of the
annulus is pushed at time `t` to `(t / 2 + i y √(1 - t² / 4), w)`, along an arc of an ellipse
that stays on the boundary torus when `y = ± 1`. -/
noncomputable def diameterCollar (q : diameterAnnulus × Icc (-1 : ℝ) 1) :
    closedBall (0 : ℂ) 1 × Circle :=
  (discProj ((((q.2 : ℝ) / 2 : ℝ) : ℂ) +
    (((q.1 : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im * Real.sqrt (1 - (q.2 : ℝ) ^ 2 / 4) : ℝ) *
      Complex.I), (q.1 : closedBall (0 : ℂ) 1 × Circle).2)

theorem continuous_diameterCollar : Continuous diameterCollar := by
  unfold diameterCollar
  refine (continuous_discProj.comp ?_).prodMk (by fun_prop)
  fun_prop

theorem sqrt_collar_pos (t : Icc (-1 : ℝ) 1) : 0 < Real.sqrt (1 - (t : ℝ) ^ 2 / 4) := by
  apply Real.sqrt_pos.2
  nlinarith [t.2.1, t.2.2]

theorem sq_sqrt_collar (t : Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - (t : ℝ) ^ 2 / 4) ^ 2 = 1 - (t : ℝ) ^ 2 / 4 :=
  Real.sq_sqrt (Real.sqrt_pos.1 (sqrt_collar_pos t)).le

theorem im_sq_le_one (x : diameterAnnulus) :
    ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 ≤ 1 := by
  have h := re_sq_add_im_sq_le_one (x : closedBall (0 : ℂ) 1 × Circle).1
  nlinarith [sq_nonneg ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re]

/-- The first coordinate of the bicollar, as a complex number. -/
theorem diameterCollar_fst (x : diameterAnnulus) (t : Icc (-1 : ℝ) 1) :
    ((diameterCollar (x, t)).1 : ℂ) = (((t : ℝ) / 2 : ℝ) : ℂ) +
      ((((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im * Real.sqrt (1 - (t : ℝ) ^ 2 / 4) : ℝ) : ℂ) *
        Complex.I := by
  refine discProj_of_norm_le (norm_le_one_of_sq_add_sq_le ?_)
  have h1 := im_sq_le_one x
  have h2 := sq_sqrt_collar t
  have h3 := sqrt_collar_pos t
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  rw [mul_pow, h2]
  nlinarith [sq_nonneg (t : ℝ), t.2.1, t.2.2]

theorem diameterCollar_re (x : diameterAnnulus) (t : Icc (-1 : ℝ) 1) :
    ((diameterCollar (x, t)).1 : ℂ).re = (t : ℝ) / 2 := by
  rw [diameterCollar_fst]
  simp

theorem diameterCollar_im (x : diameterAnnulus) (t : Icc (-1 : ℝ) 1) :
    ((diameterCollar (x, t)).1 : ℂ).im =
      ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im * Real.sqrt (1 - (t : ℝ) ^ 2 / 4) := by
  rw [diameterCollar_fst]
  simp

theorem diameterCollar_snd (x : diameterAnnulus) (t : Icc (-1 : ℝ) 1) :
    (diameterCollar (x, t)).2 = (x : closedBall (0 : ℂ) 1 × Circle).2 := rfl

theorem injective_diameterCollar : Function.Injective diameterCollar := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  have hre := congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).re) h
  have him := congrArg (fun p : closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ).im) h
  have hsnd := congrArg Prod.snd h
  simp only [diameterCollar_re, diameterCollar_im] at hre him
  rw [diameterCollar_snd, diameterCollar_snd] at hsnd
  have ht : (t : ℝ) = t' := by linarith
  have ht' : t = t' := Subtype.ext ht
  subst ht'
  have hy : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im =
      ((x' : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im :=
    mul_right_cancel₀ (sqrt_collar_pos t).ne' him
  have hx : x = x' := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Complex.ext ?_ hy)) hsnd
    have h1 : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
    have h2 : ((x' : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x'.2
    rw [h1, h2]
  rw [hx]

theorem isEmbedding_diameterCollar : IsEmbedding diameterCollar := by
  have hc : CompactSpace diameterAnnulus :=
    isCompact_iff_compactSpace.1 isClosed_diameterAnnulus.isCompact
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_diameterCollar
    injective_diameterCollar continuous_diameterCollar.isClosedMap).isEmbedding

theorem diameterCollar_zero (x : diameterAnnulus) (t : Icc (-1 : ℝ) 1) (ht : (t : ℝ) = 0) :
    diameterCollar (x, t) = x := by
  have h1 : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
  refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) rfl
  · rw [diameterCollar_re, ht, h1]
    simp
  · rw [diameterCollar_im, ht]
    simp

/-- The bicollar reaches the boundary torus exactly over the two boundary circles of the
annulus. -/
theorem diameterCollar_norm_eq_one_iff (x : diameterAnnulus) (t : Icc (-1 : ℝ) 1) :
    ‖((diameterCollar (x, t)).1 : ℂ)‖ = 1 ↔
      ‖((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 := by
  have h1 : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
  have h2 := sq_sqrt_collar t
  have h3 : 0 < 1 - (t : ℝ) ^ 2 / 4 := Real.sqrt_pos.1 (sqrt_collar_pos t)
  have key : ∀ z : ℂ, ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
    intro z
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    constructor <;> intro h <;> nlinarith
  rw [key, key, diameterCollar_re, diameterCollar_im, h1, mul_pow, h2]
  constructor
  · intro h
    have : (((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 - 1) *
        (1 - (t : ℝ) ^ 2 / 4) = 0 := by
      nlinarith
    rcases mul_eq_zero.1 this with h4 | h4
    · nlinarith
    · exact absurd h4 h3.ne'
  · intro h
    have h5 : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 = 1 := by nlinarith
    rw [h5]
    ring

/-- The image of the bicollar contains the open set `{|re z| < 1 / 2}`, a neighbourhood of the
annulus. -/
theorem subset_range_diameterCollar :
    {p : closedBall (0 : ℂ) 1 × Circle | |(p.1 : ℂ).re| < 1 / 2} ⊆ range diameterCollar := by
  intro p hp
  have hx : |(p.1 : ℂ).re| < 1 / 2 := hp
  have hle := re_sq_add_im_sq_le_one p.1
  have hx2 : (p.1 : ℂ).re ^ 2 < 1 / 4 := by
    have := abs_lt.1 hx
    nlinarith
  have hr : 0 < Real.sqrt (1 - (p.1 : ℂ).re ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hr2 : Real.sqrt (1 - (p.1 : ℂ).re ^ 2) ^ 2 = 1 - (p.1 : ℂ).re ^ 2 :=
    Real.sq_sqrt (by linarith)
  -- the point of the annulus below `p`
  have hy : ‖(((p.1 : ℂ).im / Real.sqrt (1 - (p.1 : ℂ).re ^ 2) : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
    refine norm_le_one_of_sq_add_sq_le ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, Complex.mul_im, add_zero]
    rw [div_pow, hr2]
    have h4 : (p.1 : ℂ).im ^ 2 ≤ 1 - (p.1 : ℂ).re ^ 2 := by linarith
    have h5 : (0 : ℝ) < 1 - (p.1 : ℂ).re ^ 2 := by linarith
    have := (div_le_one h5).2 h4
    nlinarith
  let a : closedBall (0 : ℂ) 1 × Circle :=
    (discProj ((((p.1 : ℂ).im / Real.sqrt (1 - (p.1 : ℂ).re ^ 2) : ℝ) : ℂ) * Complex.I), p.2)
  have ha : a ∈ diameterAnnulus := re_discProj_ofReal_mul_I _
  have haim : (a.1 : ℂ).im = (p.1 : ℂ).im / Real.sqrt (1 - (p.1 : ℂ).re ^ 2) := by
    change (discProj ((((p.1 : ℂ).im / Real.sqrt (1 - (p.1 : ℂ).re ^ 2) : ℝ) : ℂ) *
      Complex.I) : ℂ).im = _
    rw [discProj_of_norm_le hy]
    simp
  have ht : 2 * (p.1 : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
    have := abs_lt.1 hx
    constructor <;> linarith
  refine ⟨(⟨a, ha⟩, ⟨2 * (p.1 : ℂ).re, ht⟩), ?_⟩
  have hsq : Real.sqrt (1 - (2 * (p.1 : ℂ).re) ^ 2 / 4) = Real.sqrt (1 - (p.1 : ℂ).re ^ 2) := by
    congr 1
    ring
  refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) rfl
  · rw [diameterCollar_re]
    change 2 * (p.1 : ℂ).re / 2 = (p.1 : ℂ).re
    ring
  · rw [diameterCollar_im]
    change (a.1 : ℂ).im * Real.sqrt (1 - (2 * (p.1 : ℂ).re) ^ 2 / 4) = (p.1 : ℂ).im
    rw [haim, hsq]
    field_simp

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` has a bicollar neighbourhood that meets
the boundary torus `{‖z‖ = 1}` exactly over the two boundary circles of the annulus. -/
theorem isTwoSidedRel_diameterAnnulus :
    IsTwoSidedRel {p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1} diameterAnnulus := by
  refine isTwoSidedRel_of_isEmbedding isEmbedding_diameterCollar diameterCollar_zero ?_
    diameterCollar_norm_eq_one_iff
  have hopen : IsOpen {p : closedBall (0 : ℂ) 1 × Circle | |(p.1 : ℂ).re| < 1 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  refine Filter.mem_of_superset ((hopen.mem_nhdsSet).2 ?_) subset_range_diameterCollar
  intro p hp
  have hre : (p.1 : ℂ).re = 0 := hp
  change |(p.1 : ℂ).re| < 1 / 2
  rw [hre]
  norm_num

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` is two-sided. -/
theorem isTwoSided_diameterAnnulus : IsTwoSided diameterAnnulus :=
  isTwoSidedRel_diameterAnnulus.isTwoSided TopManifold.boundary_solidTorus

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` is bicollared. -/
theorem isBicollared_diameterAnnulus :
    Topology.IsBicollared (Subtype.val : diameterAnnulus → closedBall (0 : ℂ) 1 × Circle) :=
  isTwoSidedRel_diameterAnnulus.isBicollared

end BoundaryArcs

end Manifold3
