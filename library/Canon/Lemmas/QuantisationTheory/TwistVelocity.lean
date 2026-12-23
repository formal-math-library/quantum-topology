/-
The velocity of the twists of the sphere moves the images of a curve, and its opposite does not.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereTwistPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionDifference

/-!
# The velocity of a twist

Along the images of a curve of the sphere under the twists with the angles `τ θ` the complex
structure changes.  The velocity of the twists is a motion with all series zero, and its opposite is
no motion: twice the velocity would then be holomorphic in the coordinates, but it vanishes on an
open set and not near all of its boundary.

## Main results

* `QuantisationTheory.ConformalBlocks.isMotion_twistVelocity`: the velocity is a motion.
* `QuantisationTheory.ConformalBlocks.not_isMotion_neg_twistVelocity`: its opposite is none.
-/

open BordismB BordismB.MarkedSurface Metric Set Filter FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology

noncomputable section

namespace QuantisationTheory.ConformalBlocks

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {r : ∀ p : (∅ : Finset (ClosedOrientedManifold.sphere 2).carrier),
  Module.RaySpace (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier))}

/-- The velocity at time `t` of the twists of the sphere with the angles `τ θ`. -/
def twistVelocity (t : ℝ) (w : (markedSphere ∅ r).surface.carrier) : TangentSpace (𝓡 2) w :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
    (fun τ => (SphereTwistPath.twist r τ).1 ((SphereTwistPath.twist r t).1.symm w)) t (1 : ℝ)

/-- **The velocity of the twists is a motion** of the images of a curve, with all series zero. -/
theorem isMotion_twistVelocity {m : ℕ} (c : PointedCurve (markedSphere ∅ r) m) (t : ℝ) :
    PointedCurve.IsMotion (fun τ => c.image (SphereTwistPath.twist r τ)) t (twistVelocity t)
      (0 : PointIndex (markedSphere ∅ r) m → LaurentSeries ℂ) := by
  set F := SphereTwistPath.twist r with hFdef
  have hF := SphereTwistPath.contMDiff_twist (r := r)
  refine ⟨fun y _ => exists_coordinateFamily_speed_family (φ := fun τ => (F τ).1)
    (hor := fun τ => (F τ).2.1) hF (fun _ => rfl) t y, fun j => ?_⟩
  set i := (indexEquiv (F t) m).symm j
  have hfun : (fun τ => (c.image (F τ)).coord j) = fun τ y => c.coord i ((F τ).1.symm y) := by
    funext τ y
    show c.coord ((indexEquiv (F τ) m).symm j) ((F τ).1.symm y) = _
    rw [indexEquiv_eq_of_isotopy hF τ t]
  obtain ⟨-, hsrc, h0⟩ := c.insertion.2 i
  filter_upwards [mem_nhdsWithin_of_mem_nhds (show (c.insertion.coord i).target ∈ 𝓝 (0 : ℂ) from
    h0 ▸ (c.insertion.coord i).open_target.mem_nhds ((c.insertion.coord i).map_source hsrc))]
    with s hst
  rw [hfun]
  refine Eq.mpr (congrArg (HasSum _) (flowSpeed_family (φ := fun τ => (F τ).1) hF
    (y := (c.image (F t)).coordInv j s) ?_)) (by simp)
  rw [show (c.image (F t)).coordInv j s = (F t).1 (c.coordInv i s) from rfl,
    (F t).1.symm_apply_apply]
  exact ((c.contMDiffOn_coord i).contMDiffAt ((c.insertion.coord i).open_source.mem_nhds
    ((c.insertion.coord i).map_target hst))).mdifferentiableAt (by simp)

/-- At time zero the velocity vanishes where the angle does. -/
theorem twistVelocity_zero_of_le {w : (markedSphere ∅ r).surface.carrier} (h : w.1 0 ≤ -(1 / 2)) :
    twistVelocity 0 w = 0 := by
  have hw : (SphereTwistPath.twist r 0).1.symm w = w := by
    conv_lhs => arg 2; rw [← SphereTwistPath.twist_zero_apply (r := r) w]
    exact (SphereTwistPath.twist r 0).1.symm_apply_apply w
  have hc : (fun τ => (SphereTwistPath.twist r τ).1 w) = fun _ => w := funext fun τ =>
    Subtype.ext (Surface.axisTwist_of_eq_zero (θ := fun t => τ * Surface.twistAngle (1 / 2) t)
      (by rw [Surface.twistAngle_of_le (by norm_num) h, mul_zero]))
  rw [twistVelocity, hw, hc, mfderiv_const]
  rfl

/-- At time zero the velocity does not vanish where the angle is positive, off one meridian. -/
theorem twistVelocity_zero_ne {w : (markedSphere ∅ r).surface.carrier} (h : -(1 / 2) < w.1 0)
    (h2 : w.1 2 ≠ 0) : twistVelocity 0 w ≠ 0 := by
  intro h0
  have hw : (SphereTwistPath.twist r 0).1.symm w = w := by
    conv_lhs => arg 2; rw [← SphereTwistPath.twist_zero_apply (r := r) w]
    exact (SphereTwistPath.twist r 0).1.symm_apply_apply w
  rw [twistVelocity, hw] at h0
  set θ := Surface.twistAngle (1 / 2) (w.1 0) with hθ
  have hθ0 : θ ≠ 0 := ne_of_gt (mul_pos (by positivity)
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))))
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => (SphereTwistPath.twist r τ).1 w) 0 :=
    (SphereTwistPath.contMDiff_twist.comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => (y : EuclideanSpace ℝ (Fin (2 + 1))))
      ((SphereTwistPath.twist r 0).1 w) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have e := (mfderiv_comp_apply (x := (0 : ℝ)) hi hd (1 : ℝ)).trans
    ((congrArg _ h0).trans (map_zero _))
  rw [mfderiv_eq_fderiv] at e
  have h1 : HasDerivAt (fun τ : ℝ => Surface.axisTwist
      (fun t => τ * Surface.twistAngle (1 / 2) t) w.1 1) (-(θ * w.1 2)) 0 := by
    have ha : HasDerivAt (fun τ : ℝ => τ * θ) θ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const θ
    have := (ha.cos.mul_const (w.1 1)).fun_sub (ha.sin.mul_const (w.1 2))
    simp only [zero_mul, Real.sin_zero, Real.cos_zero, neg_zero, zero_sub, one_mul] at this
    simpa [Surface.axisTwist_apply, hθ] using this
  have hF : DifferentiableAt ℝ
      (fun τ : ℝ => Surface.axisTwist (fun t => τ * Surface.twistAngle (1 / 2) t) w.1) 0 := by
    have := hi.comp (0 : ℝ) hd
    exact mdifferentiableAt_iff_differentiableAt.1 this
  have h2' := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    hF.hasDerivAt).unique h1
  rw [show deriv (fun τ : ℝ => Surface.axisTwist (fun t => τ * Surface.twistAngle (1 / 2) t) w.1)
    0 = 0 from e, map_zero] at h2'
  exact mul_ne_zero hθ0 h2 (neg_eq_zero.1 h2'.symm)

/-- The point of the sphere at the height `-1/2 + s`, for small `s`, over the abscissa `u`. -/
theorem exists_curve {u : ℝ} (hu : |u| < 1 / 2) :
    ∃ q : ℝ → (markedSphere ∅ r).surface.carrier, Continuous q ∧ (q 0).1 1 = u ∧
      (∀ s, (q s).1 2 ≠ 0) ∧ ∀ s, |s| ≤ 1 / 4 → (q s).1 0 = -(1 / 2) + s := by
  set a : ℝ → ℝ := fun s => -(1 / 2) + max (-(1 / 4)) (min s (1 / 4)) with ha
  have ha1 : ∀ s, a s ∈ Icc (-(3 / 4) : ℝ) (-(1 / 4)) := fun s =>
    ⟨by have := le_max_left (-(1 / 4) : ℝ) (min s (1 / 4)); simp only [ha]; linarith,
      by have := max_le (show (-(1 / 4) : ℝ) ≤ 1 / 4 by norm_num) (min_le_right s (1 / 4))
         simp only [ha]; linarith⟩
  have hpos : ∀ s, 0 < 1 - a s ^ 2 - u ^ 2 := fun s => by
    nlinarith [(ha1 s).1, (ha1 s).2, abs_lt.1 hu]
  have hmem : ∀ s, !₂[a s, u, √(1 - a s ^ 2 - u ^ 2)] ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun s => by
    have hn := EuclideanSpace.real_norm_sq_eq !₂[a s, u, √(1 - a s ^ 2 - u ^ 2)]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.sq_sqrt (hpos s).le] at hn
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg !₂[a s, u, √(1 - a s ^ 2 - u ^ 2)]]
  refine ⟨fun s => ⟨_, hmem s⟩, Continuous.subtype_mk ?_ _, by simp, fun s => ?_, fun s hs => ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [ha] <;> fun_prop
  · simpa using (Real.sqrt_pos.2 (hpos s)).ne'
  · have h := abs_le.1 hs
    show a s = _
    rw [ha]
    simp only [min_eq_left h.2, max_eq_right h.1]

/-- **The opposite velocity is no motion** of the images, with any series: the two terms of a
speed count with their relative sign. -/
theorem not_isMotion_neg_twistVelocity {m : ℕ} (c : PointedCurve (markedSphere ∅ r) m)
    (ℓ : PointIndex (markedSphere ∅ r) m → LaurentSeries ℂ) :
    ¬ PointedCurve.IsMotion (fun τ => c.image (SphereTwistPath.twist r τ)) 0
      (fun w => -twistVelocity 0 w) ℓ := by
  intro hneg
  set c₀ := c.image (SphereTwistPath.twist r 0)
  have h := (isMotion_twistVelocity c 0).sub hneg
  -- a point at the height `-1/2` off the points
  obtain ⟨u, hu, hoff⟩ : ∃ u : ℝ, |u| < 1 / 2 ∧ ∀ i, (c₀.point i).1 1 ≠ u := by
    obtain ⟨u, hu, hu'⟩ := (Ioo_infinite (show (-(1 / 2) : ℝ) < 1 / 2 by norm_num)).exists_notMem_finset
      (Finset.univ.image fun i => (c₀.point i).1 1)
    exact ⟨u, abs_lt.2 hu, fun i hi => hu' (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)⟩
  obtain ⟨q, hq, hq1, hq2, hq0⟩ := exists_curve (r := r) hu
  set C := c₀.complexStructure
  let := C.chartedSpace
  have : RiemannSurface (markedSphere ∅ r).surface.carrier := C.isRiemannSurface
  set e := chartAt ℂ (q 0)
  have he := chart_mem_atlas ℂ (q 0)
  have hxe : q 0 ∈ e.source := mem_chart_source ℂ (q 0)
  have hef := C.contMDiffOn_chart e he
  have hdb : ∀ y ∈ e.source, Function.Bijective (coordinateDifferential e y) := fun y hy =>
    bijective_coordinateDifferential_of_preservesAt (C.preservesAt_chart e he y hy)
  have hes := contMDiffOn_symm_of_bijective hef hdb
  have hx : q 0 ∈ (range c₀.point)ᶜ := fun ⟨i, hi⟩ => hoff i (by rw [hi, hq1])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source hxe))
    ((e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds
      ((finite_range _).isClosed.isOpen_compl.mem_nhds (by rwa [e.left_inv hxe]))))
  set g : ℂ → ℂ := fun v => coordinateDifferential e (e.symm v)
    (twistVelocity 0 (e.symm v) - -twistVelocity 0 (e.symm v))
  have hg : AnalyticOnNhd ℂ g (ball (e (q 0)) ε) := DifferentiableOn.analyticOnNhd (fun v hv =>
    (PointedCurve.differentiableAt_mfderiv_of_isMotion_const h.1
      (IsManifold.chart_mem_maximalAtlas (q 0)) hes hef (hball hv).1
        (hball hv).2).differentiableWithinAt) isOpen_ball
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), q s ∈ e.source ∧ e (q s) ∈ ball (e (q 0)) ε ∧ |s| ≤ 1 / 4 := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe),
      (ContinuousAt.comp (e.continuousAt hxe) hq.continuousAt).preimage_mem_nhds
        (ball_mem_nhds _ hε), Icc_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num)
          (show (0 : ℝ) < 1 / 4 by norm_num)] with s h1 h2 h3
    exact ⟨h1, h2, abs_le.2 h3⟩
  obtain ⟨δ, hδ, hsδ⟩ := Metric.eventually_nhds_iff.1 hne
  have hd : ∀ s, |s| ≤ δ / 2 → q s ∈ e.source ∧ e (q s) ∈ ball (e (q 0)) ε ∧ |s| ≤ 1 / 4 :=
    fun s hs => hsδ (by rw [Real.dist_0_eq_abs]; linarith)
  -- it vanishes on an open set
  obtain ⟨hl, hlb, hl4⟩ := hd (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)])
  have hlow : (q (-(δ / 2))).1 0 < -(1 / 2) := by rw [hq0 _ hl4]; linarith
  have hzero : g =ᶠ[𝓝 (e (q (-(δ / 2))))] 0 := by
    have hc : ContinuousAt (fun v => (e.symm v).1 0) (e (q (-(δ / 2)))) := by
      have h1 : Continuous fun p : (markedSphere ∅ r).surface.carrier => p.1 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val
      exact h1.continuousAt.comp' (e.continuousAt_symm (e.map_source hl))
    filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds (show (e.symm (e (q (-(δ / 2))))).1 0 <
      -(1 / 2) by rwa [e.left_inv hl]))] with v hv
    show coordinateDifferential e (e.symm v) _ = 0
    rw [twistVelocity_zero_of_le (le_of_lt hv), neg_zero, sub_zero, map_zero]
  -- and is nonzero nearby
  obtain ⟨hh, hhb, hh4⟩ := hd (δ / 2) (by rw [abs_of_pos (half_pos hδ)])
  have hgz := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hlb hzero hhb
  have h0 : twistVelocity 0 (q (δ / 2)) - -twistVelocity 0 (q (δ / 2)) = 0 := by
    refine (hdb _ hh).1 ?_
    rw [map_zero]
    exact (congrArg (fun p => coordinateDifferential e p
      (twistVelocity 0 p - -twistVelocity 0 p)) (e.left_inv hh)).symm.trans hgz
  rw [sub_neg_eq_add, ← two_smul ℝ] at h0
  exact twistVelocity_zero_ne (by rw [hq0 _ hh4]; linarith) (hq2 _)
    ((smul_eq_zero.1 h0).resolve_left two_ne_zero)

end QuantisationTheory.ConformalBlocks

end
