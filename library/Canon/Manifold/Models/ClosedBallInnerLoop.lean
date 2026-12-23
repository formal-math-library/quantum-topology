/-
The round loop of radius one half in the closed unit disc, and the discs which it bounds.
-/
import Canon.Lemmas.Topology.DiscBoundary
import Canon.Manifold.Models.ClosedBallBoundaryArc

/-!
# The round loop of radius one half in the closed unit disc

The circle of radius `1 / 2` about the centre of the closed unit disc, run once from the point
`(1 / 2, 0)` back to it, is an arc whose two ends coincide and which does not meet the boundary
circle. It bounds the round disc of radius `1 / 2`, and every disc which it bounds in the closed
unit disc contains the centre in its interior.

## Main definitions and results

* `Manifold.ClosedBall.shrink`: the map `p ↦ p / 2` of the closed unit disc into itself.
* `Manifold.ClosedBall.centre`: the centre `(0, 0)` of the disc.
* `Manifold.ClosedBall.innerLoop`: the arc `t ↦ (cos (2 π t), sin (2 π t)) / 2`, a smooth map
  with injective differential, injective away from its two ends.
* `Manifold.ClosedBall.innerDisc`: the round disc of radius `1 / 2`, an embedded disc whose
  boundary circle is the image of `innerLoop`.
* `Manifold.ClosedBall.exists_eq_centre_of_image_sphere_eq`: every embedded disc whose boundary
  circle is the image of `innerLoop` has the centre in its interior.
-/

open Set Metric
open scoped Manifold ContDiff Real

namespace Manifold.ClosedBall

/-- The map `p ↦ p / 2` of the closed unit disc into itself. -/
noncomputable def shrink (p : ClosedBall 2) : ClosedBall 2 :=
  mk ((1 / 2 : ℝ) • p.val) (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_val_le p])

/-- The point of the plane under `shrink p` is half the point under `p`. -/
theorem val_shrink (p : ClosedBall 2) : (shrink p).val = (1 / 2 : ℝ) • p.val :=
  rfl

/-- The map `shrink` halves the distance to the centre. -/
theorem norm_val_shrink (p : ClosedBall 2) : ‖(shrink p).val‖ = ‖p.val‖ / 2 := by
  rw [val_shrink, norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-- The map `shrink` is injective. -/
theorem injective_shrink : Function.Injective shrink := fun p q h =>
  ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg val h))

/-- The map `shrink` is continuous. -/
theorem continuous_shrink : Continuous shrink :=
  isEmbedding_val.continuous_iff.2 (continuous_val.const_smul (1 / 2 : ℝ))

/-- The centre `(0, 0)` of the closed unit disc. -/
noncomputable def centre : ClosedBall 2 :=
  mk 0 (by simp)

/-- The point of the plane under the centre is the origin. -/
theorem val_centre : centre.val = 0 :=
  rfl

/-- The plane path `t ↦ (cos (2 π t), sin (2 π t)) / 2` once around the circle of radius
`1 / 2`. -/
noncomputable def innerPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • circlePath t

/-- The path around the circle of radius `1 / 2` stays on that circle. -/
theorem norm_innerPath (t : ℝ) : ‖innerPath t‖ = 1 / 2 := by
  rw [innerPath, norm_smul, norm_circlePath, Real.norm_of_nonneg (by norm_num), mul_one]

/-- The path around the circle of radius `1 / 2` is smooth. -/
theorem contDiff_innerPath : ContDiff ℝ ∞ innerPath :=
  contDiff_circlePath.const_smul (1 / 2 : ℝ)

/-- The velocity of the path around the circle of radius `1 / 2` is never zero. -/
theorem deriv_innerPath_ne_zero (t : ℝ) : deriv innerPath t ≠ 0 := by
  have h : HasDerivAt innerPath ((1 / 2 : ℝ) • deriv circlePath t) t :=
    HasDerivAt.const_smul (1 / 2 : ℝ)
      (contDiff_circlePath.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [h.deriv]
  exact smul_ne_zero (by norm_num) (deriv_circlePath_ne_zero t)

/-- The circle of radius `1 / 2` about the centre of the closed unit disc, run once from the
point `(1 / 2, 0)` back to it: an arc whose two ends coincide. -/
noncomputable def innerLoop : Icc (0 : ℝ) 1 → ClosedBall 2 :=
  arc innerPath fun t _ => by rw [norm_innerPath]; norm_num

/-- The inner loop is the boundary arc of the disc, shrunk by the factor `1 / 2`. -/
theorem innerLoop_eq_shrink (t : Icc (0 : ℝ) 1) : innerLoop t = shrink (boundaryArc t) :=
  rfl

/-- The inner loop starts at the point `(1 / 2, 0)`. -/
theorem innerLoop_bot : innerLoop ⊥ = shrink east := by
  rw [innerLoop_eq_shrink, boundaryArc_bot]

/-- The inner loop ends at the point `(1 / 2, 0)`. -/
theorem innerLoop_top : innerLoop ⊤ = shrink east := by
  rw [innerLoop_eq_shrink, boundaryArc_top]

/-- The inner loop is a smooth map of the interval into the disc. -/
theorem contMDiff_innerLoop : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ innerLoop :=
  contMDiff_arc _ contDiff_innerPath

/-- The differential of the inner loop is injective at every point, end points included. -/
theorem injective_mfderiv_innerLoop (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) innerLoop t) :=
  injective_mfderiv_arc _ contDiff_innerPath t (deriv_innerPath_ne_zero t)

/-- The inner loop passes through the point `(1 / 2, 0)` only at its two ends. -/
theorem innerLoop_eq_shrink_east_iff (t : Icc (0 : ℝ) 1) :
    innerLoop t = shrink east ↔ t = ⊥ ∨ t = ⊤ := by
  rw [innerLoop_eq_shrink, injective_shrink.eq_iff, boundaryArc_eq_east_iff]

/-- The inner loop is injective away from its two ends. -/
theorem injOn_innerLoop : InjOn innerLoop {t : Icc (0 : ℝ) 1 | (0 : ℝ) < t ∧ (t : ℝ) < 1} :=
  fun _ hs _ ht hst => injOn_boundaryArc hs ht (injective_shrink hst)

/-- The points of the inner loop are at distance `1 / 2` from the centre. -/
theorem norm_val_innerLoop (t : Icc (0 : ℝ) 1) : ‖(innerLoop t).val‖ = 1 / 2 :=
  norm_innerPath t

/-- The point `(1 / 2, 0)` is at distance `1 / 2` from the centre. -/
theorem norm_val_shrink_east : ‖(shrink east).val‖ = 1 / 2 := by
  rw [norm_val_shrink, norm_val_east]

/-- The centre is not the point `(1 / 2, 0)`. -/
theorem centre_ne_shrink_east : centre ≠ shrink east := fun h => by
  have h1 := norm_val_shrink_east
  rw [← h, val_centre, norm_zero] at h1
  norm_num at h1

/-- The inner loop does not pass through the centre. -/
theorem innerLoop_ne_centre (t : Icc (0 : ℝ) 1) : innerLoop t ≠ centre := fun h => by
  have h1 := norm_val_innerLoop t
  rw [h, val_centre, norm_zero] at h1
  norm_num at h1

/-- The round disc of radius `1 / 2` about the centre of the closed unit disc, as a map of the
closed unit disc of the complex plane. -/
noncomputable def innerDisc (z : closedBall (0 : ℂ) 1) : ClosedBall 2 :=
  shrink (unitDisc z)

/-- The round disc of radius `1 / 2` is an embedded disc. -/
theorem isEmbedding_innerDisc : Topology.IsEmbedding innerDisc :=
  ((continuous_shrink.comp isEmbedding_unitDisc.continuous).isClosedEmbedding
    (injective_shrink.comp isEmbedding_unitDisc.injective)).isEmbedding

/-- The boundary circle of the round disc of radius `1 / 2` is the image of the inner loop. -/
theorem image_innerDisc_sphere : innerDisc '' {z | ‖(z : ℂ)‖ = 1} = range innerLoop := by
  have h1 : innerDisc = shrink ∘ unitDisc := rfl
  have h2 : innerLoop = shrink ∘ boundaryArc := rfl
  rw [h1, h2, image_comp, image_unitDisc_sphere, range_comp]

/-- The interior points of the round disc of radius `1 / 2` are at distance less than `1 / 2`
from the centre. -/
theorem norm_val_innerDisc_lt {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    ‖(innerDisc z).val‖ < 1 / 2 := by
  rw [innerDisc, norm_val_shrink, val_unitDisc, norm_planeEquiv]
  linarith

/-- The point `(1 / 2, 0)` is not an interior point of the round disc of radius `1 / 2`: it is
on its boundary circle. -/
theorem innerDisc_ne_shrink_east {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    innerDisc z ≠ shrink east := fun h => by
  have h1 := norm_val_innerDisc_lt hz
  rw [h, norm_val_shrink_east] at h1
  exact lt_irrefl _ h1

/-- **Every disc bounded by the inner loop contains the centre.** Every closed disc embedded in
the closed unit disc whose boundary circle is the image of the inner loop, the circle of radius
`1 / 2` about the centre, has the centre in its interior. -/
theorem exists_eq_centre_of_image_sphere_eq {e : closedBall (0 : ℂ) 1 → ClosedBall 2}
    (he : Continuous e) (hei : Function.Injective e)
    (h : e '' {z | ‖(z : ℂ)‖ = 1} = range innerLoop) :
    ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 ∧ e z = centre := by
  by_contra hne
  push Not at hne
  -- the point `e z`, as a complex number
  have hg : Continuous fun z : closedBall (0 : ℂ) 1 => HalfPlane.planeEquiv.symm (e z).val :=
    HalfPlane.planeEquiv.symm.continuous.comp (continuous_val.comp he)
  have hcirc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ‖HalfPlane.planeEquiv.symm (e z).val‖ = 1 / 2 := by
    intro z hz
    obtain ⟨t, ht⟩ : e z ∈ range innerLoop := h ▸ mem_image_of_mem e hz
    rw [← norm_planeEquiv, ContinuousLinearEquiv.apply_symm_apply, ← ht, norm_val_innerLoop]
  have h0 : ∀ z : closedBall (0 : ℂ) 1, HalfPlane.planeEquiv.symm (e z).val ≠ 0 := by
    intro z hz
    have h1 : e z = centre := by
      refine ext ?_
      rw [val_centre, ← HalfPlane.planeEquiv.apply_symm_apply (e z).val, hz, map_zero]
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 z.2) with hlt | heq
    · exact hne z hlt h1
    · have h2 := hcirc z heq
      rw [hz, norm_zero] at h2
      norm_num at h2
  obtain ⟨z, hz, hdir⟩ := Complex.exists_div_norm_eq_neg_of_continuous_closedBall hg h0
  have hz' : ‖((-z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by
    rw [coe_neg_closedBall, norm_neg, hz]
  rw [hcirc z hz, hcirc (-z) hz'] at hdir
  have h1 : e z = e (-z) := by
    refine ext (HalfPlane.planeEquiv.symm.injective ?_)
    have h2 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact (div_left_inj' h2).1 hdir
  have h2 : (z : ℂ) = -(z : ℂ) := congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) (hei h1)
  have h3 : (z : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * h2
  rw [h3, norm_zero] at hz
  exact zero_ne_one hz

end Manifold.ClosedBall
