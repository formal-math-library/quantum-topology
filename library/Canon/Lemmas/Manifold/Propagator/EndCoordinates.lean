/-
Coordinates near the point at infinity of a parametrised end.
-/
import Canon.Manifold.Propagator
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Coordinates at the end

A map `e` that is a local diffeomorphism and injective on the unit ball has a smooth inverse on
the image of the ball, and a function on the ball with support in a smaller closed ball extends
by zero to a smooth function on the manifold.

## Main definitions and results

* `Manifold.endCoord e`: the inverse.
* `Manifold.endExtension e f`: the extension by zero of a function on the ball.
* `Manifold.IsEndParametrisation.contMDiffAt_endExtension`: its smoothness.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]

/-- The coordinate of a point near infinity: an inverse of `e` on the unit ball. -/
def endCoord (e : E₃ → M) : M → E₃ :=
  invFunOn e (ball 0 1)

open Classical in
/-- A function on the unit ball, moved to the manifold by `e` and extended by zero. -/
def endExtension {F : Type*} [Zero F] (e : E₃ → M) (f : E₃ → F) (x : M) : F :=
  if x ∈ e '' ball 0 1 then f (endCoord e x) else 0

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : E₃ → M}

namespace IsEndParametrisation

/-- The coordinate inverts the parametrisation. -/
theorem endCoord_apply (he : IsEndParametrisation o e) {w : E₃} (hw : w ∈ ball (0 : E₃) 1) :
    endCoord e (e w) = w :=
  he.2.1.leftInvOn_invFunOn hw

/-- The extension at a point of the ball. -/
theorem endExtension_apply {F : Type*} [Zero F] (he : IsEndParametrisation o e) (f : E₃ → F)
    {w : E₃} (hw : w ∈ ball (0 : E₃) 1) : endExtension e f (e w) = f w := by
  rw [endExtension, if_pos (mem_image_of_mem e hw), he.endCoord_apply hw]

/-- The parametrisation is smooth on the ball. -/
theorem contMDiffAt (he : IsEndParametrisation o e) {w : E₃} (hw : w ∈ ball (0 : E₃) 1) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ e w :=
  (he.1 ⟨w, hw⟩).contMDiffAt

/-- Near the image of a point of the ball the image of a neighbourhood is a neighbourhood, and
the coordinate is the local inverse there. -/
theorem eventually_mem_image (he : IsEndParametrisation o e) {w : E₃} (hw : w ∈ ball (0 : E₃) 1)
    {s : Set E₃} (hs : s ∈ 𝓝 w) :
    ∀ᶠ z in 𝓝 (e w), z ∈ e '' s ∧ endCoord e z = (he.1 ⟨w, hw⟩).localInverse z := by
  let hl := he.1 ⟨w, hw⟩
  have hli : hl.localInverse (e w) = w :=
    hl.localInverse_left_inv hl.localInverse_mem_target
  have hc : ContinuousAt hl.localInverse (e w) :=
    hl.localInverse.contMDiffOn_toFun.continuousOn.continuousAt
      (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)
  have hsb : s ∩ ball 0 1 ∈ 𝓝 (hl.localInverse (e w)) := by
    rw [hli]
    exact inter_mem hs (isOpen_ball.mem_nhds hw)
  filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
    hc.preimage_mem_nhds hsb] with z hz hz'
  have he' : e (hl.localInverse z) = z := hl.localInverse_right_inv hz
  refine ⟨⟨_, hz'.1, he'⟩, ?_⟩
  conv_lhs => rw [← he']
  exact he.endCoord_apply hz'.2

/-- The images of open subsets of the ball are open. -/
theorem isOpen_image (he : IsEndParametrisation o e) {s : Set E₃} (hs : IsOpen s)
    (hsb : s ⊆ ball 0 1) : IsOpen (e '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  exact (he.eventually_mem_image (hsb hw) (hs.mem_nhds hw)).mono fun z hz => hz.1

/-- The coordinate is smooth on the image of the ball. -/
theorem contMDiffAt_endCoord (he : IsEndParametrisation o e) {w : E₃}
    (hw : w ∈ ball (0 : E₃) 1) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (endCoord e) (e w) :=
  (he.1 ⟨w, hw⟩).localInverse_contMDiffAt.congr_of_eventuallyEq
    ((he.eventually_mem_image hw univ_mem).mono fun _ hz => hz.2)

/-- The differential of the coordinate inverts that of the parametrisation. -/
theorem mfderiv_endCoord (he : IsEndParametrisation o e) {w : E₃} (hw : w ∈ ball (0 : E₃) 1)
    (v : E₃) :
    mfderiv (𝓡 3) (𝓡 3) (endCoord e) (e w) (mfderiv (𝓡 3) (𝓡 3) e w v) = v := by
  have h : endCoord e ∘ e =ᶠ[𝓝 w] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) fun x hx => he.endCoord_apply hx
  have hc := mfderiv_comp w ((he.contMDiffAt_endCoord hw).mdifferentiableAt (by simp))
    ((he.contMDiffAt hw).mdifferentiableAt (by simp))
  rw [h.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The image of a closed ball inside the unit ball is closed. -/
theorem isClosed_image_closedBall [T2Space M] (he : IsEndParametrisation o e) {R : ℝ} (hR : R < 1) :
    IsClosed (e '' closedBall 0 R) :=
  ((isCompact_closedBall _ _).image_of_continuousOn fun _ hw =>
    (he.contMDiffAt (closedBall_subset_ball hR hw)).continuousAt.continuousWithinAt).isClosed

/-- The extension vanishes near the points off the image of a closed ball containing the
support. -/
theorem endExtension_eventuallyEq_zero [T2Space M] {F : Type*} [Zero F]
    (he : IsEndParametrisation o e) {R : ℝ} (hR : R < 1) {f : E₃ → F}
    (hf : ∀ w ∈ ball (0 : E₃) 1, w ∉ closedBall (0 : E₃) R → f w = 0) {x : M}
    (hx : x ∉ e '' closedBall 0 R) : ∀ᶠ y in 𝓝 x, endExtension e f y = 0 := by
  filter_upwards [(he.isClosed_image_closedBall hR).isOpen_compl.mem_nhds hx] with y hy
  by_cases hy1 : y ∈ e '' ball 0 1
  · obtain ⟨w, hw, rfl⟩ := hy1
    rw [he.endExtension_apply f hw]
    exact hf w hw fun h => hy (mem_image_of_mem e h)
  · exact if_neg hy1

/-- **Smoothness of the extension by zero.** -/
theorem contMDiffAt_endExtension [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (he : IsEndParametrisation o e) {R : ℝ} (hR : R < 1) {f : E₃ → F}
    (hf : ∀ w ∈ ball (0 : E₃) 1, w ∉ closedBall (0 : E₃) R → f w = 0) {x : M}
    (hfs : ∀ w ∈ closedBall (0 : E₃) R, e w = x → ContDiffAt ℝ ∞ f w) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, F) ∞ (endExtension e f) x := by
  by_cases hx : x ∈ e '' closedBall 0 R
  · obtain ⟨w, hw, rfl⟩ := hx
    have hwb : w ∈ ball (0 : E₃) 1 := closedBall_subset_ball hR hw
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, F) ∞ (fun y => f (endCoord e y)) (e w) := by
      have hfw : ContDiffAt ℝ ∞ f (endCoord e (e w)) := by
        rw [he.endCoord_apply hwb]
        exact hfs w hw rfl
      exact hfw.contMDiffAt.comp (e w) (he.contMDiffAt_endCoord hwb)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [he.eventually_mem_image hwb (isOpen_ball.mem_nhds hwb)] with z hz
    exact if_pos hz.1
  · exact contMDiffAt_const.congr_of_eventuallyEq (he.endExtension_eventuallyEq_zero hR hf hx)

end IsEndParametrisation

end Manifold

end
