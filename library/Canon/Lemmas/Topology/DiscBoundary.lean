/-
The boundary circle of a closed disc: antipodal directions and arcs.
-/
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Homotopy.Lifting

/-!
# The boundary circle of a closed disc

Two facts about continuous maps of the closed unit disc of the complex plane, each reduced to the
statement that a continuous real function on the circle takes the same value at two antipodal
points.

* `Complex.exists_div_norm_eq_neg_of_continuous_closedBall`: a continuous complex function on the
  closed unit disc which vanishes nowhere has the same direction at some pair of antipodal points
  of the unit circle. The function is lifted through the exponential map, a covering of the
  punctured plane, and the imaginary part of the lift is a continuous real function on the circle.
  This is the form of the no-retraction theorem in dimension two used to show that a disc bounded
  by a round circle contains the centre of the circle.
* `Topology.image_unit_circle_ne_image_of_injOn`: the boundary circle of an embedded closed disc
  is not an arc.
-/

open Set Metric

namespace Complex

/-- The direction of the complex number `exp x` is `exp (i Im x)`. -/
theorem exp_div_norm_exp (x : ℂ) : exp x / ‖exp x‖ = exp (x.im * I) := by
  have h1 : exp x = exp (x.re : ℂ) * exp (x.im * I) := by
    rw [← Complex.exp_add, Complex.re_add_im]
  rw [Complex.norm_exp, Complex.ofReal_exp]
  nth_rewrite 1 [h1]
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

/-- A continuous complex function on the closed unit disc which vanishes nowhere has the same
direction at some pair of antipodal points of the unit circle. -/
theorem exists_div_norm_eq_neg_of_continuous_closedBall {g : closedBall (0 : ℂ) 1 → ℂ}
    (hg : Continuous g) (h0 : ∀ z, g z ≠ 0) :
    ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧ g z / ‖g z‖ = g (-z) / ‖g (-z)‖ := by
  -- the radial projection of the plane onto the closed unit disc
  have hpos : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmem : ∀ z : ℂ, (max 1 ‖z‖)⁻¹ • z ∈ closedBall (0 : ℂ) 1 := by
    intro z
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos z).le,
      inv_mul_le_iff₀ (hpos z), mul_one]
    exact le_max_right _ _
  have hproj : Continuous fun z : ℂ => (⟨(max 1 ‖z‖)⁻¹ • z, hmem z⟩ : closedBall (0 : ℂ) 1) :=
    (((continuous_const.max continuous_norm).inv₀ fun z => (hpos z).ne').smul
      continuous_id).subtype_mk _
  -- the function extended to the plane, and its lift through the exponential map
  let G : C(ℂ, {w : ℂ // w ≠ 0}) :=
    ⟨fun z => ⟨g ⟨(max 1 ‖z‖)⁻¹ • z, hmem z⟩, h0 _⟩, (hg.comp hproj).subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0
    (Complex.log (G 0 : ℂ)) (Subtype.ext (Complex.exp_log (G 0).2))
  have key : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1), ‖z‖ = 1 → g ⟨z, hz⟩ = exp (L z) := by
    intro z hz hz1
    have h1 : exp (L z) = g ⟨(max 1 ‖z‖)⁻¹ • z, hmem z⟩ :=
      congrArg Subtype.val (congrFun hL z)
    rw [h1]
    congr 1
    refine Subtype.ext ?_
    simp [hz1]
  -- the imaginary part of the lift takes the same value at two antipodal points of the circle
  obtain ⟨w, hw⟩ := Circle.exists_eq_neg_of_continuous (f := fun w : Circle => (L (w : ℂ)).im)
    (Complex.continuous_im.comp (L.continuous.comp continuous_subtype_val))
  have hwm : (w : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  refine ⟨⟨(w : ℂ), hwm⟩, Circle.norm_coe w, ?_⟩
  have h1 := key (w : ℂ) hwm (Circle.norm_coe w)
  have h2 : g (-⟨(w : ℂ), hwm⟩) = exp (L ((-w : Circle) : ℂ)) :=
    key ((-w : Circle) : ℂ) _ (Circle.norm_coe (-w))
  rw [h1, h2, exp_div_norm_exp, exp_div_norm_exp]
  exact congrArg (fun t : ℝ => exp (t * I)) hw

end Complex

/-- **The boundary circle of an embedded disc is not an arc.** Let `α` be continuous and
injective on a compact set `K` on which some continuous real function `ψ` is injective, as on an
interval. Then `α '' K` is not the image of the unit circle under a continuous injective map of
the closed unit disc of the complex plane into a Hausdorff space. -/
theorem Topology.image_unit_circle_ne_image_of_injOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {α : X → Y}
    (hα : ContinuousOn α K) (hαi : InjOn α K) {ψ : X → ℝ} (hψ : ContinuousOn ψ K)
    (hψi : InjOn ψ K) {e : closedBall (0 : ℂ) 1 → Y} (he : Continuous e)
    (hei : Function.Injective e) : e '' {z | ‖(z : ℂ)‖ = 1} ≠ α '' K := by
  intro heq
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous fun k : K => α k := continuousOn_iff_continuous_domRestrict.mp hα
  have hemb : Topology.IsClosedEmbedding fun k : K => α k :=
    hc.isClosedEmbedding (injOn_iff_injective.mp hαi)
  have hwm : ∀ w : Circle, (w : ℂ) ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hmem : ∀ w : Circle, e ⟨(w : ℂ), hwm w⟩ ∈ range fun k : K => α k := by
    intro w
    have h1 : e ⟨(w : ℂ), hwm w⟩ ∈ α '' K := heq ▸ mem_image_of_mem e (Circle.norm_coe w)
    obtain ⟨k, hk, hk'⟩ := h1
    exact ⟨⟨k, hk⟩, hk'⟩
  -- the circle, carried into `K` through the disc and composed with `ψ`
  have hγ : Continuous fun w : Circle =>
      ψ (hemb.isEmbedding.toHomeomorph.symm ⟨e ⟨(w : ℂ), hwm w⟩, hmem w⟩ : K) :=
    (continuousOn_iff_continuous_domRestrict.mp hψ).comp
      (hemb.isEmbedding.toHomeomorph.symm.continuous.comp
        ((he.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _))
  refine Circle.not_injective_of_continuous hγ fun w w' h => ?_
  have h1 := hψi (Subtype.coe_prop _) (Subtype.coe_prop _) h
  have h2 := hemb.isEmbedding.toHomeomorph.symm.injective (Subtype.ext h1)
  have h3 := hei (congrArg Subtype.val h2)
  exact Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) h3)
