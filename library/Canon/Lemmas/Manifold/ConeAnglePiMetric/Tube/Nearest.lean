/-
Nearest points of a closed subset of a Euclidean space, and the weight of a tube.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nearest points

The point chosen nearest to `x` in a closed set is at the distance of the set, it is the only
such point wherever the choice is differentiable, and it only depends on the part of the set
near `x`.

## Main results

* `Manifold.ConeTube.eq_nearest_of_differentiableAt`: differentiability implies uniqueness.
* `Manifold.ConeTube.IsTubePoint.eventually_unique`: uniqueness holds near a tube point.
* `Manifold.ConeTube.coneTerm_eq_zero`: the cone term vanishes away from the set.
-/

open Metric Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S T : Set E} {x y : E} {ε : ℝ}

/-- The chosen nearest point of a nonempty closed set is a nearest point. -/
theorem nearest_spec (hc : IsClosed S) (hne : S.Nonempty) (x : E) :
    nearest S x ∈ S ∧ dist x (nearest S x) = infDist x S :=
  Classical.epsilon_spec (p := fun y => y ∈ S ∧ dist x y = infDist x S) <| by
    obtain ⟨y, hy, h⟩ := hc.exists_infDist_eq_dist hne x
    exact ⟨y, hy, h.symm⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A point within the infimal distance of all points of `S` is the nearest one if that is
unique. -/
theorem nearest_eq (hy : y ∈ S) (hxy : dist x y = infDist x S)
    (hu : ∀ z ∈ S, dist x z = infDist x S → z = y) : nearest S x = y := by
  have h := Classical.epsilon_spec (p := fun z => z ∈ S ∧ dist x z = infDist x S) ⟨y, hy, hxy⟩
  exact hu _ h.1 h.2

/-- The weight is `1` up to half the radius. -/
theorem tubeWeight_eq_one (hε : 0 < ε) {d : ℝ} (hd : d ≤ ε / 2) : tubeWeight ε d = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hε]
  linarith

/-- The weight is `0` from three quarters of the radius on. -/
theorem tubeWeight_eq_zero (hε : 0 < ε) {d : ℝ} (hd : 3 * ε / 4 ≤ d) : tubeWeight ε d = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, le_div_iff₀ hε]
  linarith

/-- The weight is smooth in the distance. -/
theorem contDiff_tubeWeight (ε : ℝ) : ContDiff ℝ ∞ (tubeWeight ε) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))

/-- Three quarters of the radius away from the set the cone term vanishes. -/
theorem coneTerm_eq_zero (hε : 0 < ε) (h : 3 * ε / 4 ≤ infDist x S) : coneTerm S ε x = 0 := by
  ext v w
  simp [coneTerm, tubeWeight_eq_zero hε h]

/-- Where a choice of nearest point is differentiable the nearest point is unique. -/
theorem eq_nearest_of_differentiableAt (hc : IsClosed S) (hne : S.Nonempty)
    (hd : DifferentiableAt ℝ (nearest S) x) (hy : y ∈ S) (hxy : dist x y = infDist x S) :
    y = nearest S x := by
  set N := nearest S x
  set L := fderiv ℝ (nearest S) x
  have hN : HasFDerivAt (nearest S) L x := hd.hasFDerivAt
  have hmin : ∀ u, ‖x - N‖ ^ 2 ≤ ‖x - nearest S u‖ ^ 2 := fun u => by
    have h := (nearest_spec hc hne x).2.trans_le (infDist_le_dist_of_mem
      (nearest_spec hc hne u).1)
    rw [dist_eq_norm, dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have h1 := IsLocalMin.hasFDerivAt_eq_zero
    (f := fun u => ‖x - nearest S u‖ ^ 2) (.of_forall hmin) ((hN.const_sub x).norm_sq)
  have h2 : HasFDerivAt (fun u => ‖u - y‖ ^ 2 - ‖u - nearest S u‖ ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E) -
        2 • (innerSL ℝ (x - N)).comp (ContinuousLinearMap.id ℝ E - L)) x :=
    ((hasFDerivAt_id x).sub_const y).norm_sq.sub ((hasFDerivAt_id x).sub hN).norm_sq
  have hge : ∀ u, ‖x - y‖ ^ 2 - ‖x - N‖ ^ 2 ≤ ‖u - y‖ ^ 2 - ‖u - nearest S u‖ ^ 2 := fun u => by
    have e : ‖x - y‖ = ‖x - N‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, hxy, (nearest_spec hc hne x).2]
    have h := (nearest_spec hc hne u).2.trans_le (infDist_le_dist_of_mem hy)
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [e]
    nlinarith [norm_nonneg (u - nearest S u), norm_nonneg (u - y)]
  have h3 := IsLocalMin.hasFDerivAt_eq_zero
    (f := fun u => ‖u - y‖ ^ 2 - ‖u - nearest S u‖ ^ 2) (.of_forall hge) h2
  have key : ∀ v, inner ℝ (x - y) v = inner ℝ (x - N) v := fun v => by
    have e1 := congrArg (fun f : E →L[ℝ] ℝ => f v) h1
    have e3 := congrArg (fun f : E →L[ℝ] ℝ => f v) h3
    simp [N] at e1 e3
    rw [inner_sub_left, inner_sub_left]
    linarith
  have := ext_inner_right ℝ key
  exact sub_right_injective this

/-- Near a tube point the nearest point is unique. -/
theorem IsTubePoint.eventually_unique (h : IsTubePoint S x) (hc : IsClosed S) :
    ∀ᶠ u in 𝓝 x, ∀ z ∈ S, dist u z = infDist u S → z = nearest S u := by
  filter_upwards [(h.2.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with u hu
  exact fun z hz hzu => eq_nearest_of_differentiableAt hc ⟨z, hz⟩
    (hu.differentiableAt (by simp)) hz hzu

omit [FiniteDimensional ℝ E] in
/-- Sets that agree near `y` have the same span of velocities there. -/
theorem tangentSpan_congr (h : ∀ᶠ u in 𝓝 y, u ∈ S ↔ u ∈ T) :
    tangentSpan S y = tangentSpan T y := by
  refine congrArg (Submodule.span ℝ) (Set.ext fun v => ?_)
  constructor <;> rintro ⟨γ, h0, hd, hγ⟩ <;> refine ⟨γ, h0, hd, ?_⟩ <;>
    filter_upwards [hγ, (show Tendsto γ (𝓝 0) (𝓝 y) from h0 ▸ hd.continuousAt).eventually h]
      with r hr hiff
  exacts [hiff.1 hr, hiff.2 hr]

/-- Sets that agree near `y` have the same normal projection there. -/
theorem normalProj_congr (h : ∀ᶠ u in 𝓝 y, u ∈ S ↔ u ∈ T) : normalProj S y = normalProj T y := by
  simp only [normalProj, tangentSpan_congr h]

end Manifold.ConeTube
