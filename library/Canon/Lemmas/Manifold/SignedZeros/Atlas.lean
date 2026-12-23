/-
Smooth maps and Jacobian signs in an oriented family of charts.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Signs of zeros in an oriented family of charts

A manifold is given here by a chart at every point, with smooth changes of coordinates that keep
the orientation.  A zero of a map to the model space has a sign, that of the Jacobian determinant
in any of these charts.

## Main definitions

* `SignedZeros.IsOrientedAtlas κ`: the charts `κ x` overlap smoothly and keep the orientation.
* `SignedZeros.SmoothAt κ f x`: the map `f` is smooth at `x`.
* `SignedZeros.jacobianSign κ f x`: the sign of the Jacobian determinant of `f` at `x`.
* `SignedZeros.count κ f K`: the number of zeros of `f` in `K`, with signs.

## Main results

* `SignedZeros.IsOrientedAtlas.smoothAt_iff`, `SignedZeros.IsOrientedAtlas.sign_det`: smoothness and
  the sign may be read in every chart.
* `SignedZeros.IsOrientedAtlas.exists_bump`: bump functions.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable {Y : Type*} {φ ψ : OpenPartialHomeomorph X E} {f g : X → Y} {x : X}

omit [NormedSpace ℝ E] in
/-- Composition with an inverse chart respects germs. -/
theorem eventuallyEq_comp_symm (hx : x ∈ φ.source) (h : f =ᶠ[𝓝 x] g) :
    f ∘ φ.symm =ᶠ[𝓝 (φ x)] g ∘ φ.symm :=
  (φ.tendsto_symm hx).eventually h

omit [NormedSpace ℝ E] in
/-- Change of the chart, for germs of maps. -/
theorem comp_symm_eventuallyEq (f : X → Y) (hx : x ∈ φ.source) (hy : x ∈ ψ.source) :
    f ∘ φ.symm =ᶠ[𝓝 (φ x)] (f ∘ ψ.symm) ∘ (ψ ∘ φ.symm) := by
  filter_upwards [(φ.tendsto_symm hx).eventually (ψ.open_source.mem_nhds hy)] with p hp
  simp [ψ.left_inv hp]

end

/-- The charts `κ x` at the points `x` overlap smoothly and keep the orientation. -/
structure IsOrientedAtlas (κ : X → OpenPartialHomeomorph X E) : Prop where
  mem_source (x : X) : x ∈ (κ x).source
  contDiffAt {x y z : X} : z ∈ (κ x).source → z ∈ (κ y).source →
    ContDiffAt ℝ ∞ (κ y ∘ (κ x).symm) (κ x z)
  det_pos {x y z : X} : z ∈ (κ x).source → z ∈ (κ y).source →
    0 < (fderiv ℝ (κ y ∘ (κ x).symm) (κ x z)).det

variable (κ : X → OpenPartialHomeomorph X E)

/-- The map `f` is smooth at `x`, in the chart there. -/
def SmoothAt (f : X → F) (x : X) : Prop :=
  ContDiffAt ℝ ∞ (f ∘ (κ x).symm) (κ x x)

/-- The sign of the Jacobian determinant of `f` at `x`, in the chart there. -/
def jacobianSign (f : X → E) (x : X) : ℤ :=
  SignType.sign (fderiv ℝ (f ∘ (κ x).symm) (κ x x)).det

/-- The number of zeros of `f` in `K`, with the signs of the Jacobian determinants. -/
def count (f : X → E) (K : Set X) : ℤ :=
  ∑ᶠ x ∈ K ∩ f ⁻¹' {0}, jacobianSign κ f x

variable {κ} {f g : X → F} {x x₀ : X}

namespace IsOrientedAtlas

variable (hκ : IsOrientedAtlas κ)
include hκ

/-- Smoothness may be tested in any chart. -/
theorem smoothAt_iff (hx : x ∈ (κ x₀).source) :
    SmoothAt κ f x ↔ ContDiffAt ℝ ∞ (f ∘ (κ x₀).symm) (κ x₀ x) := by
  have key : ∀ {y z : X}, x ∈ (κ y).source → x ∈ (κ z).source →
      ContDiffAt ℝ ∞ (f ∘ (κ y).symm) (κ y x) → ContDiffAt ℝ ∞ (f ∘ (κ z).symm) (κ z x) := by
    intro y z hy hz h
    refine ContDiffAt.congr_of_eventuallyEq ?_ (comp_symm_eventuallyEq f hz hy)
    refine ContDiffAt.comp (κ z x) ?_ (hκ.contDiffAt hz hy)
    rwa [Function.comp_apply, (κ z).left_inv hz]
  exact ⟨key (hκ.mem_source x) hx, key hx (hκ.mem_source x)⟩

/-- Smoothness depends on the germ only. -/
theorem smoothAt_congr (h : f =ᶠ[𝓝 x] g) : SmoothAt κ f x ↔ SmoothAt κ g x :=
  ⟨fun hf => hf.congr_of_eventuallyEq (eventuallyEq_comp_symm (hκ.mem_source x) h.symm),
    fun hg => hg.congr_of_eventuallyEq (eventuallyEq_comp_symm (hκ.mem_source x) h)⟩

/-- Smooth maps are continuous. -/
theorem continuousAt (h : SmoothAt κ f x) : ContinuousAt f x := by
  refine ((h.continuousAt).comp ((κ x).continuousAt (hκ.mem_source x))).congr ?_
  filter_upwards [(κ x).open_source.mem_nhds (hκ.mem_source x)] with y hy
  simp [(κ x).left_inv hy]

/-- The sign of a zero depends on the germ only. -/
theorem jacobianSign_congr {f g : X → E} (h : f =ᶠ[𝓝 x] g) :
    jacobianSign κ f x = jacobianSign κ g x := by
  rw [jacobianSign, jacobianSign, (eventuallyEq_comp_symm (hκ.mem_source x) h).fderiv_eq]

/-- The sign may be read in any chart. -/
theorem sign_det {f : X → E} (hf : SmoothAt κ f x) (hx : x ∈ (κ x₀).source) :
    (SignType.sign (fderiv ℝ (f ∘ (κ x₀).symm) (κ x₀ x)).det : ℤ) = jacobianSign κ f x := by
  have hx' := hκ.mem_source x
  have hp : (κ x ∘ (κ x₀).symm) (κ x₀ x) = κ x x := by
    rw [Function.comp_apply, (κ x₀).left_inv hx]
  have h1 : DifferentiableAt ℝ (f ∘ (κ x).symm) ((κ x ∘ (κ x₀).symm) (κ x₀ x)) := by
    rw [hp]
    exact hf.differentiableAt (by simp)
  have h2 := (hκ.contDiffAt hx hx').differentiableAt (n := ∞) (by simp)
  have hmul : (fderiv ℝ (f ∘ (κ x₀).symm) (κ x₀ x)).det =
      (fderiv ℝ (f ∘ (κ x).symm) (κ x x)).det * (fderiv ℝ (κ x ∘ (κ x₀).symm) (κ x₀ x)).det := by
    rw [(comp_symm_eventuallyEq f hx hx').fderiv_eq, fderiv_comp _ h1 h2, hp]
    exact map_mul LinearMap.det _ _
  rw [hmul, sign_mul, sign_pos (hκ.det_pos hx hx'), mul_one, jacobianSign]

/-- **Bump functions**: near every point, supported in a small ball in the chart there. -/
theorem exists_bump [T2Space X] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r)
    (h : closedBall (κ x₀ x₀) r ⊆ (κ x₀).target) :
    ∃ ρ : X → ℝ, (∀ x, SmoothAt κ ρ x) ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝 x₀, ρ x = 1) ∧
      ∀ x ∉ (κ x₀).symm '' closedBall (κ x₀ x₀) (r / 2), ρ x = 0 := by
  classical
  let b : ContDiffBump (κ x₀ x₀) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hb : closedBall (κ x₀ x₀) (r / 2) ⊆ (κ x₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans h
  let L := (κ x₀).symm '' closedBall (κ x₀ x₀) (r / 2)
  have hL : IsClosed L := ((isCompact_closedBall _ _).image_of_continuousOn
    ((κ x₀).continuousOn_symm.mono hb)).isClosed
  let ρ : X → ℝ := (κ x₀).source.indicator fun x => b (κ x₀ x)
  have hin : ∀ x ∈ (κ x₀).source, ρ x = b (κ x₀ x) := fun x hx => indicator_of_mem hx _
  have hout : ∀ x ∉ (κ x₀).source, ρ x = 0 := fun x hx => indicator_of_notMem hx _
  have hρ : ∀ x ∉ L, ρ x = 0 := fun x hx => by
    by_cases hxs : x ∈ (κ x₀).source
    · rw [hin x hxs]
      refine b.zero_of_le_dist (le_of_not_gt fun hlt => hx ⟨κ x₀ x, ?_, (κ x₀).left_inv hxs⟩)
      exact mem_closedBall.2 hlt.le
    · exact hout x hxs
  refine ⟨ρ, fun x => ?_, fun x => ?_, ?_, hρ⟩
  · by_cases hx : x ∈ L
    · obtain ⟨p, hp, rfl⟩ := hx
      have hps := (κ x₀).map_target (hb hp)
      refine (hκ.smoothAt_iff hps).2 (b.contDiffAt.congr_of_eventuallyEq ?_)
      rw [(κ x₀).right_inv (hb hp)]
      filter_upwards [(κ x₀).open_target.mem_nhds (hb hp)] with q hq
      rw [Function.comp_apply, hin _ ((κ x₀).map_target hq), (κ x₀).right_inv hq]
    · refine (hκ.smoothAt_congr (g := fun _ => (0 : ℝ)) ?_).2 contDiffAt_const
      filter_upwards [hL.isOpen_compl.mem_nhds hx] with y hy using hρ y hy
  · by_cases hxs : x ∈ (κ x₀).source
    · rw [hin x hxs]
      exact ⟨b.nonneg, b.le_one⟩
    · simp [hout x hxs]
  · have h0 := hκ.mem_source x₀
    filter_upwards [(κ x₀).open_source.mem_nhds h0,
      ((κ x₀).continuousAt h0).eventually (b.eventuallyEq_one)] with x hx hx'
    rw [hin x hx]
    exact hx'

end IsOrientedAtlas

end SignedZeros
