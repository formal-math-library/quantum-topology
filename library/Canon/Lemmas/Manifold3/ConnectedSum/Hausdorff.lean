/-
A space glued from two punctured spaces along the inversion of a punctured ball is Hausdorff.
-/
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Gluing along the inversion keeps the Hausdorff property

Let `i₁ : E → M` and `i₂ : E → N` be two balls in Hausdorff spaces.  Suppose that `P` is covered
by two open pieces `U₁` and `U₂`, the first embedded in `M` without the centre of the first ball
and the second in `N` without the centre of the second ball, and that the two pieces overlap in
the punctured balls, matched by the inversion in the unit sphere.  Then `P` is Hausdorff
(`t2Space_of_inversion`): a point of `U₁` that comes near to the centre of the first ball leaves
the second one.
-/

open Metric Set

namespace Manifold3

variable {E M N P : Type*}

/-- Two points of an open piece that is embedded in a Hausdorff space have disjoint
neighbourhoods. -/
theorem exists_isOpen_disjoint_of_injOn [TopologicalSpace P] [TopologicalSpace M] [T2Space M]
    {U : Set P} {k : P → M} (hU : IsOpen U) (hk : ContinuousOn k U) (hinj : InjOn k U) {p q : P}
    (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) :
    ∃ V W : Set P, IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ q ∈ W ∧ Disjoint V W := by
  obtain ⟨V, W, hV, hW, hpV, hqW, hd⟩ := t2_separation fun h => hpq (hinj hp hq h)
  exact ⟨U ∩ k ⁻¹' V, U ∩ k ⁻¹' W, hk.isOpen_inter_preimage hU hV,
    hk.isOpen_inter_preimage hU hW, ⟨hp, hpV⟩, ⟨hq, hqW⟩,
    disjoint_left.2 fun r hr hr' => disjoint_left.1 hd hr.2 hr'.2⟩

/-- A point of one piece that does not lie in the other piece lies outside the ball. -/
theorem notMem_range_of_notMem [Zero E] {U₁ U₂ : Set P} {k : P → M} {i : E → M}
    (hk : BijOn k U₁ {i 0}ᶜ) (hinter : i '' {0}ᶜ ⊆ k '' (U₁ ∩ U₂)) {p : P} (hp : p ∈ U₁)
    (hp' : p ∉ U₂) :
    k p ∉ range i := by
  rintro ⟨x, hx⟩
  by_cases h0 : x = 0
  · subst h0
    exact hk.mapsTo hp hx.symm
  · obtain ⟨q, hq, hqx⟩ := hinter ⟨x, h0, hx⟩
    exact hp' (hk.injOn hq.1 hp hqx ▸ hq.2)

/-- A space that is glued from two Hausdorff spaces without a point along the inversion of a
punctured ball is Hausdorff. -/
theorem t2Space_of_inversion [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    [TopologicalSpace P]
    {i₁ : E → M} {i₂ : E → N} {U₁ U₂ : Set P} {k₁ : P → M} {k₂ : P → N}
    (hi₁ : Continuous i₁) (hi₂ : Continuous i₂)
    (hU₁ : IsOpen U₁) (hc₁ : ContinuousOn k₁ U₁) (hk₁ : BijOn k₁ U₁ {i₁ 0}ᶜ)
    (hU₂ : IsOpen U₂) (hc₂ : ContinuousOn k₂ U₂) (hk₂ : BijOn k₂ U₂ {i₂ 0}ᶜ)
    (hcover : U₁ ∪ U₂ = univ) (hinter : k₁ '' (U₁ ∩ U₂) = i₁ '' {0}ᶜ)
    (hinv : ∀ p ∈ U₁ ∩ U₂, ∀ x : E, k₁ p = i₁ x →
      k₂ p = i₂ (EuclideanGeometry.inversion 0 1 x)) : T2Space P := by
  have hinter₂ : i₂ '' {0}ᶜ ⊆ k₂ '' (U₂ ∩ U₁) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : EuclideanGeometry.inversion (0 : E) 1 y ≠ 0 := by
      simpa [EuclideanGeometry.inversion_eq_center'] using hy
    obtain ⟨p, hp, hpy⟩ : i₁ (EuclideanGeometry.inversion 0 1 y) ∈ k₁ '' (U₁ ∩ U₂) :=
      hinter ▸ ⟨_, hy', rfl⟩
    exact ⟨p, hp.symm, by
      rw [hinv p hp _ hpy, EuclideanGeometry.inversion_inversion _ one_ne_zero]⟩
  have hopen₁ : IsOpen (U₁ ∩ k₁ ⁻¹' (i₁ '' closedBall 0 1)ᶜ) :=
    hc₁.isOpen_inter_preimage hU₁ ((isCompact_closedBall 0 1).image hi₁).isClosed.isOpen_compl
  have hopen₂ : IsOpen (U₂ ∩ k₂ ⁻¹' (i₂ '' closedBall 0 1)ᶜ) :=
    hc₂.isOpen_inter_preimage hU₂ ((isCompact_closedBall 0 1).image hi₂).isClosed.isOpen_compl
  have hdisj : Disjoint (U₁ ∩ k₁ ⁻¹' (i₁ '' closedBall 0 1)ᶜ)
      (U₂ ∩ k₂ ⁻¹' (i₂ '' closedBall 0 1)ᶜ) := by
    refine disjoint_left.2 fun r hr hr' => ?_
    obtain ⟨x, hx0, hx⟩ : k₁ r ∈ i₁ '' {0}ᶜ := hinter ▸ ⟨r, ⟨hr.1, hr'.1⟩, rfl⟩
    have h1 : 1 < ‖x‖ := by
      by_contra h
      exact hr.2 ⟨x, by simpa using h, hx⟩
    refine hr'.2 ⟨_, ?_, (hinv r ⟨hr.1, hr'.1⟩ x hx.symm).symm⟩
    have h2 := EuclideanGeometry.dist_inversion_center (0 : E) x 1
    rw [dist_zero_right, dist_zero_right, one_pow, one_div] at h2
    rw [mem_closedBall_zero_iff, h2]
    exact inv_le_one_of_one_le₀ h1.le
  have hmem : ∀ p ∈ U₁, p ∉ U₂ → p ∈ U₁ ∩ k₁ ⁻¹' (i₁ '' closedBall 0 1)ᶜ := fun p hp hp' =>
    ⟨hp, fun h => notMem_range_of_notMem hk₁ hinter.ge hp hp' (image_subset_range _ _ h)⟩
  have hmem₂ : ∀ p ∈ U₂, p ∉ U₁ → p ∈ U₂ ∩ k₂ ⁻¹' (i₂ '' closedBall 0 1)ᶜ := fun p hp hp' =>
    ⟨hp, fun h => notMem_range_of_notMem hk₂ hinter₂ hp hp' (image_subset_range _ _ h)⟩
  have hor : ∀ p, p ∈ U₁ ∨ p ∈ U₂ := fun p => by simp [← mem_union, hcover]
  refine ⟨fun p q hpq => ?_⟩
  by_cases hp : p ∈ U₁
  · by_cases hq : q ∈ U₁
    · exact exists_isOpen_disjoint_of_injOn hU₁ hc₁ hk₁.injOn hp hq hpq
    · have hq₂ := (hor q).resolve_left hq
      by_cases hp₂ : p ∈ U₂
      · exact exists_isOpen_disjoint_of_injOn hU₂ hc₂ hk₂.injOn hp₂ hq₂ hpq
      · exact ⟨_, _, hopen₁, hopen₂, hmem p hp hp₂, hmem₂ q hq₂ hq, hdisj⟩
  · have hp₂ := (hor p).resolve_left hp
    by_cases hq₂ : q ∈ U₂
    · exact exists_isOpen_disjoint_of_injOn hU₂ hc₂ hk₂.injOn hp₂ hq₂ hpq
    · exact ⟨_, _, hopen₂, hopen₁, hmem₂ p hp₂ hp, hmem q ((hor q).resolve_right hq₂) hq₂,
        hdisj.symm⟩

end Manifold3
