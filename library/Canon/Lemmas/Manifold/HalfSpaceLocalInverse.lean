/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.InverseWithin
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Local inverses of maps between manifolds with boundary

A smooth map between manifolds with boundary of the same dimension whose differential at a
point is bijective has a smooth local inverse, also when the point is a boundary point, and
whether or not the map sends it to a boundary point: the inverse is defined on the image of a
neighbourhood of the point and is smooth within that image, which need not be a neighbourhood
of the image point.  When two boundary arcs of a surface are glued, this gives the inverse of
the gluing map on either side of the seam, smooth up to the seam.

In a chart the map is smooth within a closed half-space.  It agrees there with a map of the
whole space that is strictly differentiable at the point
(`Manifold.HalfSpace.exists_hasStrictFDerivAt_eqOn`), so it is injective near the point with a
continuous inverse, and the inverse is smooth within the image by
`ContDiffOn.of_leftInverse`.

## Main results

* `Manifold.HalfSpace.exists_contDiffOn_leftInverse`: the local inverse in a half-space.
* `Manifold.HalfSpace.exists_contMDiffOn_leftInverse`: the local inverse on manifolds.
* `Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior`: every point has small open
  neighbourhoods whose interior points form a preconnected set.
* `Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr`: the differential of a function vanishes
  at a local extremum in the interior.
-/

open scoped Topology ContDiff Manifold
open Filter Set

namespace Manifold.HalfSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A local inverse at a point of a closed half-space.**  Let `φ` be smooth within the part of
the closed half-space `{u | 0 ≤ ℓ u}` in an open set `D`, with invertible derivative at a point
`u₀` of it, which may lie on the bounding hyperplane.  Then `φ` has a left inverse on a
neighbourhood of `u₀` in the half-space which is smooth within the image of that
neighbourhood. -/
theorem exists_contDiffOn_leftInverse [CompleteSpace E] (ℓ : E →L[ℝ] ℝ) {e₀ : E}
    (he₀ : ℓ e₀ = 1) {φ : E → F} {D : Set E} (hD : IsOpen D) {u₀ : E} (hu₀D : u₀ ∈ D)
    (hu₀ : 0 ≤ ℓ u₀) (hφ : ContDiffOn ℝ ∞ φ (D ∩ {u | 0 ≤ ℓ u})) {A : E ≃L[ℝ] F}
    (hA : HasFDerivWithinAt φ (A : E →L[ℝ] F) (D ∩ {u | 0 ≤ ℓ u}) u₀) :
    ∃ (O : Set E) (g : F → E), IsOpen O ∧ u₀ ∈ O ∧ O ⊆ D ∧
      (∀ u ∈ O, 0 ≤ ℓ u → g (φ u) = u) ∧ ContDiffOn ℝ ∞ g (φ '' (O ∩ {u | 0 ≤ ℓ u})) := by
  set s₀ : Set E := {u | 0 ≤ ℓ u} with hs₀
  have hconv : Convex ℝ s₀ := convex_halfSpace_ge ℓ.toLinearMap.isLinear 0
  have hopen : IsOpen {u : E | 0 < ℓ u} := isOpen_lt continuous_const ℓ.continuous
  have hint : (interior s₀).Nonempty := by
    have hsub : {u : E | 0 < ℓ u} ⊆ s₀ := fun u (hu : 0 < ℓ u) => hu.le
    refine ⟨u₀ + e₀, interior_maximal hsub hopen ?_⟩
    change 0 < ℓ (u₀ + e₀)
    rw [map_add, he₀]
    exact add_pos_of_nonneg_of_pos hu₀ zero_lt_one
  have hud₀ : UniqueDiffOn ℝ s₀ := uniqueDiffOn_convex hconv hint
  have hud : ∀ {O : Set E}, IsOpen O → UniqueDiffOn ℝ (O ∩ s₀) := fun hO => by
    rw [inter_comm]
    exact hud₀.inter hO
  have hmem : D ∩ s₀ ∈ 𝓝[s₀] u₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hu₀D)) self_mem_nhdsWithin
  have hφ1 : ContDiffWithinAt ℝ 1 φ s₀ u₀ :=
    ((hφ u₀ ⟨hu₀D, hu₀⟩).of_le (by simp)).mono_of_mem_nhdsWithin hmem
  have hA' : HasFDerivWithinAt φ (A : E →L[ℝ] F) s₀ u₀ := hA.mono_of_mem_nhdsWithin hmem
  obtain ⟨ψ, hψ, hψφ, -⟩ := exists_hasStrictFDerivAt_eqOn ℓ he₀ hu₀ hφ1 hA'
  set Θ := hψ.toOpenPartialHomeomorph ψ with hΘ
  have hΘcoe : ⇑Θ = ψ := hψ.toOpenPartialHomeomorph_coe
  -- the derivative stays invertible near `u₀`
  obtain ⟨W, hWo, hu₀W, hW⟩ : ∃ W, IsOpen W ∧ u₀ ∈ W ∧ ∀ z ∈ W ∩ (D ∩ s₀),
      fderivWithin ℝ φ (D ∩ s₀) z ∈ Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    have hcont : ContinuousWithinAt (fderivWithin ℝ φ (D ∩ s₀)) (D ∩ s₀) u₀ :=
      (hφ.continuousOn_fderivWithin (hud hD) (by simp)) u₀ ⟨hu₀D, hu₀⟩
    have h1 := hcont.preimage_mem_nhdsWithin
      ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := F)).mem_nhds
        ⟨A, (hA.fderivWithin ((hud hD) u₀ ⟨hu₀D, hu₀⟩)).symm⟩)
    obtain ⟨W, hWo, hu₀W, hWs⟩ := mem_nhdsWithin.1 h1
    exact ⟨W, hWo, hu₀W, fun z hz => hWs hz⟩
  set O : Set E := Θ.source ∩ D ∩ W with hO
  have hOo : IsOpen O := (Θ.open_source.inter hD).inter hWo
  have hOD : O ⊆ D := fun u hu => hu.1.2
  have hleft : ∀ u ∈ O, 0 ≤ ℓ u → Θ.symm (φ u) = u := by
    intro u hu hu0
    rw [← hψφ u hu0, ← hΘcoe]
    exact Θ.left_inv hu.1.1
  refine ⟨O, Θ.symm, hOo, ⟨⟨hψ.mem_toOpenPartialHomeomorph_source, hu₀D⟩, hu₀W⟩, hOD, hleft, ?_⟩
  refine ContDiffOn.of_leftInverse (f := φ) (s := O ∩ s₀)
    (hφ.mono (inter_subset_inter_left _ hOD)) (hud hOo) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨B, hB⟩ := hW u ⟨hu.1.2, hOD hu.1, hu.2⟩
    refine ⟨B, ?_⟩
    rw [hB]
    exact ((hφ.differentiableOn (by simp) u ⟨hOD hu.1, hu.2⟩).hasFDerivWithinAt).mono
      (inter_subset_inter_left _ hOD)
  · refine Θ.continuousOn_symm.mono ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [← hψφ u hu.2, ← hΘcoe]
    exact Θ.map_source hu.1.1.1
  · rintro _ ⟨u, hu, rfl⟩
    rw [hleft u hu.1 hu.2]
    exact hu
  · rintro _ ⟨u, hu, rfl⟩
    rw [hleft u hu.1 hu.2]

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- **A local inverse of a map between manifolds with boundary.**  A smooth map between manifolds
with boundary of the same dimension whose differential at a point `x` is bijective has, on a
neighbourhood `U` of `x`, a left inverse that is smooth within the image of `U`.  The point `x`
may be a boundary point, and the image of `U` need not be a neighbourhood of the image point. -/
theorem exists_contMDiffOn_leftInverse {f : M → N} (hf : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f) {x : M}
    (hbij : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x)) {U₀ : Set M} (hU₀ : U₀ ∈ 𝓝 x) :
    ∃ (U : Set M) (g : N → M), IsOpen U ∧ x ∈ U ∧ U ⊆ U₀ ∧ (∀ w ∈ U, g (f w) = w) ∧
      ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ g (f '' U) := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ) with he₀
  have hℓe₀ : ℓ e₀ = 1 := by simp [hℓ, he₀]
  have hrange : Set.range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  have hnonneg : ∀ w : M, 0 ≤ ℓ (extChartAt (𝓡∂ n) x w) := by
    intro w
    have h : extChartAt (𝓡∂ n) x w ∈ Set.range (𝓡∂ n) := Set.mem_range_self _
    rw [hrange] at h
    exact h
  set e := extChartAt (𝓡∂ n) x with he
  set κ := extChartAt (𝓡∂ n) (f x) with hκ
  set c := chartAt (EuclideanHalfSpace n) x with hc
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    writtenInExtChartAt (𝓡∂ n) (𝓡∂ n) x f with hφ
  set u₀ : EuclideanSpace ℝ (Fin n) := e x with hu₀
  have hφapp : ∀ u, φ u = κ (f (e.symm u)) := fun u => rfl
  have hesymm : e.symm u₀ = x := extChartAt_to_inv x
  have hfc : Continuous f := hf.continuous
  set Q : Set M := f ⁻¹' κ.source ∩ interior U₀ with hQ
  have hQo : IsOpen Q := ((isOpen_extChartAt_source (f x)).preimage hfc).inter isOpen_interior
  have hxQ : x ∈ Q := ⟨mem_extChartAt_source (f x), mem_interior_iff_mem_nhds.2 hU₀⟩
  set O' : Set (EuclideanSpace ℝ (Fin n)) := (𝓡∂ n).symm ⁻¹' (c.target ∩ c.symm ⁻¹' Q) with hO'
  have hO'o : IsOpen O' := (c.isOpen_inter_preimage_symm hQo).preimage (𝓡∂ n).continuous_symm
  have hO't : ∀ u ∈ O', 0 ≤ ℓ u → u ∈ e.target ∧ e.symm u ∈ Q := by
    intro u hu hu0
    refine ⟨?_, hu.2⟩
    rw [he, extChartAt_target]
    exact ⟨hu.1, by rw [hrange]; exact hu0⟩
  have hu₀O' : u₀ ∈ O' := by
    have h := mem_extChartAt_target (I := 𝓡∂ n) x
    rw [extChartAt_target] at h
    refine ⟨h.1, ?_⟩
    change e.symm u₀ ∈ Q
    rw [hesymm]
    exact hxQ
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        mfderiv (𝓡∂ n) (𝓡∂ n) f x :=
    ⟨ContinuousLinearEquiv.ofBijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  have hsub : O' ∩ {u | 0 ≤ ℓ u} ⊆ Set.range (𝓡∂ n) := fun u hu => by
    rw [hrange]
    exact hu.2
  have hφD : ContDiffOn ℝ ∞ φ (O' ∩ {u | 0 ≤ ℓ u}) :=
    ((contMDiff_iff.1 hf).2 x (f x)).mono fun u hu =>
      ⟨(hO't u hu.1 hu.2).1, (hO't u hu.1 hu.2).2.1⟩
  have hd : HasFDerivWithinAt φ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (O' ∩ {u | 0 ≤ ℓ u}) u₀ := by
    rw [hA]
    exact (((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2).mono hsub
  obtain ⟨O, g₀, hOo, hu₀O, hOO', hleft, hsm⟩ :=
    exists_contDiffOn_leftInverse ℓ hℓe₀ hO'o hu₀O' (hnonneg x) hφD hd
  have hUQ : ∀ w ∈ e.source ∩ e ⁻¹' O, w ∈ Q := by
    intro w hw
    have h := (hO't (e w) (hOO' hw.2) (hnonneg w)).2
    rwa [e.left_inv hw.1] at h
  have hκf : ∀ w ∈ e.source ∩ e ⁻¹' O, κ (f w) = φ (e w) := by
    intro w hw
    rw [hφapp, e.left_inv hw.1]
  refine ⟨e.source ∩ e ⁻¹' O, fun z => e.symm (g₀ (κ z)), isOpen_extChartAt_preimage' x hOo,
    ⟨mem_extChartAt_source x, hu₀O⟩, fun w hw => interior_subset (hUQ w hw).2, fun w hw => ?_, ?_⟩
  · change e.symm (g₀ (κ (f w))) = w
    rw [hκf w hw, hleft _ hw.2 (hnonneg w), e.left_inv hw.1]
  · have h1 : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ κ
        (f '' (e.source ∩ e ⁻¹' O)) := by
      refine (contMDiffOn_extChartAt (x := f x)).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      have h := (hUQ w hw).1
      rwa [mem_preimage, hκ, extChartAt_source] at h
    have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g₀
        (φ '' (O ∩ {u | 0 ≤ ℓ u})) := hsm.contMDiffOn
    have h3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ e.symm e.target :=
      contMDiffOn_extChartAt_symm x
    have h4 : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun z => g₀ (κ z))
        (f '' (e.source ∩ e ⁻¹' O)) := by
      refine h2.comp h1 ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨e w, ⟨hw.2, hnonneg w⟩, (hκf w hw).symm⟩
    refine h3.comp h4 ?_
    rintro _ ⟨w, hw, rfl⟩
    change g₀ (κ (f w)) ∈ e.target
    rw [hκf w hw, hleft _ hw.2 (hnonneg w)]
    exact e.map_source hw.1

/-- Every neighbourhood of a point of a smooth manifold modelled on a half-space contains an
open neighbourhood of the point whose interior points form a preconnected set: a half-ball in
a chart. -/
theorem exists_isOpen_isPreconnected_inter_interior (x : M) {U₀ : Set M} (hU₀ : U₀ ∈ 𝓝 x) :
    ∃ B : Set M, IsOpen B ∧ x ∈ B ∧ B ⊆ U₀ ∧ IsPreconnected (B ∩ (𝓡∂ n).interior M) := by
  set e := extChartAt (𝓡∂ n) x with he
  set u₀ : EuclideanSpace ℝ (Fin n) := e x with hu₀
  have hsrc : ∀ w, w ∈ e.source → w ∈ (chartAt (EuclideanHalfSpace n) x).source := by
    intro w hw
    rwa [he, extChartAt_source] at hw
  have hrange : Set.range (𝓡∂ n) = {u | 0 ≤ u 0} := range_modelWithCornersEuclideanHalfSpace n
  have hnonneg : ∀ w : M, 0 ≤ e w 0 := by
    intro w
    have h : e w ∈ Set.range (𝓡∂ n) := Set.mem_range_self _
    rw [hrange] at h
    exact h
  have hint : ∀ w ∈ e.source, ((𝓡∂ n).IsInteriorPoint w ↔ 0 < e w 0) := by
    intro w hw
    rw [(𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint,
      isBoundaryPoint_iff_extChartAt_apply_zero (hsrc w hw)]
    exact ⟨fun h => lt_of_le_of_ne (hnonneg w) (Ne.symm h), fun h => h.ne'⟩
  obtain ⟨r₁, hr₁, hball₁⟩ : ∃ r > 0, Metric.ball u₀ r ∩ Set.range (𝓡∂ n) ⊆ e.target :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin x)
  obtain ⟨r₂, hr₂, hball₂⟩ : ∃ r > 0, Metric.ball u₀ r ⊆ e.symm ⁻¹' U₀ := by
    refine Metric.mem_nhds_iff.1 ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_)
    rw [extChartAt_to_inv]
    exact hU₀
  set r := min r₁ r₂ with hr
  have hrpos : 0 < r := lt_min hr₁ hr₂
  set P : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball u₀ r ∩ {u | 0 < u 0} with hP
  have hPt : P ⊆ e.target := fun u hu =>
    hball₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hu.1, by
      rw [hrange]
      exact (show 0 < u 0 from hu.2).le⟩
  have hPconv : Convex ℝ P := by
    refine (convex_ball u₀ r).inter ?_
    have : {u : EuclideanSpace ℝ (Fin n) | 0 < u 0} =
        {u | 0 < EuclideanSpace.proj (0 : Fin n) u} := rfl
    rw [this]
    exact convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin n)).toLinearMap.isLinear 0
  refine ⟨e.source ∩ e ⁻¹' Metric.ball u₀ r, isOpen_extChartAt_preimage' x Metric.isOpen_ball,
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hrpos⟩, fun w hw => ?_, ?_⟩
  · have h := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hw.2)
    rwa [mem_preimage, e.left_inv hw.1] at h
  · have heq : (e.source ∩ e ⁻¹' Metric.ball u₀ r) ∩ (𝓡∂ n).interior M = e.symm '' P := by
      ext w
      constructor
      · rintro ⟨⟨hws, hwb⟩, hwi⟩
        exact ⟨e w, ⟨hwb, (hint w hws).1 hwi⟩, e.left_inv hws⟩
      · rintro ⟨u, hu, rfl⟩
        have hus : e.symm u ∈ e.source := e.map_target (hPt hu)
        have hue : e (e.symm u) = u := e.right_inv (hPt hu)
        refine ⟨⟨hus, ?_⟩, (hint _ hus).2 ?_⟩
        · rw [mem_preimage, hue]
          exact hu.1
        · rw [hue]
          exact hu.2
    rw [heq]
    exact hPconv.isPreconnected.image _ ((continuousOn_extChartAt_symm x).mono hPt)

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- A real function on a manifold with boundary which is differentiable at an interior point
where it has a local extremum has zero differential there. -/
theorem mfderiv_eq_zero_of_isLocalExtr {g : M → ℝ} {p : M} (hp : (𝓡∂ n).IsInteriorPoint p)
    (hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ) g p) (hext : IsLocalExtr g p) :
    mfderiv (𝓡∂ n) 𝓘(ℝ) g p = 0 := by
  have h1 : mfderiv (𝓡∂ n) 𝓘(ℝ) g p =
      fderivWithin ℝ (g ∘ (extChartAt (𝓡∂ n) p).symm) (Set.range (𝓡∂ n))
        (extChartAt (𝓡∂ n) p p) := hg.mfderiv
  rw [h1, fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hp)]
  refine IsLocalExtr.fderiv_eq_zero
    (IsLocalExtr.comp_continuous ?_ (continuousAt_extChartAt_symm p))
  rw [extChartAt_to_inv]
  exact hext

end Manifold.HalfSpace
