/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Basic
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse

/-!
# Lifting smoothness through a cut map

A cut map `j : S₁ → S` (`Skein.IsCutMap`) is an immersion of surfaces with boundary, also at the
boundary points, where the inverse function theorem of open sets is not available.  This file
collects what the local inverses of such a map, smooth up to the boundary
(`Manifold.HalfSpace.exists_contMDiffOn_leftInverse`), give for lifts: a continuous lift of a
smooth map is smooth, on any set; and the inverse of a cut map off the wall is smooth.

## Main results

* `Skein.contMDiffOn_of_comp`: a continuous map into `S₁` whose composite with an immersion of
  surfaces with boundary is smooth on a set is smooth on this set.
* `Skein.IsCutMap.exists_leftInverse`: the inverse of a cut map off the wall is smooth, up to
  the boundary.
* `Skein.exists_isOpen_isPreconnected_diff_boundary`: a point of a surface has arbitrarily small
  open neighbourhoods whose points off the boundary form a preconnected set.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **A continuous lift of a smooth map through an immersion is smooth.**  Let `j : S₁ → S` be a
smooth map of surfaces with boundary whose differential is injective at every point, boundary
points included.  A map `g` into `S₁` which is continuous on a set and whose composite with `j`
is smooth on this set is smooth on this set: near a point `g` is the composite of `j ∘ g` with a
local inverse of `j`, smooth within the image of a neighbourhood. -/
theorem contMDiffOn_of_comp {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {j : S₁ → S} (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j x)) {g : M → S₁} {s : Set M}
    (hc : ContinuousOn g s) (h : ContMDiffOn J (𝓡∂ 2) ∞ (j ∘ g) s) :
    ContMDiffOn J (𝓡∂ 2) ∞ g s := by
  intro m hm
  have hbij : Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j (g m)) := by
    set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) j (g m) with hA
    exact ⟨hd (g m), (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 (hd (g m))⟩
  obtain ⟨U, g₁, hUo, hxU, -, hleft, hsm⟩ :=
    Manifold.HalfSpace.exists_contMDiffOn_leftInverse hj hbij Filter.univ_mem
  have hmem : s ∩ g ⁻¹' U ∈ 𝓝[s] m :=
    Filter.inter_mem self_mem_nhdsWithin ((hc m hm).preimage_mem_nhdsWithin (hUo.mem_nhds hxU))
  have h1 : ContMDiffWithinAt J (𝓡∂ 2) ∞ (g₁ ∘ (j ∘ g)) (s ∩ g ⁻¹' U) m :=
    ContMDiffWithinAt.comp m (hsm (j (g m)) ⟨g m, hxU, rfl⟩) ((h m hm).mono inter_subset_left)
      fun m' hm' => ⟨g m', hm'.2, rfl⟩
  have h2 : ContMDiffWithinAt J (𝓡∂ 2) ∞ g (s ∩ g ⁻¹' U) m :=
    h1.congr (fun m' hm' => (hleft (g m') hm'.2).symm) (hleft (g m) hxU).symm
  exact h2.mono_of_mem_nhdsWithin hmem

/-- **The inverse of a cut map off the wall is smooth, up to the boundary.**  Off the wall a cut
map is a closed continuous bijection onto the complement of the wall, so its inverse is
continuous there, and smooth because the cut map is an immersion. -/
theorem IsCutMap.exists_leftInverse {j : S₁ → S} {W : Set S} (hj : IsCutMap j W) :
    ∃ g : S → S₁, ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ g Wᶜ ∧ ∀ x, j x ∉ W → g (j x) = x := by
  obtain ⟨g, hg⟩ := hj.surjective.hasRightInverse
  have hleft : ∀ x, j x ∉ W → g (j x) = x := fun x hx =>
    hj.eq_of_notMem_wall (hg (j x)) (by rw [hg (j x)]; exact hx)
  have hcont : ContinuousOn g Wᶜ := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨j '' C, hj.isClosedMap C hC, ?_⟩
    ext y
    constructor
    · rintro ⟨hyC, hyW⟩
      exact ⟨⟨g y, hyC, hg y⟩, hyW⟩
    · rintro ⟨⟨x, hxC, rfl⟩, hyW⟩
      refine ⟨?_, hyW⟩
      change g (j x) ∈ C
      rw [hleft x hyW]
      exact hxC
  exact ⟨g, contMDiffOn_of_comp hj.contMDiff hj.injective_mfderiv hcont
    (contMDiffOn_id.congr fun y _ => hg y), hleft⟩

/-- A point of a surface has arbitrarily small open neighbourhoods whose points off the boundary
form a preconnected set: at a boundary point, a half-disc of a chart without its diameter. -/
theorem exists_isOpen_isPreconnected_diff_boundary (x : S₁) {O : Set S₁} (hO : O ∈ 𝓝 x) :
    ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U \ (𝓡∂ 2).boundary S₁) := by
  obtain ⟨B, hBo, hxB, hBO, hpre⟩ :=
    Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) x hO
  refine ⟨B, hBO, hBo, hxB, ?_⟩
  rwa [sdiff_eq, ModelWithCorners.compl_boundary]

end Skein
