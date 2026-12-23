/-
The levels off the knot in a slab of a flow that keeps it.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.LevelGraph
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PuncturedSurface

/-!
# Levels off the knot

The projection along a flow that keeps a knot carries the levels of its slab, off the knot, onto
one another. So when one level is a connected closed surface with
finitely many points of the knot, every level off the knot has free fundamental groups.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.levelOffEquiv`

## Main results

* `Manifold3.SeifertIsotopy.isFreeGroup_levelOff`
* `Manifold3.SeifertIsotopy.pathConnectedSpace_levelOff`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {c d t t' : ℝ}

/-- The projection between two levels off the knot. -/
def Thin.IsKnotFlow.levelOffEquiv (hΘ : IsKnotFlow h γ Θ c d) (hh : Continuous h)
    (ht : t ∈ Icc c d) (ht' : t' ∈ Icc c d) : LevelOff h γ t ≃ₜ LevelOff h γ t' where
  toFun x := ⟨⟨levelProj h Θ t' x.1, hΘ.height_levelProj ht' (x.1.2.symm ▸ ht)⟩,
    fun hm => x.2 ((hΘ.levelProj_mem_range_iff ht' (x.1.2.symm ▸ ht)).1 hm)⟩
  invFun x := ⟨⟨levelProj h Θ t x.1, hΘ.height_levelProj ht (x.1.2.symm ▸ ht')⟩,
    fun hm => x.2 ((hΘ.levelProj_mem_range_iff ht (x.1.2.symm ▸ ht')).1 hm)⟩
  left_inv x := Subtype.ext (Subtype.ext (by
    show levelProj h Θ t (levelProj h Θ t' x.1) = x.1
    rw [hΘ.levelProj_levelProj ht' (x.1.2.symm ▸ ht), levelProj_of_eq hΘ.map_zero x.1.2]))
  right_inv x := Subtype.ext (Subtype.ext (by
    show levelProj h Θ t' (levelProj h Θ t x.1) = x.1
    rw [hΘ.levelProj_levelProj ht (x.1.2.symm ▸ ht'), levelProj_of_eq hΘ.map_zero x.1.2]))
  continuous_toFun := (((hΘ.continuous_levelProj hh).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := (((hΘ.continuous_levelProj hh).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

/-- **A level off the knot has free fundamental groups** if some level of the slab is a connected
closed surface with finitely many points of the knot. -/
theorem isFreeGroup_levelOff [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (hΘ : IsKnotFlow h γ Θ c d) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {ta : ℝ}
    (hta : ta ∈ Icc c d) (hreg : ∀ y, h y = ta → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    [ConnectedSpace {y : M // h y = ta}]
    (hfin : {y : {y : M // h y = ta} | (y : M) ∈ range γ}.Finite)
    (hne : {y : {y : M // h y = ta} | (y : M) ∈ range γ}.Nonempty)
    (ht : t ∈ Icc c d) (x : LevelOff h γ t) : IsFreeGroup (FundamentalGroup (LevelOff h γ t) x) := by
  have : CompactSpace {y : M // h y = ta} := isCompact_iff_compactSpace.1
    ((isClosed_eq hh.continuous continuous_const : IsClosed {y | h y = ta}).isCompact)
  obtain ⟨_⟩ := exists_chartedSpace_level hh hreg
  let e : LevelOff h γ t ≃ₜ ↥((↑hfin.toFinset : Set {y : M // h y = ta})ᶜ) :=
    (hΘ.levelOffEquiv hh.continuous ht hta).trans
      (Homeomorph.setCongr (by rw [Set.Finite.coe_toFinset]; rfl))
  have : IsFreeGroup (FundamentalGroup ↥((↑hfin.toFinset : Set {y : M // h y = ta})ᶜ) (e x)) :=
    isFreeGroup_compl_finset _ (by simpa using hne) _
  exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective _
    (FundamentalGroup.map_homeomorph_bijective e x)).symm

/-- **A level off the knot is path connected** under the same hypothesis. -/
theorem pathConnectedSpace_levelOff [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (hΘ : IsKnotFlow h γ Θ c d) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {ta : ℝ}
    (hta : ta ∈ Icc c d) (hreg : ∀ y, h y = ta → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    [ConnectedSpace {y : M // h y = ta}]
    (hfin : {y : {y : M // h y = ta} | (y : M) ∈ range γ}.Finite) (ht : t ∈ Icc c d) :
    PathConnectedSpace (LevelOff h γ t) := by
  set S := {y : M // h y = ta}
  obtain ⟨_⟩ := exists_chartedSpace_level hh hreg
  set s : Set S := {y | (y : M) ∈ range γ}
  have hcon : IsPreconnected sᶜ := by
    rw [compl_eq_univ_sdiff]
    exact Port.isPreconnected_diff_finite (E := Plane) (by simp [← Module.finrank_eq_rank])
      isOpen_univ isPreconnected_univ hfin
  have hne : sᶜ.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
    obtain ⟨y⟩ : Nonempty S := inferInstance
    have hS : (univ : Set S).Finite := hempty ▸ hfin
    have htarget : (chartAt Plane y).target.Finite := by
      rw [← (chartAt Plane y).image_source_eq_target]
      exact (hS.subset (subset_univ _)).image _
    exact (infinite_of_mem_nhds _ ((chartAt Plane y).open_target.mem_nhds
      ((chartAt Plane y).map_source (mem_chart_source Plane y)))) htarget
  let O : TopologicalSpace.Opens S := ⟨sᶜ, hfin.isClosed.isOpen_compl⟩
  have : LocallyPathConnectedSpace ↥O := ChartedSpace.locallyPathConnectedSpace Plane ↥O
  have : ConnectedSpace ↥O := isConnected_iff_connectedSpace.1 ⟨hne, hcon⟩
  have : PathConnectedSpace ↥O := pathConnectedSpace_iff_connectedSpace.2 this
  let e : ↥O ≃ₜ LevelOff h γ t :=
    (Homeomorph.setCongr (by rfl : (O : Set S) = {y : S | (y : M) ∉ range γ})).trans
      (hΘ.levelOffEquiv hh.continuous hta ht)
  exact e.surjective.pathConnectedSpace e.continuous

end Manifold3.SeifertIsotopy

end
