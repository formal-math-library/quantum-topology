/-
Regions of space with smooth frontier are manifolds.
-/
import Canon.Lemmas.Links2.Manifold.DomainInterior
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface
import Canon.Manifold.ModelChangeEuclidean

/-!
# Regions with smooth frontier

A closed connected subset of space whose frontier is a closed surface, and which has an interior
point, is a smooth 3-manifold with this surface as its boundary.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.exists_isManifold_of_frontier`: such a set is a manifold.
* `ComparisonTheorems.RegularNeighbourhood.exists_isManifold_of_frontier_eq_union`: the same for a set
  with a frontier in two parts.
* `ComparisonTheorems.RegularNeighbourhood.exists_isManifold_of_isHypersurface`: a closed surface in space
  is a manifold with empty boundary.
-/

open Filter Function Manifold FurtherNotions Set Topology
open scoped ContDiff

namespace ComparisonTheorems.RegularNeighbourhood

section Sides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E}

/-- Near a regular point of its frontier a closed set is one side of the frontier or lies in it. -/
theorem exists_side {f : E → ℝ} {p : E} (hC : IsClosed C) (hp : p ∈ frontier C)
    (hf : ContDiffAt ℝ ∞ f p) (hdf : fderiv ℝ f p ≠ 0)
    (hfr : ∀ᶠ x in 𝓝 p, x ∈ frontier C ↔ f x = 0) :
    (∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ x in 𝓝 p, x ∈ C ↔ 0 ≤ σ * f x) ∨ ∀ᶠ x in 𝓝 p, x ∈ C → x ∈ frontier C := by
  obtain ⟨R, hR, hRf, hpos, hneg⟩ := exists_isPreconnected_sides hfr hf hdf
  have side : ∀ A ⊆ R, IsPreconnected A → (∀ x ∈ A, f x ≠ 0) → A ⊆ interior C ∨ A ⊆ Cᶜ :=
    fun A hA hAc hA0 => hAc.subset_or_subset isOpen_interior hC.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) fun x hx => by
        by_contra! h
        exact hA0 x hx ((hRf (hA hx)).1 ((hC.frontier_eq ▸ ⟨not_not.1 fun h' => h (.inr h'),
          fun h' => h (.inl h')⟩ : x ∈ frontier C)))
  have hfrC : ∀ x ∈ R, f x = 0 → x ∈ C := fun x hx h => hC.frontier_subset ((hRf hx).2 h)
  rcases side _ inter_subset_left hpos fun x hx => ne_of_gt hx.2 with h1 | h1 <;>
    rcases side _ inter_subset_left hneg fun x hx => ne_of_lt hx.2 with h2 | h2
  · refine absurd (mem_interior_iff_mem_nhds.2 (mem_of_superset hR fun x hx => ?_)) hp.2
    rcases lt_trichotomy (f x) 0 with h | h | h
    · exact interior_subset (h2 ⟨hx, h⟩)
    · exact hfrC x hx h
    · exact interior_subset (h1 ⟨hx, h⟩)
  · refine .inl ⟨1, one_ne_zero, mem_of_superset hR fun x hx => ?_⟩
    show x ∈ C ↔ 0 ≤ 1 * f x
    rw [one_mul]
    refine ⟨fun h => not_lt.1 fun h' => h2 ⟨hx, h'⟩ h, fun h => ?_⟩
    exact h.eq_or_lt.elim (fun h => hfrC x hx h.symm) fun h => interior_subset (h1 ⟨hx, h⟩)
  · refine .inl ⟨-1, by norm_num, mem_of_superset hR fun x hx => ?_⟩
    show x ∈ C ↔ 0 ≤ -1 * f x
    rw [neg_one_mul, neg_nonneg]
    refine ⟨fun h => not_lt.1 fun h' => h1 ⟨hx, h'⟩ h, fun h => ?_⟩
    exact h.eq_or_lt.elim (hfrC x hx) fun h => interior_subset (h2 ⟨hx, h⟩)
  · refine .inr (mem_of_superset hR fun x hx hxC => (hRf hx).2 ?_)
    by_contra! h
    exact h.lt_or_gt.elim (fun h => h2 ⟨hx, h⟩ hxC) fun h => h1 ⟨hx, h⟩ hxC

/-- Near every point of its frontier a closed connected set with an interior point and with smooth
frontier is given by a regular inequality. -/
theorem exists_regular_inequality (hC : IsClosed C) (hc : IsPreconnected C)
    (hi : (interior C).Nonempty) (hfr : IsHypersurface (frontier C)) {p : E}
    (hp : p ∈ frontier C) : ∃ (O : Set E) (F : E → ℝ), IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ F O ∧
      fderiv ℝ F p ≠ 0 ∧ ∀ y ∈ O, y ∈ C ↔ 0 ≤ F y := by
  have hside : ∀ p ∈ frontier C, (∃ (O : Set E) (F : E → ℝ), IsOpen O ∧ p ∈ O ∧
      ContDiffOn ℝ ∞ F O ∧ (∀ y ∈ O, fderiv ℝ F y ≠ 0) ∧ (∀ y ∈ O, y ∈ frontier C ↔ F y = 0) ∧
        ∀ y ∈ O, y ∈ C ↔ 0 ≤ F y) ∨ ∀ᶠ x in 𝓝 p, x ∈ C → x ∈ frontier C := fun p hp => by
    obtain ⟨U, f, hU, hpU, hf, hz, hdf⟩ := hfr p hp
    refine (exists_side hC hp (hf.contDiffAt (hU.mem_nhds hpU)) hdf
      (mem_of_superset (hU.mem_nhds hpU) hz)).imp_left fun ⟨σ, hσ, h⟩ => ?_
    obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 h
    have hUd : IsOpen (U ∩ fderiv ℝ f ⁻¹' {0}ᶜ) := (hf.continuousOn_fderiv_of_isOpen hU
      (by simp)).isOpen_inter_preimage hU isOpen_compl_singleton
    refine ⟨U ∩ fderiv ℝ f ⁻¹' {0}ᶜ ∩ V, fun x => σ * f x, hUd.inter hVo, ⟨⟨hpU, hdf⟩, hpV⟩,
      contDiffOn_const.mul (hf.mono fun x hx => hx.1.1), fun y hy => ?_, fun y hy => ?_,
      fun y hy => hV y hy.2⟩
    · rw [fderiv_const_mul ((hf.contDiffAt (hU.mem_nhds hy.1.1)).differentiableAt (by simp))]
      exact smul_ne_zero hσ hy.1.2
    · rw [hz y hy.1.1, mul_eq_zero, or_iff_right hσ]
  -- the points near which `C` lies in its frontier form an open and closed part of `C`
  have key : C ⊆ interior (Cᶜ ∪ frontier C) ∨
      C ⊆ interior (Cᶜ ∪ (interior (Cᶜ ∪ frontier C))ᶜ) := by
    refine isPreconnected_iff_subset_of_disjoint.1 hc _ _ isOpen_interior isOpen_interior
      (fun x hx => ?_) (eq_empty_of_forall_notMem fun x hx =>
        (interior_subset hx.2.2).elim (fun h => h hx.1) fun h => h hx.2.1)
    by_cases hxf : x ∈ frontier C
    · rcases hside x hxf with ⟨O, F, hO, hxO, -, hdF, hF0, hFC⟩ | h
      · refine .inr (mem_interior_iff_mem_nhds.2 (mem_of_superset (hO.mem_nhds hxO) fun y hy => ?_))
        refine or_iff_not_imp_left.2 fun hyC hyi => hdF y hy (IsLocalMax.fderiv_eq_zero ?_)
        have hyC : y ∈ C := not_not.1 hyC
        have hy0 : F y = 0 := (hF0 y hy).1 ((interior_subset hyi).resolve_left fun h => h hyC)
        filter_upwards [hO.mem_nhds hy, isOpen_interior.mem_nhds hyi] with z hz hzi
        rw [hy0]
        by_contra! h
        exact h.ne' ((hF0 z hz).1 ((interior_subset hzi).resolve_left fun h' =>
          h' ((hFC z hz).2 h.le)))
      · exact .inl (mem_interior_iff_mem_nhds.2 (mem_of_superset h fun y hy => by
          by_cases h : y ∈ C
          exacts [.inr (hy h), .inl h]))
    · refine .inr (mem_interior_iff_mem_nhds.2 (mem_of_superset
        (isClosed_frontier.isOpen_compl.mem_nhds hxf) fun y hy => or_iff_not_imp_left.2
          fun hyC hyi => hy ((interior_subset hyi).resolve_left hyC)))
  have hkey := key.resolve_left fun h => by
    obtain ⟨x, hx⟩ := hi
    exact ((interior_subset (h (interior_subset hx))).resolve_left fun h' =>
      h' (interior_subset hx)).2 hx
  obtain ⟨O, F, hO, hpO, hF, hdF, -, hFC⟩ := (hside p hp).resolve_right fun h =>
    (interior_subset (hkey (hC.frontier_subset hp))).elim (fun h' => h' (hC.frontier_subset hp))
      fun h' => h' (mem_interior_iff_mem_nhds.2 (mem_of_superset h fun y hy => by
          by_cases h : y ∈ C
          exacts [.inr (hy h), .inl h]))
  exact ⟨O, F, hO, hpO, hF, hdF p hpO, hFC⟩

end Sides

variable {C S T : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A region of space with smooth frontier is a manifold.** -/
theorem exists_isManifold_of_frontier (hC : IsClosed C) (hc : IsPreconnected C)
    (hi : (interior C).Nonempty) (hfr : IsHypersurface (frontier C)) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) C) (_ : IsManifold (𝓡∂ 3) ∞ C),
      (𝓡∂ 3).boundary C = {x : C | (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier C} := by
  have hmem : ∀ x : C, (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier C ↔
      (x : EuclideanSpace ℝ (Fin 3)) ∉ interior C := fun x => by
    rw [hC.frontier_eq, Set.mem_sdiff, and_iff_right x.2]
  have h : ∀ x : C, ∃ c : DomainChart (𝓡∂ 3) C, (x : EuclideanSpace ℝ (Fin 3)) ∈ c.source :=
    fun x => by
      by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ interior C
      · exact DomainChart.exists_of_mem_interior finrank_euclideanSpace_fin hx
      · obtain ⟨O, F, hO, hxO, hF, hdF, hFC⟩ :=
          exists_regular_inequality hC hc hi hfr ((hmem x).2 hx)
        exact DomainChart.exists_of_regular finrank_euclideanSpace_fin hO hxO hF hdF hFC
  let _ := DomainChart.chartedSpace h
  refine ⟨_, DomainChart.isManifold h, Set.ext fun x => ?_⟩
  refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).trans ?_
  exact (Published2.DomainInterior.isInteriorPoint_iff_mem_interior h rfl x).not.trans (hmem x).symm

/-- The union of two disjoint closed surfaces is one. -/
theorem isHypersurface_union (hS : IsClosed S) (hT : IsClosed T) (hd : Disjoint S T)
    (hSh : IsHypersurface S) (hTh : IsHypersurface T) : IsHypersurface (S ∪ T) := by
  have h : ∀ {S T : Set (EuclideanSpace ℝ (Fin 3))}, IsClosed T → Disjoint S T → IsHypersurface S →
      ∀ p ∈ S, ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U ∧
        p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ (∀ x ∈ U, x ∈ S ∪ T ↔ f x = 0) ∧ fderiv ℝ f p ≠ 0 :=
    fun hT hd hSh p hp => by
      obtain ⟨U, f, hU, hpU, hf, hz, hdf⟩ := hSh p hp
      exact ⟨U \ _, f, hU.sdiff hT, ⟨hpU, disjoint_left.1 hd hp⟩, hf.mono sdiff_subset,
        fun x hx => (or_iff_left hx.2).trans (hz x hx.1), hdf⟩
  rintro p (hp | hp)
  · exact h hT hd hSh p hp
  · exact union_comm T S ▸ h hS hd.symm hTh p hp

/-- A region of space whose frontier consists of two closed surfaces is a manifold with these as its
boundary. -/
theorem exists_isManifold_of_frontier_eq_union (hC : IsClosed C) (hc : IsPreconnected C)
    (hfr : frontier C = S ∪ T) (hd : Disjoint S T) (hS : IsClosed S) (hT : IsClosed T)
    (hSn : S.Nonempty) (hTn : T.Nonempty) (hSh : IsHypersurface S) (hTh : IsHypersurface T) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) C) (_ : IsManifold (𝓡∂ 3) ∞ C),
      (𝓡∂ 3).boundary C = {x : C | (x : EuclideanSpace ℝ (Fin 3)) ∈ S ∪ T} := by
  have hSTC : S ∪ T ⊆ C := hfr ▸ hC.frontier_subset
  refine hfr ▸ exists_isManifold_of_frontier hC hc (nonempty_iff_ne_empty.2 fun h => ?_)
    (hfr ▸ isHypersurface_union hS hT hd hSh hTh)
  rw [hC.frontier_eq, h, sdiff_empty] at hfr
  obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.1 hc S T hS hT hfr.subset
    (hSn.mono fun x hx => ⟨hSTC (.inl hx), hx⟩) (hTn.mono fun x hx => ⟨hSTC (.inr hx), hx⟩)
  exact disjoint_left.1 hd hx.1 hx.2

/-- **A closed surface in space is a manifold with empty boundary.** -/
theorem exists_isManifold_of_isHypersurface (hS : IsClosed S) (hSh : IsHypersurface S) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S),
      (𝓡∂ 2).boundary S = ∅ := by
  obtain ⟨G, hG⟩ := hSh.exists_isSubmersiveLevelSet hS
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + Module.finrank ℝ ℝ := by simp
  let _ := hG.chartedSpace hE
  have := hG.isManifold hE
  have hb : (𝓡∂ 2).boundary (OverHalfSpace 2 S) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  exact ⟨_, OverHalfSpace.instIsManifold 2 S, hb⟩

end ComparisonTheorems.RegularNeighbourhood
