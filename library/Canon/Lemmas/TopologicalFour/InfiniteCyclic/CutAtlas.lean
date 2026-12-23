/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Subdomain
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.SlabComplement

/-!
# The slab complement is a smooth manifold with boundary

The open part lies in the open ball; at radius `1/2` over the open set `W` the space is the side
`r ≤ 1/2` of a hypersurface.

## Main results

* `TopologicalFour.InfiniteCyclic.contDiff_radialChart`,
  `TopologicalFour.InfiniteCyclic.contDiffOn_radialChart_symm`: radial coordinates are smooth.
* `TopologicalFour.InfiniteCyclic.exists_subdomainChart_slabComplement`: the flattening charts,
  which give the structure by `Manifold.SubdomainChart.chartedSpace`.
* `TopologicalFour.InfiniteCyclic.isBoundaryPoint_slabComplement_iff`: the boundary is
  `W × {1/2}`.
-/

open Set Metric Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic

/-- Radial coordinates are smooth. -/
theorem contDiff_radialChart : ContDiff ℝ ∞ radialChart :=
  contDiff_snd.smul (contDiff_coe_stereoInv.comp contDiff_fst)

/-- The inverse of the radial coordinates is smooth. -/
theorem contDiffOn_radialChart_symm : ContDiffOn ℝ ∞ radialChart.symm radialChart.target := by
  intro y hy
  have hn : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => ‖z‖) y := contDiffAt_norm ℝ hy.1
  have hu : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => ‖z‖⁻¹ • z) y :=
    (hn.inv (norm_ne_zero_iff.2 hy.1)).smul contDiffAt_id
  have hc : ∀ j : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z j) (‖y‖⁻¹ • y) :=
    fun j => (contDiff_euclidean.1 contDiff_id j).contDiffAt
  have hp : ContDiffAt ℝ ∞ stereoProj (‖y‖⁻¹ • y) := by
    refine ((contDiffAt_const.sub (hc 3)).inv (sub_ne_zero.2 (Ne.symm hy.2))).smul ?_
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact ((ContDiffAt.comp (f := fun z : EuclideanSpace ℝ (Fin 4) => ‖z‖⁻¹ • z) y hp hu).prodMk
    hn).contDiffWithinAt

/-- The depth below the radius `1/2`, then the point of space. -/
def depthCoord : EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun q := !₂[1 / 2 - q.2, q.1 0, q.1 1, q.1 2]
  invFun z := (!₂[z 1, z 2, z 3], 1 / 2 - z 0)
  left_inv q := by
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i <;> simp
  right_inv z := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {δ : ℝ} {F C Z W : Set (EuclideanSpace ℝ (Fin 3))}

/-- In radial coordinates over `W`, up to the top of the slab, the space is the side `r ≤ 1/2`. -/
theorem radialChart_mem_slabComplement_iff_le (hδ : 0 < δ) (hδ1 : 1 / 2 + δ < 1) (hWZ : W ⊆ Z)
    {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hx : x ∈ W) (hr : 0 < r) (hr1 : r < 1 / 2 + δ) :
    radialChart (x, r) ∈ slabComplement δ F C Z W ↔ r ≤ 1 / 2 := by
  refine ⟨fun h => not_lt.1 fun hlt => ?_, fun hle => ?_⟩
  · linarith [((radialChart_mem_slabComplement_iff hlt).1 h).2.2 (hWZ hx)]
  refine ⟨by rw [mem_ofPred_eq, norm_radialChart x hr.le]; linarith, ?_⟩
  rintro ⟨⟨⟨x', r'⟩, h, he⟩, hn⟩
  have hr' : 1 / 2 ≤ r' := by
    rcases h with (h | h) | h
    exacts [h.2, h.2.1, (show r' = 1 / 2 from h.2).ge]
  obtain ⟨rfl, rfl⟩ := radialChart_injOn (by linarith) hr he
  exact hn ⟨(x', r'), ⟨hx, le_antisymm hle hr'⟩, rfl⟩

/-- Off `W × {1/2}` the space is open in space of four dimensions. -/
theorem exists_isOpen_subset_slabComplement (hF : IsCompact F) (hC : IsCompact C)
    (hZ : IsCompact Z) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ slabComplement δ F C Z W)
    (hyW : y ∉ radialChart '' (W ×ˢ {1 / 2})) :
    ∃ O, IsOpen O ∧ y ∈ O ∧ O ⊆ slabComplement δ F C Z W := by
  set D := radialChart '' (C ×ˢ Icc (1 / 2) 1 ∪ Z ×ˢ Icc (1 / 2) (1 / 2 + δ) ∪ F ×ˢ {1 / 2})
    with hD
  have hDc : IsCompact D := (((hC.prod isCompact_Icc).union (hZ.prod isCompact_Icc)).union
    (hF.prod isCompact_singleton)).image_of_continuousOn
      contDiff_radialChart.continuous.continuousOn
  refine ⟨ball 0 1 \ D, isOpen_ball.sdiff hDc.isClosed,
    ⟨mem_ball_zero_iff.2 hy.1, fun hyD => ?_⟩, fun z hz => ⟨mem_ball_zero_iff.1 hz.1, ?_⟩⟩
  · refine hy.2 ⟨?_, hyW⟩
    exact image_mono (union_subset_union_left _ (union_subset_union_left _
      (prod_mono le_rfl Icc_subset_Ici_self))) hyD
  · rintro ⟨⟨⟨x, r⟩, (⟨hx, hr : 1 / 2 ≤ r⟩ | h) | h, rfl⟩, -⟩
    · have h1 := mem_ball_zero_iff.1 hz.1
      rw [norm_radialChart x (by linarith)] at h1
      exact hz.2 ⟨(x, r), Or.inl (Or.inl ⟨hx, hr, h1.le⟩), rfl⟩
    · exact hz.2 ⟨(x, r), Or.inl (Or.inr h), rfl⟩
    · exact hz.2 ⟨(x, r), Or.inr h, rfl⟩

/-- The chart at the boundary: the depth below the radius `1/2`, over the radii below the top of
the slab. -/
def depthChart (hδ : 0 < δ) (hδ1 : 1 / 2 + δ < 1) (hW : IsOpen W) (hWZ : W ⊆ Z) :
    Manifold.SubdomainChart 4 (slabComplement δ F C Z W) where
  toFlat := (radialChart.symm.trans ((OpenPartialHomeomorph.refl _).restrOpen _
    (hW.prod isOpen_Iio (t := Iio (1 / 2 + δ : ℝ))))).trans depthCoord.toOpenPartialHomeomorph
  contMDiffOn := by
    rw [contMDiffOn_iff_contDiffOn]
    have h : ContDiff ℝ ∞ depthCoord := by
      rw [contDiff_euclidean]
      intro i
      have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1 j :=
        contDiff_euclidean.1 contDiff_fst
      fin_cases i
      · exact contDiff_const.sub contDiff_snd
      exacts [hc 0, hc 1, hc 2]
    exact h.comp_contDiffOn (contDiffOn_radialChart_symm.mono fun y hy => hy.1.1)
  contMDiffOn_symm := by
    rw [contMDiffOn_iff_contDiffOn]
    have h : ContDiff ℝ ∞ depthCoord.symm := by
      have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
        fun j => contDiff_euclidean.1 contDiff_id j
      refine ContDiff.prodMk ?_ (contDiff_const.sub (hc 0))
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact hc 1
      · exact hc 2
      · exact hc 3
    exact (contDiff_radialChart.comp h).contDiffOn
  mem_iff y hy := by
    obtain ⟨⟨h1 : y ∈ radialChart.target, -, h2 : (radialChart.symm y).1 ∈ W,
      h3 : (radialChart.symm y).2 < 1 / 2 + δ⟩, -⟩ := hy
    have h0 : 0 < (radialChart.symm y).2 := (radialChart.map_target h1).2
    have key := radialChart_mem_slabComplement_iff_le (F := F) (C := C) hδ hδ1 hWZ h2 h0 h3
    rw [show radialChart ((radialChart.symm y).1, (radialChart.symm y).2) = y from
      radialChart.right_inv h1] at key
    exact key.trans sub_nonneg.symm

/-- The points of the boundary chart. -/
theorem mem_source_depthChart (hδ : 0 < δ) (hδ1 : 1 / 2 + δ < 1) (hW : IsOpen W) (hWZ : W ⊆ Z)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ W) {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2 + δ) :
    radialChart (x, r) ∈ (depthChart (F := F) (C := C) hδ hδ1 hW hWZ).toFlat.source ∧
      (depthChart (F := F) (C := C) hδ hδ1 hW hWZ).toFlat (radialChart (x, r)) 0 = 1 / 2 - r := by
  have h1 : (x, r) ∈ radialChart.source := ⟨mem_univ _, hr⟩
  have h2 : radialChart.symm (radialChart (x, r)) = (x, r) := radialChart.left_inv h1
  exact ⟨by simp [depthChart, radialChart.map_source h1, h2, hx, show r < 2⁻¹ + δ by linarith],
    by simp [depthChart, h2, depthCoord]⟩

/-- **A cut complement inside the open ball is a smooth manifold with boundary**: each point has
a chart that flattens it. -/
theorem exists_subdomainChart_slabComplement (hδ : 0 < δ) (hδ1 : 1 / 2 + δ < 1)
    (hF : IsCompact F) (hC : IsCompact C)
    (hZ : IsCompact Z) (hW : IsOpen W) (hWZ : W ⊆ Z) (y : slabComplement δ F C Z W) :
    ∃ c : Manifold.SubdomainChart 4 (slabComplement δ F C Z W),
      (y : EuclideanSpace ℝ (Fin 4)) ∈ c.toFlat.source := by
  by_cases hy : (y : EuclideanSpace ℝ (Fin 4)) ∈ radialChart '' (W ×ˢ {1 / 2})
  · obtain ⟨⟨x, r⟩, ⟨hx, hr : r = 1 / 2⟩, he⟩ := hy
    exact ⟨depthChart hδ hδ1 hW hWZ,
      he ▸ (mem_source_depthChart hδ hδ1 hW hWZ hx (by linarith) (by linarith)).1⟩
  · obtain ⟨O, hO, hyO, hOM⟩ := exists_isOpen_subset_slabComplement hF hC hZ y.2 hy
    exact Manifold.SubdomainChart.exists_of_mem_interior (mem_interior.2 ⟨O, hOM, hO, hyO⟩)

/-- **The boundary of a cut complement** is `W × {1/2}`. -/
theorem isBoundaryPoint_slabComplement_iff (hδ : 0 < δ) (hδ1 : 1 / 2 + δ < 1)
    (hF : IsCompact F) (hC : IsCompact C)
    (hZ : IsCompact Z) (hW : IsOpen W) (hWZ : W ⊆ Z) (y : slabComplement δ F C Z W) :
    letI := Manifold.SubdomainChart.chartedSpace
      (exists_subdomainChart_slabComplement hδ hδ1 hF hC hZ hW hWZ)
    (𝓡∂ 4).IsBoundaryPoint y ↔
      (y : EuclideanSpace ℝ (Fin 4)) ∈ radialChart '' (W ×ˢ {1 / 2}) := by
  have h := exists_subdomainChart_slabComplement hδ hδ1 hF hC hZ hW hWZ
  let _ := Manifold.SubdomainChart.chartedSpace h
  refine ⟨fun hb => by_contra fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨O, hO, hyO, hOM⟩ := exists_isOpen_subset_slabComplement hF hC hZ y.2 hy
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint y).1
      (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior h
        (mem_interior.2 ⟨O, hOM, hO, hyO⟩)) hb
  · obtain ⟨⟨x, r⟩, ⟨hx, hr : r = 1 / 2⟩, he⟩ := hy
    have hs := mem_source_depthChart (F := F) (C := C) hδ hδ1 hW hWZ hx (r := r) (by linarith)
      (by linarith)
    rw [he] at hs
    rw [Manifold.SubdomainChart.isBoundaryPoint_iff h (depthChart hδ hδ1 hW hWZ) y hs.1, hs.2, hr,
      sub_self]

end TopologicalFour.InfiniteCyclic
