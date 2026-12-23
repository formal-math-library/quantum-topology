/-
Straightening a multicurve at the collars of the ends of a bundle of intervals.
-/
import Canon.Lemmas.Skein.RelFibred.CentreLine
import Canon.Lemmas.Skein.Relative.Shear.Model
import Canon.Lemmas.Skein.Relative.Rails.Charts
import Canon.Lemmas.Manifold.IBundleBoundary
import Canon.Lemmas.Skein.Fibred.ZeroSection

/-!
# Straightening a multicurve at the collars

Let `p : W → F` and `s : F → W` form a smooth bundle of intervals with zero section over a
surface `F` with boundary, and let the framed points `ξ i` be in standard position
(`Skein.RelFibred.IsStandardEnds`) with respect to charts `χ i` of `F`.  A smooth relative
multicurve `C` of `F` with the end points under the centres `ξ i 0` leaves the boundary
transversally, but not along the centre lines `σ ↦ χ i⁻¹ (σ, 0)` of the collars.  This file
moves it there: an isotopy of `W` which preserves the zero section and fixes the boundary
carries the part of the zero section over `C` onto the part over a multicurve `C'` which inside
small collars is the centre line.

Near the end point `z` of one chart the multicurve and the centre line are, in the preferred
chart at `z`, graphs over the inward coordinate; in a corner box chart of `W` at `s z`, in which
the zero section is the level `1 / 2`, a shear along the boundary direction carries the first
graph to the second (`Skein.ShearModel.exists_horizontal_shear`).  The ends are treated one
after the other, each inside the part of `W` over the domain of its chart.

## Main definitions

* `Skein.RelFibred.IsSectionIsotopy I p s Ξ`: the diffeomorphisms `Ξ u` of `W` form a smooth
  isotopy, with smooth inverses, from the identity, which fixes the boundary and preserves the
  zero section.

## Main results

* `Skein.RelFibred.IsSectionIsotopy.smoothIsotopicRelBoundary`: a section isotopy moves a
  subset of the surface by an isotopy relative to the boundary.
* `Skein.RelFibred.exists_isSectionIsotopy_straighten_end`: one end is straightened by a
  section isotopy supported near it.
* `Skein.RelFibred.exists_pos_forall_coord_eq_zero`: a closed set which is straight near the
  end point of a chart is straight in a whole collar.
* `Skein.RelFibred.exists_isSectionIsotopy_straighten`,
  `Skein.RelFibred.exists_straighten_ends`: all ends are straightened at once.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.RelFibred

open Skein.SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} {p : W → F} {s : F → W} {Ξ Ξ' : ℝ → W ≃ₘ⟮I, I⟯ W}

/-- The diffeomorphisms `Ξ u` of the total space `W` form a **section isotopy** of the pair
`(p, s)`: they depend smoothly on the time `u` and the point together, as do their inverses,
start at the identity, fix every boundary point of `W`, and carry the section `s '' F` onto
itself.  Such an isotopy moves the surface `F` inside `W`, by the maps
`y ↦ p (Ξ u (s y))`. -/
structure IsSectionIsotopy (I : ModelWithCorners ℝ E H) (p : W → F) (s : F → W)
    (Ξ : ℝ → W ≃ₘ⟮I, I⟯ W) : Prop where
  /-- A section isotopy is smooth in the time and the point together. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => Ξ z.1 z.2
  /-- The inverses of a section isotopy are smooth in the time and the point together. -/
  contMDiff_symm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => (Ξ z.1).symm z.2
  /-- A section isotopy starts at the identity. -/
  apply_zero : ∀ x, Ξ 0 x = x
  /-- A section isotopy fixes the boundary points. -/
  apply_boundary : ∀ u, ∀ x ∈ I.boundary W, Ξ u x = x
  /-- A section isotopy maps the section into itself. -/
  section_apply : ∀ u y, s (p (Ξ u (s y))) = Ξ u (s y)
  /-- The inverses of a section isotopy map the section into itself. -/
  section_symm_apply : ∀ u y, s (p ((Ξ u).symm (s y))) = (Ξ u).symm (s y)

namespace IsSectionIsotopy

/-- The constant isotopy is a section isotopy. -/
theorem refl (hs : ∀ y, p (s y) = y) :
    IsSectionIsotopy I p s fun _ => Diffeomorph.refl I W ∞ where
  contMDiff := contMDiff_snd
  contMDiff_symm := contMDiff_snd
  apply_zero _ := rfl
  apply_boundary _ _ _ := rfl
  section_apply _ y := congrArg s (hs y)
  section_symm_apply _ y := congrArg s (hs y)

/-- Two section isotopies, performed one after the other at each time, form a section
isotopy. -/
theorem trans (h : IsSectionIsotopy I p s Ξ) (h' : IsSectionIsotopy I p s Ξ') :
    IsSectionIsotopy I p s fun u => (Ξ u).trans (Ξ' u) where
  contMDiff := h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  contMDiff_symm := h.contMDiff_symm.comp (contMDiff_fst.prodMk h'.contMDiff_symm)
  apply_zero x := by
    change Ξ' 0 (Ξ 0 x) = x
    rw [h.apply_zero, h'.apply_zero]
  apply_boundary u x hx := by
    change Ξ' u (Ξ u x) = x
    rw [h.apply_boundary u x hx, h'.apply_boundary u x hx]
  section_apply u y := by
    change s (p (Ξ' u (Ξ u (s y)))) = Ξ' u (Ξ u (s y))
    rw [← h.section_apply u y]
    exact h'.section_apply u _
  section_symm_apply u y := by
    change s (p ((Ξ u).symm ((Ξ' u).symm (s y)))) = (Ξ u).symm ((Ξ' u).symm (s y))
    rw [← h'.section_symm_apply u y]
    exact h.section_symm_apply u _

/-- A section isotopy maps the part of the section over a subset `C` of the surface onto the
part over the image of `C` under its map of the surface. -/
theorem image_section_image (h : IsSectionIsotopy I p s Ξ) (u : ℝ) (C : Set F) :
    Ξ u '' (s '' C) = s '' ((fun y => p (Ξ u (s y))) '' C) := by
  rw [image_image, image_image]
  exact image_congr fun y _ => (h.section_apply u y).symm

/-- The map of the surface of the inverse of a section isotopy is a left inverse of its map of
the surface. -/
theorem proj_symm_section (h : IsSectionIsotopy I p s Ξ) (hs : ∀ y, p (s y) = y) (u : ℝ)
    (y : F) : p ((Ξ u).symm (s (p (Ξ u (s y))))) = y := by
  rw [h.section_apply, (Ξ u).symm_apply_apply, hs]

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **A section isotopy is an isotopy of the surface.**  The maps `y ↦ p (Ξ u (s y))` of a
section isotopy of a bundle of intervals with zero section form an isotopy of the surface which
fixes every boundary point: a subset `C` of the surface is smoothly isotopic relative to the
boundary to its image at the time `1`. -/
theorem smoothIsotopicRelBoundary (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (h : IsSectionIsotopy I p s Ξ) (C : Set F) :
    Surface.SmoothIsotopicRelBoundary C ((fun y => p (Ξ 1 (s y))) '' C) := by
  refine ⟨{ toFun := fun z => (z.1, p (Ξ z.1 (s z.2)))
            invFun := fun z => (z.1, p ((Ξ z.1).symm (s z.2)))
            left_inv := fun z => by
              simp only
              rw [h.section_apply, (Ξ z.1).symm_apply_apply, hE.proj_section]
            right_inv := fun z => by
              simp only
              rw [h.section_symm_apply, (Ξ z.1).apply_symm_apply, hE.proj_section]
            contMDiff_toFun := contMDiff_fst.prodMk (hE.contMDiff_proj.comp
              (h.contMDiff.comp (contMDiff_fst.prodMk (hE.contMDiff_section.comp contMDiff_snd))))
            contMDiff_invFun := contMDiff_fst.prodMk (hE.contMDiff_proj.comp
              (h.contMDiff_symm.comp
                (contMDiff_fst.prodMk (hE.contMDiff_section.comp contMDiff_snd)))) },
    fun x => rfl, fun y => ?_, fun t y hy => ?_, rfl⟩
  · change ((0 : ℝ), p (Ξ 0 (s y))) = (0, y)
    rw [h.apply_zero, hE.proj_section]
  · change (t, p (Ξ t (s y))) = (t, y)
    rw [h.apply_boundary t _ (hE.preimage_subset_boundary hy (hE.proj_section y)),
      hE.proj_section]

end IsSectionIsotopy

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space W]

/-- **Straightening one end.**  Let `χ` be smooth half-plane coordinates of the base `F` of a
bundle of intervals with zero section whose image contains the half disc of radius `2`, and let
the point `z` with the coordinates `(0, 0)` be an end point of a smooth relative multicurve `C`.
In every neighbourhood `V` of `s z` there is supported a section isotopy which carries `C` to a
multicurve that near `z` runs along the centre line of the collar: its points near `z` have
second `χ`-coordinate zero. -/
theorem exists_isSectionIsotopy_straighten_end
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} (hχ : IsSmoothChart (𝓡∂ 2) χ)
    (hball : {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2} ⊆ χ.target) {P C : Set F}
    (hC : Surface.IsSmoothRelMulticurve P C) (hP : χ.symm (halfPoint 0 0) ∈ P)
    {V : Set W} (hV : V ∈ 𝓝 (s (χ.symm (halfPoint 0 0)))) :
    ∃ Ξ : ℝ → W ≃ₘ⟮I, I⟯ W, IsSectionIsotopy I p s Ξ ∧ (∀ u x, x ∉ V → Ξ u x = x) ∧
      ∀ᶠ y in 𝓝 (χ.symm (halfPoint 0 0)), y ∈ (fun y => p (Ξ 1 (s y))) '' C →
        y ∈ χ.source ∧ (χ y).1 1 = 0 := by
  set z : F := χ.symm (halfPoint 0 0) with hzdef
  have hzb : z ∈ (𝓡∂ 2).boundary F := hC.subset_boundary hP
  have hzC : z ∈ C := hC.subset hP
  obtain ⟨Ψ, Φ, a, b, N, hch, hzN, hNV, -, -, -, -, -, hΦs, hlevel⟩ :=
    exists_isCornerBoxChart_zeroSection_level hE hzb hV
  have hzsrc : z ∈ (chartAt (EuclideanHalfSpace 2) z).source := mem_chart_source _ z
  have hz0 : extChartAt (𝓡∂ 2) z z 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hzsrc).1 hzb
  set β₀ : ℝ := extChartAt (𝓡∂ 2) z z 1 with hβ₀
  have hq₀ : ((0 : ℝ), (1 / 2 : ℝ), β₀) ∈ openBox a b := by
    have h1 := (hch.mapsTo hzN).1
    rwa [(hΦs z hzN).2, hz0] at h1
  -- the multicurve and the centre line are graphs in the chart at `z`
  obtain ⟨k, hk, hkC⟩ := hC.exists_contDiff_graph_nhds hP
  have hk0 : k 0 = β₀ := by
    have h1 := hkC.self_of_nhds hzC
    rw [hz0] at h1
    exact h1.symm
  obtain ⟨g, hg, hg0, hgχ⟩ := exists_contDiff_graph_centreLine hχ hball
  -- the shear from the first graph to the second
  obtain ⟨K, T, r, hK, hKb, hKpos, hT, hr, hTfix, hTface, hTgraph⟩ :=
    ShearModel.exists_horizontal_shear hq₀ hk hg hk0 hg0
  obtain ⟨Θ, hΘs, hΘN, hΘout, hΘ0, hΘsymm⟩ := hch.exists_diffeomorph_family hK hKb hT
  have hTmaps := hT.mapsTo hKb
  -- the isotopy preserves the section
  have hsec : ∀ u y, s (p (Θ u (s y))) = Θ u (s y) := by
    intro u y
    by_cases hy : s y ∈ N
    · rw [hΘN u _ hy]
      refine hlevel _ (hTmaps u (hch.mapsTo hy)) ?_
      rw [(hTfix u _).2, (hΦs y hy).2]
    · rw [hΘout u _ hy, hE.proj_section]
  have hsec' : ∀ u y, s (p ((Θ u).symm (s y))) = (Θ u).symm (s y) := by
    intro u y
    have hw : Θ u ((Θ u).symm (s y)) = s y := (Θ u).apply_symm_apply _
    by_cases hN : (Θ u).symm (s y) ∈ N
    · have h2 : T u (Φ ((Θ u).symm (s y))) ∈ openBox a b ∩ cornerRegion :=
        hTmaps u (hch.mapsTo hN)
      have h1 : s y = Ψ (T u (Φ ((Θ u).symm (s y)))) := by rw [← hΘN u _ hN, hw]
      have h3 : s y ∈ N := h1 ▸ hch.mapsTo_symm h2
      have h4 : Φ (s y) = T u (Φ ((Θ u).symm (s y))) := by
        conv_lhs => rw [h1]
        exact hch.right_inv _ h2
      have h5 : (Φ ((Θ u).symm (s y))).2.1 = 1 / 2 := by
        rw [← (hTfix u (Φ ((Θ u).symm (s y)))).2, ← h4, (hΦs y h3).2]
      have h6 := hlevel _ (hch.mapsTo hN) h5
      rwa [hch.left_inv _ hN] at h6
    · have h1 : (Θ u).symm (s y) = s y := by
        conv_rhs => rw [← hw]
        exact (hΘout u _ hN).symm
      rw [h1, hE.proj_section]
  have hiso : IsSectionIsotopy I p s Θ := by
    refine ⟨hΘs, hΘsymm, hΘ0, fun u x hx => ?_, hsec, hsec'⟩
    by_cases hN : x ∈ N
    · rw [hΘN u x hN]
      have h1 := (hch.boundary _ (hch.mapsTo hN)).1 (by rwa [hch.left_inv x hN])
      have h2 : T u (Φ x) = Φ x := by
        rcases h1 with h1 | h1
        · exact hTface u _ h1
        · exact hT.eq_self_of_notMem u _ fun hK' => (hKpos _ hK').ne' h1
      rw [h2, hch.left_inv x hN]
    · exact hΘout u x hN
  refine ⟨Θ, hiso, fun u x hx => hΘout u x fun hN => hx (hNV hN), ?_⟩
  -- the straightened curve near `z`
  have hψc : Continuous fun y => p ((Θ 1).symm (s y)) :=
    hE.contMDiff_proj.continuous.comp
      ((Θ 1).symm.continuous.comp hE.contMDiff_section.continuous)
  have hszb : s z ∈ I.boundary W := hE.preimage_subset_boundary hzb (hE.proj_section z)
  have hψz : p ((Θ 1).symm (s z)) = z := by
    have h1 : (Θ 1).symm (s z) = s z := by
      conv_lhs => rw [← hiso.apply_boundary 1 _ hszb]
      exact (Θ 1).symm_apply_apply _
    rw [h1, hE.proj_section]
  have hψt : Filter.Tendsto (fun y => p ((Θ 1).symm (s y))) (𝓝 z) (𝓝 z) := by
    have h1 := hψc.continuousAt (x := z)
    rwa [ContinuousAt, hψz] at h1
  have hcont : ContinuousAt (fun y => extChartAt (𝓡∂ 2) z y 0) z :=
    (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.comp
      (continuousAt_extChartAt (I := 𝓡∂ 2) z)
  have hev : ∀ᶠ y' in 𝓝 z, s y' ∈ N ∧
      (y' ∈ C → extChartAt (𝓡∂ 2) z y' 1 = k (extChartAt (𝓡∂ 2) z y' 0)) ∧
      |extChartAt (𝓡∂ 2) z y' 0| ≤ r := by
    have h1 : ∀ᶠ y' in 𝓝 z, s y' ∈ N :=
      hE.contMDiff_section.continuous.continuousAt.eventually_mem (hch.isOpen.mem_nhds hzN)
    have h2 : ∀ᶠ y' in 𝓝 z, |extChartAt (𝓡∂ 2) z y' 0| < r :=
      hcont.abs.eventually_lt continuousAt_const (by rw [hz0, abs_zero]; exact hr)
    filter_upwards [h1, hkC, h2] with y' h1 h2 h3 using ⟨h1, h2, h3.le⟩
  filter_upwards [hψt.eventually hev, hgχ] with y hy1 h4 hy
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  simp only at hy1
  rw [hiso.proj_symm_section hE.proj_section 1 y₀] at hy1
  obtain ⟨h1, h2, h3⟩ := hy1
  have h6 : Φ (s y₀) =
      (extChartAt (𝓡∂ 2) z y₀ 0, 1 / 2, k (extChartAt (𝓡∂ 2) z y₀ 0)) := by
    rw [(hΦs y₀ h1).2, h2 hy₀]
  have h8 : (extChartAt (𝓡∂ 2) z y₀ 0, (1 / 2 : ℝ), g (extChartAt (𝓡∂ 2) z y₀ 0)) ∈
      openBox a b ∩ cornerRegion := by
    have h := hTmaps 1 (hch.mapsTo h1)
    rwa [h6, hTgraph _ h3] at h
  have h9 : s (p (Θ 1 (s y₀))) =
      Ψ (extChartAt (𝓡∂ 2) z y₀ 0, 1 / 2, g (extChartAt (𝓡∂ 2) z y₀ 0)) := by
    rw [hsec, hΘN 1 _ h1, h6, hTgraph _ h3]
  have h10 : s (p (Θ 1 (s y₀))) ∈ N := h9 ▸ hch.mapsTo_symm h8
  have h11 := (hΦs _ h10).2
  rw [h9, hch.right_inv _ h8] at h11
  have h12 : extChartAt (𝓡∂ 2) z (p (Θ 1 (s y₀))) 0 = extChartAt (𝓡∂ 2) z y₀ 0 :=
    (congrArg Prod.fst h11).symm
  have h13 : extChartAt (𝓡∂ 2) z (p (Θ 1 (s y₀))) 1 = g (extChartAt (𝓡∂ 2) z y₀ 0) :=
    (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h11).symm
  exact h4 (h13.trans (congrArg g h12.symm))

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- **Straight near the end point, straight in a collar.**  Let `χ` be half-plane coordinates of
a surface whose image contains the half disc of radius `2`, and `C` a closed set which meets
the boundary line of `χ` only at the point `z` with the coordinates `(0, 0)` and whose points
near `z` have second coordinate zero.  Then, for some `δ > 0`, all the points of `C` with first
coordinate at most `δ` and second coordinate in `[-1, 1]` have second coordinate zero. -/
theorem exists_pos_forall_coord_eq_zero {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hball : {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2} ⊆ χ.target) {C : Set F} (hC : IsClosed C)
    (hbd : ∀ y ∈ C, y ∈ χ.source → (χ y).1 0 = 0 → y = χ.symm (halfPoint 0 0))
    (hloc : ∀ᶠ y in 𝓝 (χ.symm (halfPoint 0 0)), y ∈ C → (χ y).1 1 = 0) :
    ∃ δ > 0, ∀ y ∈ C, y ∈ χ.source → (χ y).1 0 ≤ δ → |(χ y).1 1| ≤ 1 → (χ y).1 1 = 0 := by
  obtain ⟨O, hOsub, hO, hzO⟩ := mem_nhds_iff.1 hloc
  have hmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, halfPoint q.1 q.2 ∈ χ.target :=
    fun q hq => hball (norm_halfPoint_lt hq.1.2
      (abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩))
  have hκ : ContinuousOn (fun q : ℝ × ℝ => χ.symm (halfPoint q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    χ.continuousOn_symm.comp continuous_halfPoint.continuousOn hmem
  have hBc : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
      (fun q : ℝ × ℝ => χ.symm (halfPoint q.1 q.2)) ⁻¹' (C \ O)) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hκ.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) (hC.sdiff hO))
      inter_subset_left
  have hpos : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
      (fun q : ℝ × ℝ => χ.symm (halfPoint q.1 q.2)) ⁻¹' (C \ O), 0 < q.1 := by
    intro q hq
    refine lt_of_le_of_ne hq.1.1.1 fun h0 => hq.2.2 ?_
    have h1 := hbd _ hq.2.1 (χ.map_target (hmem q hq.1)) (by
      rw [χ.right_inv (hmem q hq.1)]
      simp [halfPoint, ← h0])
    rw [h1]
    exact hzO
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
      (fun q : ℝ × ℝ => χ.symm (halfPoint q.1 q.2)) ⁻¹' (C \ O), δ₀ ≤ q.1 := by
    rcases eq_empty_or_nonempty ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
      (fun q : ℝ × ℝ => χ.symm (halfPoint q.1 q.2)) ⁻¹' (C \ O)) with h | h
    · exact ⟨1, one_pos, fun q hq => by rw [h] at hq; exact absurd hq (notMem_empty q)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hBc.exists_isMinOn h continuous_fst.continuousOn
      exact ⟨q₀.1, hpos q₀ hq₀, fun q hq => hmin hq⟩
  refine ⟨min (δ₀ / 2) 1, lt_min (half_pos hδ₀) one_pos, fun y hy hysrc h0 h1 => ?_⟩
  have hy' : χ.symm (halfPoint ((χ y).1 0) ((χ y).1 1)) = y := by
    rw [halfPoint_eta, χ.left_inv hysrc]
  by_contra hne
  have hyO : y ∉ O := fun h => hne (hOsub h hy)
  have h2 := hle ((χ y).1 0, (χ y).1 1)
    ⟨⟨⟨(χ y).2, h0.trans (min_le_right _ _)⟩, abs_le.1 h1⟩, by
      rw [mem_preimage]
      simp only
      rw [hy']
      exact ⟨hy, hyO⟩⟩
  have h3 := h0.trans (min_le_left _ _)
  simp only at h2
  linarith

variable {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **Straightening all ends by a section isotopy.**  Let the framed points `ξ i` be in standard
position with respect to the zero section `s` of a bundle of intervals and the charts `χ i`, and
let `C` be a smooth relative multicurve of the base with the end points under the centres
`ξ i 0`.  There is a section isotopy whose last map carries `C` to a multicurve which, near the
end point of each chart `χ i`, runs along the centre line of the collar of `χ i`. -/
theorem exists_isSectionIsotopy_straighten
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {C : Set F} (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C) :
    ∃ Ξ : ℝ → W ≃ₘ⟮I, I⟯ W, IsSectionIsotopy I p s Ξ ∧
      ∀ i, ∀ᶠ y in 𝓝 ((χ i).symm (halfPoint 0 0)), y ∈ (fun y => p (Ξ 1 (s y))) '' C →
        y ∈ (χ i).source ∧ (χ i y).1 1 = 0 := by
  have hz : ∀ i, s ((χ i).symm (halfPoint 0 0)) = ξ i 0 := fun i =>
    (hst.apply_eq i 0 ⟨by norm_num, by norm_num⟩).symm
  have hzsrc : ∀ i, (χ i).symm (halfPoint 0 0) ∈ (χ i).source := fun i =>
    hst.symm_halfPoint_mem_source i zero_le_one (by norm_num)
  have key : ∀ S : Finset (Fin k), ∃ Ξ : ℝ → W ≃ₘ⟮I, I⟯ W, IsSectionIsotopy I p s Ξ ∧
      ∀ i ∈ S, ∀ᶠ y in 𝓝 ((χ i).symm (halfPoint 0 0)), y ∈ (fun y => p (Ξ 1 (s y))) '' C →
        y ∈ (χ i).source ∧ (χ i y).1 1 = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨_, IsSectionIsotopy.refl hE.proj_section, fun i hi =>
        absurd hi (Finset.notMem_empty i)⟩
    | insert j S hj ih =>
      obtain ⟨Ξ, hΞ, hS⟩ := ih
      have hC' := (hΞ.smoothIsotopicRelBoundary hE C).isSmoothRelMulticurve hC
      have hV : p ⁻¹' (χ j).source ∈ 𝓝 (s ((χ j).symm (halfPoint 0 0))) :=
        ((χ j).open_source.preimage hE.contMDiff_proj.continuous).mem_nhds (by
          rw [mem_preimage, hE.proj_section]
          exact hzsrc j)
      obtain ⟨Ξ', hΞ', hsupp, hj'⟩ := exists_isSectionIsotopy_straighten_end hE
        (hst.isSmoothChart j) (hst.ball_subset j) hC' ⟨j, hz j⟩ hV
      have himg : (fun y => p (((Ξ 1).trans (Ξ' 1)) (s y))) '' C =
          (fun y => p (Ξ' 1 (s y))) '' ((fun y => p (Ξ 1 (s y))) '' C) := by
        rw [image_image]
        refine image_congr fun y _ => ?_
        change p (Ξ' 1 (Ξ 1 (s y))) = p (Ξ' 1 (s (p (Ξ 1 (s y)))))
        rw [hΞ.section_apply]
      refine ⟨fun u => (Ξ u).trans (Ξ' u), hΞ.trans hΞ', fun i hi => ?_⟩
      simp only [himg]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hj'
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        filter_upwards [hS i hi, (χ i).open_source.mem_nhds (hzsrc i)] with y hy hysrc hyC
        obtain ⟨y₀, hy₀, rfl⟩ := hyC
        have h1 : s y₀ ∉ p ⁻¹' (χ j).source := by
          intro h
          have h2 : Ξ' 1 (s y₀) ∈ p ⁻¹' (χ j).source := by
            by_contra h3
            have h4 : Ξ' 1 (s y₀) = s y₀ := (Ξ' 1).injective (hsupp 1 _ h3)
            rw [h4] at h3
            exact h3 h
          exact Set.disjoint_left.1 (hst.disjoint hij) hysrc h2
        have h5 : p (Ξ' 1 (s y₀)) = y₀ := by rw [hsupp 1 _ h1, hE.proj_section]
        simp only [h5] at hy ⊢
        exact hy hy₀
  obtain ⟨Ξ, hΞ, h⟩ := key Finset.univ
  exact ⟨Ξ, hΞ, fun i => h i (Finset.mem_univ i)⟩

/-- **(STR), the geometric half: a multicurve can be straightened at the collars.**  Let the
framed points `ξ i` be in standard position with respect to the zero section `s` of a bundle of
intervals and the charts `χ i`, and let `C` be a smooth relative multicurve of the base with the
end points under the centres `ξ i 0`.  There are a multicurve `C'`, isotopic to `C` relative to
the boundary, a size `δ > 0`, and a smooth family `Ξ` of diffeomorphisms of the total space,
starting at the identity and fixing every boundary point, whose last map carries the part of
the zero section over `C` onto the part over `C'`, such that inside the collar of size `δ` of
each chart `χ i` the multicurve `C'` is the centre line of the collar. -/
theorem exists_straighten_ends (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {C : Set F}
    (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C) :
    ∃ (C' : Set F) (δ : ℝ) (Ξ : ℝ → W ≃ₘ⟮I, I⟯ W), 0 < δ ∧
      Surface.SmoothIsotopicRelBoundary C C' ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Ξ z.1 z.2) ∧ (∀ x, Ξ 0 x = x) ∧
      (∀ u, ∀ x ∈ I.boundary W, Ξ u x = x) ∧ Ξ 1 '' (s '' C) = s '' C' ∧
      ∀ i, ∀ y ∈ C', y ∈ (χ i).source → (χ i y).1 0 ≤ δ → |(χ i y).1 1| ≤ 1 →
        (χ i y).1 1 = 0 := by
  obtain ⟨Ξ, hΞ, hloc⟩ := exists_isSectionIsotopy_straighten hE hst hC
  have hiso := hΞ.smoothIsotopicRelBoundary hE C
  have hC' := hiso.isSmoothRelMulticurve hC
  have hz : ∀ i, s ((χ i).symm (halfPoint 0 0)) = ξ i 0 := fun i =>
    (hst.apply_eq i 0 ⟨by norm_num, by norm_num⟩).symm
  have hzsrc : ∀ i, (χ i).symm (halfPoint 0 0) ∈ (χ i).source := fun i =>
    hst.symm_halfPoint_mem_source i zero_le_one (by norm_num)
  have hδ : ∀ i, ∃ δ > 0, ∀ y ∈ (fun y => p (Ξ 1 (s y))) '' C, y ∈ (χ i).source →
      (χ i y).1 0 ≤ δ → |(χ i y).1 1| ≤ 1 → (χ i y).1 1 = 0 := by
    intro i
    refine exists_pos_forall_coord_eq_zero (hst.ball_subset i) hC'.isCompact.isClosed
      (fun y hy hysrc h0 => ?_) ((hloc i).mono fun y hy hyC => (hy hyC).2)
    have hyb : (𝓡∂ 2).IsBoundaryPoint y :=
      (Brouwer.isBoundaryPoint_halfSpace_iff (χ i) hysrc).2 h0
    have hyP : y ∈ {x : F | ∃ i, s x = ξ i 0} := by
      rw [← hC'.inter_boundary_eq]
      exact ⟨hy, hyb⟩
    obtain ⟨j, hj⟩ := hyP
    have h1 : y = (χ j).symm (halfPoint 0 0) := by
      have h2 := congrArg p (hj.trans (hz j).symm)
      rwa [hE.proj_section, hE.proj_section] at h2
    by_cases hij : i = j
    · rw [h1, hij]
    · exact absurd (h1 ▸ hzsrc j) (Set.disjoint_left.1 (hst.disjoint hij) hysrc)
  choose δ hδpos hδ using hδ
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ i, δ₀ ≤ δ i := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d ≤ δ i :=
      Filter.eventually_all.2 fun i =>
        Filter.eventually_of_mem (Ioc_mem_nhdsGT (hδpos i)) fun d hd => hd.2
    obtain ⟨d, hd, hd0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨d, hd0, hd⟩
  exact ⟨_, δ₀, Ξ, hδ₀, hiso, hΞ.contMDiff, hΞ.apply_zero, hΞ.apply_boundary,
    hΞ.image_section_image 1 C, fun i y hy hysrc h0 h1 =>
      hδ i y hy hysrc (h0.trans (hle i)) h1⟩

end Skein.RelFibred
