/-
The track of the axis of a half-plane chart under an isotopy of the surface which fixes the
boundary.
-/
import Canon.Lemmas.Analysis.BoundaryTransverse
import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.Skein.RelFibred.ThinClean

/-!
# The track of a collar axis under an isotopy fixing the boundary

Let `χ` be a half-plane chart of a surface `F` at which framed points are in standard position,
and let `Ψ u`, `u : ℝ`, be a smooth family of maps of `F` which fix every boundary point and
have a smooth family of left inverses with the same property, as the time maps of an isotopy of
the surface relative to the boundary do.  The axis of the chart is the curve
`σ ↦ χ⁻¹ (σ, 0)`, `σ ≥ 0`, which leaves the boundary at `χ⁻¹ (0, 0)`.  Its images
`σ ↦ Ψ u (χ⁻¹ (σ, 0))` start at the same point, and this file shows that near it they stay in
the chart and leave the boundary transversally, uniformly for `u` in `[0, 1]`: the first
coordinate of `χ (Ψ u (χ⁻¹ (σ, 0)))` has a positive derivative in `σ` for small `σ > 0`.

## Main definitions

* `Skein.RelFibred.collarTrack χ Ψ`: the coordinates in the chart `χ` of the image under `Ψ u`
  of the point with the coordinates `(x, y)`, as a function of `(u, x, y)`.
* `Skein.RelFibred.IsEndTrack χ Ψ σ₀ ρ`: up to the depth `σ₀` the track of the axis of `χ` stays
  in the chart, within the square of half-width `ρ`, and its first coordinate increases.

## Main results

* `Skein.RelFibred.IsStandardEnds.exists_isEndTrack`: the track of the axis of a chart of framed
  points in standard position is transverse up to some depth.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- The coordinates, in the half-plane chart `χ`, of the image under the map `Ψ u` of the point
of the surface with the coordinates `(x, y)`, as a function of `(u, x, y)`. -/
def collarTrack (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F)
    (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  collarCoord id χ (Ψ q.1 (χ.symm (halfPoint q.2.1 q.2.2)))

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The first coordinate of the track is not negative. -/
theorem collarTrack_fst_nonneg (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (Ψ : ℝ → F → F) (q : ℝ × ℝ × ℝ) : 0 ≤ (collarTrack χ Ψ q).1 :=
  (χ (Ψ q.1 (χ.symm (halfPoint q.2.1 q.2.2)))).2

/-- The track of the axis of the half-plane chart `χ` under the maps `Ψ u` is **transverse** up
to the depth `σ₀`, within the square of half-width `ρ`: the points with coordinates `(x, y)`,
`x ≤ 1`, `|y| ≤ 1`, lie in the image of the smooth chart `χ`; for `u` in `[-1, 2]` and
`0 ≤ σ ≤ σ₀` the point `Ψ u (χ⁻¹ (σ, 0))` lies in the domain of the chart, with coordinates of
absolute value less than `ρ`, and these coordinates depend smoothly on `(u, σ)`; the point
`χ⁻¹ (0, 0)` does not move; and for `u` in `[0, 1]` and `0 < σ < σ₀` the first coordinate has a
positive derivative in `σ`. -/
structure IsEndTrack (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F)
    (σ₀ ρ : ℝ) : Prop where
  /-- The depth is positive. -/
  pos : 0 < σ₀
  /-- The depth is at most `1`. -/
  le_one : σ₀ ≤ 1
  /-- The half-width of the square is at most `1`. -/
  rho_le_one : ρ ≤ 1
  /-- The chart is smooth. -/
  isSmoothChart : IsSmoothChart (𝓡∂ 2) χ
  /-- The image of the chart contains the points with coordinates `x ≤ 1`, `|y| ≤ 1`. -/
  mem_target : ∀ x y : ℝ, x ≤ 1 → |y| ≤ 1 → halfPoint x y ∈ χ.target
  /-- The track stays in the domain of the chart. -/
  mem_source : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ σ ∈ Icc 0 σ₀, Ψ u (χ.symm (halfPoint σ 0)) ∈ χ.source
  /-- The first coordinate of the track is small. -/
  abs_fst_lt : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ σ ∈ Icc 0 σ₀, |(collarTrack χ Ψ (u, σ, 0)).1| < ρ
  /-- The second coordinate of the track is small. -/
  abs_snd_lt : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ σ ∈ Icc 0 σ₀, |(collarTrack χ Ψ (u, σ, 0)).2| < ρ
  /-- The track is smooth up to the boundary. -/
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => collarTrack χ Ψ (q.1, q.2, 0))
    (Icc (-1 : ℝ) 2 ×ˢ Icc 0 σ₀)
  /-- The track starts at the origin of the chart. -/
  apply_zero : ∀ u ∈ Icc (-1 : ℝ) 2, collarTrack χ Ψ (u, 0, 0) = (0, 0)
  /-- The first coordinate of the track increases. -/
  deriv_pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Ioo 0 σ₀,
    0 < deriv (fun τ => (collarTrack χ Ψ (u, τ, 0)).1) σ

/-- A transverse track is transverse up to every smaller depth. -/
theorem IsEndTrack.mono {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {Ψ : ℝ → F → F}
    {σ₀ σ₁ ρ : ℝ} (h : IsEndTrack χ Ψ σ₀ ρ) (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₀) :
    IsEndTrack χ Ψ σ₁ ρ where
  pos := hσ₁
  le_one := hle.trans h.le_one
  rho_le_one := h.rho_le_one
  isSmoothChart := h.isSmoothChart
  mem_target := h.mem_target
  mem_source u hu σ hσ := h.mem_source u hu σ ⟨hσ.1, hσ.2.trans hle⟩
  abs_fst_lt u hu σ hσ := h.abs_fst_lt u hu σ ⟨hσ.1, hσ.2.trans hle⟩
  abs_snd_lt u hu σ hσ := h.abs_snd_lt u hu σ ⟨hσ.1, hσ.2.trans hle⟩
  contDiffOn := h.contDiffOn.mono (prod_mono subset_rfl (Icc_subset_Icc_right hle))
  apply_zero := h.apply_zero
  deriv_pos u hu σ hσ := h.deriv_pos u hu σ ⟨hσ.1, hσ.2.trans_le hle⟩

namespace IsStandardEnds

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The map `(u, x, y) ↦ Ψ u (χ⁻¹ (x, y))` is smooth on the points with `0 ≤ x ≤ 1` and
`|y| ≤ 1`, for a smooth family `Ψ`. -/
theorem contMDiffOn_comp_symm_halfPoint (hst : IsStandardEnds s ξ χ) (i : Fin k)
    {Ψ : ℝ → F → F}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × F => Ψ q.1 q.2) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ × ℝ => Ψ q.1 ((χ i).symm (halfPoint q.2.1 q.2.2)))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun v : ℝ × ℝ => (χ i).symm (halfPoint v.1 v.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (hst.isSmoothChart i).2.comp (contMDiffOn_halfPoint.mono fun v hv => hv.1.1)
      fun v hv => hst.halfPoint_mem_target i hv.1.2 (abs_le.2 hv.2)
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ × ℝ => (χ i).symm (halfPoint q.2.1 q.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    h1.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn fun q hq => hq.2
  exact hΨ.comp_contMDiffOn
    ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn.prodMk h2)

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- **The track of the axis of a chart leaves the boundary transversally.**  Let `Ψ u` be a
smooth family of maps of the surface which fix the boundary points, with a smooth family `Ψi u`
of left inverses which fix the boundary points.  For every `ρ` in `(0, 1]` the track of the axis
of the chart `χ i` under the maps `Ψ u` is transverse up to some depth `σ₀`, within the square
of half-width `ρ`. -/
theorem exists_isEndTrack (hst : IsStandardEnds s ξ χ) (i : Fin k) {Ψ Ψi : ℝ → F → F}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × F => Ψ q.1 q.2)
    (hΨi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × F => Ψi q.1 q.2)
    (hinv : ∀ u y, Ψi u (Ψ u y) = y) (hb : ∀ u, ∀ y ∈ (𝓡∂ 2).boundary F, Ψ u y = y)
    (hbi : ∀ u, ∀ y ∈ (𝓡∂ 2).boundary F, Ψi u y = y) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ σ₀, IsEndTrack (χ i) Ψ σ₀ ρ := by
  set G : ℝ × ℝ × ℝ → F := fun q => Ψ q.1 ((χ i).symm (halfPoint q.2.1 q.2.2)) with hGdef
  set Gi : ℝ × ℝ × ℝ → F := fun q => Ψi q.1 ((χ i).symm (halfPoint q.2.1 q.2.2)) with hGidef
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ G
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := hst.contMDiffOn_comp_symm_halfPoint i hΨ
  have hGi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ Gi
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := hst.contMDiffOn_comp_symm_halfPoint i hΨi
  -- the boundary points do not move
  have hbd : ∀ y : ℝ, |y| ≤ 1 → (χ i).symm (halfPoint 0 y) ∈ (𝓡∂ 2).boundary F := fun y hy =>
    (hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one hy).2 le_rfl
  have hG0 : ∀ u y, |y| ≤ 1 → G (u, 0, y) = (χ i).symm (halfPoint 0 y) := fun u y hy =>
    hb u _ (hbd y hy)
  have hGi0 : ∀ u y, |y| ≤ 1 → Gi (u, 0, y) = (χ i).symm (halfPoint 0 y) := fun u y hy =>
    hbi u _ (hbd y hy)
  have hsrc0 : ∀ u, G (u, 0, 0) ∈ (χ i).source ∧ Gi (u, 0, 0) ∈ (χ i).source := fun u => by
    rw [hG0 u 0 (by simp), hGi0 u 0 (by simp)]
    exact ⟨hst.symm_halfPoint_mem_source i zero_le_one (by simp),
      hst.symm_halfPoint_mem_source i zero_le_one (by simp)⟩
  -- near the origin the images stay in the domain of the chart
  have hev : ∀ᶠ v : ℝ × ℝ in 𝓝 ((0, 0) : ℝ × ℝ), ∀ u ∈ Icc (-1 : ℝ) 2,
      v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → G (u, v) ∈ (χ i).source ∧ Gi (u, v) ∈ (χ i).source := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    have hmem : ((u, (0, 0)) : ℝ × ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, by norm_num, zero_le_one⟩
    have hswap : ContinuousWithinAt (fun z : (ℝ × ℝ) × ℝ => ((z.2, z.1) : ℝ × ℝ × ℝ))
        {z : (ℝ × ℝ) × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1} ((0, 0), u) :=
      (continuous_snd.prodMk continuous_fst).continuousWithinAt
    have hc : ContinuousWithinAt (fun z : (ℝ × ℝ) × ℝ => G (z.2, z.1))
        {z : (ℝ × ℝ) × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1} ((0, 0), u) :=
      ContinuousWithinAt.comp (g := G) (f := fun z : (ℝ × ℝ) × ℝ => ((z.2, z.1) : ℝ × ℝ × ℝ))
        (x := ((0, 0), u)) (hG.continuousOn _ hmem) hswap fun z hz => ⟨mem_univ _, hz⟩
    have hci : ContinuousWithinAt (fun z : (ℝ × ℝ) × ℝ => Gi (z.2, z.1))
        {z : (ℝ × ℝ) × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1} ((0, 0), u) :=
      ContinuousWithinAt.comp (g := Gi) (f := fun z : (ℝ × ℝ) × ℝ => ((z.2, z.1) : ℝ × ℝ × ℝ))
        (x := ((0, 0), u)) (hGi.continuousOn _ hmem) hswap fun z hz => ⟨mem_univ _, hz⟩
    have h1 := hc.preimage_mem_nhdsWithin ((χ i).open_source.mem_nhds (hsrc0 u).1)
    have h2 := hci.preimage_mem_nhdsWithin ((χ i).open_source.mem_nhds (hsrc0 u).2)
    filter_upwards [eventually_nhdsWithin_iff.1 h1, eventually_nhdsWithin_iff.1 h2]
      with z hz1 hz2 hz
    exact ⟨hz1 hz, hz2 hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set r : ℝ := min (ε / 2) 1 with hr
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hboxsub : BoundaryTransverse.box r ⊆
      (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun q hq =>
    ⟨mem_univ _, ⟨hq.2.1.1, hq.2.1.2.trans hr1⟩, by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩
  have hdom : ∀ q ∈ BoundaryTransverse.box r, G q ∈ (χ i).source ∧ Gi q ∈ (χ i).source := by
    rintro ⟨u, x, y⟩ hq
    refine hball (y := (x, y)) ?_ u hq.1 (hboxsub hq).2
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by rw [abs_of_nonneg hq.2.1.1]; exact hq.2.1.2.trans_lt hrε)
      (by rw [abs_lt]; constructor <;> linarith [hq.2.2.1, hq.2.2.2])
  -- the coordinates of the images are smooth on the box
  have hf : ContDiffOn ℝ ∞ (collarTrack (χ i) Ψ) (BoundaryTransverse.box r) := by
    refine contMDiffOn_iff_contDiffOn.1 fun q hq => ?_
    exact (contMDiffAt_collarCoord contMDiff_id (hst.isSmoothChart i)
      (hdom q hq).1).comp_contMDiffWithinAt q ((hG q (hboxsub hq)).mono hboxsub)
  have hg : ContDiffOn ℝ ∞ (collarTrack (χ i) Ψi) (BoundaryTransverse.box r) := by
    refine contMDiffOn_iff_contDiffOn.1 fun q hq => ?_
    exact (contMDiffAt_collarCoord contMDiff_id (hst.isSmoothChart i)
      (hdom q hq).2).comp_contMDiffWithinAt q ((hGi q (hboxsub hq)).mono hboxsub)
  have hg0 : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ y ∈ Icc (-r) r, (collarTrack (χ i) Ψi (u, 0, y)).1 = 0 := by
    intro u _ y hy
    have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    change ((χ i) (Gi (u, 0, y))).1 0 = 0
    rw [hGi0 u y hy1, (χ i).right_inv (hst.halfPoint_mem_target i zero_le_one hy1),
      halfPoint_val_zero, max_self]
  have hf00 : ∀ u, collarTrack (χ i) Ψ (u, 0, 0) = (0, 0) := by
    intro u
    change (((χ i) (G (u, 0, 0))).1 0, ((χ i) (G (u, 0, 0))).1 1) = (0, 0)
    rw [hG0 u 0 (by simp), (χ i).right_inv (hst.halfPoint_mem_target i zero_le_one (by simp)),
      halfPoint_val_zero, halfPoint_val_one, max_self]
  -- near the boundary the coordinates of the track are small
  have hρ' : 0 < min r ρ := lt_min hr0 hρ
  have hev2 : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (-1 : ℝ) 2, u ∈ Icc (-1 : ℝ) 2 → σ ∈ Icc 0 r →
      |(collarTrack (χ i) Ψ (u, σ, 0)).1| < min r ρ ∧
        |(collarTrack (χ i) Ψ (u, σ, 0)).2| < min r ρ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hmem : ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ BoundaryTransverse.box r :=
      ⟨hu, ⟨le_rfl, hr0.le⟩, by constructor <;> linarith⟩
    have hc : ContinuousWithinAt (fun z : ℝ × ℝ => collarTrack (χ i) Ψ (z.2, z.1, 0))
        {z : ℝ × ℝ | z.2 ∈ Icc (-1 : ℝ) 2 ∧ z.1 ∈ Icc 0 r} (0, u) :=
      ContinuousWithinAt.comp (g := collarTrack (χ i) Ψ)
        (f := fun z : ℝ × ℝ => ((z.2, z.1, 0) : ℝ × ℝ × ℝ)) (x := (0, u))
        (hf.continuousOn _ hmem)
        (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)).continuousWithinAt
        fun z hz => ⟨hz.1, hz.2, by constructor <;> linarith⟩
    have h1 : ∀ᶠ z in 𝓝[{z : ℝ × ℝ | z.2 ∈ Icc (-1 : ℝ) 2 ∧ z.1 ∈ Icc 0 r}] ((0, u) : ℝ × ℝ),
        |(collarTrack (χ i) Ψ (z.2, z.1, 0)).1| < min r ρ :=
      (continuous_abs.continuousAt.comp_continuousWithinAt
        (continuous_fst.continuousAt.comp_continuousWithinAt hc)).eventually_lt_const
        (by simpa [hf00 u] using hρ')
    have h2 : ∀ᶠ z in 𝓝[{z : ℝ × ℝ | z.2 ∈ Icc (-1 : ℝ) 2 ∧ z.1 ∈ Icc 0 r}] ((0, u) : ℝ × ℝ),
        |(collarTrack (χ i) Ψ (z.2, z.1, 0)).2| < min r ρ :=
      (continuous_abs.continuousAt.comp_continuousWithinAt
        (continuous_snd.continuousAt.comp_continuousWithinAt hc)).eventually_lt_const
        (by simpa [hf00 u] using hρ')
    filter_upwards [eventually_nhdsWithin_iff.1 h1, eventually_nhdsWithin_iff.1 h2]
      with z hz1 hz2 hzu hzσ
    exact ⟨hz1 ⟨hzu, hzσ⟩, hz2 ⟨hzu, hzσ⟩⟩
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hev2
  set σ₀ : ℝ := min r (ε₂ / 2) with hσ₀
  have hσ₀0 : 0 < σ₀ := lt_min hr0 (by positivity)
  have hσ₀r : σ₀ ≤ r := min_le_left _ _
  have hsmall : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ σ ∈ Icc 0 σ₀,
      |(collarTrack (χ i) Ψ (u, σ, 0)).1| < min r ρ ∧
        |(collarTrack (χ i) Ψ (u, σ, 0)).2| < min r ρ := by
    intro u hu σ hσ
    refine hball₂ ?_ u hu hu ⟨hσ.1, hσ.2.trans hσ₀r⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
    have := hσ.2.trans (min_le_right r (ε₂ / 2))
    linarith
  have hrayBox : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ σ ∈ Icc 0 σ₀,
      ((u, σ, 0) : ℝ × ℝ × ℝ) ∈ BoundaryTransverse.box r := fun u hu σ hσ =>
    ⟨hu, ⟨hσ.1, hσ.2.trans hσ₀r⟩, by constructor <;> linarith⟩
  have hu01 : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ Icc (-1 : ℝ) 2 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hfB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc 0 σ₀,
      collarTrack (χ i) Ψ (u, σ, 0) ∈ Icc (0 : ℝ) r ×ˢ Icc (-r) r := by
    intro u hu σ hσ
    obtain ⟨h1, h2⟩ := hsmall u (hu01 u hu) σ hσ
    have h3 := (abs_lt.1 (h1.trans_le (min_le_left r ρ)))
    have h4 := (abs_lt.1 (h2.trans_le (min_le_left r ρ)))
    exact ⟨⟨collarTrack_fst_nonneg _ _ _, h3.2.le⟩, h4.1.le, h4.2.le⟩
  have hgf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc 0 σ₀,
      (collarTrack (χ i) Ψi (u, collarTrack (χ i) Ψ (u, σ, 0))).1 = σ := by
    intro u hu σ hσ
    have hσ1 : σ ≤ 1 := hσ.2.trans (hσ₀r.trans hr1)
    have hY : G (u, σ, 0) ∈ (χ i).source := (hdom _ (hrayBox u (hu01 u hu) σ hσ)).1
    change ((χ i) (Ψi u ((χ i).symm (halfPoint (((χ i) (G (u, σ, 0))).1 0)
      (((χ i) (G (u, σ, 0))).1 1))))).1 0 = σ
    rw [halfPoint_eta, (χ i).left_inv hY]
    change ((χ i) (Ψi u (Ψ u ((χ i).symm (halfPoint σ 0))))).1 0 = σ
    rw [hinv, (χ i).right_inv (hst.halfPoint_mem_target i hσ1 (by simp)), halfPoint_val_zero,
      max_eq_left hσ.1]
  obtain ⟨σ₁, hσ₁, c, hc, hder⟩ := BoundaryTransverse.exists_forall_le_deriv_fst hr0 hσ₀0 hσ₀r
    hf hg hg0 (fun u _ => by rw [hf00 u]) hfB hgf
  have hσ₁' : ∀ σ ∈ Icc 0 σ₁, σ ∈ Icc 0 σ₀ := fun σ hσ => ⟨hσ.1, hσ.2.trans hσ₁.2⟩
  refine ⟨σ₁, hσ₁.1, hσ₁.2.trans (hσ₀r.trans hr1), hρ1, hst.isSmoothChart i,
    fun x y hx hy => hst.halfPoint_mem_target i hx hy,
    fun u hu σ hσ => (hdom _ (hrayBox u hu σ (hσ₁' σ hσ))).1,
    fun u hu σ hσ => (hsmall u hu σ (hσ₁' σ hσ)).1.trans_le (min_le_right r ρ),
    fun u hu σ hσ => (hsmall u hu σ (hσ₁' σ hσ)).2.trans_le (min_le_right r ρ), ?_,
    fun u _ => hf00 u, fun u hu σ hσ => hc.trans_le (hder u hu σ hσ)⟩
  have hmap : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  exact hf.comp hmap.contDiffOn fun q hq => hrayBox q.1 hq.1 q.2 (hσ₁' q.2 hq.2)

end IsStandardEnds

end Skein.RelFibred
