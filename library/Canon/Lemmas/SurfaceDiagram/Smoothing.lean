/-
Chart independence of the smoothings of a crossing of a link diagram on a surface.
-/
import Canon.Lemmas.SurfaceDiagram.ChartIsotopy
import Canon.Lemmas.SurfaceDiagram.Surgery
import Canon.Lemmas.PlaneIsotopy.Radial
import Canon.Lemmas.PlaneIsotopy.AxisScaling
import Canon.Lemmas.PlaneIsotopy.Linearize
import Canon.Lemmas.PlaneIsotopy.PictureImage
import Canon.Lemmas.PlaneIsotopy.CrossPreserving

/-!
# The smoothings of a crossing do not depend on the chart

A smoothing of a crossing of a link diagram is made in a crossing chart: the two axes are
replaced, inside the disc of radius two, by a picture.  This file proves that the result is well
defined up to isotopy: surgeries with one picture at one crossing, in two crossing charts, are
isotopic link diagrams.

The proof follows the usual argument for the invariance of the Kauffman bracket.  Shrink the
picture by a radial isotopy of the plane, so that both surgeries take place in a small disc
around the crossing.  The transition map between the two charts preserves the two axes and the
marked pair of quadrants, so it preserves the first quadrant near the origin, or does so after
the half-turn about the origin, under which the pictures are symmetric.  Hence near the origin
it is a positive scaling of the two axes, possibly followed by the swap of the coordinates,
composed with a map `g` tangent to the identity that preserves the axes.  The map `g` is
realised by an isotopy of the plane which preserves the diagram, the scaling by an isotopy
supported in the chart, and the pictures are symmetric under the swap.

## Main results

* `Skein.SurfaceDiagram.IsCrossingChart.exists_isotopic_smul`: shrinking the picture of a
  surgery gives an isotopic diagram.
* `Skein.SurfaceDiagram.IsCrossingChart.exists_isotopic_axis_scaling`: scaling the axes of a
  small picture gives an isotopic diagram.
* `Skein.SurfaceDiagram.IsCrossingChart.isotopic_of_isSurgery_of_eventually`: chart independence
  for two charts whose transition map preserves the first quadrant near the origin.
* `Skein.SurfaceDiagram.IsCrossingChart.isotopic_of_isSurgery`: chart independence.
* `Skein.SurfaceDiagram.IsKauffmanTriple.exists_closedBall_three`: the crossing chart of a
  Kauffman triple may be taken with image containing the closed disc of radius three.
-/

open scoped Manifold ContDiff Topology Pointwise
open Set

namespace Skein

namespace SurfaceDiagram

/-- Outside the disc of radius `2 * c` the picture `c • P` is the pair of axes. -/
theorem IsPicture.mem_smul_iff_of_notMem_ball {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPicture P) {c : ℝ} (hc : 0 < c) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * c)) :
    x ∈ c • P ↔ x 0 = 0 ∨ x 1 = 0 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  have h1 : c⁻¹ • x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    simp only [Metric.mem_ball, dist_zero_right, not_lt, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hc] at hx ⊢
    rw [le_inv_mul_iff₀ hc]
    linarith
  rw [hP.mem_iff_of_notMem_ball _ h1]
  simp [hc.ne']

/-- A shrunk picture is symmetric under the swap of the two coordinates. -/
theorem IsPicture.swap_mem_smul_iff {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPicture P) {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 2)) :
    (!₂[x 1, x 0] : EuclideanSpace ℝ (Fin 2)) ∈ c • P ↔ x ∈ c • P := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne',
    ← hP.swap_mem_iff (c⁻¹ • x)]
  have : c⁻¹ • (!₂[x 1, x 0] : EuclideanSpace ℝ (Fin 2)) = !₂[(c⁻¹ • x) 1, (c⁻¹ • x) 0] := by
    ext i
    fin_cases i <;> simp
  rw [this]

/-- The square of the norm of a point of the plane is the sum of the squares of its
coordinates. -/
theorem norm_sq_plane (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_two]

variable {F : Type*} [TopologicalSpace F]

/-- If the image of a chart contains the closed disc of radius two, it contains a larger closed
disc. -/
theorem exists_closedBall_subset_target {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ e.target) :
    ∃ R : ℝ, 2 < R ∧ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ e.target := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    2).exists_cthickening_subset_open e.open_target h
  refine ⟨2 + δ, by linarith, fun x hx => hsub ?_⟩
  rw [cthickening_closedBall hδ.le (by norm_num)]
  simpa [add_comm] using hx

section ClosedBallThree

variable [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- The radius `2` in the definition of a Kauffman triple is immaterial: the crossing chart of a
Kauffman triple can be chosen so that its image contains the closed disc of radius `3`, with all
other clauses unchanged.  The chart is the given one followed by a diffeomorphism of the plane
that fixes the disc of radius `2`, moves every point along its ray from the origin, and is the
homothety of ratio `3 / 2` far away. -/
theorem IsKauffmanTriple.exists_closedBall_three [IsManifold (𝓡∂ 2) ∞ F]
    {D DA DB : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) :
    ∃ (p : F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))), IsSmoothChart (𝓡 2) e ∧
      p ∈ e.source ∧ e p = 0 ∧ Metric.closedBall 0 3 ⊆ e.target ∧
      e '' (D.carrier ∩ e.source) = {x | x 0 = 0 ∨ x 1 = 0} ∩ e.target ∧
      D.mark p = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) ∧
      e '' (DA.carrier ∩ e.source) = smoothingA ∩ e.target ∧
      e '' (DB.carrier ∩ e.source) = smoothingB ∩ e.target ∧
      DA.carrier \ e.source = D.carrier \ e.source ∧
      DB.carrier \ e.source = D.carrier \ e.source ∧
      ∀ q, q ≠ p → DA.mark q = D.mark q ∧ DB.mark q = D.mark q := by
  obtain ⟨p, e, hc, hA, hB'⟩ := isKauffmanTriple_iff.1 h
  obtain ⟨R, hR2, hR⟩ := exists_closedBall_subset_target hc.closedBall_subset
  obtain ⟨G, hG1, -, hGK, hGc, hGray⟩ :=
    PlaneIsotopy.exists_radial_isotopy (c := 2 / 3) (by norm_num) (by norm_num) (r := 2) (R := R)
      (by norm_num) hR2
  -- the time-one map of the radial isotopy, then the homothety of ratio `3 / 2`
  let τ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := timeMap G.toHomeomorph hG1 1
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (3 / 2 : ℝ) (by norm_num))
  have hτ : ∀ x, τ x = (G (1, x)).2 := fun x => rfl
  have hL : ∀ x, L x = (3 / 2 : ℝ) • x := fun x => rfl
  -- the three properties of the composite
  have hfix : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, L (τ x) = x := by
    intro x hx
    rw [hL, hτ, hGc x hx, smul_smul]
    norm_num
  have hfar : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      L (τ x) = (3 / 2 : ℝ) • x := by
    intro x hx
    rw [hL, hτ, hGK 1 x hx]
  have hray : ∀ x, ∃ a : ℝ, 0 < a ∧ L (τ x) = a • x := by
    intro x
    obtain ⟨a, ha, hax⟩ := hGray 1 x
    exact ⟨3 / 2 * a, by positivity, by rw [hL, hτ, hax, smul_smul]⟩
  have hcross : ∀ x : EuclideanSpace ℝ (Fin 2),
      (L (τ x) 0 = 0 ∨ L (τ x) 1 = 0) ↔ (x 0 = 0 ∨ x 1 = 0) := by
    intro x
    obtain ⟨a, ha, hax⟩ := hray x
    rw [hax]
    simp [ha.ne']
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 < L (τ x) 0 * L (τ x) 1 ↔ 0 < x 0 * x 1 := by
    intro x
    obtain ⟨a, ha, hax⟩ := hray x
    rw [hax]
    show 0 < a * x 0 * (a * x 1) ↔ _
    rw [mul_mul_mul_comm, mul_pos_iff_of_pos_left (mul_pos ha ha)]
  have hpic : ∀ P : Set (EuclideanSpace ℝ (Fin 2)), IsPicture P →
      ∀ x, L (τ x) ∈ P ↔ x ∈ P := by
    intro P hP x
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    · rw [hfix x hx]
    · have hx' : L (τ x) ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
        intro hmem
        have h1 := hfix _ hmem
        have h2 : L (τ x) = x := τ.injective (L.injective h1)
        exact hx (h2 ▸ hmem)
      rw [hP.mem_iff_of_notMem_ball _ fun hb => hx' (Metric.ball_subset_closedBall hb),
        hP.mem_iff_of_notMem_ball _ fun hb => hx (Metric.ball_subset_closedBall hb)]
      exact hcross x
  -- the new chart
  have he₁ : IsSmoothChart (𝓡 2) (e.transHomeomorph τ) := by
    rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
    refine hc.isSmoothChart.trans ?_ ?_
    · exact (contMDiff_snd.comp
        (G.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))).contMDiffOn
    · exact (contMDiff_snd.comp
        (G.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))).contMDiffOn
  have he' : IsSmoothChart (𝓡 2) ((e.transHomeomorph τ).transHomeomorph L.toHomeomorph) := by
    rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
    refine he₁.trans ?_ ?_
    · rw [contMDiffOn_iff_contDiffOn]
      exact L.contDiff.contDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      exact L.symm.contDiff.contDiffOn
  obtain ⟨e', he'def⟩ : ∃ e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      e' = (e.transHomeomorph τ).transHomeomorph L.toHomeomorph := ⟨_, rfl⟩
  rw [← he'def] at he'
  have hsrc : e'.source = e.source := by rw [he'def]; rfl
  have happ : ∀ q, e' q = L (τ (e q)) := fun q => by rw [he'def]; rfl
  have htgt : ∀ y, y ∈ e'.target ↔ τ.symm (L.symm y) ∈ e.target := fun y => by
    rw [he'def]; rfl
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e'.target := by
    intro y hy
    rw [htgt]
    have hy' : L (τ (τ.symm (L.symm y))) = y := by simp
    by_contra hnot
    have hxR : τ.symm (L.symm y) ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R :=
      fun hmem => hnot (hR hmem)
    rw [hfar _ hxR] at hy'
    rw [Metric.mem_closedBall, dist_zero_right] at hy hxR
    rw [← hy', norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hy
    linarith
  have hc' : IsCrossingChart D p e' := by
    refine ⟨he', hsrc ▸ hc.mem_source, ?_,
      (Metric.closedBall_subset_closedBall (by norm_num)).trans hball, fun q hq => ?_, ?_⟩
    · rw [happ, hc.map_eq_zero]
      exact hfix 0 (by simp)
    · rw [hsrc] at hq
      rw [happ, hcross]
      exact hc.mem_iff q hq
    · rw [hc.mark_eq]
      congr 1
      funext q
      rw [happ]
      exact propext (hquad (e q)).symm
  have hA' : IsSurgery D DA e' smoothingA :=
    hA.congr hsrc fun q _ => by rw [happ]; exact hpic _ isPicture_smoothingA (e q)
  have hB'' : IsSurgery D DB e' smoothingB :=
    hB'.congr hsrc fun q _ => by rw [happ]; exact hpic _ isPicture_smoothingB (e q)
  have key : ∀ (D' : SurfaceDiagram B) (P : Set (EuclideanSpace ℝ (Fin 2))),
      IsSurgery D D' e' P → e' '' (D'.carrier ∩ e'.source) = P ∩ e'.target ∧
      D'.carrier \ e'.source = D.carrier \ e'.source ∧ ∀ q, q ≠ p → D'.mark q = D.mark q := by
    intro D' P hs
    refine ⟨(image_inter_source_eq_iff e' _ _).2 fun q hq => (hs.1 q hq).1, ?_, fun q hqp => ?_⟩
    · ext q
      by_cases hq : q ∈ e'.source
      · simp [hq]
      · simp [hq, (hs.2 q hq).1]
    · by_cases hq : q ∈ e'.source
      · rw [(hs.1 q hq).2, hc'.mark_eq_false hq hqp]
      · exact (hs.2 q hq).2
  obtain ⟨a1, a2, a3⟩ := key DA _ hA'
  obtain ⟨b1, b2, b3⟩ := key DB _ hB''
  exact ⟨p, e', hc'.isSmoothChart, hc'.mem_source, hc'.map_eq_zero, hball,
    (image_inter_source_eq_iff e' _ _).2 hc'.mem_iff, hc'.mark_eq, a1, b1, a2, b2,
    fun q hq => ⟨a3 q hq, b3 q hq⟩⟩

end ClosedBallThree

variable [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- Shrinking the picture of a surgery in a crossing chart by a homothety gives an isotopic
diagram. -/
theorem IsCrossingChart.exists_isotopic_smul [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D D₁ : SurfaceDiagram B} {p : F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (h : IsCrossingChart D p e) {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPicture P)
    (hs : IsSurgery D D₁ e P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ D₂ : SurfaceDiagram B, D₁.IsotopicB D₂ ∧ IsSurgery D D₂ e (c • P) := by
  obtain ⟨R, hR2, hR⟩ := exists_closedBall_subset_target h.closedBall_subset
  obtain ⟨G, hG1, hG0, hGK, hGc, hGray⟩ :=
    PlaneIsotopy.exists_radial_isotopy hc hc1 (r := 2) (R := R) (by norm_num) hR2
  obtain ⟨D₂, hiso, hs₂⟩ := hs.exists_isotopic_of_chart hB h.isSmoothChart
    (isCompact_closedBall 0 R) hR G hG1 hG0 hGK
  rw [PlaneIsotopy.image_eq_smul_of_radial hP.mem_iff_of_notMem_ball hc G hG1 hGc hGray] at hs₂
  exact ⟨D₂, hiso, hs₂⟩

/-- Scaling the two axes of a small enough picture of a surgery in a crossing chart gives an
isotopic diagram. -/
theorem IsCrossingChart.exists_isotopic_axis_scaling [IsManifold (𝓡∂ 2) ∞ F]
    (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D : SurfaceDiagram B} {p : F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (h : IsCrossingChart D p e) {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPicture P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, 0 < c → 2 * c ≤ r → ∀ D₁ : SurfaceDiagram B,
      IsSurgery D D₁ e (c • P) → ∃ D₂ : SurfaceDiagram B, D₁.IsotopicB D₂ ∧
        IsSurgery D D₂ e {x | (!₂[a * x 0, b * x 1] : EuclideanSpace ℝ (Fin 2)) ∈ c • P} := by
  obtain ⟨r, hr, G, hG1, hG0, hGK, hGr, hGax⟩ :=
    PlaneIsotopy.exists_axis_scaling_isotopy (a := 1 / a) (b := 1 / b) (R := 2)
      (by positivity) (by positivity) (by norm_num)
  refine ⟨r, hr, fun c hc hcr D₁ hs => ?_⟩
  obtain ⟨D₂, hiso, hs₂⟩ := hs.exists_isotopic_of_chart hB h.isSmoothChart
    (isCompact_closedBall 0 2) h.closedBall_subset G hG1 hG0 hGK
  rw [PlaneIsotopy.image_smul_eq_of_axis_scaling hP.mem_iff_of_notMem_ball (by positivity)
    (by positivity) hc hcr G hG1 hGr hGax] at hs₂
  refine ⟨D₂, hiso, ?_⟩
  have : {x : EuclideanSpace ℝ (Fin 2) |
      (!₂[x 0 / (1 / a), x 1 / (1 / b)] : EuclideanSpace ℝ (Fin 2)) ∈ c • P} =
      {x | (!₂[a * x 0, b * x 1] : EuclideanSpace ℝ (Fin 2)) ∈ c • P} := by
    ext x
    simp only [Set.mem_ofPred_eq, div_div_eq_mul_div, div_one, mul_comm]
  rwa [this] at hs₂

/-- Two crossing charts at the same crossing which near the crossing differ by a positive
scaling of the two axes, possibly followed by the swap of the coordinates, give isotopic
surgeries. -/
theorem IsCrossingChart.isotopic_of_eventually [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D D₁ D₂ : SurfaceDiagram B} {p : F}
    {e₁ e₂ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h₁ : IsCrossingChart D p e₁)
    (h₂ : IsCrossingChart D p e₂) {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPicture P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hloc : ∀ᶠ q in 𝓝 p, (e₂ q 0 = a * e₁ q 0 ∧ e₂ q 1 = b * e₁ q 1) ∨
      (e₂ q 0 = b * e₁ q 1 ∧ e₂ q 1 = a * e₁ q 0))
    (hs₁ : IsSurgery D D₁ e₁ P) (hs₂ : IsSurgery D D₂ e₂ P) : D₁.IsotopicB D₂ := by
  -- an open neighbourhood of the crossing on which the charts are related
  obtain ⟨W₀, hW₀, hW₀o, hpW₀⟩ := eventually_nhds_iff.1 hloc |> fun ⟨t, ht, hto, hpt⟩ =>
    (⟨t, ht, hto, hpt⟩ : ∃ t : Set F, (∀ q ∈ t, (e₂ q 0 = a * e₁ q 0 ∧ e₂ q 1 = b * e₁ q 1) ∨
      (e₂ q 0 = b * e₁ q 1 ∧ e₂ q 1 = a * e₁ q 0)) ∧ IsOpen t ∧ p ∈ t)
  set W : Set F := W₀ ∩ (e₁.source ∩ e₂.source) with hW
  have hWo : IsOpen W := hW₀o.inter (e₁.open_source.inter e₂.open_source)
  have hpW : p ∈ W := ⟨hpW₀, h₁.mem_source, h₂.mem_source⟩
  -- the axis scaling in the first chart
  obtain ⟨r, hr, hscale⟩ := h₁.exists_isotopic_axis_scaling hB hP ha hb
  -- small discs in the two charts inside the neighbourhood
  have hN₁ : e₁.target ∩ e₁.symm ⁻¹' W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine (e₁.isOpen_inter_preimage_symm hWo).mem_nhds ⟨?_, ?_⟩
    · exact h₁.map_eq_zero ▸ e₁.map_source h₁.mem_source
    · rw [Set.mem_preimage, ← h₁.map_eq_zero, e₁.left_inv h₁.mem_source]
      exact hpW
  have hN₂ : e₂.target ∩ e₂.symm ⁻¹' W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine (e₂.isOpen_inter_preimage_symm hWo).mem_nhds ⟨?_, ?_⟩
    · exact h₂.map_eq_zero ▸ e₂.map_source h₂.mem_source
    · rw [Set.mem_preimage, ← h₂.map_eq_zero, e₂.left_inv h₂.mem_source]
      exact hpW
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hN₁
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1 hN₂
  set m : ℝ := min a b with hm
  have hmpos : 0 < m := lt_min ha hb
  set c : ℝ := min (min 1 (r / 2)) (min (ε₂ / 4) (m * ε₁ / 4)) with hc
  have hcpos : 0 < c := by
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcr : 2 * c ≤ r := by
    have : c ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hcε₂ : 2 * c < ε₂ := by
    have : c ≤ ε₂ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hcε₁ : 2 * c < m * ε₁ := by
    have : c ≤ m * ε₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have : 0 < m * ε₁ := by positivity
    linarith
  -- points of the second chart outside the neighbourhood are far from the origin
  have hfar₂ : ∀ q ∈ e₂.source, q ∉ W →
      e₂ q ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * c) := by
    intro q hq hqW hmem
    have : e₂ q ∈ e₂.target ∩ e₂.symm ⁻¹' W :=
      hball₂ (Metric.ball_subset_ball hcε₂.le hmem)
    exact hqW (by simpa [e₂.left_inv hq] using this.2)
  -- points of the first chart outside the neighbourhood are far from the origin, after scaling
  have hfar₁ : ∀ q ∈ e₁.source, q ∉ W →
      (!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2)) ∉
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * c) := by
    intro q hq hqW hmem
    have hx : e₁ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε₁ := by
      rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
      have h1 := norm_sq_plane (!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2))
      have h2 := norm_sq_plane (e₁ q)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have hma : m ≤ a := min_le_left _ _
      have hmb : m ≤ b := min_le_right _ _
      have h3 : (m * ‖e₁ q‖) ^ 2 ≤
          ‖(!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
        rw [h1, mul_pow, h2]
        have e0 := sq_nonneg (e₁ q 0)
        have e1 := sq_nonneg (e₁ q 1)
        have ha2 : m ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hmpos.le hma 2
        have hb2 : m ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hmpos.le hmb 2
        nlinarith
      have h4 : m * ‖e₁ q‖ ≤ ‖(!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2))‖ :=
        (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h3
      have h5 : m * ‖e₁ q‖ < m * ε₁ := by linarith
      exact lt_of_mul_lt_mul_left h5 hmpos.le
    have : e₁ q ∈ e₁.target ∩ e₁.symm ⁻¹' W := hball₁ hx
    exact hqW (by simpa [e₁.left_inv hq] using this.2)
  -- on the neighbourhood the two pictures correspond
  have hkey : ∀ q ∈ W, (e₂ q ∈ c • P ↔
      (!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2)) ∈ c • P) := by
    intro q hq
    rcases hW₀ q hq.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have : e₂ q = !₂[a * e₁ q 0, b * e₁ q 1] := by
        ext i
        fin_cases i <;> simp [h0, h1]
      rw [this]
    · have : e₂ q = !₂[(!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2)) 1,
          (!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2)) 0] := by
        ext i
        fin_cases i <;> simp [h0, h1]
      rw [this, hP.swap_mem_smul_iff hcpos]
  have hcross : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((!₂[a * x 0, b * x 1] : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∨
        (!₂[a * x 0, b * x 1] : EuclideanSpace ℝ (Fin 2)) 1 = 0) ↔ (x 0 = 0 ∨ x 1 = 0) := by
    intro x
    simp [ha.ne', hb.ne']
  -- shrink both surgeries
  obtain ⟨D₁c, hiso₁, hs₁c⟩ := h₁.exists_isotopic_smul hB hP hs₁ hcpos hc1
  obtain ⟨D₂c, hiso₂, hs₂c⟩ := h₂.exists_isotopic_smul hB hP hs₂ hcpos hc1
  -- scale the axes in the first chart
  obtain ⟨D₃, hiso₃, hs₃⟩ := hscale c hcpos hcr D₁c hs₁c
  -- the result is the shrunk surgery in the second chart
  have hs₂' : IsSurgery D D₂c e₁
      {x | (!₂[a * x 0, b * x 1] : EuclideanSpace ℝ (Fin 2)) ∈ c • P} := by
    refine ⟨fun q hq => ⟨?_, ?_⟩, fun q hq => ⟨?_, ?_⟩⟩
    · by_cases hqW : q ∈ W
      · rw [(hs₂c.1 q hqW.2.2).1]
        exact hkey q hqW
      · have hR : (!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2)) ∈ c • P ↔
            q ∈ D.carrier := by
          rw [hP.mem_smul_iff_of_notMem_ball hcpos (hfar₁ q hq hqW), hcross, h₁.mem_iff q hq]
        show q ∈ D₂c.carrier ↔ (!₂[a * e₁ q 0, b * e₁ q 1] : EuclideanSpace ℝ (Fin 2)) ∈ c • P
        rw [hR]
        by_cases hq₂ : q ∈ e₂.source
        · rw [(hs₂c.1 q hq₂).1, hP.mem_smul_iff_of_notMem_ball hcpos (hfar₂ q hq₂ hqW),
            h₂.mem_iff q hq₂]
        · exact (hs₂c.2 q hq₂).1
    · by_cases hq₂ : q ∈ e₂.source
      · exact (hs₂c.1 q hq₂).2
      · rw [(hs₂c.2 q hq₂).2]
        exact h₁.mark_eq_false hq fun hqp => hq₂ (hqp ▸ h₂.mem_source)
    · by_cases hq₂ : q ∈ e₂.source
      · have hqW : q ∉ W := fun hqW => hq hqW.2.1
        rw [(hs₂c.1 q hq₂).1, hP.mem_smul_iff_of_notMem_ball hcpos (hfar₂ q hq₂ hqW),
          h₂.mem_iff q hq₂]
      · exact (hs₂c.2 q hq₂).1
    · by_cases hq₂ : q ∈ e₂.source
      · rw [(hs₂c.1 q hq₂).2]
        exact (h₂.mark_eq_false hq₂ fun hqp => hq (hqp ▸ h₁.mem_source)).symm
      · exact (hs₂c.2 q hq₂).2
  have h32 : D₃ = D₂c := hs₃.unique hs₂'
  exact (hiso₁.trans (h32 ▸ hiso₃)).trans hiso₂.symm

/-- Chart independence of the smoothings, for two crossing charts whose transition map preserves
the first quadrant near the origin: surgeries of a link diagram at one crossing with the same
picture, in two such charts, are isotopic. -/
theorem IsCrossingChart.isotopic_of_isSurgery_of_eventually [IsManifold (𝓡∂ 2) ∞ F]
    (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D D₁ D₂ : SurfaceDiagram B} {p : F}
    {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e)
    (h' : IsCrossingChart D p e') {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPicture P)
    (hquad : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (0 < (e.symm ≫ₕ e') x 0 ∧ 0 < (e.symm ≫ₕ e') x 1) ↔ (0 < x 0 ∧ 0 < x 1))
    (hs : IsSurgery D D₁ e P) (hs' : IsSurgery D D₂ e' P) : D₁.IsotopicB D₂ := by
  -- the transition map between the two charts
  set τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    e.symm ≫ₕ e' with hτ
  have hsymm0 : e.symm 0 = p := by rw [← h.map_eq_zero, e.left_inv h.mem_source]
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target := h.map_eq_zero ▸ e.map_source h.mem_source
  have hτsrc : ∀ x, x ∈ τ.source ↔ x ∈ e.target ∧ e.symm x ∈ e'.source := by
    intro x
    simp [hτ]
  have hτapp : ∀ x, τ x = e' (e.symm x) := fun x => rfl
  have hτsmooth : ContDiffOn ℝ ∞ τ τ.source :=
    h.isSmoothChart.contDiffOn_symm_trans h'.isSmoothChart
  have hτsmooth' : ContDiffOn ℝ ∞ τ.symm τ.target := by
    have := h'.isSmoothChart.contDiffOn_symm_trans h.isSmoothChart
    have hsymm : τ.symm = e'.symm ≫ₕ e := by
      rw [hτ, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    rw [← hsymm] at this
    exact this
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τ.source :=
    (hτsrc 0).2 ⟨h0t, hsymm0 ▸ h'.mem_source⟩
  have hτ0 : τ 0 = 0 := by rw [hτapp, hsymm0, h'.map_eq_zero]
  have hcross : ∀ x ∈ τ.source, (τ x 0 = 0 ∨ τ x 1 = 0) ↔ (x 0 = 0 ∨ x 1 = 0) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := (hτsrc x).1 hx
    rw [hτapp, ← h'.mem_iff _ hx2, h.mem_iff _ (e.map_target hx1), e.right_inv hx1]
  -- its normal form near the origin
  obtain ⟨a, b, ρ, g, ha, hb, hρ, hball, hgs, hg0, hg', hgax, hcase⟩ :=
    PlaneIsotopy.exists_normal_form_of_cross_preserving τ hτsmooth hτsmooth' h0 hτ0 hcross hquad
  -- the isotopy of the plane that realises the nonlinear part
  obtain ⟨r, hr, H, hH1, hH0, hHK, hHr, hHsign⟩ :=
    PlaneIsotopy.exists_linearizing_isotopy (U := Metric.ball 0 ρ) Metric.isOpen_ball
      (Metric.mem_ball_self hρ) hgs hg0 hg' hgax (R := 2) (by norm_num)
  obtain ⟨φ, hφB, hφiso, hφD, hφp, hφe⟩ := h.exists_diffeomorph_isImage_self hB
    (isCompact_closedBall 0 2) h.closedBall_subset H hH1 hH0 hHK (fun x i => hHsign 1 x i)
  -- transport the first surgery by the inverse diffeomorphism
  have hψB : ∀ b ∈ B, φ.symm b = b := fun b hb => by
    conv_lhs => rw [← hφB b hb]
    exact φ.symm_apply_apply b
  have hψp : φ.symm p = p := by
    conv_lhs => rw [← hφp]
    exact φ.symm_apply_apply p
  have hψD : IsImage φ.symm D D := IsImage.symm φ.toHomeomorph hφD
  obtain ⟨D₁', hD₁'⟩ := exists_isImage φ.symm hψB D₁
  have hiso : D₁.IsotopicB D₁' :=
    (hφiso D₁' D₁ (IsImage.symm φ.symm.toHomeomorph hD₁')).symm
  have hc'' := h.image φ.symm hψD
  rw [hψp] at hc''
  have hs'' := hs.image φ.symm hψD hD₁'
  refine hiso.trans (hc''.isotopic_of_eventually hB h' hP ha hb ?_ hs'' hs')
  -- near the crossing the second chart is the first one followed by the linear map
  have hopen : IsOpen (e.source ∩ e'.source ∩ e ⁻¹' Metric.ball 0 (min r ρ)) := by
    have := e.isOpen_inter_preimage (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (ε := min r ρ))
    have h2 : e.source ∩ e'.source ∩ e ⁻¹' Metric.ball 0 (min r ρ) =
        (e.source ∩ e ⁻¹' Metric.ball 0 (min r ρ)) ∩ e'.source := by
      ext q
      simp only [Set.mem_inter_iff]
      tauto
    rw [h2]
    exact this.inter e'.open_source
  have hpmem : p ∈ e.source ∩ e'.source ∩ e ⁻¹' Metric.ball 0 (min r ρ) :=
    ⟨⟨h.mem_source, h'.mem_source⟩, by
      rw [Set.mem_preimage, h.map_eq_zero]
      exact Metric.mem_ball_self (lt_min hr hρ)⟩
  filter_upwards [hopen.mem_nhds hpmem] with q hq
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  have hxρ : e q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ :=
    Metric.ball_subset_ball (min_le_right _ _) hq3
  have hxr : e q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hq3)
  have hτq : τ (e q) = e' q := by rw [hτapp, e.left_inv hq1]
  have hφq : e (φ q) = g (e q) := by
    rw [(hφe q hq1).2, hHr (e q) hxr]
  have hchart : (φ.symm.symm.toHomeomorph.transOpenPartialHomeomorph e) q = e (φ q) := rfl
  rw [hchart, hφq, ← hτq]
  rcases hcase with hc | hc
  · exact Or.inl (hc (e q) hxρ)
  · exact Or.inr (hc (e q) hxρ)

/-- **Chart independence of the smoothings.**  Surgeries of a link diagram at one crossing with
the same picture, in two crossing charts, are isotopic.  The transition map between the charts
preserves the marked pair of quadrants, so it preserves the first quadrant near the origin or
carries it to the third; in the second case the second chart is followed by the half-turn about
the origin, which preserves the picture. -/
theorem IsCrossingChart.isotopic_of_isSurgery [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D D₁ D₂ : SurfaceDiagram B} {p : F}
    {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (h : IsCrossingChart D p e)
    (h' : IsCrossingChart D p e') {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPicture P)
    (hs : IsSurgery D D₁ e P) (hs' : IsSurgery D D₂ e' P) : D₁.IsotopicB D₂ := by
  have hsymm0 : e.symm 0 = p := by rw [← h.map_eq_zero, e.left_inv h.mem_source]
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target := h.map_eq_zero ▸ e.map_source h.mem_source
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (e.symm ≫ₕ e').source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    exact ⟨h0t, hsymm0 ▸ h'.mem_source⟩
  have hτ0 : (e.symm ≫ₕ e') 0 = 0 := by
    show e' (e.symm 0) = 0
    rw [hsymm0, h'.map_eq_zero]
  have hprod : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      0 < (e.symm ≫ₕ e') x 0 * (e.symm ≫ₕ e') x 1 ↔ 0 < x 0 * x 1 := by
    have hm := germ_eq_iff.1 (h'.mark_eq.symm.trans h.mark_eq)
    have ht : Filter.Tendsto e.symm (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) (𝓝 p) := by
      have := e.continuousAt_symm h0t
      rwa [ContinuousAt, hsymm0] at this
    filter_upwards [ht.eventually hm, e.open_target.mem_nhds h0t] with x hx hxt
    show 0 < e' (e.symm x) 0 * e' (e.symm x) 1 ↔ _
    rw [hx, e.right_inv hxt]
  rcases PlaneIsotopy.eventually_quadrant_or_of_eventually_mul_pos _ h0 hτ0 hprod with hq | hq
  · exact h.isotopic_of_isSurgery_of_eventually hB h' hP hq hs hs'
  · refine h.isotopic_of_isSurgery_of_eventually hB h'.transNeg hP ?_ hs (hs'.transNeg hP)
    filter_upwards [hq] with x hx
    rw [← hx]
    show (0 < -(e' (e.symm x) 0) ∧ 0 < -(e' (e.symm x) 1)) ↔ _
    rw [neg_pos, neg_pos]
    rfl

end SurfaceDiagram

end Skein
