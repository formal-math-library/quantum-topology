/-
Maps of a compact set of a surface that are close to the identity together with their difference
quotients are realised by ambient isotopies.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Small displacements are ambient isotopies

Let `S` be a compact surface with boundary and `L` a compact subset of it which contains the
boundary and the marked points.  A family of maps `a s : L → S` is *near the identity* along a
filter if it tends to the identity, and if moreover, read in the charts, the displacement
`a s x - x` has a Lipschitz constant on `L` which tends to zero.  Such a family which fixes the
boundary and the marked points is, eventually, carried out by ambient isotopies.

In one chart the displacement extends to a map of the plane with a small Lipschitz constant which
vanishes on the boundary line; cut off, it gives a homeomorphism close to the identity, isotopic to
the identity by scaling the displacement.  Finitely many charts cover `L`.

## Main definitions and results

* `MarkedSurface.eventually_norm_sub_sub_apply_le`: a `C¹` map on a convex set is strictly
  differentiable at each point of it, within the set.
* `MarkedSurface.ChartEstimate`, `MarkedSurface.IsNearId`: the notion of nearness.
* `MarkedSurface.IsNearId.eventually_ambientIsotopic`: the realisation by ambient isotopies.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace MarkedSurface

/-! ### Two lemmas of analysis -/

/-- A `C¹` map on a convex set is, at each point of the set, strictly differentiable within it. -/
theorem eventually_norm_sub_sub_apply_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} {x : E} (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hf : ContDiffWithinAt ℝ 1 f s x) (hx : x ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[s] x ×ˢ 𝓝[s] x,
      ‖f z.1 - f z.2 - fderivWithin ℝ f s x (z.1 - z.2)‖ ≤ ε * ‖z.1 - z.2‖ := by
  obtain ⟨U, hU, hxU, hcU⟩ := hf.contDiffOn' (m := 1) le_rfl (by simp)
  rw [insert_eq_of_mem hx] at hcU
  have hcont := (hcU.continuousOn_fderivWithin (hu.inter hU) le_rfl) x ⟨hx, hxU⟩
  rw [ContinuousWithinAt, fderivWithin_inter (hU.mem_nhds hxU), tendsto_iff_norm_sub_tendsto_zero]
    at hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.eventually (Iic_mem_nhds hε))
  obtain ⟨δ', hδ', hballU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxU)
  set B := ball x (min δ δ') ∩ s
  have hBU : B ⊆ s ∩ U := fun p hp => ⟨hp.2, hballU (ball_subset_ball (min_le_right _ _) hp.1)⟩
  have hconv : Convex ℝ B := (convex_ball _ _).inter hs
  have hB : B ∈ 𝓝[s] x := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min hδ hδ')))
    self_mem_nhdsWithin
  filter_upwards [prod_mem_prod hB hB] with z hz
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f)
    (f' := fderivWithin ℝ f (s ∩ U)) (φ := fderivWithin ℝ f s x) (C := ε)
    (fun q hq => (((hcU.differentiableOn (by simp)) q (hBU hq)).hasFDerivWithinAt).mono hBU)
    (fun q hq => hball ⟨ball_subset_ball (min_le_left _ _) hq.1, hBU hq⟩) hz.2 hz.1

/-- A map on a set with values in a finite dimensional space has an extension whose Lipschitz
constant is, up to the factor of the space, as good as every Lipschitz constant of the map. -/
theorem exists_lipschitz_extension_of_all {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : α → E) (s : Set α) :
    ∃ g : α → E, ∀ K : ℝ≥0, LipschitzOnWith K f s →
      LipschitzWith (lipschitzExtensionConstant E * K) g ∧ EqOn g f s := by
  by_cases h : {K : ℝ≥0 | LipschitzOnWith K f s}.Nonempty
  · have hbest : LipschitzOnWith (sInf {K : ℝ≥0 | LipschitzOnWith K f s}) f s := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | h0
      · obtain ⟨K, hK⟩ := h
        have := hK.dist_le_mul x hx y hy
        rw [← h0, mul_zero] at this ⊢
        exact this
      · rw [← div_le_iff₀ h0]
        have h1 : (dist (f x) (f y) / dist x y).toNNReal ≤
            sInf {K : ℝ≥0 | LipschitzOnWith K f s} := le_csInf h fun K hK =>
          Real.toNNReal_le_iff_le_coe.2 ((div_le_iff₀ h0).2 (hK.dist_le_mul x hx y hy))
        exact Real.toNNReal_le_iff_le_coe.1 h1
    obtain ⟨g, hg, hgf⟩ := hbest.extend_finite_dimension
    exact ⟨g, fun K hK => ⟨hg.weaken (mul_le_mul_right (csInf_le (OrderBot.bddBelow _) hK) _),
      hgf.symm⟩⟩
  · exact ⟨f, fun K hK => absurd ⟨K, hK⟩ h⟩

/-! ### Nearness to the identity -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {ι : Type*} {l : Filter ι} {L : Set S}

/-- Near `p`, the displacement of the maps `a s` read in the chart at `q` is Lipschitz on `L`,
with a constant that tends to zero along the filter. -/
def ChartEstimate (l : Filter ι) (L : Set S) (a : ι → S → S) (q p : S) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ z : ι × S × S in l ×ˢ (𝓝[L] p ×ˢ 𝓝[L] p),
    ‖(extChartAt (𝓡∂ 2) q (a z.1 z.2.1) - extChartAt (𝓡∂ 2) q z.2.1) -
        (extChartAt (𝓡∂ 2) q (a z.1 z.2.2) - extChartAt (𝓡∂ 2) q z.2.2)‖ ≤
      ε * ‖extChartAt (𝓡∂ 2) q z.2.1 - extChartAt (𝓡∂ 2) q z.2.2‖

/-- The maps `a s` are near the identity on `L`: they tend to it, and so do their difference
quotients in the charts. -/
structure IsNearId (l : Filter ι) (L : Set S) (a : ι → S → S) : Prop where
  /-- The maps tend to the identity, locally uniformly. -/
  tendsto : ∀ p ∈ L, Tendsto (fun z : ι × S => a z.1 z.2) (l ×ˢ 𝓝[L] p) (𝓝 p)
  /-- The displacements have small Lipschitz constants. -/
  estimate : ∀ p ∈ L, ChartEstimate l L a p p

/-- The constant family is near the identity. -/
theorem isNearId_id : IsNearId l L fun _ x => x where
  tendsto _ _ := tendsto_snd.mono_right nhdsWithin_le_nhds
  estimate _ _ ε hε := Eventually.of_forall fun z => by
    simp only [sub_self, norm_zero]
    positivity

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The estimate passes from one chart to another. -/
theorem ChartEstimate.transfer {a : ι → S → S} {q r p : S} (h : ChartEstimate l L a q p)
    (ha : Tendsto (fun z : ι × S => a z.1 z.2) (l ×ˢ 𝓝[L] p) (𝓝 p))
    (hq : p ∈ (extChartAt (𝓡∂ 2) q).source) (hr : p ∈ (extChartAt (𝓡∂ 2) r).source) :
    ChartEstimate l L a r p := by
  intro ε hε
  set e := extChartAt (𝓡∂ 2) q with he
  set e' := extChartAt (𝓡∂ 2) r with he'
  set F := e' ∘ e.symm with hF
  have hy : e p ∈ (e.symm.trans e').source := by
    simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
    exact ⟨e.map_source hq, by rwa [e.left_inv hq]⟩
  have hFd : ContDiffWithinAt ℝ 1 F (range (𝓡∂ 2)) (e p) :=
    (contDiffWithinAt_ext_coord_change (n := ∞) r q hy).of_le (by simp)
  set A := fderivWithin ℝ F (range (𝓡∂ 2)) (e p)
  set η : ℝ := min 1 (ε / (4 * (‖A‖ + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  -- the change of chart does not shrink distances too much
  set F' := e ∘ e'.symm with hF'
  have hy' : e' p ∈ (e'.symm.trans e).source := by
    simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage]
    exact ⟨e'.map_source hr, by rwa [e'.left_inv hr]⟩
  have hF'd : ContDiffWithinAt ℝ 1 F' (range (𝓡∂ 2)) (e' p) :=
    (contDiffWithinAt_ext_coord_change (n := ∞) q r hy').of_le (by simp)
  set A' := fderivWithin ℝ F' (range (𝓡∂ 2)) (e' p)
  set C : ℝ := ‖A'‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hrange : Convex ℝ (range (𝓡∂ 2)) := (𝓡∂ 2).convex_range
  have hu : UniqueDiffOn ℝ (range (𝓡∂ 2)) := (𝓡∂ 2).uniqueDiffOn
  have hmem : ∀ (w : S) (x : S), extChartAt (𝓡∂ 2) w x ∈ range (𝓡∂ 2) :=
    fun w x => by simp only [extChartAt_coe, comp_apply, mem_range_self]
  -- the points and their images in the two charts
  have hsnd : Tendsto (fun z : ι × S => z.2) (l ×ˢ 𝓝[L] p) (𝓝 p) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hin : ∀ {w : S}, p ∈ (extChartAt (𝓡∂ 2) w).source →
      ∀ {b : ι × S → S}, Tendsto b (l ×ˢ 𝓝[L] p) (𝓝 p) →
      Tendsto (fun z => extChartAt (𝓡∂ 2) w (b z)) (l ×ˢ 𝓝[L] p)
        (𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) w p) := fun hw b hb =>
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt' hw).tendsto.comp hb,
      .of_forall fun _ => hmem _ _⟩
  have hfst : Tendsto (fun z : ι × S × S => (z.1, z.2.1)) (l ×ˢ (𝓝[L] p ×ˢ 𝓝[L] p))
      (l ×ˢ 𝓝[L] p) := tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
  have hlst : Tendsto (fun z : ι × S × S => (z.1, z.2.2)) (l ×ˢ (𝓝[L] p ×ˢ 𝓝[L] p))
      (l ×ˢ 𝓝[L] p) := tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)
  have hsrc : ∀ {b : ι × S → S}, Tendsto b (l ×ˢ 𝓝[L] p) (𝓝 p) →
      ∀ᶠ z in l ×ˢ 𝓝[L] p, b z ∈ e.source ∧ b z ∈ e'.source := fun hb =>
    hb (inter_mem (extChartAt_source_mem_nhds' hq) (extChartAt_source_mem_nhds' hr))
  have hstrict := eventually_norm_sub_sub_apply_le hrange hu hFd (hmem _ _) hη0
  have hstrict' := eventually_norm_sub_sub_apply_le hrange hu hF'd (hmem _ _) one_pos
  set ζ : ℝ := min η (ε / (4 * (‖A‖ + 1) * C)) with hζ
  have hζ0 : 0 < ζ := lt_min hη0 (by positivity)
  have hstrictC := eventually_norm_sub_sub_apply_le hrange hu hFd (hmem _ _)
    (show 0 < ε / (4 * C) by positivity)
  filter_upwards [h ζ hζ0, hfst.eventually (hsrc hsnd), hlst.eventually (hsrc hsnd),
    hfst.eventually (hsrc ha), hlst.eventually (hsrc ha),
    (((hin hq hsnd).comp hfst).prodMk ((hin hq hsnd).comp hlst)).eventually hstrictC,
    (((hin hq ha).comp hfst).prodMk ((hin hq ha).comp hlst)).eventually hstrictC,
    (((hin hr hsnd).comp hfst).prodMk ((hin hr hsnd).comp hlst)).eventually hstrict']
    with ⟨s, x, y⟩ h0 hx hy hax hay h1 h2 h3
  simp only [comp_apply] at h1 h2 h3 h0 ⊢
  have hFe : ∀ w : S, w ∈ e.source → F (e w) = e' w := fun w hw => by simp [hF, e.left_inv hw]
  have hFe' : ∀ w : S, w ∈ e'.source → F' (e' w) = e w := fun w hw => by
    simp [hF', e'.left_inv hw]
  rw [hFe _ hx.1, hFe _ hy.1] at h1
  rw [hFe _ hax.1, hFe _ hay.1] at h2
  rw [hFe' _ hx.2, hFe' _ hy.2] at h3
  -- distances in the first chart are bounded by those in the second
  have hxy : ‖e x - e y‖ ≤ C * ‖e' x - e' y‖ := by
    have h4 : ‖A' (e' x - e' y)‖ ≤ ‖A'‖ * ‖e' x - e' y‖ := A'.le_opNorm _
    have h5 := norm_le_norm_sub_add (e x - e y) (A' (e' x - e' y))
    rw [hC]
    nlinarith [norm_nonneg (e' x - e' y)]
  -- the displacement in the first chart
  have hd : ‖e (a s x) - e (a s y)‖ ≤ 2 * ‖e x - e y‖ := by
    have h4 := norm_le_norm_sub_add (e (a s x) - e (a s y)) (e x - e y)
    have h5 : e (a s x) - e (a s y) - (e x - e y) = e (a s x) - e x - (e (a s y) - e y) := by
      abel
    rw [h5] at h4
    have h6 : ζ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith [norm_nonneg (e x - e y)]
  have h7 : ‖e' (a s x) - e' x - (e' (a s y) - e' y)‖ ≤
      ‖A (e (a s x) - e x - (e (a s y) - e y))‖ +
        (ε / (4 * C) * ‖e (a s x) - e (a s y)‖ + ε / (4 * C) * ‖e x - e y‖) := by
    have h8 : e' (a s x) - e' x - (e' (a s y) - e' y) =
        A (e (a s x) - e x - (e (a s y) - e y)) +
          ((e' (a s x) - e' (a s y) - A (e (a s x) - e (a s y))) -
            (e' x - e' y - A (e x - e y))) := by
      simp only [map_sub]
      abel
    rw [h8]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
    exact add_le_add h2 h1
  have h9 : ‖A (e (a s x) - e x - (e (a s y) - e y))‖ ≤
      ε / (4 * C) * ‖e x - e y‖ := by
    refine (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h0 (norm_nonneg _)).trans ?_)
    have h10 : ‖A‖ * ζ ≤ ε / (4 * C) := by
      calc ‖A‖ * ζ ≤ (‖A‖ + 1) * (ε / (4 * (‖A‖ + 1) * C)) :=
            mul_le_mul (by linarith) (min_le_right _ _) hζ0.le (by positivity)
        _ = ε / (4 * C) := by field_simp
    calc ‖A‖ * (ζ * ‖e x - e y‖) = ‖A‖ * ζ * ‖e x - e y‖ := by ring
      _ ≤ ε / (4 * C) * ‖e x - e y‖ := mul_le_mul_of_nonneg_right h10 (norm_nonneg _)
  have hε4 : 0 ≤ ε / (4 * C) := by positivity
  calc ‖e' (a s x) - e' x - (e' (a s y) - e' y)‖
      ≤ 4 * (ε / (4 * C)) * ‖e x - e y‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hd hε4, norm_nonneg (e x - e y)]
    _ = ε / C * ‖e x - e y‖ := by field_simp
    _ ≤ ε / C * (C * ‖e' x - e' y‖) := mul_le_mul_of_nonneg_left hxy (by positivity)
    _ = ε * ‖e' x - e' y‖ := by field_simp

/-- The estimate in the chart of a point of a compact set holds, eventually, on all of the set. -/
theorem IsNearId.eventually_forall_le {a : ι → S → S} (ha : IsNearId l L a) {q : S} {K : Set S}
    (hK : IsCompact K) (hKL : K ⊆ L) (hKq : K ⊆ (extChartAt (𝓡∂ 2) q).source) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ x ∈ K, a s x ∈ (extChartAt (𝓡∂ 2) q).source ∧
      ‖extChartAt (𝓡∂ 2) q (a s x) - extChartAt (𝓡∂ 2) q x‖ ≤ ε ∧
      ∀ y ∈ K, ‖(extChartAt (𝓡∂ 2) q (a s x) - extChartAt (𝓡∂ 2) q x) -
          (extChartAt (𝓡∂ 2) q (a s y) - extChartAt (𝓡∂ 2) q y)‖ ≤
        ε * ‖extChartAt (𝓡∂ 2) q x - extChartAt (𝓡∂ 2) q y‖ := by
  set e := extChartAt (𝓡∂ 2) q
  -- the displacement is small at each point
  have hdisp : ∀ p ∈ K, ∀ δ > (0 : ℝ), ∀ᶠ z : ι × S in l ×ˢ 𝓝[L] p,
      a z.1 z.2 ∈ e.source ∧ z.2 ∈ e.source ∧ ‖e (a z.1 z.2) - e z.2‖ ≤ δ := fun p hp δ hδ => by
    have h1 := ha.tendsto p (hKL hp)
    have h2 : Tendsto (fun z : ι × S => z.2) (l ×ˢ 𝓝[L] p) (𝓝 p) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hc := continuousAt_extChartAt' (I := 𝓡∂ 2) (hKq hp)
    have h3 : Tendsto (fun z : ι × S => ‖e (a z.1 z.2) - e z.2‖) (l ×ˢ 𝓝[L] p) (𝓝 0) := by
      simpa only [comp_def, sub_self, norm_zero] using
        ((hc.tendsto.comp h1).sub (hc.tendsto.comp h2)).norm
    exact (h1.eventually (extChartAt_source_mem_nhds' (hKq hp))).and
      ((h2.eventually (extChartAt_source_mem_nhds' (hKq hp))).and
        (h3.eventually (Iic_mem_nhds hδ)))
  have hsmall : ∀ δ > (0 : ℝ), ∀ᶠ s in l, ∀ x ∈ K, a s x ∈ e.source ∧
      ‖e (a s x) - e x‖ ≤ δ := by
    intro δ hδ
    have h1 : ∀ p ∈ K, ∀ᶠ z : ι × S in l ×ˢ 𝓝 p, z.2 ∈ K →
        a z.1 z.2 ∈ e.source ∧ ‖e (a z.1 z.2) - e z.2‖ ≤ δ := fun p hp => by
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hdisp p hp δ hδ)
      rw [eventually_nhdsWithin_iff] at hQ
      exact eventually_prod_iff.2 ⟨P, hP, _, hQ, fun hs y hy hyK =>
        ⟨(hPQ hs (hy (hKL hyK))).1, (hPQ hs (hy (hKL hyK))).2.2⟩⟩
    have h2 : ∀ᶠ z : ι × S in l ×ˢ 𝓝ˢ K, z.2 ∈ K →
        a z.1 z.2 ∈ e.source ∧ ‖e (a z.1 z.2) - e z.2‖ ≤ δ :=
      hK.mem_prod_nhdsSet_of_forall h1
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h2
    filter_upwards [hP] with s hs x hx using hPQ hs (subset_of_mem_nhdsSet hQ hx) hx
  -- the difference quotients are small near each pair
  have hpair : ∀ p ∈ K ×ˢ K, ∀ᶠ z : ι × S × S in l ×ˢ 𝓝 p, z.2 ∈ K ×ˢ K →
      ‖(e (a z.1 z.2.1) - e z.2.1) - (e (a z.1 z.2.2) - e z.2.2)‖ ≤
        ε * ‖e z.2.1 - e z.2.2‖ := by
    rintro ⟨p, p'⟩ ⟨hp, hp'⟩
    rw [nhds_prod_eq]
    by_cases hpp : p = p'
    · subst hpp
      have h1 := (ha.estimate p (hKL hp)).transfer (r := q) (ha.tendsto p (hKL hp))
        (mem_extChartAt_source p) (hKq hp) ε hε
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
      obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hQQ⟩ := eventually_prod_iff.1 hQ
      rw [eventually_nhdsWithin_iff] at hQ₁ hQ₂
      exact eventually_prod_iff.2 ⟨P, hP, fun w => (w.1 ∈ L → Q₁ w.1) ∧ (w.2 ∈ L → Q₂ w.2),
        eventually_prod_iff.2 ⟨_, hQ₁, _, hQ₂, fun ha b hb => ⟨ha, hb⟩⟩,
        fun hs w hw hwK => hPQ hs (hQQ (hw.1 (hKL hwK.1)) (hw.2 (hKL hwK.2)))⟩
    · have hne : 0 < ‖e p - e p'‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun h => hpp (e.injOn (hKq hp) (hKq hp') h))
      have hcont : Tendsto (fun w : S × S => ‖e w.1 - e w.2‖) (𝓝 p ×ˢ 𝓝 p')
          (𝓝 ‖e p - e p'‖) :=
        (((continuousAt_extChartAt' (hKq hp)).tendsto.comp tendsto_fst).sub
          ((continuousAt_extChartAt' (hKq hp')).tendsto.comp tendsto_snd)).norm
      refine eventually_prod_iff.2 ⟨_, hsmall (ε * (‖e p - e p'‖ / 2) / 2) (by positivity), _,
        hcont.eventually (Ici_mem_nhds (half_lt_self hne)), fun hs w hw hwK => ?_⟩
      refine (norm_sub_le _ _).trans ?_
      have := (hs _ hwK.1).2
      have := (hs _ hwK.2).2
      have h3 : ε * (‖e p - e p'‖ / 2) ≤ ε * ‖e w.1 - e w.2‖ :=
        mul_le_mul_of_nonneg_left hw hε.le
      linarith
  have hq := (hK.prod hK).mem_prod_nhdsSet_of_forall hpair
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hq
  filter_upwards [hP, hsmall ε hε] with s hs hs' x hx
  exact ⟨(hs' x hx).1, (hs' x hx).2,
    fun y hy => hPQ hs (y := (x, y)) (subset_of_mem_nhdsSet hQ ⟨hx, hy⟩) ⟨hx, hy⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A compact set on which the maps tend to the identity is, eventually, not moved into a closed
set disjoint from it. -/
theorem IsNearId.eventually_forall_notMem {a : ι → S → S} (ha : IsNearId l L a) {Q N : Set S}
    (hQ : IsCompact Q) (hQL : Q ⊆ L) (hN : IsClosed N) (hQN : Disjoint Q N) :
    ∀ᶠ s in l, ∀ x ∈ Q, a s x ∉ N := by
  have h1 : ∀ p ∈ Q, ∀ᶠ z : ι × S in l ×ˢ 𝓝 p, z.2 ∈ Q → a z.1 z.2 ∉ N := fun p hp => by
    obtain ⟨P, hP, R, hR, hPR⟩ := eventually_prod_iff.1 ((ha.tendsto p (hQL hp)).eventually
      (hN.isOpen_compl.mem_nhds (Set.disjoint_left.1 hQN hp)))
    rw [eventually_nhdsWithin_iff] at hR
    exact eventually_prod_iff.2 ⟨P, hP, _, hR, fun hs y hy hyQ => hPR hs (hy (hQL hyQ))⟩
  obtain ⟨P, hP, R, hR, hPR⟩ := eventually_prod_iff.1 (hQ.mem_prod_nhdsSet_of_forall h1)
  filter_upwards [hP] with s hs x hx using hPR hs (subset_of_mem_nhdsSet hR hx) hx

/-! ### Displacements of the half-plane -/

/-- A displacement with Lipschitz constant below one which vanishes on the boundary line gives,
by scaling, an isotopy of the closed half-plane. -/
theorem exists_isotopy_halfSpace {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ≥0}
    (hg : LipschitzWith c g) (hc : c < 1)
    (hwall : ∀ z : (EuclideanSpace ℝ (Fin 2)), z 0 = 0 → g z = 0) :
    ∃ G G' : unitInterval → EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
      Continuous (fun x : unitInterval × EuclideanHalfSpace 2 => G x.1 x.2) ∧
      (∀ t, Continuous (G' t)) ∧ (∀ t w, G' t (G t w) = w) ∧ (∀ t w, G t (G' t w) = w) ∧
      ∀ t w, (G t w).1 = w.1 + (t : ℝ) • g w.1 := by
  have hbound : ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin 2)),
      |((t : ℝ) • g z) 0| ≤ c * |z 0| := fun t z => by
    have h1 : ‖g z - g (z - z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ≤ c * |z 0| := by
      refine (hg.norm_sub_le _ _).trans (le_of_eq ?_)
      simp [norm_smul]
    rw [hwall (z - z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp), sub_zero] at h1
    calc |((t : ℝ) • g z) 0| ≤ ‖(t : ℝ) • g z‖ := by
          simpa using PiLp.norm_apply_le ((t : ℝ) • g z) 0
      _ ≤ 1 * ‖g z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
          exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
      _ ≤ c * |z 0| := by rwa [one_mul]
  have hL : ∀ t : unitInterval, LipschitzWith c fun z => (t : ℝ) • g z := fun t =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact (mul_le_mul_of_nonneg_right t.2.2 dist_nonneg).trans
        (by rw [one_mul]; exact hg.dist_le_mul x y)
  set F := fun t : unitInterval => LipschitzPerturbation.homeomorph _ (hL t) hc with hF
  have hc' : (c : ℝ) < 1 := hc
  have hfwd : ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin 2)),
      0 ≤ z 0 → 0 ≤ F t z 0 := fun t z hz => by
    have h1 := (abs_le.1 (hbound t z)).1
    have h2 : F t z 0 = z 0 + ((t : ℝ) • g z) 0 := rfl
    rw [abs_of_nonneg hz] at h1
    rw [h2]
    nlinarith
  have hbwd : ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin 2)),
      0 ≤ F t z 0 → 0 ≤ z 0 := fun t z hz => by
    by_contra hneg
    have h1 := (abs_le.1 (hbound t z)).2
    have h2 : F t z 0 = z 0 + ((t : ℝ) • g z) 0 := rfl
    rw [abs_of_neg (not_le.1 hneg)] at h1
    rw [h2] at hz
    nlinarith [not_le.1 hneg]
  refine ⟨fun t w => ⟨F t w.1, hfwd t _ w.2⟩,
    fun t w => ⟨(F t).symm w.1, hbwd t _ (by rw [Homeomorph.apply_symm_apply]; exact w.2)⟩,
    ?_, fun t => ((F t).symm.continuous.comp continuous_subtype_val).subtype_mk _,
    fun t w => Subtype.ext ((F t).symm_apply_apply _),
    fun t w => Subtype.ext ((F t).apply_symm_apply _), fun t w => rfl⟩
  refine Continuous.subtype_mk ?_ _
  have := hg.continuous
  simp only [hF, LipschitzPerturbation.homeomorph_apply]
  fun_prop

/-! ### Realisation by ambient isotopies -/

variable [T2Space S]

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- Around each point there is a half-disc of a chart inside the target of the chart. -/
theorem exists_closedBall_inter_range_subset_target (q : S) :
    ∃ R > (0 : ℝ), closedBall (extChartAt (𝓡∂ 2) q q) R ∩ range (𝓡∂ 2) ⊆
      (extChartAt (𝓡∂ 2) q).target := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) q)
  exact ⟨δ / 2, half_pos hδ, (inter_subset_inter_left _
    (closedBall_subset_ball (half_lt_self hδ))).trans hball⟩

/-- The cut-off function of the step around a point. -/
private def cutOff (y₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (min 1 (2 - ‖z - y₀‖ / (R / 4)))

private theorem cutOff_mem (y₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    cutOff y₀ R z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem cutOff_eq_one {y₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z - y₀‖ ≤ R / 4) :
    cutOff y₀ R z = 1 := by
  have h1 : ‖z - y₀‖ / (R / 4) ≤ 1 := (div_le_one (by positivity)).2 hz
  rw [cutOff, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem cutOff_eq_zero {y₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : R / 2 ≤ ‖z - y₀‖) :
    cutOff y₀ R z = 0 := by
  have h1 : 2 ≤ ‖z - y₀‖ / (R / 4) := (le_div_iff₀ (by positivity)).2 (by linarith)
  rw [cutOff, max_eq_left (min_le_right _ _ |>.trans (by linarith))]

private theorem abs_cutOff_sub_le (y₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (z w : EuclideanSpace ℝ (Fin 2)) :
    |cutOff y₀ R z - cutOff y₀ R w| ≤ 4 / R * ‖z - w‖ := by
  unfold cutOff
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using by positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using by positivity) ?_)
  have h1 : 2 - ‖z - y₀‖ / (R / 4) - (2 - ‖w - y₀‖ / (R / 4)) =
      4 / R * (‖w - y₀‖ - ‖z - y₀‖) := by field_simp; ring
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 4 / R)]
  refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)) (by positivity)
  rw [sub_sub_sub_cancel_right, norm_sub_rev]

/-- One step of the realisation: near `q` the family `a` is replaced by `σ`, and the change is
an ambient isotopy supported in a chart disc around `q`. -/
theorem IsNearId.exists_step {a σ : ι → S → S} {M : Set S} (hL : IsCompact L)
    (hbL : (𝓡∂ 2).boundary S ⊆ L) (hML : M ⊆ L) (ha : IsNearId l L a) (hσ : IsNearId l L σ)
    (hafix : ∀ᶠ s in l, ∀ x ∈ (𝓡∂ 2).boundary S ∪ M, a s x = x)
    (hσfix : ∀ᶠ s in l, ∀ x ∈ (𝓡∂ 2).boundary S ∪ M, σ s x = x) {q : S} (hq : q ∈ L) {R : ℝ}
    (hR : 0 < R) (hRt : closedBall (extChartAt (𝓡∂ 2) q q) R ∩ range (𝓡∂ 2) ⊆
      (extChartAt (𝓡∂ 2) q).target) :
    ∃ a' : ι → S → S, IsNearId l L a' ∧
      (∀ᶠ s in l, ∀ x ∈ (𝓡∂ 2).boundary S ∪ M, a' s x = x) ∧
      (∀ᶠ s in l, ∀ x ∈ L, a s x = σ s x → a' s x = σ s x) ∧
      (∀ᶠ s in l, ∀ x ∈ L, x ∈ (extChartAt (𝓡∂ 2) q).source →
        ‖extChartAt (𝓡∂ 2) q x - extChartAt (𝓡∂ 2) q q‖ < R / 8 → a' s x = σ s x) ∧
      ∀ᶠ s in l, ∀ K ⊆ L, AmbientIsotopic M (a s '' K) (a' s '' K) := by
  classical
  have : Nonempty S := ⟨q⟩
  set e := extChartAt (𝓡∂ 2) q with he
  set y₀ := e q with hy₀
  have hrc : IsClosed (range (𝓡∂ 2)) := (𝓡∂ 2).isClosed_range
  have hrange : ∀ x : S, e x ∈ range (𝓡∂ 2) := fun x => by
    simp only [he, extChartAt_coe, comp_apply, mem_range_self]
  have hdisc : ∀ {r : ℝ}, r ≤ R → IsCompact (e.symm '' (closedBall y₀ r ∩ range (𝓡∂ 2))) :=
    fun {r} hr => ((isCompact_closedBall y₀ r).inter_right hrc).image_of_continuousOn
      ((continuousOn_extChartAt_symm q).mono
        ((inter_subset_inter_left _ (closedBall_subset_closedBall hr)).trans hRt))
  have hmemdisc : ∀ {r : ℝ}, r ≤ R → ∀ x, x ∈ e.symm '' (closedBall y₀ r ∩ range (𝓡∂ 2)) ↔
      x ∈ e.source ∧ e x ∈ closedBall y₀ r := fun {r} hr x => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ e.target := hRt ⟨closedBall_subset_closedBall hr hz.1, hz.2⟩
      exact ⟨e.map_target hzt, by rw [e.right_inv hzt]; exact hz.1⟩
    · exact fun h => ⟨e x, ⟨h.2, hrange x⟩, e.left_inv h.1⟩
  -- the part of `L` in the disc
  set K₀ := L ∩ e.symm '' (closedBall y₀ R ∩ range (𝓡∂ 2)) with hK₀
  have hK₀c : IsCompact K₀ := hL.inter (hdisc le_rfl)
  have hK₀mem : ∀ x, x ∈ K₀ ↔ x ∈ L ∧ x ∈ e.source ∧ e x ∈ closedBall y₀ R := fun x => by
    rw [hK₀, mem_inter_iff, hmemdisc le_rfl]
  have hK₀e : K₀ ⊆ e.source := fun x hx => ((hK₀mem x).1 hx).2.1
  have hqK₀ : q ∈ K₀ := (hK₀mem q).2 ⟨hq, mem_extChartAt_source q, by simp [y₀, hR.le]⟩
  -- what is moved into the middle disc comes from the disc
  obtain hpre : ∀ᶠ s in l, ∀ x ∈ L, a s x ∈ e.source → e (a s x) ∈ closedBall y₀ (R / 2) →
      x ∈ K₀ := by
    have hO : IsOpen (e.source ∩ e ⁻¹' ball y₀ R) :=
      (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball
    have hdisj : Disjoint (L \ (e.source ∩ e ⁻¹' ball y₀ R))
        (e.symm '' (closedBall y₀ (R / 2) ∩ range (𝓡∂ 2))) := by
      refine Set.disjoint_left.2 fun x hx hx' => hx.2 ?_
      rw [hmemdisc (half_le_self hR.le)] at hx'
      exact ⟨hx'.1, closedBall_subset_ball (half_lt_self hR) hx'.2⟩
    filter_upwards [ha.eventually_forall_notMem (hL.diff hO) sdiff_subset
      (hdisc (half_le_self hR.le)).isClosed hdisj] with s hs x hxL hxs hxb
    by_contra hK
    refine hs x ⟨hxL, fun h => hK ((hK₀mem x).2 ⟨hxL, h.1, ball_subset_closedBall h.2⟩)⟩ ?_
    exact (hmemdisc (half_le_self hR.le) _).2 ⟨hxs, hxb⟩
  -- the displacement from `a` to `σ` and its extension
  choose D hD using fun s => exists_lipschitz_extension_of_all
    (fun z => e (σ s (invFunOn (fun x => e (a s x)) K₀ z)) - z) ((fun x => e (a s x)) '' K₀)
  set g : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun s z => cutOff y₀ R z • D s z with hg
  set C := ((lipschitzExtensionConstant (EuclideanSpace ℝ (Fin 2)) : ℝ≥0) : ℝ)
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have hbig : ∀ ε > (0 : ℝ), ∀ᶠ s in l, LipschitzWith ε.toNNReal (g s) ∧ (∀ z, ‖g s z‖ ≤ ε) ∧
      (∀ z : (EuclideanSpace ℝ (Fin 2)), z ∈ range (𝓡∂ 2) → z 0 = 0 → g s z = 0) ∧
      (∀ x ∈ (𝓡∂ 2).boundary S ∪ M, x ∈ e.source → g s (e x) = 0) ∧
      ∀ x ∈ K₀, D s (e (a s x)) = e (σ s x) - e (a s x) := by
    intro ε hε
    set κ : ℝ := 2 + 4 * C * (2 * R + 1) with hκ
    have hκ0 : 0 < κ := by positivity
    set η : ℝ := min (1 / 2) (ε / (κ + 4 * C + 4 / R * κ + 1)) with hη
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 / 2 := min_le_left _ _
    have hη2 : η * (κ + 4 * C + 4 / R * κ + 1) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    filter_upwards [ha.eventually_forall_le hK₀c inter_subset_left hK₀e hη0,
      hσ.eventually_forall_le hK₀c inter_subset_left hK₀e hη0, hafix, hσfix]
      with s hsa hsσ hfa hfσ
    -- two points of the disc
    have hlow : ∀ x ∈ K₀, ∀ y ∈ K₀, ‖e x - e y‖ ≤ 2 * ‖e (a s x) - e (a s y)‖ := by
      intro x hx y hy
      have h1 := (hsa x hx).2.2 y hy
      have h2 := norm_le_norm_sub_add (e x - e y) (e (a s x) - e (a s y))
      have h3 : e x - e y - (e (a s x) - e (a s y)) =
          -(e (a s x) - e x - (e (a s y) - e y)) := by abel
      rw [h3, norm_neg] at h2
      nlinarith [norm_nonneg (e x - e y)]
    have hinj : InjOn (fun x => e (a s x)) K₀ := fun x hx y hy hxy => by
      have h1 := hlow x hx y hy
      rw [show e (a s x) = e (a s y) from hxy, sub_self, norm_zero, mul_zero] at h1
      exact e.injOn (hK₀e hx) (hK₀e hy) (sub_eq_zero.1 (norm_le_zero_iff.1 h1))
    set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z => e (σ s (invFunOn (fun x => e (a s x)) K₀ z)) - z with hf
    have hfeval : ∀ x ∈ K₀, f (e (a s x)) = e (σ s x) - e (a s x) := fun x hx => by
      simp only [hf]
      rw [hinj.leftInvOn_invFunOn hx]
    have hfLip : LipschitzOnWith (4 * η).toNNReal f ((fun x => e (a s x)) '' K₀) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), hfeval x hx,
        hfeval y hy]
      have h1 := (hsa x hx).2.2 y hy
      have h2 := (hsσ x hx).2.2 y hy
      have h3 : e (σ s x) - e (a s x) - (e (σ s y) - e (a s y)) =
          e (σ s x) - e x - (e (σ s y) - e y) - (e (a s x) - e x - (e (a s y) - e y)) := by abel
      rw [h3]
      have := norm_sub_le (e (σ s x) - e x - (e (σ s y) - e y))
        (e (a s x) - e x - (e (a s y) - e y))
      nlinarith [hlow x hx y hy]
    obtain ⟨hDL, hDeq⟩ := hD s _ hfLip
    have hDeval : ∀ x ∈ K₀, D s (e (a s x)) = e (σ s x) - e (a s x) := fun x hx => by
      rw [hDeq (mem_image_of_mem _ hx)]
      exact hfeval x hx
    have hDL' : ∀ z w, ‖D s z - D s w‖ ≤ 4 * C * η * ‖z - w‖ := fun z w => by
      refine (hDL.norm_sub_le z w).trans (le_of_eq ?_)
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
      ring
    -- the displacement is small on the disc
    have hDsmall : ∀ z ∈ closedBall y₀ R, ‖D s z‖ ≤ κ * η := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 := hDL' z (e (a s q))
      have h2 : ‖D s (e (a s q))‖ ≤ 2 * η := by
        rw [hDeval q hqK₀]
        have := (hsσ q hqK₀).2.1
        have := (hsa q hqK₀).2.1
        have := norm_sub_le (e (σ s q) - y₀) (e (a s q) - y₀)
        rw [sub_sub_sub_cancel_right] at this
        linarith
      have h3 : ‖z - e (a s q)‖ ≤ 2 * R + 1 := by
        have := (hsa q hqK₀).2.1
        have := norm_sub_le_norm_sub_add_norm_sub z y₀ (e (a s q))
        rw [norm_sub_rev y₀] at this
        linarith
      calc ‖D s z‖ ≤ ‖D s z - D s (e (a s q))‖ + ‖D s (e (a s q))‖ := norm_le_norm_sub_add _ _
        _ ≤ 4 * C * η * (2 * R + 1) + 2 * η := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = κ * η := by rw [hκ]; ring
    -- the cut-off displacement
    have hgsmall : ∀ z, ‖g s z‖ ≤ ε := fun z => by
      have hm := cutOff_mem y₀ R z
      by_cases hz : R / 2 ≤ ‖z - y₀‖
      · simp [hg, cutOff_eq_zero hR hz, hε.le]
      · simp only [hg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm.1]
        refine (mul_le_of_le_one_left (norm_nonneg _) hm.2).trans
          ((hDsmall z (mem_closedBall_iff_norm.2 (by linarith [not_le.1 hz]))).trans ?_)
        have : 0 ≤ η * (4 * C + 4 / R * κ + 1) := by positivity
        nlinarith
    have hgfix : ∀ x ∈ (𝓡∂ 2).boundary S ∪ M, x ∈ e.source → g s (e x) = 0 := by
      intro x hx hxe
      by_cases hz : R / 2 ≤ ‖e x - y₀‖
      · simp [hg, cutOff_eq_zero hR hz]
      · have hxK : x ∈ K₀ := (hK₀mem x).2 ⟨hx.elim (fun h => hbL h) (fun h => hML h), hxe,
          mem_closedBall_iff_norm.2 (by linarith [not_le.1 hz])⟩
        have h1 := hDeval x hxK
        rw [hfa x hx, hfσ x hx, sub_self] at h1
        simp [hg, h1]
    refine ⟨LipschitzWith.of_dist_le_mul fun z w => ?_, hgsmall, fun z hzr hz0 => ?_, hgfix,
      hDeval⟩
    · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hε.le]
      have key : ∀ z w, ¬ R / 2 ≤ ‖w - y₀‖ → ‖g s z - g s w‖ ≤ ε * ‖z - w‖ := by
        intro z w hw
        have h1 : g s z - g s w =
            cutOff y₀ R z • (D s z - D s w) + (cutOff y₀ R z - cutOff y₀ R w) • D s w := by
          simp only [hg, smul_sub, sub_smul]
          abel
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hm := cutOff_mem y₀ R z
        have h2 := hDsmall w (mem_closedBall_iff_norm.2 (by linarith [not_le.1 hw]))
        calc |cutOff y₀ R z| * ‖D s z - D s w‖ + |cutOff y₀ R z - cutOff y₀ R w| * ‖D s w‖
            ≤ 1 * (4 * C * η * ‖z - w‖) + 4 / R * ‖z - w‖ * (κ * η) := by
              gcongr
              · rw [abs_of_nonneg hm.1]
                exact hm.2
              · exact hDL' z w
              · exact abs_cutOff_sub_le y₀ hR z w
          _ = η * (4 * C + 4 / R * κ) * ‖z - w‖ := by ring
          _ ≤ ε * ‖z - w‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              nlinarith
      by_cases hw : R / 2 ≤ ‖w - y₀‖
      · by_cases hz : R / 2 ≤ ‖z - y₀‖
        · simp only [hg, cutOff_eq_zero hR hz, cutOff_eq_zero hR hw, zero_smul, sub_self,
            norm_zero]
          positivity
        · rw [norm_sub_rev, norm_sub_rev z w]
          exact key w z hz
      · exact key z w hw
    · by_cases hz : R / 2 ≤ ‖z - y₀‖
      · simp [hg, cutOff_eq_zero hR hz]
      · have hzt : z ∈ e.target :=
          hRt ⟨mem_closedBall_iff_norm.2 (by linarith [not_le.1 hz]), hzr⟩
        have hb : e.symm z ∈ (𝓡∂ 2).boundary S := by
          refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := q) ?_).2 ?_
          · rw [← extChartAt_source (𝓡∂ 2)]
            exact e.map_target hzt
          · rw [← he, e.right_inv hzt]
            exact hz0
        have h1 := hgfix _ (Or.inl hb) (e.map_target hzt)
        rwa [e.right_inv hzt] at h1
  -- the new family
  set a' : ι → S → S := fun s x =>
    if a s x ∈ e.source then e.symm (e (a s x) + g s (e (a s x))) else a s x with ha'
  have hrest : ∀ s x, (a s x ∈ e.source → R / 2 ≤ ‖e (a s x) - y₀‖) → a' s x = a s x := by
    intro s x h
    simp only [ha']
    split_ifs with hx
    · simp [hg, cutOff_eq_zero hR (h hx), e.left_inv hx]
    · rfl
  -- the cut-off displacement is, eventually, carried out by isotopies of the half-plane
  have hiso : ∀ᶠ s in l, ∃ G G' : unitInterval → EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
      Continuous (fun x : unitInterval × EuclideanHalfSpace 2 => G x.1 x.2) ∧
      (∀ t, Continuous (G' t)) ∧ (∀ t w, G' t (G t w) = w) ∧ (∀ t w, G t (G' t w) = w) ∧
      ∀ t w, (G t w).1 = w.1 + (t : ℝ) • g s w.1 := by
    filter_upwards [hbig (1 / 2) (by norm_num)] with s hs
    exact exists_isotopy_halfSpace hs.1 (Real.toNNReal_lt_one.2 (by norm_num)) fun z hz =>
      hs.2.2.1 z (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz.ge) hz
  have hfar : ∀ p, p ∉ e.symm '' (closedBall y₀ (R / 2) ∩ range (𝓡∂ 2)) → p ∈ L →
      ∀ᶠ z : ι × S in l ×ˢ 𝓝[L] p, a' z.1 z.2 = a z.1 z.2 := by
    intro p hp hpL
    filter_upwards [(ha.tendsto p hpL).eventually
      ((hdisc (half_le_self hR.le)).isClosed.isOpen_compl.mem_nhds hp)] with z hz
    refine hrest _ _ fun hsrc => not_lt.1 fun hlt => hz ?_
    exact (hmemdisc (half_le_self hR.le) _).2 ⟨hsrc, mem_closedBall_iff_norm.2 hlt.le⟩
  have hnear : ∀ p ∈ e.source, p ∈ L → ∀ᶠ z : ι × S in l ×ˢ 𝓝[L] p,
      a z.1 z.2 ∈ e.source ∧ e (a z.1 z.2) + g z.1 (e (a z.1 z.2)) ∈ e.target := by
    intro p hp hpL
    have h1 := ha.tendsto p hpL
    have h2 : Tendsto (fun z : ι × S => g z.1 (e (a z.1 z.2))) (l ×ˢ 𝓝[L] p) (𝓝 0) :=
      NormedAddGroup.tendsto_nhds_zero.2 fun ε hε =>
        (tendsto_fst.eventually (hbig (ε / 2) (half_pos hε))).mono fun z hz =>
          (hz.2.1 _).trans_lt (half_lt_self hε)
    have h3 := ((continuousAt_extChartAt' (I := 𝓡∂ 2) hp).tendsto.comp h1).add h2
    rw [← he, add_zero] at h3
    have h4 : ∀ᶠ z : ι × S in l ×ˢ 𝓝[L] p,
        e (a z.1 z.2) + g z.1 (e (a z.1 z.2)) ∈ range (𝓡∂ 2) := by
      filter_upwards [tendsto_fst.eventually hiso] with z ⟨G, _, _, _, _, _, hG⟩
      obtain ⟨w, hw⟩ := hrange (a z.1 z.2)
      refine ⟨G 1 w, ?_⟩
      rw [show (𝓡∂ 2) (G 1 w) = (G 1 w).1 from rfl, hG, ← hw, Icc.coe_one, one_smul]
      rfl
    exact (h1.eventually (extChartAt_source_mem_nhds' hp)).and
      ((tendsto_nhdsWithin_iff.2 ⟨h3, h4⟩).eventually (extChartAt_target_mem_nhdsWithin' hp))
  have hcase : ∀ p, p ∈ e.symm '' (closedBall y₀ (R / 2) ∩ range (𝓡∂ 2)) → p ∈ e.source :=
    fun p hp => ((hmemdisc (half_le_self hR.le) p).1 hp).1
  have hlim : ∀ p ∈ L, Tendsto (fun z : ι × S => a' z.1 z.2) (l ×ˢ 𝓝[L] p) (𝓝 p) := by
    intro p hp
    by_cases hpd : p ∈ e.symm '' (closedBall y₀ (R / 2) ∩ range (𝓡∂ 2))
    · have hps := hcase p hpd
      have h2 : Tendsto (fun z : ι × S => g z.1 (e (a z.1 z.2))) (l ×ˢ 𝓝[L] p) (𝓝 0) :=
        NormedAddGroup.tendsto_nhds_zero.2 fun ε hε =>
          (tendsto_fst.eventually (hbig (ε / 2) (half_pos hε))).mono fun z hz =>
            (hz.2.1 _).trans_lt (half_lt_self hε)
      have h3 := ((continuousAt_extChartAt' (I := 𝓡∂ 2) hps).tendsto.comp (ha.tendsto p hp)).add h2
      rw [← he, add_zero] at h3
      have h5 := ((continuousOn_extChartAt_symm q) _ (e.map_source hps)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h3, (hnear p hps hp).mono fun z hz => hz.2⟩)
      rw [← he, e.left_inv hps] at h5
      refine h5.congr' ((hnear p hps hp).mono fun z hz => ?_)
      simp only [ha', comp_apply, if_pos hz.1]
    · exact (ha.tendsto p hp).congr' ((hfar p hpd hp).mono fun z hz => hz.symm)
  refine ⟨a', ⟨hlim, fun p hp => ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- the estimate
    have hfst : Tendsto (fun z : ι × S × S => (z.1, z.2.1)) (l ×ˢ (𝓝[L] p ×ˢ 𝓝[L] p))
        (l ×ˢ 𝓝[L] p) := tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
    have hsnd : Tendsto (fun z : ι × S × S => (z.1, z.2.2)) (l ×ˢ (𝓝[L] p ×ˢ 𝓝[L] p))
        (l ×ˢ 𝓝[L] p) := tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)
    by_cases hpd : p ∈ e.symm '' (closedBall y₀ (R / 2) ∩ range (𝓡∂ 2))
    · have hps := hcase p hpd
      refine ChartEstimate.transfer (q := q) (fun ε hε => ?_) (hlim p hp) hps
        (mem_extChartAt_source p)
      filter_upwards [(ha.estimate p hp).transfer (r := q) (ha.tendsto p hp)
          (mem_extChartAt_source p) hps (min (ε / 4) 1) (lt_min (by positivity) one_pos),
        tendsto_fst.eventually (hbig (ε / 4) (by positivity)), hfst.eventually (hnear p hps hp),
        hsnd.eventually (hnear p hps hp)] with ⟨s, x, y⟩ h1 hs hx hy
      simp only [← he] at h1 ⊢
      simp only [ha', if_pos hx.1, if_pos hy.1, e.right_inv hx.2, e.right_inv hy.2]
      have h2 := hs.1.norm_sub_le (e (a s x)) (e (a s y))
      rw [Real.coe_toNNReal _ (by positivity)] at h2
      simp only at h2
      have h3 := norm_le_norm_sub_add (e (a s x) - e (a s y)) (e x - e y)
      rw [show e (a s x) - e (a s y) - (e x - e y) = e (a s x) - e x - (e (a s y) - e y) by abel]
        at h3
      have h4 : e (a s x) + g s (e (a s x)) - e x - (e (a s y) + g s (e (a s y)) - e y) =
          e (a s x) - e x - (e (a s y) - e y) + (g s (e (a s x)) - g s (e (a s y))) := by abel
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      have h5 : ‖e (a s x) - e (a s y)‖ ≤ 2 * ‖e x - e y‖ := by
        nlinarith [norm_nonneg (e x - e y), min_le_right (ε / 4) 1]
      have h6 := mul_le_mul_of_nonneg_right (min_le_left (ε / 4) 1) (norm_nonneg (e x - e y))
      have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ε / 4 by positivity)
      nlinarith [norm_nonneg (e x - e y)]
    · intro ε hε
      filter_upwards [ha.estimate p hp ε hε, hfst.eventually (hfar p hpd hp),
        hsnd.eventually (hfar p hpd hp)] with z hz h1 h2
      rw [h1, h2]
      exact hz
  · -- the boundary and the marked points
    filter_upwards [hafix, hbig 1 one_pos] with s hfa hs x hx
    simp only [ha', hfa x hx]
    split_ifs with hxe
    · rw [hs.2.2.2.1 x hx hxe, add_zero, e.left_inv hxe]
    · rfl
  · -- points already in place stay
    filter_upwards [hpre, hbig 1 one_pos] with s hpre hs x hxL hax
    rw [← hax]
    simp only [ha']
    split_ifs with hxe
    · by_cases hb : R / 2 ≤ ‖e (a s x) - y₀‖
      · simp [hg, cutOff_eq_zero hR hb, e.left_inv hxe]
      · have h1 := hs.2.2.2.2 x (hpre x hxL hxe (mem_closedBall_iff_norm.2 (not_le.1 hb).le))
        rw [← hax, sub_self] at h1
        simp [hg, h1, e.left_inv hxe]
    · rfl
  · -- the points near `q` are put in place
    filter_upwards [hbig 1 one_pos, ha.eventually_forall_le hK₀c inter_subset_left hK₀e
      (show 0 < R / 8 by positivity), hσ.eventually_forall_le hK₀c inter_subset_left hK₀e
      (show 0 < R / 8 by positivity)] with s hs hsa hsσ x hxL hxe hxq
    have hxK : x ∈ K₀ := (hK₀mem x).2 ⟨hxL, hxe, mem_closedBall_iff_norm.2 (by linarith)⟩
    have h1 := (hsa x hxK).2.1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (e (a s x)) (e x) y₀
    have hax : a s x ∈ e.source := (hsa x hxK).1
    have hχ : cutOff y₀ R (e (a s x)) = 1 := cutOff_eq_one hR (by linarith)
    simp only [ha', if_pos hax, hg, hχ, one_smul, hs.2.2.2.2 x hxK, add_sub_cancel]
    exact e.left_inv (hsσ x hxK).1
  · -- the change is an ambient isotopy
    filter_upwards [hiso, hbig 1 one_pos] with s ⟨G, G', hGc, hG'c, hl, hr, hGf⟩ hs K _
    set c := chartAt (EuclideanHalfSpace 2) q with hc
    set Cs : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' closedBall y₀ (R / 2)
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} :=
      isClosed_le continuous_const (by fun_prop)
    have hCs : IsCompact Cs :=
      hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
    have hCt : Cs ⊆ c.target := fun w hw => by
      have h1 := hRt ⟨closedBall_subset_closedBall (half_le_self hR.le) hw, w, rfl⟩
      rw [he, extChartAt_target] at h1
      have h2 : (𝓡∂ 2).symm w.1 ∈ c.target := h1.1
      rwa [show (𝓡∂ 2).symm w.1 = w from (𝓡∂ 2).left_inv w] at h2
    obtain ⟨h, hcont, h0, hoff, hon⟩ := exists_isotopy_of_chart c hCs hCt G G' hGc hG'c hl hr
      (fun t w hw => Subtype.ext (by
        rw [hGf]
        simp [hg, cutOff_eq_zero hR (not_le.1 fun h => hw (mem_closedBall_iff_norm.2 h)).le]))
      (fun w => Subtype.ext (by rw [hGf]; simp))
    have hout : ∀ t, ∀ x ∉ e.source, h t x = x := fun t x hx => hoff t x (by
      rintro ⟨w, hw, rfl⟩
      exact hx (by rw [he, extChartAt_source]; exact c.map_target (hCt hw)))
    have hsrc : ∀ x ∈ e.source, x ∈ c.source := fun x hx => by
      rwa [he, extChartAt_source] at hx
    refine ⟨h, hcont, h0, fun t x hx => ?_, ?_⟩
    · by_cases hxe : x ∈ e.source
      · rw [hon t x (hsrc x hxe), show G t (c x) = c x from Subtype.ext (by
          rw [hGf, show (c x).1 = e x from rfl, hs.2.2.2.1 x (Or.inr hx) hxe]
          simp)]
        exact c.left_inv (hsrc x hxe)
      · exact hout t x hxe
    · rw [image_image]
      refine image_congr fun x _ => ?_
      by_cases hxe : a s x ∈ e.source
      · rw [hon 1 _ (hsrc _ hxe)]
        simp only [ha', if_pos hxe]
        have h1 : e (a s x) + g s (e (a s x)) = (G 1 (c (a s x))).1 := by
          rw [hGf, Icc.coe_one, one_smul]
          rfl
        rw [h1]
        change _ = c.symm ((𝓡∂ 2).symm (G 1 (c (a s x))).1)
        rw [show (𝓡∂ 2).symm (G 1 (c (a s x))).1 = G 1 (c (a s x)) from (𝓡∂ 2).left_inv _]
      · rw [hout 1 _ hxe]
        simp only [ha', if_neg hxe]

/-- **Realisation by ambient isotopies.** A family of maps of a compact set `L` which is near the
identity and fixes the boundary and the marked points is, eventually, carried out by ambient
isotopies, uniformly on the subsets of `L`. -/
theorem IsNearId.eventually_ambientIsotopic {σ : ι → S → S} {M : Set S} (hL : IsCompact L)
    (hbL : (𝓡∂ 2).boundary S ⊆ L) (hML : M ⊆ L) (hσ : IsNearId l L σ)
    (hσfix : ∀ᶠ s in l, ∀ x ∈ (𝓡∂ 2).boundary S ∪ M, σ s x = x) :
    ∀ᶠ s in l, ∀ K ⊆ L, AmbientIsotopic M K (σ s '' K) := by
  classical
  choose R hR hRt using fun q : S => exists_closedBall_inter_range_subset_target q
  set U : S → Set S := fun q => (extChartAt (𝓡∂ 2) q).source ∩
    extChartAt (𝓡∂ 2) q ⁻¹' ball (extChartAt (𝓡∂ 2) q q) (R q / 8) with hU
  obtain ⟨t, htL, hcover⟩ := hL.elim_nhds_subcover U fun q _ =>
    ((continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source q, mem_ball_self (by positivity [hR q])⟩
  suffices key : ∀ t' : Finset S, (∀ q ∈ t', q ∈ L) → ∃ a, IsNearId l L a ∧
      (∀ᶠ s in l, ∀ x ∈ (𝓡∂ 2).boundary S ∪ M, a s x = x) ∧
      (∀ᶠ s in l, ∀ q ∈ t', ∀ x ∈ L, x ∈ U q → a s x = σ s x) ∧
      ∀ᶠ s in l, ∀ K ⊆ L, AmbientIsotopic M K (a s '' K) by
    obtain ⟨a, -, -, haσ, hiso⟩ := key t htL
    filter_upwards [haσ, hiso] with s haσ hiso K hK
    have h : a s '' K = σ s '' K := image_congr fun x hx => by
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcover (hK hx))
      exact haσ q hq x (hK hx) hxq
    exact h ▸ hiso K hK
  intro t'
  induction t' using Finset.induction with
  | empty =>
    exact fun _ => ⟨fun _ x => x, isNearId_id, Eventually.of_forall fun _ _ _ => rfl,
      Eventually.of_forall fun _ q hq => absurd hq (Finset.notMem_empty q),
      Eventually.of_forall fun _ K _ => by
        rw [image_id']
        exact exists_isotopy_refl M K⟩
  | insert q t' _ ih =>
    intro hsub
    obtain ⟨a, ha, hafix, haσ, hiso⟩ := ih fun p hp => hsub p (Finset.mem_insert_of_mem hp)
    obtain ⟨a', ha', ha'fix, hkeep, hnew, hstep⟩ := ha.exists_step hL hbL hML hσ hafix hσfix
      (hsub q (Finset.mem_insert_self q t')) (hR q) (hRt q)
    refine ⟨a', ha', ha'fix, ?_, ?_⟩
    · filter_upwards [haσ, hkeep, hnew] with s haσ hkeep hnew p hp x hxL hxp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hnew x hxL hxp.1 (mem_ball_iff_norm.1 hxp.2)
      · exact hkeep x hxL (haσ p hp x hxL hxp)
    · filter_upwards [hiso, hstep] with s hiso hstep K hK
      exact exists_isotopy_trans (hiso K hK) (hstep K hK)

end MarkedSurface
