/-
The integrals along the squashing read in charts, continuous up to width zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.MovedHeights
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ShiftForms

/-!
# Shifts continuous up to width zero

In the collar a point and the height of its image move with the moved heights, so near a pair the
paths of the squashing are one smooth map of the pair and the moved heights of its two points.
Read in a chart of pairs of interior points the integrand of a shift is the width times a bounded
function, continuous at positive widths.  So the shift, zero at width zero, is continuous in pair
and width.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_moveModel`: one point.
* `QuantisationTheory.BVBFV.ClusterLimit.continuousWithinAt_imageShift`: the continuity.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold MeasureTheory Module BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [T2Space M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ : ℝ}
  (h : IsSeamCollar (k := k) seam V B p t δ)

/-- The model of a pair of points. -/
abbrev pairModel (k : ℕ) :=
  (𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))

/-- The coordinates of a pair of points. -/
abbrev PairCoordinates (k : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))

/-- The shift at positive widths, zero at the others. -/
def positiveShift {V' : Type*} [Zero V'] (f : ℝ → V') (ε : ℝ) : V' :=
  if 0 < ε then f ε else 0

include h in
/-- **One point of a pair**: near it the squashing is a smooth map of the point and its moved
height. -/
theorem exists_moveModel (x : M) : ∃ (O : Set M) (I : Set ℝ) (b : M × ℝ → M),
    IsOpen O ∧ IsOpen I ∧ x ∈ O ∧
      ContMDiffOn ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ b (O ×ˢ I) ∧
      ∀ y ∈ O, b (y, t y) = y ∧ ∀ ε ∈ Icc 0 (δ / 9), ∀ s, (movedHeights ε (t y, s)).1 ∈ I ∧
        (0 < ε → squashPath V B p t ε (y, s) = b (y, (movedHeights ε (t y, s)).1)) := by
  obtain ⟨hK, hKV, -, -⟩ := h.middle_properties
  by_cases hx : x ∈ V
  · refine ⟨V, Ioo (-δ) δ, fun w => B (p w.1, w.2), h.isOpen, isOpen_Ioo, hx,
      h.contMDiffOn_param.comp
        ((h.contMDiffOn_retraction.comp contMDiffOn_fst fun w hw => hw.1).prodMk contMDiffOn_snd)
        fun w hw => ⟨mem_univ _, hw.2⟩,
      fun y hy => ⟨(h.param_inverse y hy).2, fun ε hε s => ⟨?_, fun hpos =>
        squashPath_eq_movedHeights hpos hy s⟩⟩⟩
    rcases hε.1.eq_or_lt with rfl | hpos
    · rw [movedHeights_zero]
      exact abs_lt.1 (h.param_inverse y hy).1
    · rw [movedHeights_of_pos hpos]
      exact abs_lt.1 (abs_move_lt (h.param_inverse y hy).1
        (abs_signedSquash_lt hpos (by linarith [hε.2, h.pos]) (h.param_inverse y hy).1) s)
  · exact ⟨(B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)))ᶜ, univ, Prod.fst, hK.isOpen_compl, isOpen_univ,
      fun hc => hx (hKV hc), contMDiffOn_fst, fun y hy => ⟨rfl, fun ε hε s => ⟨mem_univ _,
        fun hpos => h.squashPath_of_notMem ⟨hpos, by linarith [hε.2, h.pos]⟩ hy s⟩⟩⟩

variable [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {G : (x : (M × M) × (ℝ × ℝ)) →
    TangentSpace ((pairModel k).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {Ω : Set ((M × M) × (ℝ × ℝ))} (hΩ : IsOpen Ω)
  (hG : IsSmoothFormOn ((pairModel k).prod 𝓘(ℝ, ℝ × ℝ)) Ω G)
  (hpath : ∀ ε ∈ Ioc 0 (δ / 9), ∀ z, imagePairPath V B p t ε z ∈ Ω)

omit [CompactSpace S] [T2Space M] [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h hpath in
/-- The pairs with the absolute heights are in the domain. -/
theorem mem_domain_abs (y : M × M) : (y, (|t y.1|, |t y.2|)) ∈ Ω := by
  have hsmall : ∀ u : M, ∀ᶠ ε in 𝓝[>] (0 : ℝ), squashPath V B p t ε (u, 1) = u ∧
      imageHeightPath t ε (u, 1) = |t u| := by
    intro u
    rcases eq_or_ne (t u) 0 with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hsq := squashHeight_of_nonpos (show 0 < ε from hε) le_rfl
      refine ⟨?_, by simp [imageHeightPath, h0, hsq, Real.smoothTransition.one]⟩
      unfold squashPath
      split_ifs with hu
      · simp only [h0, signedSquash, neg_zero, sub_self, zero_mul, add_zero]
        exact (congrArg (fun a => B (p u, a)) h0.symm).trans (h.param_inverse u hu).2
      · rfl
    · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 h0)] with ε hε
      exact ⟨squashPath_of_le_abs h.param_inverse hε.1 hε.2.le 1,
        imageHeightPath_of_le_abs hε.1 hε.2.le 1⟩
  obtain ⟨ε, hε, ⟨h1, h1'⟩, h2, h2'⟩ := ((Ioc_mem_nhdsGT
    (show (0 : ℝ) < δ / 9 by linarith [h.pos]) |> eventually_of_mem <| fun _ hε => hε).and
      ((hsmall y.1).and (hsmall y.2))).exists
  have := hpath ε hε (y, 1)
  simpa [imagePairPath, squashPairPath, h1, h1', h2, h2'] using this

/-- A family of alternating maps is continuous if its values are. -/
theorem continuousWithinAt_alternating {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : X → E [⋀^Fin q]→L[ℝ] ℝ} {T : Set X} {x : X}
    (hf : ∀ v : Fin q → E, ContinuousWithinAt (fun y => f y v) T x) :
    ContinuousWithinAt f T x := by
  let b := finBasis ℝ E
  let val : (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] ((Fin q → Fin (finrank ℝ E)) → ℝ) :=
    ContinuousLinearMap.pi fun l => ContinuousAlternatingMap.apply ℝ E ℝ fun i => b (l i)
  have hinj : Injective val := fun F F' hF =>
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
      (ContinuousMultilinearMap.toMultilinearMap_injective
        (Basis.ext_multilinear (fun _ => b) fun l => congrFun hF l))
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ((LinearMap.toContinuousLinearMap L).continuous.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun l => hf _ : ContinuousWithinAt (fun y => val (f y)) T x)).congr
      (fun y _ => ?_) ?_ <;>
  exact (DFunLike.congr_fun hL _).symm

/-- A bounded multiple of the width, continuous at positive widths, is continuous up to width
zero. -/
theorem continuousOn_mul_of_bounded {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    [ProperSpace Y] {K : Set X} (hK : IsCompact K) {e : X → ℝ} (he : Continuous e) {r : X → Y}
    {C : ℝ} (hr : ∀ x ∈ K, ‖r x‖ ≤ C) (hrc : ∀ x ∈ K, e x ≠ 0 → ContinuousWithinAt r K x)
    {F : X × Y → ℝ} (hF : ContinuousOn F (K ×ˢ univ)) :
    ContinuousOn (fun x => e x * F (x, r x)) K := by
  intro x hx
  rcases eq_or_ne (e x) 0 with h0 | h0
  · obtain ⟨M₀, hM⟩ := (hK.prod (isCompact_closedBall (0 : Y) C)).exists_bound_of_continuousOn
      (hF.mono (prod_mono subset_rfl (subset_univ _)))
    have hle : ∀ y ∈ K, ‖e y * F (y, r y)‖ ≤ |e y| * M₀ := fun y hy => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM (y, r y) ⟨hy, mem_closedBall_zero_iff.2 (hr y hy)⟩)
        (abs_nonneg _)
    have ht : Tendsto (fun y => |e y| * M₀) (𝓝[K] x) (𝓝 0) := by
      simpa [ContinuousWithinAt, h0, Pi.mul_def] using
        ((he.abs.mul continuous_const).continuousWithinAt
        (s := K) (x := x) : ContinuousWithinAt (fun y => |e y| * M₀) K x)
    simpa [ContinuousWithinAt, h0] using
      squeeze_zero_norm' (eventually_nhdsWithin_of_forall hle) ht
  · exact he.continuousWithinAt.mul ((hF _ ⟨hx, mem_univ _⟩).comp
      (continuousWithinAt_id.prodMk (hrc x hx h0)) fun y hy => ⟨hy, mem_univ _⟩)

include h hΩ hG hpath in
/-- **At an interior pair the shift of the heights of the images is continuous in pair and
width.** -/
theorem continuousWithinAt_imageShift {σ σ' : M} {z : PairCoordinates k}
    (hz : z ∈ interior (extChartAt (pairModel k) (σ, σ')).target)
    (hzi : (𝓡∂ (k + 1)).IsInteriorPoint
        ((extChartAt (pairModel k) (σ, σ')).symm z).1 ∧
      (𝓡∂ (k + 1)).IsInteriorPoint
        ((extChartAt (pairModel k) (σ, σ')).symm z).2)
    {h₀ : ℝ} (hh₀ : h₀ ∈ Icc 0 (δ / 9)) :
    ContinuousWithinAt
      (fun w : PairCoordinates k × ℝ =>
        formInChartB (pairModel k) (σ, σ')
          (positiveShift (imageShift V B p t G) w.2) w.1)
      (univ ×ˢ Icc 0 (δ / 9)) (z, h₀) := by
  set φ := extChartAt (pairModel k) (σ, σ')
  set J := (pairModel k).prod 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
  set x₀ := φ.symm z
  obtain ⟨O₁, I₁, b₁, hO₁, hI₁, hx₁, hb₁, hm₁⟩ := exists_moveModel h x₀.1
  obtain ⟨O₂, I₂, b₂, hO₂, hI₂, hx₂, hb₂, hm₂⟩ := exists_moveModel h x₀.2
  -- pairs near the given one, their charts, and the map from pairs and moved heights
  set U : Set (M × M) := (O₁ ×ˢ O₂) ∩
    {y | (𝓡∂ (k + 1)).IsInteriorPoint y.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint y.2}
  have hU : IsOpen U := (hO₁.prod hO₂).inter isOpen_interiorPairs
  set Y : Set ((M × M) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    {w | w.1 ∈ U ∧ w.2.1.1 ∈ I₁ ∧ w.2.2.1 ∈ I₂}
  have hY : IsOpen Y := (hU.preimage continuous_fst).inter
    ((hI₁.preimage continuous_snd.fst.fst).inter (hI₂.preimage continuous_snd.snd.fst))
  let F : (M × M) × ((ℝ × ℝ) × (ℝ × ℝ)) → (M × M) × (ℝ × ℝ) := fun w =>
    ((b₁ (w.1.1, w.2.1.1), b₂ (w.1.2, w.2.2.1)), (w.2.1.2, w.2.2.2))
  have hF : ∀ w ∈ Y, ContMDiffAt J ((pairModel k).prod 𝓘(ℝ, ℝ × ℝ)) ∞ F w := fun w hw => by
    have hval : ∀ f : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ,
        ContMDiffAt J 𝓘(ℝ) ∞ (fun w : (M × M) × ((ℝ × ℝ) × (ℝ × ℝ)) => f w.2) w := fun f =>
      f.contMDiff.contMDiffAt.comp w contMDiffAt_snd
    set F₁ := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
    set F₂ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
    exact (((hb₁.contMDiffAt ((hO₁.prod hI₁).mem_nhds ⟨hw.1.1.1, hw.2.1⟩)).comp w
        ((contMDiffAt_fst.comp w contMDiffAt_fst).prodMk
          (hval ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp F₁)))).prodMk
      ((hb₂.contMDiffAt ((hO₂.prod hI₂).mem_nhds ⟨hw.1.1.2, hw.2.2⟩)).comp w
        ((contMDiffAt_snd.comp w contMDiffAt_fst).prodMk
          (hval ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp F₂))))).prodMk
      ((hval ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp F₁)).prodMk_space
        (hval ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp F₂)))
  set Y' := Y ∩ F ⁻¹' Ω
  have hY' : IsOpen Y' :=
    ContinuousOn.isOpen_inter_preimage (f := F)
      (fun w hw => (hF w hw).continuousAt.continuousWithinAt) hY hΩ
  set G' := pullback J ((pairModel k).prod 𝓘(ℝ, ℝ × ℝ)) F G
  have hG' : IsSmoothFormOn J Y' G' := hG.pullback hY' (fun w hw => hF w hw.1) fun w hw => hw.2
  set Zn := interior φ.target ∩ φ.symm ⁻¹' U
  have hZn : IsOpen Zn := ((continuousOn_extChartAt_symm (σ, σ')).mono
    interior_subset).isOpen_inter_preimage isOpen_interior hU
  have hzZn : z ∈ Zn := ⟨hz, ⟨hx₁, hx₂⟩, hzi⟩
  -- the heights of the two points
  set τ₁ : PairCoordinates k → ℝ := fun u => t (φ.symm u).1
  set τ₂ : PairCoordinates k → ℝ := fun u => t (φ.symm u).2
  have hτ : ContDiffOn ℝ ∞ τ₁ Zn ∧ ContDiffOn ℝ ∞ τ₂ Zn := by
    have hs : ContMDiffOn 𝓘(ℝ, PairCoordinates k) (pairModel k) ∞ φ.symm Zn :=
      (contMDiffOn_extChartAt_symm (σ, σ')).mono fun u hu => interior_subset hu.1
    exact ⟨((h.contMDiff_height.comp contMDiff_fst).comp_contMDiffOn hs).contDiffOn,
      ((h.contMDiff_height.comp contMDiff_snd).comp_contMDiffOn hs).contDiffOn⟩
  set vals : PairCoordinates k × ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun x =>
    (movedHeights x.2.1 (τ₁ x.1, x.2.2), movedHeights x.2.1 (τ₂ x.1, x.2.2))
  set W' := formInChartB J ((σ, σ'), (0 : (ℝ × ℝ) × (ℝ × ℝ))) G'
  set C' := {w : PairCoordinates k × ((ℝ × ℝ) × (ℝ × ℝ)) | w.1 ∈ Zn ∧ (φ.symm w.1, w.2) ∈ Y'}
  have hcyl : ∀ w : PairCoordinates k × ((ℝ × ℝ) × (ℝ × ℝ)), w.1 ∈ Zn →
      w ∈ (extChartAt J ((σ, σ'), (0 : (ℝ × ℝ) × (ℝ × ℝ)))).target ∧
      (extChartAt J ((σ, σ'), (0 : (ℝ × ℝ) × (ℝ × ℝ)))).symm w = (φ.symm w.1, w.2) ∧
      Zn ×ˢ (univ : Set ((ℝ × ℝ) × (ℝ × ℝ))) ∈ 𝓝 w ∧ range J ∈ 𝓝 w := fun w hw => by
    have hnb : Zn ×ˢ (univ : Set ((ℝ × ℝ) × (ℝ × ℝ))) ∈ 𝓝 w :=
      (hZn.prod isOpen_univ).mem_nhds ⟨hw, mem_univ _⟩
    refine ⟨?_, ?_, hnb, mem_of_superset hnb ?_⟩
    · simp only [J, extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
        PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
      simpa only [φ, extChartAt_prod, PartialEquiv.prod_target, mem_prod] using
        interior_subset hw.1
    · simp only [J, φ, extChartAt_prod, PartialEquiv.prod_coe_symm,
        extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
      rfl
    · simp only [J, ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
      refine prod_mono ?_ subset_rfl
      exact fun u hu => by
        simpa only [ModelWithCorners.range_prod] using
          extChartAt_target_subset_range (I := pairModel k) (σ, σ') (interior_subset hu.1)
  have hW' : ContinuousOn W' C' := fun w hw => by
    obtain ⟨htar, hsym, -, hrange⟩ := hcyl w hw.1
    refine ((contDiffWithinAt_formInChart ((σ, σ'), (0 : (ℝ × ℝ) × (ℝ × ℝ))) htar
      ?_).continuousWithinAt.continuousAt hrange).continuousWithinAt
    rw [hsym]
    exact hG' _ hw.2
  have hmem : ∀ u ∈ Zn, ∀ ε ∈ Icc 0 (δ / 9), ∀ s, (u, vals (u, ε, s)) ∈ C' := by
    intro u hu ε hε s
    obtain ⟨⟨hu₁, hu₂⟩, hui⟩ := hu.2
    obtain ⟨he₁, hall₁⟩ := hm₁ _ hu₁
    obtain ⟨he₂, hall₂⟩ := hm₂ _ hu₂
    obtain ⟨hI1, hsq₁⟩ := hall₁ ε hε s
    obtain ⟨hI2, hsq₂⟩ := hall₂ ε hε s
    refine ⟨hu, ⟨hu.2, hI1, hI2⟩, ?_⟩
    rcases hε.1.eq_or_lt with h0 | hpos
    · have := mem_domain_abs h hpath (φ.symm u)
      simpa [F, vals, τ₁, τ₂, ← h0, movedHeights_zero, he₁, he₂] using this
    · have := hpath ε ⟨hpos, hε.2⟩ (φ.symm u, s)
      simpa [F, vals, τ₁, τ₂, imagePairPath, squashPairPath, hsq₁ hpos, hsq₂ hpos,
        imageHeightPath_eq_movedHeights hpos] using this
  -- near the pair, the integrand on given vectors
  obtain ⟨ρ, hρ, hρZ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hZn.mem_nhds hzZn)
  set L := Metric.closedBall z ρ
  set D := Icc (0 : ℝ) (δ / 9)
  obtain ⟨C, hC⟩ := exists_movedRates_le
  refine continuousWithinAt_alternating fun v => ?_
  let Θ : (PairCoordinates k × ℝ × ℝ) × (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ :=
    fun w =>
    W' (w.1.1, vals w.1) (Fin.cons (0, (w.2.1.2, w.2.2.2)) fun i =>
      (v i, (fderiv ℝ τ₁ w.1.1 (v i) • w.2.1.1, fderiv ℝ τ₂ w.1.1 (v i) • w.2.2.1)))
  set rates : PairCoordinates k × ℝ × ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) := fun x =>
    (movedRates x.2.1 (τ₁ x.1, x.2.2), movedRates x.2.1 (τ₂ x.1, x.2.2))
  set K : Set (PairCoordinates k × ℝ × ℝ) := L ×ˢ D ×ˢ Icc 0 1
  have hτc : ∀ τ : PairCoordinates k → ℝ, ContDiffOn ℝ ∞ τ Zn →
      ContinuousOn (fun x : PairCoordinates k × ℝ × ℝ => ((x.2.1, τ x.1, x.2.2) : ℝ × ℝ × ℝ)) K :=
    fun τ hτ => continuous_snd.fst.continuousOn.prodMk
      ((hτ.continuousOn.comp continuousOn_fst fun x hx => hρZ hx.1).prodMk
        continuous_snd.snd.continuousOn)
  have hvals : ContinuousOn vals K :=
    (continuousOn_movedHeights.comp (hτc τ₁ hτ.1) fun x hx =>
      ⟨hx.2.1.1, mem_univ _, hx.2.2⟩).prodMk
      (continuousOn_movedHeights.comp (hτc τ₂ hτ.2) fun x hx => ⟨hx.2.1.1, mem_univ _, hx.2.2⟩)
  have hΘ : ContinuousOn Θ (K ×ˢ univ) := by
    refine continuous_eval.comp_continuousOn ((hW'.comp
      ((continuous_fst.fst.continuousOn).prodMk (hvals.comp continuousOn_fst fun w hw => hw.1))
      fun w hw => hmem _ (hρZ hw.1.1) _ hw.1.2.1 _).prodMk (continuousOn_pi.2 fun i => ?_))
    refine Fin.cases ?_ (fun j => ?_) i
    · show ContinuousOn
        (fun w : (PairCoordinates k × ℝ × ℝ) × (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) =>
        ((0 : PairCoordinates k), (w.2.1.2, w.2.2.2))) _
      fun_prop
    · have hd : ∀ τ : PairCoordinates k → ℝ, ContDiffOn ℝ ∞ τ Zn → ContinuousOn
          (fun w : (PairCoordinates k × ℝ × ℝ) × (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) =>
            fderiv ℝ τ w.1.1 (v j)) (K ×ˢ univ) := fun τ hτ =>
        ((hτ.continuousOn_fderiv_of_isOpen hZn (by simp)).comp continuous_fst.fst.continuousOn
          fun w hw => hρZ hw.1.1).clm_apply continuousOn_const
      exact continuousOn_const.prodMk (((hd τ₁ hτ.1).smul (by fun_prop)).prodMk
        ((hd τ₂ hτ.2).smul (by fun_prop)))
  have hint : ContinuousOn (fun x : PairCoordinates k × ℝ × ℝ => x.2.1 * Θ (x, rates x)) K := by
    refine continuousOn_mul_of_bounded ((isCompact_closedBall z ρ).prod
      (isCompact_Icc.prod isCompact_Icc)) continuous_snd.fst (C := C) (fun x hx => ?_)
      (fun x hx h0 => ?_) hΘ
    · exact max_le (hC _ _ hx.2.2) (hC _ _ hx.2.2)
    · have hpos : 0 < x.2.1 := lt_of_le_of_ne hx.2.1.1 (Ne.symm h0)
      exact ((continuousAt_movedRates (q := (x.2.1, τ₁ x.1, x.2.2)) hpos).comp_continuousWithinAt
          (f := fun x : PairCoordinates k × ℝ × ℝ => (x.2.1, τ₁ x.1, x.2.2))
          (hτc τ₁ hτ.1 x hx)).prodMk
        ((continuousAt_movedRates (q := (x.2.1, τ₂ x.1, x.2.2)) hpos).comp_continuousWithinAt
          (f := fun x : PairCoordinates k × ℝ × ℝ => (x.2.1, τ₂ x.1, x.2.2)) (hτc τ₂ hτ.2 x hx))
  have hintegral : ContinuousOn (fun w : PairCoordinates k × ℝ => ∫ s in (0 : ℝ)..1,
      w.2 * Θ ((w.1, w.2, s), rates (w.1, w.2, s))) (L ×ˢ D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc := hint.comp_continuous (f := fun x : ↥(L ×ˢ D) × ℝ =>
      (x.1.1.1, x.1.1.2, (projIcc 0 1 zero_le_one x.2 : ℝ))) (by fun_prop)
      fun x => ⟨x.1.2.1, x.1.2.2, Subtype.coe_prop _⟩
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (x : ↥(L ×ˢ D)) (s : ℝ) =>
        x.1.2 * Θ ((x.1.1, x.1.2, (projIcc 0 1 zero_le_one s : ℝ)),
        rates (x.1.1, x.1.2, (projIcc 0 1 zero_le_one s : ℝ)))) hc 0 1).congr fun x => ?_
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    simp only [projIcc_of_mem zero_le_one hs]
  have hnhds : L ×ˢ D ∈ 𝓝[univ ×ˢ D] (z, h₀) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod (Metric.closedBall_mem_nhds z hρ) self_mem_nhdsWithin
  refine ((hintegral (z, h₀) ⟨Metric.mem_closedBall_self hρ.le, hh₀⟩).mono_of_mem_nhdsWithin
    hnhds).congr_of_eventuallyEq_of_mem ?_ ⟨mem_univ _, hh₀⟩
  filter_upwards [hnhds] with w hw
  obtain ⟨u, ε⟩ := w
  obtain ⟨hu, hε⟩ := hw
  rcases hε.1.eq_or_lt with h0 | hpos
  · subst h0
    simp only [positiveShift, lt_irrefl, if_false, zero_mul, intervalIntegral.integral_zero]
    rfl
  -- at a positive width the integrand is the width times that function
  have hεI : ε ∈ Ioo 0 (δ / 8) := ⟨hpos, by linarith [hε.2, h.pos]⟩
  set σε := pullback ((pairModel k).prod 𝓘(ℝ)) ((pairModel k).prod 𝓘(ℝ, ℝ × ℝ))
    (imagePairPath V B p t ε) G
  have hσ : IsSmoothFormOn ((pairModel k).prod 𝓘(ℝ)) (U ×ˢ univ) σε :=
    hG.pullback (hU.prod isOpen_univ) (fun w _ => h.contMDiff_imagePairPath hεI w)
      fun w _ => hpath ε ⟨hpos, hε.2⟩ w
  have hUi : ∀ x ∈ U, (pairModel k).IsInteriorPoint x := fun x hx => by
    show x ∈ (pairModel k).interior (M × M)
    rw [ModelWithCorners.interior_prod]
    exact hx.2
  have huZ := hρZ hu
  simp only [positiveShift, if_pos hpos]
  rw [imageShift, SeamRegularisation.formInChartB_timeIntegral hUi hσ (σ, σ') huZ.1 huZ.2]
  refine ((ContinuousAlternatingMap.apply ℝ (PairCoordinates k) ℝ v).intervalIntegral_comp_comm
    ?_).symm.trans
    (intervalIntegral.integral_congr fun s _ => ?_)
  · exact ((timeInsertion (PairCoordinates k) q).continuous.comp
      ((contDiffOn_formInChartB_cylinder hσ (σ, σ')).continuousOn.comp_continuous
        (f := fun s : ℝ => ((u, s) : PairCoordinates k × ℝ)) (by fun_prop)
        fun s => ⟨⟨huZ.1, huZ.2⟩, mem_univ s⟩)).intervalIntegrable 0 1
  show timeInsertion (PairCoordinates k) q
    (formInChartB ((pairModel k).prod 𝓘(ℝ)) ((σ, σ'), (0 : ℝ)) σε (u, s)) v = _
  -- the path is the map of pairs and moved heights after the heights
  let ι : (M × M) × ℝ → (M × M) × ((ℝ × ℝ) × (ℝ × ℝ)) := fun y =>
    (y.1, (movedHeights ε (t y.1.1, y.2), movedHeights ε (t y.1.2, y.2)))
  have hι : ∀ y, MDifferentiableAt ((pairModel k).prod 𝓘(ℝ)) J ι y := fun y => by
    have hm : ∀ {f : (M × M) × ℝ → M},
        MDifferentiableAt ((pairModel k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) f y →
        MDifferentiableAt ((pairModel k).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ)
          (fun y => movedHeights ε (t (f y), y.2)) y :=
      fun hf => (mdifferentiableAt_iff_differentiableAt.2
          (hasFDerivAt_movedHeights hpos _).differentiableAt).comp y
        (((h.contMDiff_height.mdifferentiableAt (by simp)).comp y hf).prodMk_space
          mdifferentiableAt_snd)
    exact mdifferentiableAt_fst.prodMk
      ((hm (mdifferentiableAt_fst.comp y mdifferentiableAt_fst)).prodMk_space
        (hm (mdifferentiableAt_snd.comp y mdifferentiableAt_fst)))
  set w₀ := (extChartAt ((pairModel k).prod 𝓘(ℝ)) ((σ, σ'), (0 : ℝ))).symm (u, s)
  have hsym : w₀ = (φ.symm u, s) := by
    simp only [w₀, φ, extChartAt_prod, PartialEquiv.prod_coe_symm,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
    rfl
  have heq : σε w₀ = pullback ((pairModel k).prod 𝓘(ℝ)) J ι G' w₀ := by
    rw [hsym]
    refine Eq.trans (pullback_eq_of_eventuallyEq G ?_) (pullback_pullback_at (g := ι) (h := F)
      ((hF _ (hmem u huZ ε hε s).2.1).mdifferentiableAt (by simp)) (hι _) G).symm
    filter_upwards [(hU.preimage continuous_fst).mem_nhds (show (φ.symm u, s).1 ∈ U from huZ.2)]
      with y hy
    obtain ⟨⟨hy₁, hy₂⟩, -⟩ := hy
    simp [F, ι, imagePairPath, squashPairPath, ((hm₁ _ hy₁).2 ε hε _).2 hpos,
      ((hm₂ _ hy₂).2 ε hε _).2 hpos, imageHeightPath_eq_movedHeights hpos]
  have hform : formInChartB ((pairModel k).prod 𝓘(ℝ)) ((σ, σ'), (0 : ℝ)) σε (u, s) =
      formInChartB ((pairModel k).prod 𝓘(ℝ)) ((σ, σ'), (0 : ℝ))
        (pullback ((pairModel k).prod 𝓘(ℝ)) J ι G') (u, s) := by
    unfold formInChartB
    exact congrArg (fun A => ContinuousAlternatingMap.compContinuousLinearMap A _) heq
  rw [hform]
  have htar : ((u, s) : PairCoordinates k × ℝ) ∈
      (extChartAt ((pairModel k).prod 𝓘(ℝ)) ((σ, σ'), (0 : ℝ))).target := by
    rw [extChartAt_prod, PartialEquiv.prod_target]
    exact ⟨interior_subset huZ.1, by simp [chartAt_self_eq]⟩
  have hfz : ι ((extChartAt ((pairModel k).prod 𝓘(ℝ)) ((σ, σ'), (0 : ℝ))).symm (u, s)) ∈
      (extChartAt J ((σ, σ'), (0 : (ℝ × ℝ) × (ℝ × ℝ)))).source := by
    rw [show (extChartAt ((pairModel k).prod 𝓘(ℝ)) ((σ, σ'), (0 : ℝ))).symm (u, s) =
      (φ.symm u, s) from hsym]
    simp only [J, ι, extChartAt_prod, PartialEquiv.prod_source, extChartAt_model_space_eq_id,
      PartialEquiv.refl_source, mem_prod, mem_univ, and_true]
    simpa only [φ, extChartAt_prod, PartialEquiv.prod_source, mem_prod] using
      φ.map_target (interior_subset huZ.1)
  rw [formInChartB_pullback_apply_eq htar hfz (hι _)]
  set ιc : PairCoordinates k × ℝ → PairCoordinates k × ((ℝ × ℝ) × (ℝ × ℝ)) := fun w =>
    (w.1, (movedHeights ε (τ₁ w.1, w.2), movedHeights ε (τ₂ w.1, w.2)))
  have hnb : Zn ×ˢ (univ : Set ℝ) ∈ 𝓝 (u, s) :=
    (hZn.prod isOpen_univ).mem_nhds ⟨huZ, mem_univ _⟩
  have hev : extChartAt J ((σ, σ'), (0 : (ℝ × ℝ) × (ℝ × ℝ))) ∘ ι ∘
      (extChartAt ((pairModel k).prod 𝓘(ℝ)) ((σ, σ'), (0 : ℝ))).symm =ᶠ[𝓝 (u, s)] ιc := by
    filter_upwards [hnb] with w hw
    simp only [Function.comp_apply, J, ι, extChartAt_prod (I := pairModel k),
      PartialEquiv.prod_coe, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact Prod.ext (φ.right_inv (interior_subset hw.1.1)) rfl
  have hrange : range ((pairModel k).prod 𝓘(ℝ)) ∈ 𝓝 (u, s) := by
    refine mem_of_superset hnb ?_
    simp only [ModelWithCorners.range_prod (I := pairModel k), modelWithCornersSelf_coe, range_id]
    exact prod_mono (fun x hx => extChartAt_target_subset_range (I := pairModel k) (σ, σ')
      (interior_subset hx.1)) subset_rfl
  have hderiv : ∀ x : PairCoordinates k × ℝ, fderiv ℝ ιc (u, s) x = (x.1,
      (fderiv ℝ τ₁ u x.1 • (rates (u, ε, s)).1.1 + (ε * x.2) • (rates (u, ε, s)).1.2,
        fderiv ℝ τ₂ u x.1 • (rates (u, ε, s)).2.1 + (ε * x.2) • (rates (u, ε, s)).2.2)) := by
    have hd : ∀ τ : PairCoordinates k → ℝ, ContDiffOn ℝ ∞ τ Zn →
        HasFDerivAt (fun w : PairCoordinates k × ℝ => movedHeights ε (τ w.1, w.2)) _ (u, s) :=
      fun τ hτ =>
      (hasFDerivAt_movedHeights hpos (τ u, s)).comp
        (f := fun w : PairCoordinates k × ℝ => (τ w.1, w.2)) (u, s)
        (((((hτ.contDiffAt (hZn.mem_nhds huZ)).differentiableAt (by simp)).hasFDerivAt).comp
          (f := Prod.fst) (u, s) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    have := hasFDerivAt_fst.prodMk ((hd τ₁ hτ.1).prodMk (hd τ₂ hτ.2))
    intro x
    rw [show fderiv ℝ ιc (u, s) = _ from this.fderiv]
    simp [rates, smul_smul]
  rw [fderivWithin_of_mem_nhds hrange, hev.fderiv_eq, hev.eq_of_nhds, timeInsertion_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hvec : (fun i => fderiv ℝ ιc (u, s)
      ((Fin.cons (0, 1) fun j => (v j, 0) : Fin (q + 1) → PairCoordinates k × ℝ) i)) =
      Fin.cons (ε • ((0 : PairCoordinates k), ((rates (u, ε, s)).1.2, (rates (u, ε, s)).2.2)))
        fun j =>
        (v j, (fderiv ℝ τ₁ u (v j) • (rates (u, ε, s)).1.1,
          fderiv ℝ τ₂ u (v j) • (rates (u, ε, s)).2.1)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hderiv]
  rw [Function.comp_def, hvec]
  exact (W' (ιc (u, s))).toMultilinearMap.cons_smul _ ε _

end QuantisationTheory.BVBFV.ClusterLimit

end
