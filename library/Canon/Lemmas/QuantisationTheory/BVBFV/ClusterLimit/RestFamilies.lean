/-
Seam families of the regularised rest.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CutOffFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.DiagonalFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RestReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularFamily

/-!
# Seam families of the regularised rest

Let a rest be smooth off the seam and, near pairs with a point on the seam and off its diagonal,
the pull-back by coordinates which small squashings keep and by the heights of a form regular
along the strata of less than half the orders; let its base form differ from it, in the window at
distinct feet, by a form which is small on velocities tame in the width.  Then the readings of the
regularised rest have flat parts at every pair which has not collapsed on the seam, so flat parts
at the collapsed pairs give a seam family.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsHalfRegularPair`: the hypothesis on the rest.
* `QuantisationTheory.BVBFV.ClusterLimit.IsSmallAtDistinctFeet`: that on the change in the window.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_regularisedRest`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N q : ℕ} {P : PolarisedManifold (n + 1)} {Sm : Type} [TopologicalSpace Sm]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Sm]
  {sm : Sm → P.M} {V : Set P.M} {B : Sm × ℝ → P.M} {pr : P.M → Sm} {δ : ℝ}
  {seam Wn : Set P.M} {t : P.M → ℝ} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector (n + 1) k m)} {K : SeamCentring P seam Wn t c e s}
  {z : ConfigurationVector (n + 1) k m}

/-- Near pairs with a point on the seam and off its diagonal the form is the pull-back, by
coordinates which small squashings keep and the heights of the points on the seam, of a form
regular along the strata of less than half the orders. -/
structure IsHalfRegularPair (sm : Sm → P.M) (V : Set P.M) (B : Sm × ℝ → P.M) (pr : P.M → Sm)
    (t : P.M → ℝ) (R : P.PairForm q) : Prop where
  both : ∀ v v' : Sm, v ≠ v' → IsHalfSquashedReading V B pr t R (sm v, sm v')
    (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ)
  fst : ∀ (v : Sm) (y : P.M), y ∉ range sm →
    IsHalfSquashedReading V B pr t R (sm v, y) fun (_ : Unit) y => t y.1
  snd : ∀ (y : P.M) (v : Sm), y ∉ range sm →
    IsHalfSquashedReading V B pr t R (y, sm v) fun (_ : Unit) y => t y.2

/-- **A form over feet, heights and width is small at distinct feet**: near such feet, in the
window of fifteen widths, it tends to zero with the width, uniformly on velocities whose heights
and width move at most like the square root of the width. -/
def IsSmallAtDistinctFeet {d : ℕ} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
    (D : (x : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 d).prod (𝓡 d)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ a b : S, a ≠ b → ∃ O ∈ 𝓝 (extChartAt ((𝓡 d).prod (𝓡 d)) (a, b) (a, b)),
    ∀ C : ℝ, ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ κ : ℝ → ℝ, Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ r ∈ Ioc 0 r₀, ∀ v ∈ O, ∀ h h' w : ℝ, w ∈ Ioc 0 r → |h| ≤ 15 * w → |h'| ≤ 15 * w →
        ∀ u : Fin q → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ × ℝ),
          (∀ i, ‖(u i).1‖ ≤ C ∧ ‖(u i).2‖ ≤ C * √w) →
            |Manifold.formInChartB (((𝓡 d).prod (𝓡 d)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
              ((a, b), (0, 0, 0)) D (v, (h, h', w)) u| ≤ κ r

/-- The inverse of a chart of pairs. -/
theorem pairChart_symm_apply (x y : P.M) (v : Coord (n + 2) × Coord (n + 2)) :
    (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (x, y)).symm v =
      ((extChartAt (𝓡∂ (n + 2)) x).symm v.1, (extChartAt (𝓡∂ (n + 2)) y).symm v.2) := by
  rw [extChartAt_prod, PartialEquiv.prod_coe_symm]

/-- The inverse of a chart of pairs and widths. -/
theorem pairWidthChart_symm_apply (x₀ : P.M × P.M) (v : Coord (n + 2) × Coord (n + 2)) (τ : ℝ) :
    (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (x₀, (0 : ℝ))).symm (v, τ) =
      ((extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) x₀).symm v, τ) := by
  rw [extChartAt_prod, PartialEquiv.prod_coe_symm]
  simp [chartAt_self_eq]

/-- The readings of a sum. -/
theorem SeamCentring.pairReading_add
    (σ σ' : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    (p p' : Fin k ⊕ Fin m) :
    K.pairReading (σ + σ') p p' = K.pairReading σ p p' + K.pairReading σ' p p' := by
  funext h w
  refine ContinuousAlternatingMap.ext fun u => ?_
  simp only [SeamCentring.pairReading, Manifold.formInChart_add]
  rfl

/-- **A point on the seam is a bulk point of height zero**, whose height in the chart is that of
the coordinates. -/
theorem SeamCentring.exists_seamPlace (hW : IsSeamHeight P seam Wn t) (hz : z ∈ K.coords '' s)
    {p : Fin k ⊕ Fin m} (hp : K.pointAt p z ∈ seam) :
    ∃ v, p = Sum.inl v ∧ v ∈ seamSet (coordsHeight n) z ∧
      (∀ x, stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z x = 0 → seamHeights (Sum.inl v) x = 0) ∧
      ∀ w ∈ K.coordsDomain, t (K.pointAt p w) = seamHeights (Sum.inl v) w ∧
        ∃ L : Coord (n + 2) →L[ℝ] ℝ,
          HasFDerivAt (t ∘ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm) L
            ((K.patch p).symm (patchPosition p w)) ∧
          L.comp ((fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p)) =
            seamHeights (Sum.inl v) := by
  obtain ⟨u, hu, rfl⟩ := hz
  have hpt : K.pointAt p (K.coords u) = chartPoint P c e u p := by
    rw [SeamCentring.pointAt, SeamCentring.patchPosition_coords hu,
      (K.patch p).left_inv (K.mem_patch u hu p)]
    exact (extChartAt (𝓡∂ (n + 2)) _).left_inv (K.source_mem u hu p)
  rw [hpt] at hp
  have hb : K.base p ∈ seam := by_contra fun h => ((K.shift_patch p h).2 u hu).1 hp
  rcases p with v | b
  swap
  · exact absurd hb (K.boundary_notMem b)
  have hv : v ∈ seamSet (coordsHeight n) (K.coords u) :=
    mem_seamSet.2 ((K.coords_zero_iff hW hu v).2 hp)
  refine ⟨v, rfl, hv, fun x hx => ((stratumRel_eq_zero_iff (coordsHeight_single n) x).1 hx).1 v hv,
    fun w hw => ?_⟩
  obtain ⟨hψt, -, hℓ⟩ := K.mapsTo_patch_symm hb
  set θ := extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl v))
  set Φ := K.patch (Sum.inl v)
  have hy : patchPosition (Sum.inl v) w ∈ Φ.target := (hw _).1
  refine ⟨hℓ _ hy, ?_⟩
  have hd : HasFDerivAt (t ∘ θ.symm) (fderiv ℝ (t ∘ θ.symm) (Φ.symm (patchPosition (Sum.inl v) w)))
      (Φ.symm (patchPosition (Sum.inl v) w)) :=
    ((((hW.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm _)).contDiffOn.mono
      interior_subset).contDiffAt (isOpen_interior.mem_nhds (hψt hy))).differentiableAt
        (by simp)).hasFDerivAt
  refine ⟨_, hd, ?_⟩
  have hψd : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (patchPosition (Sum.inl v) w))
      (patchPosition (Sum.inl v) w) :=
    (((K.isPatch _).contDiffOn_symm.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have heq : (t ∘ θ.symm) ∘ Φ.symm =ᶠ[𝓝 (patchPosition (Sum.inl v) w)] coordsHeight n :=
    Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hy) fun y hy => hℓ y hy
  have hcomp := (hd.comp _ hψd).unique
    ((coordsHeight n).hasFDerivAt.congr_of_eventuallyEq heq)
  rw [← ContinuousLinearMap.comp_assoc, hcomp]
  rfl

variable [CompactSpace Sm] (hC : IsSeamCollar (k := n + 1) sm V B pr t δ)

include hC in
/-- A point off the seam is not within fifteen widths of it at small widths. -/
theorem eventually_notMem_window {x : P.M} (hx : x ∉ range sm) :
    ∀ᶠ y : P.M × ℝ in 𝓝 (x, 0), ¬(y.1 ∈ V ∧ |t y.1| ≤ 15 * y.2) := by
  obtain ⟨hK, -, -, -⟩ := hC.middle_properties
  by_cases hV : x ∈ V
  · have ht : (0 : ℝ) < |t x| := abs_pos.2 fun h0 => hx ⟨pr x, by
      rw [← hC.param_zero, ← h0]
      exact (hC.param_inverse x hV).2⟩
    filter_upwards [(hC.contMDiff_height.continuous.abs.comp continuous_fst).continuousAt.eventually
        (lt_mem_nhds (show |t x| / 2 < |t x| by linarith)),
      continuous_snd.continuousAt.eventually
        (gt_mem_nhds (show (0 : ℝ) < |t x| / 32 by positivity))] with y h1 h2 h3
    simp only [comp_apply] at h1
    linarith [h3.2]
  · have hxK : x ∉ B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)) := fun h =>
      hV (hC.middle_properties.2.1 h)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hxK),
      continuous_snd.continuousAt.eventually
        (gt_mem_nhds (show (0 : ℝ) < δ / 32 by linarith [hC.pos]))] with y h1 h2 h3
    refine h1 ⟨(pr y.1, t y.1), ⟨trivial, abs_le.1 ?_⟩, (hC.param_inverse _ h3.1).2⟩
    linarith [h3.2, hC.pos]

variable [IsManifold (𝓡 (n + 1)) ∞ Sm]
  {R : P.PairForm (q + 1)}
  {Ψ : (x : (Sm × Sm) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [IsManifold (𝓡 (n + 1)) ∞ Sm] in
include hC in
/-- Unless both points are on the seam the regularised rest is the squashed form at small
widths. -/
theorem eventually_regularisedRest_eq {x₀ : P.M × P.M}
    (hx₀ : x₀.1 ∉ range sm ∨ x₀.2 ∉ range sm) :
    ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)), regularisedRest V B pr t R Ψ x =
      Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (squashWidth V B pr t) R x := by
  refine nhdsWithin_le_nhds ?_
  rcases hx₀ with h | h
  · filter_upwards [(((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto
      (x₀, (0 : ℝ))).eventually (eventually_notMem_window hC h)] with x hx
    exact regularisedRest_of_notMem fun hw => hx ⟨hw.1, hw.2.2.1⟩
  · filter_upwards [(((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto
      (x₀, (0 : ℝ))).eventually (eventually_notMem_window hC h)] with x hx
    exact regularisedRest_of_notMem fun hw => hx ⟨hw.2.1, hw.2.2.2⟩

omit [IsManifold (𝓡 (n + 1)) ∞ Sm] in
include hC in
/-- Off the seam the squashed form is the form at small widths. -/
theorem eventually_pullback_squashWidth_eq_fst {x₀ : P.M × P.M} (h : x₀.1 ∉ range sm)
    (h' : x₀.2 ∉ range sm) :
    ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)),
      Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (squashWidth V B pr t) R x =
        Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst R x := by
  obtain ⟨O, d, hO, hxO, -, hd, hid⟩ := exists_seamSquash_eq_self hC h
  obtain ⟨O', d', hO', hxO', -, hd', hid'⟩ := exists_seamSquash_eq_self hC h'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((hO.prod hO').prod
    (isOpen_Iio (a := min d d'))).mem_nhds (show (x₀, (0 : ℝ)) ∈ (O ×ˢ O') ×ˢ Iio (min d d') from
      ⟨⟨hxO, hxO'⟩, lt_min hd hd'⟩))] with x hx hxO₂
  refine Manifold.pullback_eq_of_eventuallyEq R ?_
  filter_upwards [((hO.prod hO').prod (isOpen_Ioo (a := (0 : ℝ)) (b := min d d'))).mem_nhds
    (show x ∈ (O ×ˢ O') ×ˢ Ioo 0 (min d d') from ⟨hxO₂.1, hx.2, hxO₂.2⟩)] with y hy
  exact Prod.ext (hid _ hy.1.1 _ ⟨hy.2.1, hy.2.2.trans_le (min_le_left _ _)⟩)
    (hid' _ hy.1.2 _ ⟨hy.2.1, hy.2.2.trans_le (min_le_right _ _)⟩)

variable {A : ConfigurationVector (n + 1) k m → Fin k → Coord (n + 2) →L[ℝ] Coord N}
  {M : ConfigurationVector (n + 1) k m → Fin k →
    ConfigurationVector (n + 1) k m →L[ℝ] NormalMotions n N}
  {Sh : ConfigurationVector (n + 1) k m → Fin k →
    Coord (n + 2) →L[ℝ] ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2)}
  {ends : Fin k × Fin k}

omit [CompactSpace Sm] [IsManifold (𝓡 (n + 1)) ∞ Sm] [TopologicalSpace Sm]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Sm] in
/-- **Flat parts see a form only near the pair at small widths.** -/
theorem SeamCentring.hasFlatParts_congr_pair (hW : IsSeamHeight P seam Wn t) (hs : IsCompact s)
    (hz : z ∈ K.coords '' s) {p p' : Fin k ⊕ Fin m}
    {σ σ' : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (heq : ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] ((K.pointAt p z, K.pointAt p' z), (0 : ℝ)), σ' x = σ x)
    (h : ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pairReading σ p p')) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pairReading σ' p p') := by
  obtain ⟨S₁, hS₁, h₁⟩ := h
  obtain ⟨N₀, hN₀, hxN₀, hNsub⟩ := mem_nhdsWithin.1 heq
  obtain ⟨O₁, hO₁, B₁, hB₁, hOB⟩ := mem_nhds_prod_iff.1 (hN₀.mem_nhds hxN₀)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB₁
  set θ := extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')
  obtain ⟨hπc, -, hπm⟩ := K.pairPosition_properties p p'
  have hzd := K.image_subset_coordsDomain hz
  have hev : ∀ᶠ w in 𝓝[K.coordsDomain] z, θ.symm (K.pairPosition p p' w) ∈ O₁ := by
    refine (((continuousOn_extChartAt_symm _).comp hπc hπm) z hzd).preimage_mem_nhdsWithin ?_
    rwa [comp_apply, pairChart_symm_apply]
  obtain ⟨Ow, hOw, hOwsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨S₂, hS₂, -, C, ρ, hρ, -, hCsub, hmove⟩ := K.exists_compact_moves hW hs hz hOw
  refine ⟨S₁ ∩ S₂, inter_mem hS₁ hS₂, (h₁.mono (inter_subset_inter_left _
    inter_subset_left)).congr (lt_min hρ (half_pos hε)) fun w hw hw1 τ hτ r hr => ?_⟩
  set Rz := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
    (fun v => K.base (Sum.inl v)) z
  have hmem : radiusScale Rz r w ∈ Ow ∩ K.coordsDomain := by
    refine hCsub ?_
    rw [radiusScale_apply]
    refine hmove _ ⟨hw.1.2, hw.2⟩ _ (by rw [map_smul, stratumRel_stratumRel
      (coordsHeight_single n)]) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hw1).trans (hr.2.trans (min_le_left _ _))
  refine congrArg (fun L => ContinuousAlternatingMap.compContinuousLinearMap L _) ?_
  unfold Manifold.formInChartB
  rw [pairWidthChart_symm_apply]
  refine congrArg (fun L => ContinuousAlternatingMap.compContinuousLinearMap L _) ?_
  refine hNsub ⟨hOB ⟨hOwsub hmem, hεB ?_⟩, mem_univ _, mul_pos hr.1 hτ.1⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (mul_pos hr.1 hτ.1)]
  exact ((mul_le_of_le_one_right hr.1.le hτ.2).trans (hr.2.trans (min_le_right _ _))).trans_lt
    (half_lt_self hε)

include hC in
omit [CompactSpace Sm] [IsManifold (𝓡 (n + 1)) ∞ Sm] in
/-- **The height of one point of a pair** on the seam: it is squashed, and linear in the
coordinates, zero on the stratum and a scale. -/
theorem SeamCentring.pairHeight_properties (hW : IsSeamHeight P seam Wn t)
    (hseam : seam = range sm) (hz : z ∈ K.coords '' s) {p p' r : Fin k ⊕ Fin m}
    (g : P.M × P.M → P.M) (G : Coord (n + 2) × Coord (n + 2) →L[ℝ] Coord (n + 2))
    (hg : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (𝓡∂ (n + 2)) ∞ g)
    (hgG : ∀ v, g ((extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p')).symm v) =
      (extChartAt (𝓡∂ (n + 2)) (K.centre r)).symm (G v))
    (hgπ : ∀ w, G (K.pairPosition p p' w) = (K.patch r).symm (patchPosition r w))
    (hgD : ∀ w, G.comp (K.pairVelocity p p' w) =
      (fderiv ℝ (K.patch r).symm (patchPosition r w)).comp (patchPosition r))
    (hgs : ∀ x, g (squashWidth V B pr t x) = seamSquash V B pr t x.2 (g x.1))
    (hr : K.pointAt r z ∈ seam) :
    ∃ v, r = Sum.inl v ∧ v ∈ seamSet (coordsHeight n) z ∧
      (∀ x, stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z x = 0 → seamHeights (Sum.inl v) x = 0) ∧
      ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ (fun y => t (g y)) ∧
      (∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] ((K.pointAt p z, K.pointAt p' z), (0 : ℝ)),
        t (g (squashWidth V B pr t x)) = signedSquash x.2 (t (g x.1))) ∧
      ∀ w ∈ K.coordsDomain,
        ((fun y => t (g y)) ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
            (K.centre p, K.centre p')).symm) (K.pairPosition p p' w) = seamHeights (Sum.inl v) w ∧
          ∃ L : Coord (n + 2) × Coord (n + 2) →L[ℝ] ℝ,
            HasFDerivWithinAt ((fun y => t (g y)) ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
              (K.centre p, K.centre p')).symm) L (range ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))))
              (K.pairPosition p p' w) ∧
            L.comp (K.pairVelocity p p' w) = seamHeights (Sum.inl v) := by
  obtain ⟨v, hv, hvs, hv0, hlin⟩ := K.exists_seamPlace hW hz hr
  refine ⟨v, hv, hvs, hv0, hW.contMDiff.comp hg, ?_, fun w hw => ?_⟩
  · have hx₀ : g (K.pointAt p z, K.pointAt p' z) = K.pointAt r z := by
      have h := hgG (K.pairPosition p p' z)
      rwa [pairChart_symm_apply, hgπ] at h
    have hV : g (K.pointAt p z, K.pointAt p' z) ∈ V := by
      rw [hx₀]
      exact hC.range_subset (hseam ▸ hr)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually
        (gt_mem_nhds (show (0 : ℝ) < δ / 8 by linarith [hC.pos]))),
      nhdsWithin_le_nhds ((hg.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
        (hC.isOpen.mem_nhds hV))] with x hx h8 hxV
    rw [hgs]
    exact (hC.seamSquash_coordinates ⟨hx.2, h8⟩ hxV).2.2
  obtain ⟨hval, L, hL, hLD⟩ := hlin w hw
  have hcomp : (fun y => t (g y)) ∘ (extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (K.centre p, K.centre p')).symm =
      (t ∘ (extChartAt (𝓡∂ (n + 2)) (K.centre r)).symm) ∘ G := by
    funext y
    simp only [comp_apply, hgG]
  rw [hcomp]
  refine ⟨?_, L.comp G, ?_, ?_⟩
  · simp only [comp_apply, hgπ]
    exact hval
  · rw [← hgπ w] at hL
    exact (hL.comp _ G.hasFDerivAt).hasFDerivWithinAt
  · rw [ContinuousLinearMap.comp_assoc, hgD, hLD]

omit [TopologicalSpace Sm] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Sm] [CompactSpace Sm]
  [IsManifold (𝓡 (n + 1)) ∞ Sm] in
/-- The two points of a pair and their velocities are the projections of those of the pair. -/
theorem SeamCentring.pairPoint_fst_snd (p p' : Fin k ⊕ Fin m) :
    ((∀ v : Coord (n + 2) × Coord (n + 2),
        Prod.fst ((extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (K.centre p, K.centre p')).symm v) =
          (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm (ContinuousLinearMap.fst ℝ _ _ v)) ∧
      ∀ w, (ContinuousLinearMap.fst ℝ _ _).comp (K.pairVelocity p p' w) =
        (fderiv ℝ (K.patch p).symm (patchPosition p w)).comp (patchPosition p)) ∧
    (∀ v : Coord (n + 2) × Coord (n + 2),
        Prod.snd ((extChartAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (K.centre p, K.centre p')).symm v) =
          (extChartAt (𝓡∂ (n + 2)) (K.centre p')).symm (ContinuousLinearMap.snd ℝ _ _ v)) ∧
      ∀ w, (ContinuousLinearMap.snd ℝ _ _).comp (K.pairVelocity p p' w) =
        (fderiv ℝ (K.patch p').symm (patchPosition p' w)).comp (patchPosition p') :=
  ⟨⟨fun v => by rw [pairChart_symm_apply]; rfl, fun _ => rfl⟩,
    fun v => by rw [pairChart_symm_apply]; rfl, fun _ => rfl⟩

/-- A scaled velocity moving like the square root of a height within fifteen widths moves like
the square root of the scaled width. -/
theorem abs_scaled_le {A r σ x y : ℝ} (hA : 0 ≤ A) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hy : |y| ≤ A * √x) (hx : x ≤ 15 * σ) : |r * y| ≤ A * √15 * √(r * σ) := by
  rw [abs_mul, abs_of_pos hr.1, Real.sqrt_mul hr.1.le]
  have h1 : |y| ≤ A * (√15 * √σ) := by
    refine hy.trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hx
  calc r * |y| ≤ √r * (A * (√15 * √σ)) :=
        mul_le_mul (Real.le_sqrt_of_sq_le (by nlinarith [hr.1, hr.2])) h1 (abs_nonneg y)
          (Real.sqrt_nonneg r)
    _ = _ := by ring

omit [CompactSpace Sm] in
include hC in
/-- In the window the change is read by feet, heights and width. -/
theorem SeamCentring.pairReading_windowChange {p p' : Fin k ⊕ Fin m} {η : ℝ}
    (hη : η ∈ Ioo 0 (δ / 8)) {w : ConfigurationVector (n + 1) k m} (hw : w ∈ K.coordsDomain)
    (hwin : (((extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
        p')).symm
      (K.pairPosition p p' w), η) : (P.M × P.M) × ℝ) ∈ cornerWindow V t)
    {s₁ s₂ : Sm}
    (hsrc : ((fun y : P.M × P.M => (pr y.1, pr y.2))
        ((extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
            p')).symm
          (K.pairPosition p p' w))) ∈
      (extChartAt (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) (s₁, s₂)).source)
    {fc : Coord (n + 2) × Coord (n + 2) →
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hfc : fc = extChartAt (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) (s₁, s₂) ∘
      (fun y : P.M × P.M => (pr y.1, pr y.2)) ∘
      (extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
          p')).symm)
    (hfd : DifferentiableWithinAt ℝ fc (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))))
      (K.pairPosition p p' w))
    {a₁ a₂ : ConfigurationVector (n + 1) k m →L[ℝ] ℝ}
    (hl₁ : ((fun y : P.M × P.M => t y.1) ∘
        (extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
        (K.centre p, K.centre p')).symm) (K.pairPosition p p' w) = a₁ w ∧
      ∃ L : Coord (n + 2) × Coord (n + 2) →L[ℝ] ℝ,
        HasFDerivWithinAt ((fun y : P.M × P.M => t y.1) ∘
          (extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
              p')).symm) L
          (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))) (K.pairPosition p p' w) ∧
        L.comp (K.pairVelocity p p' w) = a₁)
    (hl₂ : ((fun y : P.M × P.M => t y.2) ∘
        (extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
        (K.centre p, K.centre p')).symm) (K.pairPosition p p' w) = a₂ w ∧
      ∃ L : Coord (n + 2) × Coord (n + 2) →L[ℝ] ℝ,
        HasFDerivWithinAt ((fun y : P.M × P.M => t y.2) ∘
          (extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
              p')).symm) L
          (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))) (K.pairPosition p p' w) ∧
        L.comp (K.pairVelocity p p' w) = a₂) :
    K.pairReading (regularisedRest V B pr t R Ψ -
        Manifold.pullback
            (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
          (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (squashWidth V B pr t) R) p p' η w =
      (Manifold.formInChartB
          (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1)))
          𝓘(ℝ, ℝ × ℝ × ℝ))
        ((s₁, s₂), ((0 : ℝ), (0 : ℝ), (0 : ℝ))) (Ψ -
          Manifold.pullback
              (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1)))
              𝓘(ℝ, ℝ × ℝ × ℝ))
            (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (collarPoint B) R)
        (fc (K.pairPosition p p' w), (a₁ w, a₂ w, η))).compContinuousLinearMap
        ((((fderivWithin ℝ fc (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))))
            (K.pairPosition p p' w)).comp (K.pairVelocity p p' w)).comp
              (ContinuousLinearMap.fst ℝ _ ℝ)).prod
          ((a₁.comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
            ((a₂.comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod (ContinuousLinearMap.snd ℝ _ ℝ)))) := by
  obtain ⟨hv₁, L₁, hL₁, hLD₁⟩ := hl₁
  obtain ⟨hv₂, L₂, hL₂, hLD₂⟩ := hl₂
  set θ := extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre p')
      with hθ
  set θ₃ := extChartAt (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
      𝓘(ℝ)) ((K.centre p, K.centre p'), (0 : ℝ)) with hθ₃
  set π := K.pairPosition p p' with hπ
  set y : (P.M × P.M) × ℝ := (θ.symm (π w), η)
  have hπm : π w ∈ θ.target := (K.pairPosition_properties p p').2.2 hw
  have hsymm : θ₃.symm (π w, η) = y := pairWidthChart_symm_apply _ _ _
  set D := Ψ - Manifold.pullback
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) 𝓘(ℝ, ℝ × ℝ × ℝ))
      (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (collarPoint B) R
  have hν : (regularisedRest V B pr t R Ψ -
      Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
          𝓘(ℝ)) (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (squashWidth V B pr t) R) y =
      Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
          𝓘(ℝ)) (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1)))
          𝓘(ℝ, ℝ × ℝ × ℝ)) (baseCoordinates pr t) D y := by
    show regularisedRest V B pr t R Ψ y - _ = _
    rw [hC.pullback_squashWidth_eq R (z := y) hwin.1 hwin.2.1 hη,
      Manifold.pullback_sub, regularisedRest, if_pos hwin]
    rfl
  set Gc : (Coord (n + 2) × Coord (n + 2)) × ℝ →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × ℝ × ℝ) :=
    fun x => (fc x.1, (t (θ.symm x.1).1, t (θ.symm x.1).2, x.2)) with hGc
  have hGeq : extChartAt (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1)))
      𝓘(ℝ, ℝ × ℝ × ℝ)) ((s₁, s₂), ((0 : ℝ), (0 : ℝ), (0 : ℝ))) ∘
      baseCoordinates pr t ∘ θ₃.symm = Gc := funext fun ⟨v, τ⟩ => by
    rw [comp_apply, comp_apply, show θ₃.symm (v, τ) = (θ.symm v, τ) from
      pairWidthChart_symm_apply _ _ _, extChartAt_prod]
    show (extChartAt (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) (s₁, s₂)
        (pr (θ.symm v).1, pr (θ.symm v).2),
      extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((0 : ℝ), (0 : ℝ), (0 : ℝ))
        (t (θ.symm v).1, t (θ.symm v).2, τ)) = Gc (v, τ)
    rw [extChartAt_model_space_eq_id, hGc, hfc]
    rfl
  have hr3 : range (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
      𝓘(ℝ)) = range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) ×ˢ (univ : Set ℝ) := by
    simp only [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
  have hGder : HasFDerivWithinAt Gc
      (((fderivWithin ℝ fc (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))) (π w)).comp
          (ContinuousLinearMap.fst ℝ _ ℝ)).prod
        ((L₁.comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
          ((L₂.comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod (ContinuousLinearMap.snd ℝ _ ℝ))))
      (range (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ)))
          (π w, η) := by
    rw [hr3]
    exact (hfd.hasFDerivWithinAt.comp
      (f := Prod.fst) (π w, η) hasFDerivWithinAt_fst fun x hx => hx.1).prodMk
      ((hL₁.comp (f := Prod.fst) (π w, η) hasFDerivWithinAt_fst fun x hx => hx.1).prodMk
        ((hL₂.comp (f := Prod.fst) (π w, η) hasFDerivWithinAt_fst fun x hx => hx.1).prodMk
          hasFDerivWithinAt_snd))
  have htar : (π w, η) ∈ θ₃.target := by
    rw [hθ₃, extChartAt_prod, extChartAt_model_space_eq_id]
    exact ⟨hπm, mem_univ _⟩
  refine ContinuousAlternatingMap.ext fun u => ?_
  show Manifold.formInChartB
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
      ((K.centre p, K.centre p'), (0 : ℝ)) (regularisedRest V B pr t R Ψ -
      Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
          𝓘(ℝ)) (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (squashWidth V B pr t) R) (π w,
          η)
      (((K.pairVelocity p p' w).prodMap (ContinuousLinearMap.id ℝ ℝ)) ∘ u) = _
  have hpt : Manifold.formInChartB
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
      ((K.centre p, K.centre p'), (0 : ℝ))
      (regularisedRest V B pr t R Ψ -
        Manifold.pullback
            (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
            (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (squashWidth V B pr t) R) (π w, η) =
      Manifold.formInChartB
          (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
          ((K.centre p, K.centre p'), (0 : ℝ))
        (Manifold.pullback
            (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
            (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1)))
            𝓘(ℝ, ℝ × ℝ × ℝ)) (baseCoordinates pr t) D) (π w, η) := by
    unfold Manifold.formInChartB
    rw [hsymm, hν]
  rw [hpt, formInChartB_pullback_apply_eq
    (y₀ := ((s₁, s₂), ((0 : ℝ), (0 : ℝ), (0 : ℝ)))) htar
    (by
      rw [hsymm, extChartAt_prod]
      exact ⟨hsrc, by simp [chartAt_self_eq]⟩)
    (by
      rw [hsymm]
      exact (hC.contMDiffAt_baseCoordinates (z := y) hwin.1 hwin.2.1).mdifferentiableAt
        (by simp)) D,
    hGeq, hGder.fderivWithin
        ((ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
        𝓘(ℝ)).uniqueDiffOn _ (extChartAt_target_subset_range _ htar))]
  have hval : Gc (π w, η) = (fc (π w), (a₁ w, a₂ w, η)) := by
    rw [← hv₁, ← hv₂, hGc]
    rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hval]
  refine congrArg _ (funext fun l => Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · exact DFunLike.congr_fun hLD₁ _
  · exact DFunLike.congr_fun hLD₂ _

/-- A scaled velocity is bounded with the velocity. -/
theorem norm_radiusScale_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {R : Z →L[ℝ] Z}
    {r C : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {v : Z} (hv : ‖v‖ ≤ C) :
    ‖radiusScale R r v‖ ≤ (1 + 2 * ‖R‖) * C := by
  have hb : ‖R v‖ ≤ ‖R‖ * C := (R.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg R))
  rw [radiusScale_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_smul_le _ _)).trans ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1, add_mul, one_mul, two_mul, add_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (R v)) hr.2]

omit [CompactSpace Sm] in
include hC in
/-- Near a pair of points of the seam the feet are read in their chart, with continuous
velocities. -/
theorem SeamCentring.exists_feetReading (hz : z ∈ K.coords '' s) {p p' : Fin k ⊕ Fin m}
    {s₁ s₂ : Sm} (hs₁ : sm s₁ = K.pointAt p z) (hs₂ : sm s₂ = K.pointAt p' z)
    {OD : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))}
    (hOD : OD ∈ 𝓝 (extChartAt (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) (s₁, s₂) (s₁, s₂)))
        :
    ∃ (fc : Coord (n + 2) × Coord (n + 2) →
        EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) (Ow : Set
        (ConfigurationVector (n + 1) k m)),
      fc = extChartAt (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) (s₁, s₂) ∘
        (fun y : P.M × P.M => (pr y.1, pr y.2)) ∘
        (extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
            p')).symm ∧
      Ow ∈ 𝓝 z ∧
      (∀ w ∈ Ow ∩ K.coordsDomain,
        (fun y : P.M × P.M => (pr y.1, pr y.2))
            ((extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
                p')).symm
              (K.pairPosition p p' w)) ∈
          (extChartAt (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) (s₁, s₂)).source ∧
        fc (K.pairPosition p p' w) ∈ OD ∧
        DifferentiableWithinAt ℝ fc (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))))
          (K.pairPosition p p' w)) ∧
      ContinuousOn (fun w =>
          (fderivWithin ℝ fc (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))))
        (K.pairPosition p p' w)).comp (K.pairVelocity p p' w)) (Ow ∩ K.coordsDomain) := by
  set θ := extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre p')
      with hθ
  set χ := extChartAt (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) (s₁, s₂) with hχ
  set π := K.pairPosition p p' with hπ
  obtain ⟨hπc, hDc, hπm⟩ := K.pairPosition_properties p p'
  have hzd := K.image_subset_coordsDomain hz
  set feet : P.M × P.M → Sm × Sm := fun y => (pr y.1, pr y.2)
  have hfeet : ∀ y ∈ V ×ˢ V, ContMDiffAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
      (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1))) ∞ feet y := fun y hy =>
    ((hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hy.1)).comp y
      contMDiffAt_fst).prodMk ((hC.contMDiffOn_retraction.contMDiffAt
        (hC.isOpen.mem_nhds hy.2)).comp y contMDiffAt_snd)
  have hzero : ∀ v : Sm, sm v ∈ V ∧ pr (sm v) = v := fun v => by
    have h := hC.param_mem (v, 0) ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩
    rw [hC.param_zero] at h
    exact ⟨h.1, h.2.1⟩
  have hx₀ : θ.symm (π z) = (sm s₁, sm s₂) := by
    rw [hs₁, hs₂, hθ, pairChart_symm_apply]
    rfl
  have hf₀ : feet (θ.symm (π z)) = (s₁, s₂) := by
    rw [hx₀]
    exact Prod.ext (hzero s₁).2 (hzero s₂).2
  have hev : ∀ᶠ w in 𝓝[K.coordsDomain] z, θ.symm (π w) ∈ V ×ˢ V ∧
      feet (θ.symm (π w)) ∈ χ.source ∧ χ (feet (θ.symm (π w))) ∈ OD := by
    have hc : ContinuousWithinAt (fun w => θ.symm (π w)) K.coordsDomain z :=
      ((continuousOn_extChartAt_symm _).comp hπc hπm) z hzd
    have hV : θ.symm (π z) ∈ V ×ˢ V := by
      rw [hx₀]
      exact ⟨(hzero s₁).1, (hzero s₂).1⟩
    have hcf : ContinuousWithinAt (fun w => feet (θ.symm (π w))) K.coordsDomain z :=
      ContinuousAt.comp_continuousWithinAt (g := feet) (f := fun w => θ.symm (π w))
        (hfeet _ hV).continuousAt hc
    refine Eventually.and (hc.preimage_mem_nhdsWithin ((hC.isOpen.prod hC.isOpen).mem_nhds hV))
      (Eventually.and (hcf.preimage_mem_nhdsWithin ?_) ?_)
    · rw [hf₀]
      exact (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
    · refine ((continuousAt_extChartAt _).comp_continuousWithinAt_of_eq hcf hf₀
        ).preimage_mem_nhdsWithin ?_
      simpa only [comp_apply, hf₀] using hOD
  obtain ⟨Ow, hOw, hOwsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  set fc : Coord (n + 2) × Coord (n + 2) →
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
    χ ∘ feet ∘ θ.symm with hfcdef
  have hrange : ∀ w ∈ Ow ∩ K.coordsDomain, π w ∈ range
      (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) := fun w hw =>
    extChartAt_target_subset_range _ (hπm hw.2)
  have hfc : ∀ w ∈ Ow ∩ K.coordsDomain, ContDiffWithinAt ℝ ∞ fc
      (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))) (π w) := fun w hw =>
    contMDiffWithinAt_iff_contDiffWithinAt.1
      (((contMDiffAt_extChartAt' (by
          simpa only [← extChartAt_source (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1)))] using
              (hOwsub hw).2.1)).comp _
        (hfeet _ (hOwsub hw).1)).comp_contMDiffWithinAt _
          (contMDiffWithinAt_extChartAt_symm_range _ (hπm hw.2)))
  have hf'c : ContinuousOn
      (fun w => (fderivWithin ℝ fc (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))))
          (π w)).comp (K.pairVelocity p p' w))
      (Ow ∩ K.coordsDomain) :=
    ContinuousOn.clm_comp
      (fun w hw => (((hfc w hw).fderivWithin_right
          (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))).uniqueDiffOn (m := 0) (by simp)
        (hrange w hw)).continuousWithinAt).comp ((hπc w hw.2).mono inter_subset_right) hrange)
      (hDc.mono inter_subset_right)
  exact ⟨fc, Ow, hfcdef, hOw, fun w hw => ⟨(hOwsub hw).2.1, (hOwsub hw).2.2,
    (hfc w hw).differentiableWithinAt (by simp)⟩, hf'c⟩

omit [CompactSpace Sm] in
include hC in
/-- **The window changes the squashed form by a negligible part** at distinct points of the
seam. -/
theorem SeamCentring.hasFlatParts_windowChange (hW : IsSeamHeight P seam Wn t)
    (hs : IsCompact s) (hseam : seam = range sm) (hz : z ∈ K.coords '' s) {p p' : Fin k ⊕ Fin m}
    (hp : K.pointAt p z ∈ seam) (hp' : K.pointAt p' z ∈ seam)
    (hne : K.pointAt p z ≠ K.pointAt p' z)
    (hΨ : IsSmallAtDistinctFeet (Ψ -
      Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1)))
          𝓘(ℝ, ℝ × ℝ × ℝ))
        (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (collarPoint B) R)) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      A M Sh ends (K.pairReading (regularisedRest V B pr t R Ψ -
        Manifold.pullback
            (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
          (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (squashWidth V B pr t) R) p p') := by
  obtain ⟨⟨hfG, hfD⟩, hsG, hsD⟩ := K.pairPoint_fst_snd p p'
  obtain ⟨v₁, -, -, h01, -, -, hlin1⟩ := K.pairHeight_properties hC hW hseam hz Prod.fst
    (ContinuousLinearMap.fst ℝ _ _) contMDiff_fst hfG (fun _ => rfl) hfD (fun _ => rfl) hp
  obtain ⟨v₂, -, -, h02, -, -, hlin2⟩ := K.pairHeight_properties hC hW hseam hz Prod.snd
    (ContinuousLinearMap.snd ℝ _ _) contMDiff_snd hsG (fun _ => rfl) hsD (fun _ => rfl) hp'
  obtain ⟨s₁, hs₁⟩ := (show K.pointAt p z ∈ range sm from hseam.subset hp)
  obtain ⟨s₂, hs₂⟩ := (show K.pointAt p' z ∈ range sm from hseam.subset hp')
  have hs₁₂ : s₁ ≠ s₂ := fun h => hne (by rw [← hs₁, ← hs₂, h])
  obtain ⟨OD, hOD, hD⟩ := hΨ s₁ s₂ hs₁₂
  set θ := extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre p')
      with hθ
  obtain ⟨fc, Ow, hfcdef, hOw, hOwsub, hf'c⟩ := K.exists_feetReading hC hz hs₁ hs₂ hOD
  set π := K.pairPosition p p' with hπ
  obtain ⟨S, hS, -, C₀, ρ, hρ, hC₀, hCsub, hmove⟩ := K.exists_compact_moves hW hs hz hOw
  obtain ⟨Mf, hMf⟩ := hC₀.exists_bound_of_continuousOn (hf'c.mono hCsub)
  set Rz := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
    (fun v => K.base (Sum.inl v)) z with hRzdef
  have hRz : ∀ w, Rz (Rz w) = Rz w := stratumRel_stratumRel (coordsHeight_single n)
  have hker : ∀ (r : ℝ) (a : ConfigurationVector (n + 1) k m →L[ℝ] ℝ),
      (∀ x, Rz x = 0 → a x = 0) → ∀ w, a (radiusScale Rz r w) = r * a w := fun r a ha w => by
    have h1 := ha (w - Rz w) (by rw [map_sub, hRz, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    rw [radiusScale_apply, map_add, map_sub, map_smul, ← h1, sub_self, zero_add, smul_eq_mul]
  refine ⟨S, hS, hasFlatParts_of_base isFlatFamily_zero (fun C => ?_) fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨A₀, hA₀, hsqrt⟩ := IsSeamTame.exists_sqrt_bound
    (H := (seamHeights : Fin k ⊕ Fin k → ConfigurationVector (n + 1) k m →L[ℝ] ℝ))
    (D := pointSeparations) (C := C) (B := 15)
  set C' := |Mf| * ((1 + 2 * ‖Rz‖) * |C|) + A₀ * √15
  obtain ⟨r₀, hr₀, κ, hκ, hbound⟩ := hD C'
  refine ⟨min (min r₀ 1) (min ρ (δ / 16)), lt_min (lt_min hr₀ one_pos)
    (lt_min hρ (div_pos hC.pos (by norm_num))), fun r => |κ r|, by simpa using hκ.abs,
    fun w hw hw1 σ hσ u hu r hr => ?_⟩
  simp only [le_inf_iff, mem_Ioc] at hr
  obtain ⟨hr0, ⟨hrr₀, hr1⟩, hrρ, hrδ⟩ := hr
  have hmemC : radiusScale Rz r w ∈ C₀ := by
    rw [radiusScale_apply]
    refine hmove _ hw _ (by rw [map_smul, hRz]) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    exact (mul_le_of_le_one_right hr0.le hw1).trans hrρ
  set w' := radiusScale Rz r w with hw'
  have hη : r * σ ∈ Ioo 0 (δ / 8) :=
    ⟨mul_pos hr0 hσ.1, by linarith [mul_le_of_le_one_right hr0.le hσ.2, hC.pos]⟩
  have hmem := hCsub hmemC
  obtain ⟨hsrc, hODm, hfd⟩ := hOwsub _ hmem
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine le_of_eq_of_le (congrArg abs (sub_zero _)) ?_
  by_cases hwin : ((θ.symm (π w'), r * σ) : (P.M × P.M) × ℝ) ∈ cornerWindow V t
  swap
  · have h0 : K.pairReading (regularisedRest V B pr t R Ψ -
        Manifold.pullback
            (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
          (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (squashWidth V B pr t) R) p p' (r * σ)
              w' = 0 := by
      unfold SeamCentring.pairReading Manifold.formInChartB
      rw [pairWidthChart_symm_apply]
      show (((regularisedRest V B pr t R Ψ -
        Manifold.pullback
            (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
          (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (squashWidth V B pr t) R)
          (θ.symm (π w'), r * σ)).compContinuousLinearMap _).compContinuousLinearMap _ = 0
      rw [Pi.sub_apply, regularisedRest_of_notMem hwin, sub_self]
      rfl
    rw [h0]
    exact (le_of_eq abs_zero).trans (abs_nonneg _)
  rw [K.pairReading_windowChange hC hη hmem.2 hwin hsrc hfcdef
    hfd (hlin1 w' hmem.2) (hlin2 w' hmem.2)]
  have hval : ∀ {a : ConfigurationVector (n + 1) k m →L[ℝ] ℝ} {x : ℝ},
      x = a w' → |x| ≤ 15 * (r * σ) → |a w'| ≤ 15 * (r * σ) := fun h hx => h ▸ hx
  have hh1 := hval (hlin1 w' hmem.2).1 hwin.2.2.1
  have hh2 := hval (hlin2 w' hmem.2).1 hwin.2.2.2
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine (hbound r ⟨hr0, hrr₀⟩ _ hODm _ _ _ ⟨hη.1, mul_le_of_le_one_right hr0.le hσ.2⟩ hh1 hh2 _
    fun i => ?_).trans (le_abs_self _)
  have hC'1 : A₀ * √15 ≤ C' := le_add_of_nonneg_left (by positivity)
  have hC'2 : |Mf| * ((1 + 2 * ‖Rz‖) * |C|) ≤ C' := le_add_of_nonneg_right (by positivity)
  have hs0 : √(r * σ) * (A₀ * √15) ≤ √(r * σ) * C' :=
    mul_le_mul_of_nonneg_left hC'1 (Real.sqrt_nonneg _)
  have hheight : ∀ j, (∀ x, Rz x = 0 → seamHeights j x = 0) → |seamHeights j w'| ≤ 15 * (r * σ) →
      |seamHeights j (radiusScale Rz r (u i).1)| ≤ C' * √(r * σ) := fun j hj0 hj => by
    have hjw : |seamHeights j w| ≤ 15 * σ := by
      rw [hw', hker r _ hj0, abs_mul, abs_of_pos hr0] at hj
      exact le_of_mul_le_mul_left (by linarith) hr0
    rw [hker r _ hj0]
    refine (abs_scaled_le hA₀ ⟨hr0, hr1⟩ ((hsqrt w σ (u i) (hu i) hσ.1.le
      (hσ.2.trans (by norm_num))).2 j (hjw.trans (by linarith [hσ.2]))) hjw).trans ?_
    linarith [hs0]
  refine ⟨?_, ?_⟩
  · show ‖((fderivWithin ℝ fc (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))))
      (π w')).comp (K.pairVelocity p p' w'))
      (radiusScale Rz r (u i).1)‖ ≤ C'
    refine le_trans ?_ hC'2
    refine ((((fderivWithin ℝ fc (range (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))))
        (π w')).comp (K.pairVelocity p p' w'))).le_opNorm _
      ).trans (mul_le_mul ((hMf _ hmemC).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _))
    exact norm_radiusScale_le ⟨hr0.le, hr1⟩ ((hu i).1.trans (le_abs_self C))
  · show ‖(seamHeights (Sum.inl v₁) (radiusScale Rz r (u i).1),
      seamHeights (Sum.inl v₂) (radiusScale Rz r (u i).1), r * (u i).2)‖ ≤ C' * √(r * σ)
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩ <;> rw [Real.norm_eq_abs]
    · exact hheight _ h01 hh1
    · exact hheight _ h02 hh2
    · refine (abs_scaled_le (σ := σ) hA₀ ⟨hr0, hr1⟩ ((hsqrt w σ (u i) (hu i) hσ.1.le
        (hσ.2.trans (by norm_num))).1) (by linarith [hσ.1])).trans ?_
      linarith [hs0]

variable {es : P.M → Coord N} {ν : Coord N}

include hC in
/-- **A seam family of the regularised rest** from flat parts at the collapsed pairs. -/
theorem SeamCentring.hasSeamFamily_regularisedRest (hW : IsSeamHeight P seam Wn t)
    (hs : IsCompact s) (hseam : seam = range sm)
    (hRs : Manifold.IsSmoothFormOn (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2)))
      ((range sm)ᶜ ×ˢ (range sm)ᶜ) R)
    (hR : IsHalfRegularPair sm V B pr t R)
    (hΨ : IsSmallAtDistinctFeet (Ψ -
      Manifold.pullback (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 (n + 1)) (𝓡 (n + 1)))
          𝓘(ℝ, ℝ × ℝ × ℝ))
        (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (collarPoint B) R))
    {p p' : Fin k ⊕ Fin m} (hne : p ≠ p') {f : ℝ → P.PairForm (q + 1)}
    (hf : ∀ᶠ h in 𝓝[>] 0, f h = regularisedAt V B pr t R Ψ h) (ends : Fin k × Fin k)
    (hcol : ∀ z ∈ K.coords '' s, ∀ a b, p = Sum.inl a → p' = Sum.inl b →
      (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z →
      ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
        (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
        (K.pairReading (regularisedRest V B pr t R Ψ) p p')) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' (q + 1) f) ends := by
  classical
  refine K.hasSeamFamily_pairSlice (regularisedRest V B pr t R Ψ) p p' hf fun z hz _ => ?_
  have hx₀ : (extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
      p')).symm (K.pairPosition p p' z) =
      (K.pointAt p z, K.pointAt p' z) := pairChart_symm_apply _ _ _
  obtain ⟨⟨hfG, hfD⟩, hsG, hsD⟩ := K.pairPoint_fst_snd p p'
  have hdom : ∀ {Q : ConfigurationVector (n + 1) k m → Prop}, (∀ w ∈ K.coordsDomain, Q w) →
      ∀ᶠ w in 𝓝[K.coordsDomain] z, Q w := fun h => eventually_nhdsWithin_of_forall h
  by_cases hp : K.pointAt p z ∈ seam
  · obtain ⟨v₁, hv1, hvs, h01, ht1, hsq1, hlin1⟩ := K.pairHeight_properties hC hW hseam hz Prod.fst
      (ContinuousLinearMap.fst ℝ _ _) contMDiff_fst hfG (fun _ => rfl) hfD (fun _ => rfl) hp
    by_cases hp' : K.pointAt p' z ∈ seam
    · obtain ⟨v₂, hv2, hvs', h02, ht2, hsq2, hlin2⟩ := K.pairHeight_properties hC hW hseam hz
        Prod.snd (ContinuousLinearMap.snd ℝ _ _) contMDiff_snd hsG (fun _ => rfl) hsD
        (fun _ => rfl) hp'
      rcases K.pair_cases hz hne with ⟨a, b, ha, hb, hab⟩ | ⟨-, hno, -⟩ | hd
      · exact hcol z hz a b ha hb hab
      · exact absurd hvs (hno v₁ hv1)
      have hd' : K.pointAt p z ≠ K.pointAt p' z := hd
      obtain ⟨s₁, hs₁⟩ := (show K.pointAt p z ∈ range sm from hseam.subset hp)
      obtain ⟨s₂, hs₂⟩ := (show K.pointAt p' z ∈ range sm from hseam.subset hp')
      obtain ⟨S₁, hS₁, h₁⟩ := K.hasFlatParts_squashedPair (A := K.seamField es ν)
        (M := K.seamMotion es ν z) (Sh := K.seamShearing es ν z) (ends := ends) hC hW hs hz p p'
        hx₀ (h := (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ))
        (Fin.forall_fin_two.2 ⟨ht1, ht2⟩) (Fin.forall_fin_two.2 ⟨hsq1, hsq2⟩)
        (![seamHeights (Sum.inl v₁), seamHeights (Sum.inl v₂)] :
          Fin 2 → ConfigurationVector (n + 1) k m →L[ℝ] ℝ)
        (Fin.forall_fin_two.2 ⟨⟨h01, Sum.inl v₁, rfl⟩, h02, Sum.inl v₂, rfl⟩)
        (Fin.forall_fin_two.2 ⟨hdom hlin1, hdom hlin2⟩)
        (by
          rw [← hs₁, ← hs₂]
          exact hR.both s₁ s₂ fun h => hd' (by rw [← hs₁, ← hs₂, h]))
      obtain ⟨S₂, hS₂, h₂⟩ := K.hasFlatParts_windowChange (A := K.seamField es ν)
        (M := K.seamMotion es ν z) (Sh := K.seamShearing es ν z) (ends := ends) hC hW hs hseam hz
        hp hp' hd' hΨ
      refine ⟨S₁ ∩ S₂, inter_mem hS₁ hS₂, ?_⟩
      have h := (h₁.mono (inter_subset_inter_left _ (inter_subset_left (t := S₂)))).add
        (h₂.mono (inter_subset_inter_left _ (inter_subset_right (s := S₁))))
      rwa [← SeamCentring.pairReading_add, add_sub_cancel] at h
    · subst hseam
      obtain ⟨s₁, hs₁⟩ := hp
      refine K.hasFlatParts_congr_pair hW hs hz (eventually_regularisedRest_eq hC (Or.inr hp')) ?_
      exact K.hasFlatParts_squashedPair hC hW hs hz p p' hx₀ (h := fun (_ : Unit) y => t y.1)
        (fun _ => ht1) (fun _ => hsq1) (fun _ => seamHeights (Sum.inl v₁))
        (fun _ => ⟨h01, _, rfl⟩) (fun _ => hdom hlin1)
        (by rw [← hs₁]; exact hR.fst s₁ _ hp')
  by_cases hp' : K.pointAt p' z ∈ seam
  · obtain ⟨v₂, hv2, -, h02, ht2, hsq2, hlin2⟩ := K.pairHeight_properties hC hW hseam hz
      Prod.snd (ContinuousLinearMap.snd ℝ _ _) contMDiff_snd hsG (fun _ => rfl) hsD
      (fun _ => rfl) hp'
    subst hseam
    obtain ⟨s₂, hs₂⟩ := hp'
    refine K.hasFlatParts_congr_pair hW hs hz (eventually_regularisedRest_eq hC (Or.inl hp)) ?_
    exact K.hasFlatParts_squashedPair hC hW hs hz p p' hx₀ (h := fun (_ : Unit) y => t y.2)
      (fun _ => ht2) (fun _ => hsq2) (fun _ => seamHeights (Sum.inl v₂))
      (fun _ => ⟨h02, _, rfl⟩) (fun _ => hdom hlin2)
      (by rw [← hs₂]; exact hR.snd _ s₂ hp)
  subst hseam
  refine K.hasFlatParts_congr_pair hW hs hz
    (σ := Manifold.pullback
        (ModelWithCorners.prod (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) 𝓘(ℝ))
        (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) Prod.fst R) ?_ ?_
  · filter_upwards [eventually_regularisedRest_eq hC (R := R) (Ψ := Ψ)
        (x₀ := (K.pointAt p z, K.pointAt p' z)) (Or.inl hp),
      eventually_pullback_squashWidth_eq_fst hC (R := R)
        (x₀ := (K.pointAt p z, K.pointAt p' z)) hp hp'] with x h1 h2
    exact h1.trans h2
  set θ := extChartAt (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre p')
  obtain ⟨hπc, -, hπm⟩ := K.pairPosition_properties p p'
  have hT : K.pairPosition p p' z ∈ θ.target := hπm (K.image_subset_coordsDomain hz)
  have hopen : IsOpen ((range sm)ᶜ ×ˢ (range sm)ᶜ) :=
    (hW.isClosed.isOpen_compl).prod (hW.isClosed.isOpen_compl)
  obtain ⟨O, hO, hOT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((continuousOn_extChartAt_symm (I := (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))))
        (K.centre p, K.centre p') _ hT
      ).preimage_mem_nhdsWithin (hopen.mem_nhds (show θ.symm (K.pairPosition p p' z) ∈ _ by
        rw [hx₀]; exact ⟨hp, hp'⟩)))
  refine K.hasFlatParts_pairReading_of_continuousOn hW hs hz p p' hO one_pos ?_
  have hT2 : ∀ x, x ∈ θ.target ↔ x ∈ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target ×ˢ
      (extChartAt (𝓡∂ (n + 2)) (K.centre p')).target := fun x => by
    rw [show θ.target = _ from congrArg PartialEquiv.target (extChartAt_prod _)]
    rfl
  have hcont : ContinuousOn (Manifold.formInChartB
      (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre p') R)
      (O ∩ θ.target) := fun x hx =>
    ((Manifold.contDiffWithinAt_formInChart _ hx.2 (hRs _ (hOT hx))).continuousWithinAt).mono
      fun y hy => extChartAt_target_subset_range _ hy.2
  refine ContinuousOn.congr (f := fun x : (Coord (n + 2) × Coord (n + 2)) × ℝ =>
    (Manifold.formInChartB (ModelWithCorners.prod (𝓡∂ (n + 2)) (𝓡∂ (n + 2))) (K.centre p, K.centre
        p') R x.1).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ (Coord (n + 2) × Coord (n + 2)) ℝ)) ?_ fun x hx => ?_
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.fst ℝ (Coord (n + 2) × Coord (n + 2)) ℝ)).continuous.comp_continuousOn
        (hcont.comp continuousOn_fst fun x hx => ⟨hx.1.1, (hT2 _).2 hx.1.2⟩)
  exact formInChartB_pullback_fst R (K.centre p, K.centre p') (0 : ℝ) (J := 𝓘(ℝ))
    ((hT2 _).2 hx.1.2) (by simp [chartAt_self_eq])

end QuantisationTheory.BVBFV.ClusterLimit

end
