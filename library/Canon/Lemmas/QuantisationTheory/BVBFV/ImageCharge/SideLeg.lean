/-
The collar coordinates of the pieces at a seam point, with their polar legs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarLeg
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinReading
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs

/-!
# A piece at a seam point

Near a copy of a seam point a piece has coordinates given by the height and a chart of the seam,
and in them a two-point form vanishing on pairs of seam points is a polar leg.  This applies to the
propagator of the second piece and to that of the first with its points exchanged.

## Main results

* `QuantisationTheory.BVBFV.exists_sideLeg`: the coordinates and the polar leg.
* `QuantisationTheory.BVBFV.IsSideLeg.isSideChart`: they are coordinates on one side.
* `QuantisationTheory.BVBFV.exists_seamBump`: a cut-off for both sides.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P Q : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S]

omit [TopologicalSpace S] [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] in
/-- The boundary points near a copy of an open part of the boundary lie on it. -/
theorem eventually_mem_range_incl_comp {k : S → Q.N} (hk : IsOpen (range k)) (s : S) :
    ∀ᶠ y in 𝓝 (Q.incl (k s)), (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ range (Q.incl ∘ k) := by
  obtain ⟨O, hO, hpre⟩ := Q.isBoundary.2.1.toIsInducing.isOpen_iff.1 hk
  have hs : Q.incl (k s) ∈ O := (Set.ext_iff.1 hpre (k s)).2 (mem_range_self s)
  filter_upwards [hO.mem_nhds hs] with y hy hyb
  obtain ⟨z, rfl⟩ : y ∈ range Q.incl := Q.isBoundary.2.2.1.symm ▸ hyb
  obtain ⟨s', rfl⟩ := (Set.ext_iff.1 hpre z).1 hy
  exact ⟨s', rfl⟩

/-- `Φ` on `O` gives coordinates of the piece over the chart at `s₀` down to the seam, and the
form at a point and a seam point is in them a polar leg on `T`. -/
structure IsSideLeg (f : Q.M → P.M) (B : S × ℝ → P.M) (s₀ : S) (c : ℝ) (j : S → Q.M)
    (η : Q.PairForm n) (Φ : PointVector n → PointVector n) (O : Set (PointVector n))
    (W : Set (SeamVector n)) (T : Set (PointVector n))
    (A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ) :
    Prop where
  contMDiff : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ Φ O
  injective : Injective (fderiv ℝ Φ (seamInclusion (extChartAt (𝓡 n) s₀ s₀)))
  mem : ∀ u ∈ O, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) (j s₀)).target ∧
    horizontal u ∈ (extChartAt (𝓡 n) s₀).target ∧ 0 ≤ Φ u 0 ∧ (Φ u 0 = 0 ↔ u 0 = 0) ∧
    f ((extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ u)) =
      B ((extChartAt (𝓡 n) s₀).symm (horizontal u), c * u 0) ∧
    (u 0 = 0 → (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ u) =
      j ((extChartAt (𝓡 n) s₀).symm (horizontal u)))
  centre_mem : extChartAt (𝓡 n) s₀ s₀ ∈ W
  subset : T ⊆ O
  isPolarLeg : IsPolarLeg s₀ id W T (collarLeg η j (j s₀) Φ) A

variable {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ} {δ : ℝ}

/-- **The coordinates and the polar leg.** -/
theorem exists_sideLeg (hC : IsSeamCollar (k := n) seam V B p t δ) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hfd : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x)) {k : S → Q.N}
    (hk : ContMDiff (𝓡 n) (𝓡 n) ∞ k) (hki : Injective k) (hko : IsOpen (range k))
    (hfk : ∀ s, f (Q.incl (k s)) = seam s) {c : ℝ} (hc : c = 1 ∨ c = -1) {s₀ : S}
    (hpos : 0 < c * mvfderiv (𝓡∂ (n + 1)) (t ∘ f) (Q.incl (k s₀)) (EuclideanSpace.single 0 1))
    {η : Q.PairForm n} (hη : IsSmoothOnTwoPoints Q η)
    (hvan : ∀ s s', s ≠ s' → Manifold.pullback ((𝓡 n).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (Q.incl ∘ k) (Q.incl ∘ k) : S × S → Q.M × Q.M) η (s, s') = 0) :
    ∃ Φ O W T A, IsSideLeg f B s₀ c (Q.incl ∘ k) η Φ O W T A := by
  obtain ⟨O, Φ, hO, h₀, hΦ, -, hΦi, hmem⟩ := exists_collarCoordinates hC hf
    (j := Q.incl ∘ k) (s₀ := s₀) hfk (isBoundaryPoint_incl Q _)
    (eventually_mem_range_incl_comp hko s₀) (hfd _) hc hpos
  obtain ⟨W, T, A, hW, hTO, hL⟩ := exists_isPolarLeg_collarLeg hη
    (j := Q.incl ∘ k) (Q.smooth_incl.comp hk) ((injective_incl Q).comp hki) hvan hO hΦ h₀ hΦi
    (fun z hz h0 => by
      obtain ⟨h1, h2, -, h4, h5, -, h7⟩ := hmem z hz h0
      exact ⟨h1, h2, h4, h5, h7⟩)
    fun s => isBoundaryPoint_incl Q _
  exact ⟨Φ, O, W, T, A, ⟨hf, hO, hΦ, hΦi, fun z hz h0 => by
    obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := hmem z hz h0
    exact ⟨h1, h2, h4, h5, h6, h7⟩, hW, hTO, hL⟩⟩

variable {f : Q.M → P.M} {s₀ : S} {c : ℝ} {j : S → Q.M} {η : Q.PairForm n}
  {Φ : PointVector n → PointVector n} {O : Set (PointVector n)} {W : Set (SeamVector n)}
  {T : Set (PointVector n)}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  (h : IsSideLeg f B s₀ c j η Φ O W T A)

include h

/-- They are coordinates on one side. -/
theorem IsSideLeg.isSideChart : IsSideChart f B s₀ c (j s₀) Φ T where
  smooth := h.contMDiff
  isOpen := h.isPolarLeg.isOpen_points
  contDiffOn := h.contDiffOn.mono h.subset
  mem u hu hu0 := by
    obtain ⟨h1, -, h3, h4, h5, -⟩ := h.mem u (h.subset hu) hu0.le
    exact ⟨h1, h3.lt_of_ne fun he => hu0.ne' (h4.1 he.symm), h5⟩

/-- The coordinates down to the seam lie in the chart. -/
theorem IsSideLeg.mem_target (u : PointVector n) (hu : u ∈ T) (hu0 : 0 ≤ u 0) :
    Φ u ∈ (extChartAt (𝓡∂ (n + 1)) (j s₀)).target :=
  (h.mem u (h.subset hu) hu0).1

/-- At height zero they are the seam. -/
theorem IsSideLeg.mem_seam (a : SeamVector n) (ha : seamInclusion a ∈ T) :
    a ∈ (extChartAt (𝓡 n) s₀).target ∧
      (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ (seamInclusion a)) =
        j ((extChartAt (𝓡 n) s₀).symm a) := by
  obtain ⟨-, h2, -, -, -, h6⟩ := h.mem _ (h.subset ha) (seamInclusion_zero a).ge
  rw [horizontal_seamInclusion] at h2 h6
  exact ⟨h2, h6 (seamInclusion_zero a)⟩

/-- At positive height they avoid the seam. -/
theorem IsSideLeg.notMem_range (hj : range j ⊆ range Q.incl) (u : PointVector n) (hu : u ∈ T)
    (hu0 : 0 < u 0) : Φ u ∈ (extChartAt (𝓡∂ (n + 1)) (j s₀)).target ∧
      (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ u) ∉ range j := by
  obtain ⟨h1, h2, -⟩ := h.isSideChart.mem u hu hu0
  refine ⟨h1, fun hr => ?_⟩
  obtain ⟨z, hz⟩ := hj hr
  set e := extChartAt (𝓡∂ (n + 1)) (j s₀)
  have h0 := extChartAt_incl_zero (z := z) (x₀ := j s₀) (hz ▸ e.map_target h1)
  rw [hz, e.right_inv h1] at h0
  exact h2.ne' h0

omit h in
/-- **A cut-off for both sides.** -/
theorem exists_seamBump {T T' : Set (PointVector n)} {W W' : Set (SeamVector n)} (hT : IsOpen T)
    (hT' : IsOpen T') (hW : IsOpen W) (hW' : IsOpen W') {a₀ : SeamVector n} (ha : a₀ ∈ W)
    (ha' : a₀ ∈ W') (hTa : seamInclusion a₀ ∈ T) (hTa' : seamInclusion a₀ ∈ T') :
    ∃ (κ : PointVector n → ℝ) (U : Set (SeamVector n)) (δ₁ : ℝ), ContDiff ℝ ∞ κ ∧
      HasCompactSupport κ ∧ tsupport κ ⊆ T ∩ T' ∧ IsOpen U ∧ a₀ ∈ U ∧ U ⊆ W ∩ W' ∧ 0 < δ₁ ∧
      (∀ a ∈ U, κ (seamInclusion a) = 1) ∧ ∀ a ∈ U, ∀ s : ℝ, 0 < s → s < δ₁ →
        polarPoint s a ∈ T ∧ polarPoint s a ∈ T' ∧ κ (polarPoint s a) = 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hT.inter hT') _ ⟨hTa, hTa'⟩
  let φ : ContDiffBump (seamInclusion a₀) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hz : ∀ a : SeamVector n, polarPoint 0 a = seamInclusion a := fun a => by simp [polarPoint]
  have hN : {z : SeamVector n × ℝ | polarPoint z.2 z.1 ∈ Metric.ball (seamInclusion a₀) (ε / 4)} ∈
      𝓝 (a₀, (0 : ℝ)) := by
    have hc : Continuous fun z : SeamVector n × ℝ =>
        collarPointMap (n := n) (z.1, fun _ => z.2) := by fun_prop
    refine mem_of_superset ((hc.isOpen_preimage _ (Metric.isOpen_ball
      (x := seamInclusion a₀) (ε := ε / 4))).mem_nhds ?_) fun z hz' => ?_
    · simp [collarPointMap_apply, hz, hε]
    · simpa [collarPointMap_apply] using hz'
  obtain ⟨U₀, J, hU₀, ha₀, hJ, h0J, hsub⟩ := mem_nhds_prod_iff'.1 hN
  obtain ⟨δ₁, hδ₁, hδJ⟩ := Metric.isOpen_iff.1 hJ 0 h0J
  have hone : ∀ u ∈ Metric.ball (seamInclusion a₀) (ε / 4), φ u = 1 := fun u hu =>
    φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)
  refine ⟨φ, U₀ ∩ (W ∩ W'), δ₁, φ.contDiff, φ.hasCompactSupport, ?_, hU₀.inter (hW.inter hW'),
    ⟨ha₀, ha, ha'⟩, inter_subset_right, hδ₁, fun a hU => ?_, fun a hU s hs hs' => ?_⟩
  · rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  · have h := hsub (mk_mem_prod hU.1 h0J)
    simp only [mem_ofPred_eq, hz] at h
    exact hone _ h
  · have hsJ : s ∈ J := hδJ (by simpa [abs_of_pos hs] using hs')
    have h := hsub (mk_mem_prod hU.1 hsJ)
    simp only [mem_ofPred_eq] at h
    obtain ⟨h1, h2⟩ := hball (Metric.ball_subset_ball (by linarith) h)
    exact ⟨h1, h2, hone _ h⟩

omit h [TopologicalSpace S] [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] in
/-- **The propagator of the first piece with its points exchanged vanishes on pairs of seam
points.** -/
theorem pullback_transpose_seam_eq_zero {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) (gf₁ : GaugeFixing P₁) {s s' : G.S} (hs : s ≠ s') :
    Manifold.pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map (seamPointFst G) (seamPointFst G) : G.S × G.S → P₁.M × P₁.M)
      (transposeForm gf₁.propagator) (s, s') = 0 := by
  have hne : seamPointFst G s' ≠ seamPointFst G s := fun h =>
    hs (G.seam₁_spec.2.1.injective (injective_incl P₁ h)).symm
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_prodMap (p := (s, s')) ((contMDiff_seamPointFst G).mdifferentiableAt (by simp))
    ((contMDiff_seamPointFst G).mdifferentiableAt (by simp))]
  have hd : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) s =
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (G.seam₁ s)).comp
        (mfderiv (𝓡 n) (𝓡 n) G.seam₁ s) :=
    mfderiv_comp s ((P₁.smooth_incl _).mdifferentiableAt (by simp))
      ((G.seam₁_spec.1 s).mdifferentiableAt (by simp))
  rw [hd]
  refine (FieldTheoryResults.BVBFV.transposeForm_apply gf₁.propagator _ _).trans ?_
  exact gf₁.isPropagator.2.2.1 (G.seam₁ s) (G.seam₁_spec.2.2.2.2 (mem_range_self s))
    (seamPointFst G s') hne _ _

end QuantisationTheory.BVBFV

end
