/-
A base form of a rest with a trace at the diagonal of its seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CollapsedRest
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RestBases
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RestHalfReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BaseTrace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerGrowth
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalPrimitive

/-!
# The base form of a rest with a trace at the diagonal

Let a rest of bounded growth at the corner have readings of less than half the orders off the
diagonal of the seam, the trace zero at the diagonal where a height exceeds the width, and let its
differential be a squashed reading there.  Then it has a base form which differs from it by a form
small at distinct feet and with which the regularised rest has flat parts at every collapsed pair.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_hasFlatParts_cornerExtension`
* `QuantisationTheory.BVBFV.ClusterLimit.exists_collapsedBase`
-/

open Set Filter Function Metric BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.CrossPropagator (IsCollarCentring horizontal)
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N k m : ℕ} {P : PolarisedManifold (n + 1)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S]
  [T2Space S] {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ}
  {δ d : ℝ} (hC : IsSeamCollar (k := n + 1) seam V B p t δ) (hd : d ∈ Ioc 0 δ)
  {R : P.PairForm (n + 1)} {R' : P.PairForm (n + 1 + 1)} (hR : IsSeamRegular seam t R R')
  (hΘ : Manifold.IsSmoothFormOn (cornerModel (n + 1))
    {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
    (Manifold.pullback _ _ (collarPoint B) R'))
  (hdΘ : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
    Manifold.extDeriv (cornerModel (n + 1)) (Manifold.pullback _ _ (collarPoint B) R') z = 0)
  (hread : ∀ (s : S), ∀ x ∈ (extChartAt (𝓡 (n + 1)) s).target,
    ∃ A ∈ 𝓝 (x, x), IsCompact A ∧
      A ⊆ (extChartAt (𝓡 (n + 1)) s).target ×ˢ (extChartAt (𝓡 (n + 1)) s).target ∧
      ∃ r > (0 : ℝ), HasSquashedReading A r
        (chartReading s s (Manifold.pullback _ _ (collarPoint B) R')))
  (htrace : ∀ (s : S), ∀ x ∈ (extChartAt (𝓡 (n + 1)) s).target, ∃ O ∈ 𝓝 (x, x),
    HasPairTrace O sideHeights (fun _ => 0)
      (chartReading s s (Manifold.pullback _ _ (collarPoint B) R)))

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] in
/-- Smaller heights and widths. -/
theorem heightDomain_mono {δ d : ℝ} (h : d ≤ δ) : heightDomain d ⊆ heightDomain δ :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2.1.trans_le h, hx.2.2.1, hx.2.2.2.trans_le (by linarith)⟩

include hC hd hR hΘ hdΘ hread htrace in
/-- **Flat parts at the collapsed pairs**: with a base form whose joining form is small at the
diagonal wherever the loop is, the regularised rest has flat parts at every collapsed pair. -/
theorem exists_hasFlatParts_cornerExtension {δ' : ℝ} (hδ' : δ' ∈ Ioc 0 d)
    {J : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel (n + 1)) z [⋀^Fin n]→L[ℝ] ℝ}
    (hJ : IsLoopCorrection δ' (Manifold.pullback _ _ (collarPoint B) R -
      referencePrimitive d (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R')) J)
    (hJs : ∀ (s : S), ∀ x ∈ (extChartAt (𝓡 (n + 1)) s).target, ∀ O ∈ 𝓝 (x, x),
      O ⊆ (extChartAt (𝓡 (n + 1)) s).target ×ˢ (extChartAt (𝓡 (n + 1)) s).target →
      IsDiagonalSmall O wrongHeights 1 (chartReading s s
        (loopIntegral (Manifold.pullback _ _ (collarPoint B) R -
          referencePrimitive d (Manifold.pullback _ _ (collarPoint B) R)
            (Manifold.pullback _ _ (collarPoint B) R')))) →
      ∃ O' ∈ 𝓝 (x, x), IsDiagonalSmall O' wrongHeights 1 (chartReading s s J))
    (es : P.M → Coord N) (ν : Coord N) {c : Fin k → P.M} {e : Fin m → P.N}
    {s : Set (ConfigurationVector (n + 1) k m)} {K : SeamCentring P (range seam) V t c e s}
    (hW : IsSeamHeight P (range seam) V t) (hs : IsCompact s) (hK : IsCollarCentring K p)
    {z : ConfigurationVector (n + 1) k m} (hz : z ∈ K.coords '' s) {a b : Fin k}
    (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z)
    (ends : Fin k × Fin k) :
    ∃ O ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (O ∩ K.coords '' s)
      (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
      (K.pairReading (regularisedRest V B p t R (cornerExtension d
        (Manifold.pullback _ _ (collarPoint B) R) (Manifold.pullback _ _ (collarPoint B) R') J))
        (Sum.inl a) (Sum.inl b)) := by
  obtain ⟨-, -, hsb, -, -⟩ := mem_collapsedPairs.1 hab
  obtain ⟨hb, hzb⟩ := K.base_mem_of_mem_seamSet hW hz hsb
  set u := p (K.base (Sum.inl b))
  set x := horizontal (z.1 b)
  have hx : x ∈ (extChartAt (𝓡 (n + 1)) u).target := by
    obtain ⟨h1, h2⟩ := hK.horizontal_patch _ hb _ ((K.patch (Sum.inl b)).map_target hzb)
    rw [(K.patch (Sum.inl b)).right_inv hzb] at h2
    rw [show x = extChartAt (𝓡 (n + 1)) u _ from h2]
    exact (extChartAt (𝓡 (n + 1)) u).map_source (by rwa [extChartAt_source])
  obtain ⟨A, hA, hAc, hAt, r, hr, hAread⟩ := hread u x hx
  obtain ⟨O, hO, htr⟩ := htrace u x hx
  have hsub := heightDomain_mono hd.2
  obtain ⟨O', hO', hΦ, hΨ⟩ := (hC.restrict hd.1 hd.2).exists_hasDiagonalTrace_base hR
    (hΘ.mono fun z hz => hsub hz) (fun z hz => hdΘ z (hsub hz)) hA
    hAc hAt hr hAread hO htr hδ' hJ (hJs u x hx)
  exact SeamCentring.exists_hasFlatParts_collapsedRest hC hW hs rfl hK hz hab hO'
    continuousOn_const hΦ hΨ ends

include hC hd hR hΘ hdΘ hread htrace in
/-- **A rest of bounded growth with a trace has a base form** small at distinct feet, with which
the regularised rest has flat parts at the collapsed pairs. -/
theorem exists_collapsedBase (hW : IsSeamHeight P (range seam) V t)
    (hgrow : HasCornerGrowth B d R) (hbound : HasSquashedBound B d R')
    (hhalf : HasHalfReadings seam p t R R')
    (es : P.M → Coord N) (ν : Coord N) :
    ∃ δ' ∈ Ioc 0 d, ∃ Ψ, IsRestBase B δ' R R' Ψ ∧
      IsSmallAtDistinctFeet (Ψ - Manifold.pullback (cornerModel (n + 1))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (collarPoint B) R) ∧
      ∀ (k m : ℕ) (c : Fin k → P.M) (e : Fin m → P.N)
        (s : Set (ConfigurationVector (n + 1) k m)) (K : SeamCentring P (range seam) V t c e s),
        IsCompact s → IsCollarCentring K p → ∀ z ∈ K.coords '' s, ∀ a b,
        (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z →
        ∀ ends : Fin k × Fin k, ∃ O ∈ 𝓝 z, HasFlatParts (coordsHeight n)
          (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations
          (O ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z)
          ends (K.pairReading (regularisedRest V B p t R Ψ) (Sum.inl a) (Sum.inl b)) := by
  have hC' := hC.restrict hd.1 hd.2
  have hboth : ∀ a b : S, a ≠ b → IsHalfSquashedReading (V ∩ {y | |t y| < d}) B p t R
      (seam a, seam b) (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ) :=
    fun a b hne => (hhalf.isHalfSquashedReading hC' hne).1
  have hread' : ∀ a b : S, a ≠ b → IsHalfSquashedReading (V ∩ {y | |t y| < d}) B p t R'
      (seam a, seam b) (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ) :=
    fun a b hne => (hhalf.isHalfSquashedReading hC' hne).2
  have hsub := heightDomain_mono hd.2
  have hΘ' := hΘ.mono (V := {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain d}) fun z hz => hsub hz
  have hdΘ' := fun (z : (S × S) × (ℝ × ℝ × ℝ)) (hz : z.2 ∈ heightDomain d) => hdΘ z (hsub hz)
  obtain ⟨hs, hdR⟩ := hC'.isSmoothFormOn_pullback_collarPoint hR
  have hclosed := isClosedOffCorner_sub_referencePrimitive hs hdR hΘ' hdΘ'
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨d, ⟨hd.1, le_rfl⟩, _, hC'.isRestBase_cornerExtension hR hΘ' hdΘ' le_rfl
      (J := 0) ⟨Manifold.isSmoothFormOn_zero, fun z => (hS.false z.1.1).elim,
        fun z => (hS.false z.1.1).elim, fun z => (hS.false z.1.1).elim⟩,
      fun a => (hS.false a).elim,
      fun k m c e s K _ _ z _ a b _ => (hS.false (p (K.base (Sum.inl b)))).elim⟩
  obtain ⟨N₀, ι, U, r, hι, hU, hr, hιU, hrι⟩ :=
    Manifold.exists_smooth_retraction (n := n + 1) (M := S)
  obtain ⟨A, hA, hAU, hιA, hmild⟩ :=
    hC'.exists_isMildCorner hR hΘ' hbound hgrow hU hι hr hιU hrι
  cases n with
  | zero =>
    have hJ := isLoopCorrection_zero hclosed hU hr hrι hAU hA.measurableSet hιA hmild
      (le_refl (d * (4 / 5)))
    have hδ' : d * (4 / 5) ∈ Ioc 0 d := ⟨by linarith [hd.1], by linarith [hd.1]⟩
    exact ⟨_, hδ', _, hC'.isRestBase_cornerExtension hR hΘ' hdΘ' hδ'.2 hJ,
      isSmallAtDistinctFeet_cornerExtension_zero hC' hR hΘ' hdΘ' hboth hread' hδ' hJ,
      fun k m c e s K hs hK z hz a b hab =>
        exists_hasFlatParts_cornerExtension hC hd hR hΘ hdΘ hread htrace hδ' hJ
          (fun u x _ O hO _ _ => ⟨O, hO, fun C ε hε => ⟨1, one_pos, fun v _ _ w hw h _ _ ξ _ => by
            show |(0 : ℝ)| ≤ _
            rw [abs_zero]
            exact mul_nonneg hε.le (pow_nonneg
              (div_nonneg hw.1.le (heightOrder_pos (v := v) hw.1).le) 1)⟩⟩) es ν hW hs hK hz hab⟩
  | succ j =>
    obtain ⟨δ', hδ', φ, w₁, ⟨hφ, hsupp, hw₁⟩, hKs, hKd⟩ :=
      exists_loopPrimitive_properties hC'.pos hclosed hU hr hι hrι hA hAU hιA hmild
    have hJ := isLoopCorrection_loopCorrection hKs hKd
    exact ⟨δ', hδ', _, hC'.isRestBase_cornerExtension hR hΘ' hdΘ' hδ'.2 hJ,
      isSmallAtDistinctFeet_cornerExtension_loopCorrection hC' hR hΘ' hdΘ' hboth hread' hU hr hι
        hrι hA hAU hιA hmild hφ hsupp hw₁ hδ' hKs hKd,
      fun k m c e s K hs hK z hz a b hab =>
        exists_hasFlatParts_cornerExtension hC hd hR hΘ hdΘ hread htrace hδ' hJ
          (fun u x hx O hO hOt hloop => by
            obtain ⟨O', hO', hsmall⟩ := exists_nhds_isDiagonalSmall_loopPrimitive rfl hC'.pos
              hclosed hU hr hι hrι hA hAU hιA hmild hφ hsupp hw₁ u hx hO hloop
            exact ⟨O' ∩ O, inter_mem hO' hO, isDiagonalSmall_loopCorrection hδ'.1
              (inter_subset_right.trans hOt) hKs hKd
              (hsmall.mono inter_subset_left Subset.rfl)
              (hloop.mono inter_subset_right Subset.rfl)⟩) es ν hW hs hK hz hab⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
