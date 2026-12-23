/-
Forms with readings of less than half the orders as rests of cluster limits.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RestFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReading

/-!
# Rests with readings of less than half the orders

Squashings keep the feet of points in the collar and, at small widths, the points off the seam.
So coordinates through the feet are kept by small squashings, and forms with readings of less
than half the orders near the seam are rests of the kind whose squashed readings have flat parts.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.HasHalfReadings.isHalfRegularPair`
* `QuantisationTheory.BVBFV.SeamRegularisation.HasHalfReadings.isHalfSquashedReading`
-/

open Set Filter Function Module BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n q : ℕ} {P : PolarisedManifold (n + 1)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S]
  {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ} {δ : ℝ}
  (hC : IsSeamCollar (k := n + 1) seam V B p t δ)

omit [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S] in
include hC in
/-- Squashings keep the feet. -/
theorem retraction_seamSquash {w : ℝ} (hw : w ∈ Ioo 0 (δ / 8)) (y : P.M) :
    p (seamSquash V B p t w y) = p y := by
  unfold seamSquash
  split_ifs with hy
  · exact (hC.param_mem _ ⟨mem_univ _, abs_lt.1 (abs_signedSquash_lt hw.1
      (by linarith [hw.2]) (hC.param_inverse y hy).1)⟩).2.1
  · rfl

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
include hC in
/-- A reading by coordinates through a foot which small squashings keep gives squashed readings of
both forms. -/
theorem isHalfSquashedReading_of_isHalfReading {ι : Type} [Fintype ι] [DecidableEq ι]
    {Y : Type*} {foot : P.M × P.M → Y} {R : P.PairForm q} {R' : P.PairForm (q + 1)}
    {x₀ : P.M × P.M} {h : ι → P.M × P.M → ℝ}
    (hfoot : ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)),
      foot (squashWidth V B p t x) = foot x.1)
    (hR : IsHalfReading ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) foot R R' x₀ h) :
    IsHalfSquashedReading V B p t R x₀ h ∧ IsHalfSquashedReading V B p t R' x₀ h := by
  obtain ⟨m, φ, Ω, U, δ₁, δ', F, F', ⟨hΩ, hx₀, -, -⟩, ⟨hφ, hmap, hφf⟩, ⟨hδ', hF, hF'⟩, -, hread,
    hread'⟩ := hR
  suffices hinv : ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ)),
      φ (squashWidth V B p t x) = φ x.1 from
    ⟨⟨m, φ, Ω, U, F, hΩ, hx₀, hφ, hmap, hF.isStrataRegular (by linarith),
      hF.exists_halfOrder hδ', hread, hinv⟩,
    ⟨m, φ, Ω, U, F', hΩ, hx₀, hφ, hmap, hF'.isStrataRegular (by linarith),
      hF'.exists_halfOrder hδ', hread', hinv⟩⟩
  have hfst : Tendsto (fun x : (P.M × P.M) × ℝ => x.1) (𝓝[univ ×ˢ Ioi 0] (x₀, 0)) (𝓝 x₀) :=
    (continuous_fst.tendsto (x₀, (0 : ℝ))).mono_left nhdsWithin_le_nhds
  filter_upwards [hfoot, (tendsto_squashWidth hC x₀).eventually (hΩ.mem_nhds hx₀),
    hfst.eventually (hΩ.mem_nhds hx₀)] with x hx hsq hΩx
  exact hφf _ hsq _ hΩx hx

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
include hC in
/-- **Near a pair of distinct seam points both forms with readings of less than half the orders
are squashed readings.** -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.HasHalfReadings.isHalfSquashedReading
    {R : P.PairForm q} {R' : P.PairForm (q + 1)} (hR : HasHalfReadings seam p t R R') {s s' : S}
    (hne : s ≠ s') :
    IsHalfSquashedReading V B p t R (seam s, seam s')
        (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ) ∧
      IsHalfSquashedReading V B p t R' (seam s, seam s')
        (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ) := by
  refine isHalfSquashedReading_of_isHalfReading hC ?_ (hR.both s s' hne)
  filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds
    (show (((seam s, seam s'), (0 : ℝ)) : (P.M × P.M) × ℝ).2 ∈ Iio (δ / 8) from
      div_pos hC.pos (by norm_num))), self_mem_nhdsWithin] with x h h0
  exact Prod.ext (retraction_seamSquash hC ⟨h0.2, h⟩ x.1.1)
    (retraction_seamSquash hC ⟨h0.2, h⟩ x.1.2)

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
include hC in
/-- **Forms with readings of less than half the orders near the seam are regular rests of less
than half the orders.** -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.HasHalfReadings.isHalfRegularPair
    {R : P.PairForm q} {R' : P.PairForm (q + 1)}
    (hR : HasHalfReadings seam p t R R') :
    IsHalfRegularPair seam V B p t R := by
  have hw : ∀ x₀ : P.M × P.M, ∀ᶠ x : (P.M × P.M) × ℝ in 𝓝[univ ×ˢ Ioi 0] (x₀, 0),
      x.2 ∈ Ioo 0 (δ / 8) := fun x₀ => by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds
      (show ((x₀, (0 : ℝ)) : (P.M × P.M) × ℝ).2 ∈ Iio (δ / 8) from
        div_pos hC.pos (by norm_num))), self_mem_nhdsWithin] with x h h0
    exact ⟨h0.2, h⟩
  have hid : ∀ {x₀ : P.M × P.M} (g : P.M × P.M → P.M), Continuous g → g x₀ ∉ range seam →
      ∀ᶠ x : (P.M × P.M) × ℝ in 𝓝[univ ×ˢ Ioi 0] (x₀, 0),
        seamSquash V B p t x.2 (g x.1) = g x.1 := fun {x₀} g hg h => by
    obtain ⟨O, δ', hO, hxO, -, hδ', hid⟩ := exists_seamSquash_eq_self hC h
    filter_upwards [nhdsWithin_le_nhds (((hO.preimage hg).prod isOpen_Iio).mem_nhds
      (show (x₀, (0 : ℝ)) ∈ (g ⁻¹' O) ×ˢ Iio δ' from ⟨hxO, hδ'⟩)), self_mem_nhdsWithin]
      with x hx hx0
    exact hid _ hx.1 _ ⟨hx0.2, hx.2⟩
  refine ⟨fun s s' hne => ?_, fun s y hy => ?_, fun y s hy => ?_⟩
  · exact (hR.isHalfSquashedReading hC hne).1
  · refine (isHalfSquashedReading_of_isHalfReading hC ?_ (hR.fst s y hy)).1
    filter_upwards [hw _, hid Prod.snd continuous_snd hy] with x hx h
    exact Prod.ext (retraction_seamSquash hC hx x.1.1) h
  · refine (isHalfSquashedReading_of_isHalfReading hC ?_ (hR.snd y s hy)).1
    filter_upwards [hw _, hid Prod.fst continuous_fst hy] with x hx h
    exact Prod.ext h (retraction_seamSquash hC hx x.1.2)

end QuantisationTheory.BVBFV.ClusterLimit

end
