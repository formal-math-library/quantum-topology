/-
The seam family of the shifts of the squashing.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.MovedPairs
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ContinuousFamilies

/-!
# Seam families of the shifts

The shift of a form of pairs is that of the form on pairs and two heights not depending on the
heights.  At interior pairs such a shift is continuous up to width zero and near the others it
vanishes at all small widths, so the two shifts of a regularised propagator form a seam family.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_shift`
-/

open Set Filter Function Manifold BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Readings

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [T2Space M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}
  (h : IsSeamCollar (k := k) seam V B p t δ)

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- The shift of a form of pairs is that of its pull-back to pairs and heights. -/
theorem squashShift_eq_imageShift
    {T : (x : M × M) → TangentSpace (pairModel k) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hε : ε ∈ Ioo 0 (δ / 8)) :
    squashShift V B p t T ε = imageShift V B p t
      (pullback ((pairModel k).prod 𝓘(ℝ, ℝ × ℝ)) (pairModel k) Prod.fst T) ε :=
  funext fun x => timeIntegral_congr fun s _ =>
    (pullback_pullback_at mdifferentiableAt_fst
      ((h.contMDiff_imagePairPath hε (x, s)).mdifferentiableAt (by simp)) T).symm

variable {G : (x : (M × M) × (ℝ × ℝ)) →
    TangentSpace ((pairModel k).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {Ω : Set ((M × M) × (ℝ × ℝ))} (hΩ : IsOpen Ω)
  (hG : IsSmoothFormOn ((pairModel k).prod 𝓘(ℝ, ℝ × ℝ)) Ω G)
  (hpath : ∀ ε ∈ Ioc 0 (δ / 9), ∀ z, imagePairPath V B p t ε z ∈ Ω)

include h hΩ hG hpath in
/-- **In every chart of pairs a shift is continuous up to width zero**, if it vanishes at all
small widths near the pairs with a point on the boundary. -/
theorem continuousOn_imageShift
    (hzero : ∀ x : M × M,
      ¬((𝓡∂ (k + 1)).IsInteriorPoint x.1 ∧ (𝓡∂ (k + 1)).IsInteriorPoint x.2) →
        ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioo 0 (δ / 8), imageShift (k := k) (q := q) V B p t G ε y = 0)
    (σ σ' : M) :
    ContinuousOn (fun w : (PairCoordinates k) × ℝ =>
        formInChartB (pairModel k) (σ, σ') (positiveShift (imageShift V B p t G) w.2) w.1)
      (((extChartAt (𝓡∂ (k + 1)) σ).target ×ˢ (extChartAt (𝓡∂ (k + 1)) σ').target) ×ˢ
        Icc 0 (δ / 9)) := by
  rintro ⟨z, h₀⟩ ⟨hz, hh₀⟩
  replace hz : z ∈ (extChartAt (pairModel k) (σ, σ')).target := by rwa [extChartAt_prod]
  set φ := extChartAt (pairModel k) (σ, σ')
  by_cases hzi : (𝓡∂ (k + 1)).IsInteriorPoint (φ.symm z).1 ∧
      (𝓡∂ (k + 1)).IsInteriorPoint (φ.symm z).2
  · refine (continuousWithinAt_imageShift h hΩ hG hpath ?_ hzi hh₀).mono
      (prod_mono (subset_univ _) subset_rfl)
    have hint : (pairModel k).IsInteriorPoint (φ.symm z) := by
      show φ.symm z ∈ (pairModel k).interior (M × M)
      rw [ModelWithCorners.interior_prod]
      exact hzi
    rwa [(pairModel k).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ (σ, σ'))
      (by rw [← extChartAt_source (pairModel k)]; exact φ.map_target hz),
      show (chartAt _ (σ, σ')).extend (pairModel k) = φ from rfl, φ.right_inv hz] at hint
  · have hev : ∀ᶠ w in 𝓝[((extChartAt (𝓡∂ (k + 1)) σ).target ×ˢ
        (extChartAt (𝓡∂ (k + 1)) σ').target) ×ˢ Icc 0 (δ / 9)] (z, h₀),
        formInChartB (pairModel k) (σ, σ') (positiveShift (imageShift V B p t G) w.2) w.1 = 0 := by
      have hsub : MapsTo Prod.fst (((extChartAt (𝓡∂ (k + 1)) σ).target ×ˢ
          (extChartAt (𝓡∂ (k + 1)) σ').target) ×ˢ Icc 0 (δ / 9)) φ.target := fun w hw => by
        simpa only [φ, extChartAt_prod, PartialEquiv.prod_target] using hw.1
      filter_upwards [((continuousOn_extChartAt_symm (σ, σ') z hz).comp
          continuous_fst.continuousWithinAt hsub (x := (z, h₀))).preimage_mem_nhdsWithin
          (hzero _ hzi), self_mem_nhdsWithin] with w hw hwS
      have hval : positiveShift (imageShift V B p t G) w.2 (φ.symm w.1) = 0 := by
        unfold positiveShift
        split_ifs with hpos
        · exact hw w.2 ⟨hpos, by linarith [hwS.2.2, h.pos]⟩
        · rfl
      unfold formInChartB
      rw [hval]
      rfl
    exact (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq_of_mem hev
      ⟨by simpa only [φ, extChartAt_prod, PartialEquiv.prod_target] using hz, hh₀⟩

end Readings

variable {n k m N q : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s} {es : P.M → Coord N} {ν : Coord N}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] [CompactSpace S]
  {ι : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {pr : P.M → S} {τ : P.M → ℝ} {δ : ℝ}

/-- **A seam family of the difference of the two shifts** of a form of pairs and a form of pairs
and two heights, for all ends. -/
theorem SeamCentring.hasSeamFamily_shift (hW : IsSeamHeight P seam W t) (hs : IsCompact s)
    (hC : IsSeamCollar (k := n + 1) ι V B pr τ δ) {U : Set P.M} (hU : IsOpen U)
    (hUb : ∀ y, (𝓡∂ (n + 2)).IsBoundaryPoint y → y ∈ U) {T : P.PairForm (q + 1)}
    (hT : IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T)
    (hTV : ∀ a ∈ U, ∀ b ∈ V, T (a, b) = 0 ∧ T (b, a) = 0)
    {G : (x : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {Ω : Set ((P.M × P.M) × (ℝ × ℝ))} (hΩ : IsOpen Ω)
    (hG : IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) Ω G)
    (hpath : ∀ ε ∈ Ioc 0 (δ / 9), ∀ z, imagePairPath V B pr τ ε z ∈ Ω)
    (hG0 : ∀ z, z.1.1 ∈ U ∨ z.1.2 ∈ U → G z = 0)
    (p p' : Fin k ⊕ Fin m) (ends : Fin k × Fin k) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' q
      fun h => squashShift V B pr τ T h - imageShift V B pr τ G h) ends := by
  have hδ : 0 < δ / 9 := by linarith [hC.pos]
  have hT' : IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) univ
      (pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst T) :=
    (hT.isSmoothFormOn univ).pullback isOpen_univ
      (fun (w : (P.M × P.M) × (ℝ × ℝ)) _ => contMDiffAt_fst) fun w _ => mem_univ _
  have hTc := continuousOn_imageShift hC isOpen_univ hT' (fun _ _ _ => mem_univ _) fun x hx =>
    (hC.eventually_squashShift_eq_zero hU hUb hTV hx).mono fun y hy ε hε =>
      squashShift_eq_imageShift hC hε ▸ hy ε hε
  have hGc := continuousOn_imageShift hC hΩ hG hpath fun x hx =>
    (hC.eventually_imagePairPath_eq_zero hU hUb hG0 hx).mono fun y hy ε hε =>
      timeIntegral_eq_zero fun s _ => ContinuousAlternatingMap.ext fun v => by
        rw [pullback_apply, hy ε hε s]
        rfl
  refine SeamCentring.hasSeamFamily_pair_congr (SeamCentring.hasSeamFamily_continuousPairForms hW hs
    hδ (g := fun h => positiveShift (imageShift V B pr τ (pullback
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst T)) h -
      positiveShift (imageShift V B pr τ G) h)
    (fun x y => ((hTc x y).sub (hGc x y)).congr fun w _ => ?_) p p' ends) ?_
  · rfl
  · filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    simp only [positiveShift, if_pos hh.1]
    rw [← squashShift_eq_imageShift hC ⟨hh.1, by linarith [hh.2, hC.pos]⟩]

end QuantisationTheory.BVBFV.ClusterLimit

end
