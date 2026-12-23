/-
Flat parts of the regularised rest at a pair collapsed on the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.PairScaling
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CollarCentring
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandReadings

/-!
# The regularised rest at a collapsed pair

In coordinates straight for the collar, a form over feet, heights and width reads at a pair of one
place as its reading in the chart of the seam, at the horizontal parts, the heights and the width.
So where the form of the rest and the base form have one trace at the diagonal, the regularised
rest at a pair collapsed on the seam tends to that trace at the second point: it has a base part.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.pairReading_baseCoordinates`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.exists_hasFlatParts_collapsedRest`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Set BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.CrossPropagator (IsCollarCentring horizontal placePoint)
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N q : ℕ} {P : PolarisedManifold (n + 1)} {Sm : Type} [TopologicalSpace Sm]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Sm]
  {sm : Sm → P.M} {V : Set P.M} {B : Sm × ℝ → P.M} {pr : P.M → Sm} {δ : ℝ}
  {seam Wn : Set P.M} {t : P.M → ℝ} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector (n + 1) k m)} {K : SeamCentring P seam Wn t c e s}
  {a b : Fin k} {w : ConfigurationVector (n + 1) k m}

/-- Readings see a form at the two points and the width only. -/
theorem SeamCentring.pairReading_congr
    {σ σ' : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    {p p' : Fin k ⊕ Fin m} {h : ℝ}
    (heq : σ ((K.pointAt p w, K.pointAt p' w), h) = σ' ((K.pointAt p w, K.pointAt p' w), h)) :
    K.pairReading σ p p' h w = K.pairReading σ' p p' h w := by
  refine congrArg (fun L => ContinuousAlternatingMap.compContinuousLinearMap L _) ?_
  unfold Manifold.formInChartB
  rw [pairWidthChart_symm_apply, pairChart_symm_apply]
  exact congrArg (fun L => ContinuousAlternatingMap.compContinuousLinearMap L _) heq

variable [IsManifold (𝓡 (n + 1)) ∞ Sm]

/-- **A form over feet, heights and width read at a pair of one place**: it is its reading in the
chart of the seam at the horizontal parts, the heights and the width. -/
theorem SeamCentring.pairReading_baseCoordinates (hC : IsSeamCollar (k := n + 1) sm V B pr t δ)
    (hK : IsCollarCentring K pr) (hb : K.base (Sum.inl b) ∈ seam)
    (hab : K.base (Sum.inl a) = K.base (Sum.inl b))
    (D : (x : (Sm × Sm) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (h : ℝ)
    (hu : patchPosition (Sum.inl a) w ∈
      (K.patch (Sum.inl b)).target ∩ placePoint K (Sum.inl b) ⁻¹' V)
    (hv : patchPosition (Sum.inl b) w ∈
      (K.patch (Sum.inl b)).target ∩ placePoint K (Sum.inl b) ⁻¹' V) :
    K.pairReading (Manifold.pullback _ _ (baseCoordinates pr t) D) (Sum.inl a) (Sum.inl b) h w =
      (chartReading (pr (K.base (Sum.inl b))) (pr (K.base (Sum.inl b))) D
          (feetHeights n (patchPosition (Sum.inl a)) (patchPosition (Sum.inl b))
            (w, h))).compContinuousLinearMap
        (feetHeights n (patchPosition (Sum.inl a)) (patchPosition (Sum.inl b))) := by
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hab
  obtain ⟨hψt, -, hℓ⟩ := K.mapsTo_patch_symm hb
  set p : Fin k ⊕ Fin m := Sum.inl b
  set I := 𝓡∂ (n + 2)
  set Φ := K.patch p
  set θ := extChartAt I (K.centre p)
  set x := patchPosition (Sum.inl a) w
  set y := patchPosition p w
  set s₀ := pr (K.base p)
  set χ := extChartAt (𝓡 (n + 1)) s₀
  obtain ⟨htar, hsym, -, hrange⟩ := pairWidth_chart (K.centre p) (hψt hu.1) (hψt hv.1) h
  set J := (I.prod I).prod 𝓘(ℝ)
  have key : ∀ y ∈ Φ.target, pr (placePoint K p y) ∈ χ.source ∧
      χ (pr (placePoint K p y)) = horizontal y ∧ t (placePoint K p y) = coordsHeight n y :=
    fun y hy => by
      obtain ⟨h1, h2⟩ := hK.horizontal_patch p hb _ (Φ.map_target hy)
      rw [Φ.right_inv hy] at h2
      exact ⟨by rw [extChartAt_source]; exact h1, h2.symm, hℓ y hy⟩
  have hsrc : baseCoordinates pr t ((θ.symm (Φ.symm x), θ.symm (Φ.symm y)), h) ∈
      (extChartAt (cornerModel (n + 1)) ((s₀, s₀), ((0 : ℝ), (0 : ℝ), (0 : ℝ)))).source := by
    rw [extChartAt_prod, extChartAt_prod]
    exact ⟨⟨(key x hu.1).1, (key y hv.1).1⟩, by simp [chartAt_self_eq]⟩
  have hmd : MDifferentiableAt J (cornerModel (n + 1)) (baseCoordinates pr t)
      ((θ.symm (Φ.symm x), θ.symm (Φ.symm y)), h) :=
    (hC.contMDiffAt_baseCoordinates
      (z := ((placePoint K p x, placePoint K p y), h)) hu.2 hv.2).mdifferentiableAt (by simp)
  set G := extChartAt (cornerModel (n + 1)) ((s₀, s₀), ((0 : ℝ), (0 : ℝ), (0 : ℝ))) ∘
    baseCoordinates pr t ∘ (extChartAt J ((K.centre p, K.centre p), (0 : ℝ))).symm
  set ι : (Coord (n + 2) × Coord (n + 2)) × ℝ → (Coord (n + 2) × Coord (n + 2)) × ℝ := fun z =>
    ((Φ.symm z.1.1, Φ.symm z.1.2), z.2)
  set L := feetHeights n (ContinuousLinearMap.fst ℝ (Coord (n + 2)) (Coord (n + 2)))
    (ContinuousLinearMap.snd ℝ (Coord (n + 2)) (Coord (n + 2)))
  have hd : ∀ u ∈ Φ.target, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm u) u := fun u hu =>
    (((K.isPatch p).contDiffOn_symm.contDiffAt (Φ.open_target.mem_nhds hu)).differentiableAt
      (n := ∞) (by simp)).hasFDerivAt
  have hι : HasFDerivAt ι (((fderiv ℝ Φ.symm x).prodMap (fderiv ℝ Φ.symm y)).prodMap
      (ContinuousLinearMap.id ℝ ℝ)) ((x, y), h) :=
    ((((hd x hu.1).prodMap (p := (x, y)) (hd y hv.1))).comp
      (f := fun z : (Coord (n + 2) × Coord (n + 2)) × ℝ => z.1) ((x, y), h)
        hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hG : DifferentiableAt ℝ G (ι ((x, y), h)) := by
    refine mdifferentiableAt_iff_differentiableAt.1 ?_
    refine (mdifferentiableAt_extChartAt ?_).comp _ ((show MDifferentiableAt J _ _
      ((extChartAt J ((K.centre p, K.centre p), (0 : ℝ))).symm (ι ((x, y), h))) by
        rw [hsym]; exact hmd).comp _
      ((mdifferentiableWithinAt_extChartAt_symm htar).mdifferentiableAt hrange))
    rw [← extChartAt_source (I := cornerModel (n + 1)), Function.comp_apply, hsym]
    exact hsrc
  have hev : G ∘ ι =ᶠ[𝓝 ((x, y), h)] L := by
    filter_upwards [(continuous_fst.fst.continuousAt (x := ((x, y), h))).eventually_mem
        (Φ.open_target.mem_nhds hu.1),
      (continuous_fst.snd.continuousAt (x := ((x, y), h))).eventually_mem
        (Φ.open_target.mem_nhds hv.1)] with z z1 z2
    obtain ⟨-, hs, -, -⟩ := pairWidth_chart (K.centre p) (hψt z1) (hψt z2) z.2
    show extChartAt (cornerModel (n + 1)) ((s₀, s₀), ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
      (baseCoordinates pr t ((extChartAt J ((K.centre p, K.centre p), (0 : ℝ))).symm
        ((Φ.symm z.1.1, Φ.symm z.1.2), z.2))) = _
    rw [hs, extChartAt_prod, extChartAt_prod, extChartAt_model_space_eq_id]
    obtain ⟨-, e1, e2⟩ := key _ z1
    obtain ⟨-, e3, e4⟩ := key _ z2
    exact Prod.ext (Prod.ext e1 e3) (Prod.ext e2 (Prod.ext e4 rfl))
  have hcomp := ((hG.hasFDerivAt.comp _ hι).congr_of_eventuallyEq hev.symm).unique L.hasFDerivAt
  rw [SeamCentring.pairReading, hcentre, hpatch, formInChartB_pullback_apply_eq
    (I' := cornerModel (n + 1)) (y₀ := ((s₀, s₀), ((0 : ℝ), (0 : ℝ), (0 : ℝ)))) htar
    (by rw [hsym]; exact hsrc) (by rw [hsym]; exact hmd) D, fderivWithin_of_mem_nhds hrange]
  refine ContinuousAlternatingMap.ext fun u => ?_
  show Manifold.formInChartB (cornerModel (n + 1)) ((s₀, s₀), ((0 : ℝ), (0 : ℝ), (0 : ℝ))) D
    (G (ι ((x, y), h))) _ = _
  rw [show G (ι ((x, y), h)) = ((horizontal x, horizontal y),
      (coordsHeight n x, coordsHeight n y, h)) from hev.eq_of_nhds,
    formInChartB_eq_chartReading (0, 0, 0) ⟨(key x hu.1).2.1 ▸ χ.map_source (key x hu.1).1,
      (key y hv.1).2.1 ▸ χ.map_source (key y hv.1).1⟩ D]
  refine congrArg _ (funext fun i => ?_)
  exact DFunLike.congr_fun hcomp
    (((patchPosition (Sum.inl a)) (u i).1, patchPosition p (u i).1), (u i).2)

variable {z : ConfigurationVector (n + 1) k m} {es : P.M → Coord N} {ν : Coord N}
  {R : P.PairForm (q + 1)}
  {Ψ : (x : (Sm × Sm) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- **The regularised rest at a pair of one place is close to the trace** on tame velocities at
small scales. -/
theorem SeamCentring.exists_bound_collapsedRest (hC : IsSeamCollar (k := n + 1) sm V B pr t δ)
    (hK : IsCollarCentring K pr) (hb : K.base (Sum.inl b) ∈ seam)
    (hbase : K.base (Sum.inl a) = K.base (Sum.inl b))
    {τ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))}
    (hΦ : HasPairTrace O sideHeights τ (chartReading (pr (K.base (Sum.inl b)))
      (pr (K.base (Sum.inl b))) (Manifold.pullback _ _ (collarPoint B) R)))
    (hΨ : HasDiagonalTrace O univ τ (chartReading (pr (K.base (Sum.inl b)))
      (pr (K.base (Sum.inl b))) Ψ))
    {C ε : ℝ} (hC15 : 15 ≤ C) (hε : 0 < ε) :
    let fh := feetHeights n (patchPosition (m := m) (Sum.inl a)) (patchPosition (Sum.inl b))
    ∃ r₀ > (0 : ℝ), ∀ η ∈ Ioo 0 (δ / 8), ∀ w : ConfigurationVector (n + 1) k m,
      patchPosition (Sum.inl a) w ∈
          (K.patch (Sum.inl b)).target ∩ placePoint K (Sum.inl b) ⁻¹' V →
      patchPosition (Sum.inl b) w ∈
          (K.patch (Sum.inl b)).target ∩ placePoint K (Sum.inl b) ⁻¹' V →
      (fh (w, η)).1 ∈ O → ‖(fh (w, η)).1.1 - (fh (w, η)).1.2‖ + ‖(fh (w, η)).2‖ ≤ r₀ →
      ∀ u : Fin (q + 1) → ConfigurationVector (n + 1) k m × ℝ,
        IsPairTame C (fh (w, η)).1 (fh (w, η)).2 (fun i => fh (u i)) →
        (|coordsHeight n (patchPosition (Sum.inl a) w)| ≤ 15 * η →
          |coordsHeight n (patchPosition (Sum.inl b) w)| ≤ 15 * η →
            IsDiagonalTame C (fh (w, η)).1 (fh (w, η)).2 fun i => fh (u i)) →
        |K.pairReading (regularisedRest V B pr t R Ψ) (Sum.inl a) (Sum.inl b) η w u -
          τ (fh (w, η)).1.2 fun i => (fh (u i)).1.2| ≤ ε := by
  intro fh
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hbase
  obtain ⟨-, -, hℓ⟩ := K.mapsTo_patch_symm hb
  obtain ⟨rΦ, hrΦ, hbΦ⟩ := hΦ C ε hε
  obtain ⟨rΨ, hrΨ, hbΨ⟩ := hΨ C ε hε
  refine ⟨min rΦ rΨ, lt_min hrΦ hrΨ,
    fun η hη w hu hv hfeet hsmall u hpair hdiag => ?_⟩
  have hwidth : η ≤ min rΦ rΨ := (le_abs_self _).trans ((((norm_snd_le (fh (w, η)).2.2).trans
    (norm_snd_le (fh (w, η)).2)).trans (le_add_of_nonneg_left (norm_nonneg _))).trans hsmall)
  set x₀ : (P.M × P.M) × ℝ := ((K.pointAt (Sum.inl a) w, K.pointAt (Sum.inl b) w), η)
  have hpt : x₀.1.1 = placePoint K (Sum.inl b) (patchPosition (Sum.inl a) w) := by
    show K.pointAt (Sum.inl a) w = _
    rw [SeamCentring.pointAt, hcentre, hpatch]
    rfl
  have h1 : x₀.1.1 ∈ V := by rw [hpt]; exact hu.2
  have ht1 : t x₀.1.1 = coordsHeight n (patchPosition (Sum.inl a) w) := by
    rw [hpt]; exact hℓ _ hu.1
  have ht2 : t x₀.1.2 = coordsHeight n (patchPosition (Sum.inl b) w) := hℓ _ hv.1
  by_cases hwin : x₀ ∈ cornerWindow V t
  · rw [SeamCentring.pairReading_congr (σ' := Manifold.pullback _ _ (baseCoordinates pr t) Ψ)
        (if_pos hwin),
      SeamCentring.pairReading_baseCoordinates hC hK hb hbase Ψ _ hu hv]
    obtain ⟨-, -, hx1, hx2⟩ := hwin
    rw [ht1] at hx1
    rw [ht2] at hx2
    exact hbΨ _ hfeet
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hsmall.trans (min_le_right _ _)))
      _ ⟨hη.1, hwidth.trans (min_le_right _ _)⟩ _
      ⟨hx1.trans (mul_le_mul_of_nonneg_right hC15 hη.1.le),
        hx2.trans (mul_le_mul_of_nonneg_right hC15 hη.1.le), rfl⟩
      (mem_univ _) _ (hdiag hx1 hx2)
  · rw [SeamCentring.pairReading_congr (σ' := Manifold.pullback _ _ (baseCoordinates pr t)
          (Manifold.pullback _ _ (collarPoint B) R))
        ((regularisedRest_of_notMem hwin).trans (hC.pullback_squashWidth_eq R h1 hv.2 hη)),
      SeamCentring.pairReading_baseCoordinates hC hK hb hbase _ _ hu hv]
    refine hbΦ _ hfeet _ ?_ hη.1 (hsmall.trans (min_le_left _ _)) _ hpair
    have hηle : η ≤ 15 * η := le_mul_of_one_le_left hη.1.le (by norm_num)
    by_contra hside
    simp only [sideHeights, mem_ofPred_eq, not_or, not_lt] at hside
    exact hwin ⟨h1, hv.2, by rw [ht1]; exact hside.1.trans hηle,
      by rw [ht2]; exact hside.2.trans hηle⟩

/-- **The regularised rest has flat parts at a collapsed pair** where the form of the rest and
the base form have one trace at the diagonal: the trace at the second point. -/
theorem SeamCentring.exists_hasFlatParts_collapsedRest
    (hC : IsSeamCollar (k := n + 1) sm V B pr t δ)
    (hW : IsSeamHeight P seam Wn t) (hs : IsCompact s) (hseam : seam = range sm)
    (hK : IsCollarCentring K pr) (hz : z ∈ K.coords '' s)
    (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z)
    {τ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))}
    (hO : O ∈ 𝓝 (horizontal (z.1 b), horizontal (z.1 b)))
    (hτ : ContinuousOn τ {y | (y, y) ∈ O})
    (hΦ : HasPairTrace O sideHeights τ (chartReading (pr (K.base (Sum.inl b)))
      (pr (K.base (Sum.inl b))) (Manifold.pullback _ _ (collarPoint B) R)))
    (hΨ : HasDiagonalTrace O univ τ (chartReading (pr (K.base (Sum.inl b)))
      (pr (K.base (Sum.inl b))) Ψ))
    (ends : Fin k × Fin k) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
      (K.pairReading (regularisedRest V B pr t R Ψ) (Sum.inl a) (Sum.inl b)) := by
  obtain ⟨hne, -, hsb, hbase, hzab⟩ := mem_collapsedPairs.1 hab
  simp only at hne hbase hzab
  obtain ⟨hb, hzb⟩ := K.base_mem_of_mem_seamSet hW hz hsb
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hbase
  obtain ⟨hψt, hψW, hℓ⟩ := K.mapsTo_patch_symm hb
  set p : Fin k ⊕ Fin m := Sum.inl b
  set Φ := K.patch p
  set Rz := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
    (fun v => K.base (Sum.inl v)) z
  have hR : ∀ w, Rz (Rz w) = Rz w := stratumRel_stratumRel (coordsHeight_single n)
  set pu : ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) := patchPosition (Sum.inl a)
  set pv : ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) := patchPosition p
  have heq : ∀ w, pu (w - Rz w) = pv (w - Rz w) := SeamCentring.patchPosition_collapsed hab
  have hflat : ∀ w, coordsHeight n (pv (w - Rz w)) = 0 := SeamCentring.coordsHeight_collapsed hab
  -- both points stay in the collar, their horizontal parts near the diagonal of the trace
  set Ω := Φ.target ∩ placePoint K p ⁻¹' V
  have hΩ : IsOpen Ω := by
    refine ContinuousOn.isOpen_inter_preimage ?_ Φ.open_target hC.isOpen
    exact (continuousOn_extChartAt_symm _).comp Φ.continuousOn_symm
      fun u hu => interior_subset (hψt hu)
  have hzΩ : z.1 b ∈ Ω := by
    refine ⟨hzb, hC.range_subset (hseam ▸ ?_)⟩
    exact (hW.eq_zero_iff _ (hψW hzb)).1 ((hℓ _ hzb).trans (mem_seamSet.1 hsb))
  set U := {w : ConfigurationVector (n + 1) k m |
    (horizontal (pv w), horizontal (pv w)) ∈ interior O}
  have hU : IsOpen U := isOpen_interior.preimage (by fun_prop)
  set Ow := (pu ⁻¹' Ω ∩ pv ⁻¹' Ω) ∩
    ({w | (horizontal (pu w), horizontal (pv w)) ∈ interior O} ∩ U)
  have hOw : Ow ∈ 𝓝 z := by
    refine (((hΩ.preimage pu.continuous).inter (hΩ.preimage pv.continuous)).inter
      ((isOpen_interior.preimage (by fun_prop)).inter hU)).mem_nhds
        ⟨⟨show z.1 a ∈ Ω from hzab ▸ hzΩ, hzΩ⟩, ?_, mem_interior_iff_mem_nhds.2 hO⟩
    show (horizontal (z.1 a), horizontal (z.1 b)) ∈ interior O
    rw [hzab]
    exact mem_interior_iff_mem_nhds.2 hO
  obtain ⟨S, hS, hSc, C₀, ρ, hρ, -, hCsub, hmove⟩ := K.exists_compact_moves hW hs hz hOw
  set S₀ := S ∩ K.coords '' s
  have hSU : S₀ ⊆ U := fun x hx =>
    (hCsub (by simpa using hmove x hx 0 (map_zero Rz) (by simpa using hρ.le))).1.2.2
  -- the trace at the second point
  set a₀ : ConfigurationVector (n + 1) k m →
      ConfigurationVector (n + 1) k m [⋀^Fin (q + 1)]→L[ℝ] ℝ := fun w =>
    (τ (horizontal (pv w))).compContinuousLinearMap (horizontal.comp pv) with ha₀
  have ha : ContinuousOn a₀ U :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (horizontal.comp pv)).continuous
      |>.comp_continuousOn (hτ.comp (by fun_prop) fun w hw =>
        show (horizontal (pv w), horizontal (pv w)) ∈ O from interior_subset hw)
  set a₁ := S₀.indicator fun x => (1 : ℝ) • a₀ x
  have hm : ∀ v, Measurable fun x => a₁ x v := fun v => by
    classical
    have h : (fun x => a₁ x v) = S₀.piecewise (fun x => a₀ x v) 0 := funext fun x => by
      by_cases hx : x ∈ S₀ <;> simp [a₁, hx]
    rw [h]
    exact ((continuous_eval_const v).comp_continuousOn (ha.mono hSU)).measurable_piecewise
      continuousOn_const hSc.measurableSet
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn (ha.mono hSU)
  have hB : ∀ x ∈ S₀, ‖a₁ x‖ ≤ M := fun x hx => by
    simpa [a₁, hx] using hM x hx
  refine ⟨S, hS, hasFlatParts_of_base (isFlatFamily_baseFamily hR hm hB) (fun C => ?_)
    fun x _ hx => isBasePart_baseFamily hR a₁ hx⟩
  obtain ⟨r₁, hr₁, κ₁, hκ₁, hbase₁⟩ := isFlatLimit_continuous
    (H := (seamHeights : Fin k ⊕ Fin k → ConfigurationVector (n + 1) k m →L[ℝ] ℝ))
    (D := pointSeparations) hR hSc hU hSU ha (g := fun _ => 1) (B := 1)
    (fun _ _ => abs_one.le) one_pos (fun _ _ _ _ _ => rfl) C
  obtain ⟨C', hC', htame⟩ := exists_tame_feetHeights
    (H := (seamHeights : Fin k ⊕ Fin k → ConfigurationVector (n + 1) k m →L[ℝ] ℝ))
    (D := pointSeparations) (j := Sum.inl a) (j' := Sum.inl b)
    (a := ⟨(Sum.inl a, Sum.inl b), fun h => hne (Sum.inl_injective h)⟩)
    (pu := pu) (pv := pv) rfl rfl rfl heq hflat (q := q + 1) C
  set ρ₀ := min (min ρ 1) (δ / 16)
  set fh := feetHeights n pu pv
  obtain ⟨r₂, hr₂, κ₂, hκ₂, htrace⟩ := exists_tendsto_bound_of_forall
    (α := ConfigurationVector (n + 1) k m × ℝ × ℝ ×
      (Fin (q + 1) → ConfigurationVector (n + 1) k m × ℝ))
    (fun x => x.1 - Rz x.1 ∈ S₀ ∧ ‖Rz x.1‖ ≤ 1 ∧ x.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      (∀ i, IsSeamTame seamHeights pointSeparations C x.1 x.2.1 (x.2.2.2 i)) ∧
      x.2.2.1 ∈ Ioc 0 ρ₀)
    (fun x => x.2.2.1)
    (fun x => (K.pairReading (regularisedRest V B pr t R Ψ) (Sum.inl a) p (x.2.2.1 * x.2.1)
        (radiusScale Rz x.2.2.1 x.1)).compContinuousLinearMap (scaleVelocity Rz x.2.2.1) x.2.2.2 -
      a₀ (radiusScale Rz x.2.2.1 x.1) fun i => (scaleVelocity Rz x.2.2.1 (x.2.2.2 i)).1)
    fun ε hε => by
      obtain ⟨r₀, hr₀, hb₀⟩ := SeamCentring.exists_bound_collapsedRest
        hC hK hb hbase hΦ hΨ hC' hε
      refine ⟨r₀ / (3 * ‖fh‖ + 1), div_pos hr₀ (by positivity), ?_⟩
      rintro ⟨w, σ, r, u⟩ ⟨hw, hw1, hσ, hu, hr⟩ (hrε : r ≤ _)
      dsimp only at hw hw1 hσ hu hr ⊢
      obtain ⟨hr0, ⟨hrρ, hr1⟩, hrδ⟩ : 0 < r ∧ (r ≤ ρ ∧ r ≤ 1) ∧ r ≤ δ / 16 :=
        ⟨hr.1, le_min_iff.1 (hr.2.trans (min_le_left _ _)), hr.2.trans (min_le_right _ _)⟩
      have hη : r * σ ∈ Ioo 0 (δ / 8) :=
        ⟨mul_pos hr0 hσ.1, by linarith [mul_le_of_le_one_right hr0.le hσ.2, hC.pos]⟩
      have hmem : radiusScale Rz r w ∈ Ow := by
        refine (hCsub ?_).1
        rw [radiusScale_apply]
        refine hmove _ hw _ (by rw [map_smul, hR]) ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
        exact (mul_le_of_le_one_right hr0.le hw1).trans hrρ
      obtain ⟨⟨hu', hv'⟩, hfeet, -⟩ := hmem
      have hsmall := (norm_feetHeights_radiusScale_le heq hflat hw1 hσ hr0.le).trans
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr0.le).trans
          ((le_div_iff₀ (by positivity)).1 hrε))
      obtain ⟨hpair, hdiag⟩ := htame w σ hσ u hu r ⟨hr0, hr1⟩
      exact hb₀ (r * σ) hη _ hu' hv' (interior_subset hfeet) hsmall _ hpair hdiag
  refine ⟨min r₁ (min r₂ ρ₀), lt_min hr₁ (lt_min hr₂ (lt_min (lt_min hρ one_pos)
    (div_pos hC.pos (by norm_num)))), fun r => κ₂ r + κ₁ r, by simpa using hκ₂.add hκ₁,
    fun w hw hw1 σ hσ u hu r hr => ?_⟩
  refine (abs_sub_le _ (a₀ (radiusScale Rz r w) fun i => (scaleVelocity Rz r (u i)).1) _).trans
    (add_le_add ?_ ?_)
  · exact htrace r ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ (w, σ, r, u)
      ⟨hw, hw1, hσ, hu, hr.1, hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ le_rfl
  · have h := hbase₁ w hw hw1 σ hσ u hu r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    simp only [one_smul] at h
    simpa [a₁, one_smul, Function.comp_def] using h

end QuantisationTheory.BVBFV.ClusterLimit

end
