/-
Coordinates of a piece near a configuration of seam points and other points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.Centring
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceMaps
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Split
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The seam in centred charts of a piece

Configurations of `k` points of a seam and of other points of a piece are configurations of the
piece, read in charts centred at the images of given points of the seam.  In a centred chart of the
piece the seam is given by a change of horizontal coordinates with a local inverse.

## Main definitions

* `QuantisationTheory.BVBFV.seamSeparated`: the configurations of distinct points.
* `QuantisationTheory.BVBFV.seamEmbed`: the coordinates in the piece.
* `QuantisationTheory.BVBFV.seamFrame`: the velocities in the piece.

## Main results

* `QuantisationTheory.BVBFV.exists_seamCharts`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold PowerVector ConfigurationVector configurationPosition
  chartTangent configurationBoundaryPoint configurationBulkPoint powerTangent Centring bulkPoints
  boundaryPoints chartPoint frameMap centredMap horizontalProj horizontalLift)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k K m : ℕ} {P : PolarisedManifold n}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] {oS : Manifold.Orientation (𝓡 n) S} {σ : S → P.N} {ε : ℝ}

/-- The boundary points given by the seam and the other coordinates. -/
def seamPoints (σ : S → P.N) (e : Fin k → S) (e' : Fin m → P.N)
    (z : PowerVector n k × ConfigurationVector n K m) : Fin (k + m) → P.N :=
  Fin.append (fun r => σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)))
    (configurationBoundaryPoint e' z.2)

/-- The coordinates of distinct points, the bulk points off the boundary. -/
def seamSeparated (σ : S → P.N) (c : Fin K → P.M) (e : Fin k → S) (e' : Fin m → P.N) :
    Set (PowerVector n k × ConfigurationVector n K m) :=
  {z | (∀ r, z.1 r ∈ (extChartAt (𝓡 n) (e r)).target) ∧
    (∀ v, z.2.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
    (∀ b, z.2.2 b ∈ (extChartAt (𝓡 n) (e' b)).target) ∧
    Injective (configurationBulkPoint c z.2) ∧ Injective (seamPoints σ e e' z) ∧
    ∀ v, z.2.1 v 0 ≠ 0}

/-- The velocities of the points of the piece. -/
def seamFrame (σ : S → P.N) (c : Fin K → P.M) (e : Fin k → S) (e' : Fin m → P.N)
    (z : PowerVector n k × ConfigurationVector n K m) :
    PowerVector n k × ConfigurationVector n K m →L[ℝ] ConfigurationVector n K (k + m) :=
  seamJoin.comp (((powerDeriv σ fun r => (extChartAt (𝓡 n) (e r)).symm (z.1 r)).comp
    (powerTangent e z.1)).prodMap (chartTangent c e' z.2))

/-- The coordinates in the charts at `b` and `e'` of the points of the piece. -/
def seamEmbed (σ : S → P.N) (e : Fin k → S) (b : Fin k → P.N)
    (z : PowerVector n k × ConfigurationVector n K m) : ConfigurationVector n K (k + m) :=
  seamJoin (fun r => seamTransition σ (e r) (b r) (z.1 r), z.2)

/-- The differential of `seamEmbed`. -/
def seamEmbedDeriv (σ : S → P.N) (e : Fin k → S) (b : Fin k → P.N)
    (z : PowerVector n k × ConfigurationVector n K m) :
    PowerVector n k × ConfigurationVector n K m →L[ℝ] ConfigurationVector n K (k + m) :=
  seamJoin.comp ((ContinuousLinearMap.pi fun r =>
    (seamTransitionDeriv σ (e r) (b r) (z.1 r)).comp
      (ContinuousLinearMap.proj r)).prodMap (ContinuousLinearMap.id ℝ _))

/-- The coordinates of a seam point in the chart at another point of the seam. -/
def seamChange (a y : S) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  extChartAt (𝓡 n) y ((extChartAt (𝓡 n) a).symm w)

variable {c : Fin K → P.M} {e : Fin k → S} {e' : Fin m → P.N} {b : Fin k → P.N}
  {z : PowerVector n k × ConfigurationVector n K m}

omit [IsManifold (𝓡 n) ∞ S] in
/-- The points of embedded coordinates. -/
theorem boundaryPoints_seamEmbed
    (hb : ∀ r, σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) ∈ (extChartAt (𝓡 n) (b r)).source) :
    boundaryPoints P (Fin.append b e') (seamEmbed σ e b z) = seamPoints σ e e' z := by
  show configurationBoundaryPoint (Fin.append b e') (seamJoin _) = _
  rw [configurationBoundaryPoint_seamJoin]
  exact congrArg (Fin.append · _) (funext fun r => (extChartAt (𝓡 n) (b r)).left_inv (hb r))

/-- The differential of the embedding of coordinates. -/
theorem IsSeamMap.hasFDerivAt_seamEmbed (h : IsSeamMap oS P.boundaryOrientation σ ε)
    (hz : ∀ r, z.1 r ∈ (extChartAt (𝓡 n) (e r)).target)
    (hb : ∀ r, σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) ∈ (extChartAt (𝓡 n) (b r)).source) :
    HasFDerivAt (seamEmbed σ e b) (seamEmbedDeriv σ e b z) z := by
  have hT : HasFDerivAt
      (fun x : PowerVector n k × ConfigurationVector n K m => fun r =>
        seamTransition σ (e r) (b r) (x.1 r))
      (ContinuousLinearMap.pi fun r => (seamTransitionDeriv σ (e r) (b r) (z.1 r)).comp
        ((ContinuousLinearMap.proj r).comp
          (ContinuousLinearMap.fst ℝ (PowerVector n k) (ConfigurationVector n K m)))) z := by
    refine hasFDerivAt_pi.2 fun r => ?_
    let L : PowerVector n k × ConfigurationVector n K m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ _ _)
    exact HasFDerivAt.comp (g := seamTransition σ (e r) (b r)) (f := ⇑L) z
      (h.hasFDerivAt_seamTransition (hz r) (hb r)) L.hasFDerivAt
  exact (seamJoin (n := n) (k := k) (K := K) (m := m)).hasFDerivAt.comp z
    (hT.prodMk hasFDerivAt_snd)

/-- The frame of embedded coordinates. -/
theorem frameMap_seamEmbedDeriv
    (hb : ∀ r, σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) ∈ (extChartAt (𝓡 n) (b r)).source)
    (x : PowerVector n k × ConfigurationVector n K m) :
    frameMap P c (Fin.append b e') (seamEmbed σ e b z) (seamEmbedDeriv σ e b z x) =
      seamFrame σ c e e' z x := by
  show chartTangent c (Fin.append b e') (seamJoin (_, z.2)) (seamJoin (_, x.2)) = _
  rw [chartTangent_seamJoin]
  refine congrArg seamJoin (Prod.ext (funext fun r => ?_) rfl)
  show tangentCoordChange (𝓡 n) (b r) ((extChartAt (𝓡 n) (b r)).symm _)
      ((extChartAt (𝓡 n) (b r)).symm _) (seamTransitionDeriv σ (e r) (b r) (z.1 r) (x.1 r)) = _
  rw [show (extChartAt (𝓡 n) (b r)).symm (seamTransition σ (e r) (b r) (z.1 r)) =
    σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) from (extChartAt (𝓡 n) (b r)).left_inv (hb r),
    tangentCoordChange_seamTransitionDeriv (hb r)]
  rfl

omit [IsManifold (𝓡 n) ∞ S] in
/-- Embedded coordinates determine the coordinates. -/
theorem seamEmbed_injective (hσ : Injective σ) {z' : PowerVector n k × ConfigurationVector n K m}
    (hz : ∀ r, z.1 r ∈ (extChartAt (𝓡 n) (e r)).target)
    (hb : ∀ r, σ ((extChartAt (𝓡 n) (e r)).symm (z.1 r)) ∈ (extChartAt (𝓡 n) (b r)).source)
    (hz' : ∀ r, z'.1 r ∈ (extChartAt (𝓡 n) (e r)).target)
    (hb' : ∀ r, σ ((extChartAt (𝓡 n) (e r)).symm (z'.1 r)) ∈ (extChartAt (𝓡 n) (b r)).source)
    (heq : seamEmbed σ e b z = seamEmbed σ e b z') : z = z' := by
  have h := (seamJoinEquiv n k K m).injective
    (a₁ := (fun r => seamTransition σ (e r) (b r) (z.1 r), z.2))
    (a₂ := (fun r => seamTransition σ (e r) (b r) (z'.1 r), z'.2)) heq
  simp only [Prod.mk.injEq] at h
  refine Prod.ext (funext fun r => (extChartAt (𝓡 n) (e r)).symm.injOn (hz r) (hz' r) ?_) h.2
  exact hσ ((extChartAt (𝓡 n) (b r)).injOn (hb r) (hb' r) (congrFun h.1 r))

/-- **The seam in the centred charts of a piece**: for every point an open set of horizontal
coordinates and a change of them with bounded distortion and a local inverse, equal to the seam
at the points of the seam. -/
theorem exists_seamCharts (h : IsSeamMap oS P.boundaryOrientation σ ε) (y₀ : Fin k → S)
    {u₀ : ConfigurationVector n K (k + m)} {s : Set (ConfigurationVector n K (k + m))}
    (C : Centring P c (Fin.append b e') s) (hu₀ : u₀ ∈ s)
    (hs : s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 1))}] u₀)
    (hy : ∀ r, boundaryPoints P (Fin.append b e') u₀ (Fin.castAdd m r) = σ (y₀ r)) :
    ∃ (φ ψ : P.M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (B W : P.M → Set (EuclideanSpace ℝ (Fin n))) (Λ : P.M → ℝ),
      (∀ x, HasDistortionBound (φ x) (fderiv ℝ (φ x)) (B x) (Λ x) ∧
        (∀ a ∈ B x, DifferentiableAt ℝ (φ x) a) ∧ IsOpen (W x) ∧ ContDiffOn ℝ 1 (ψ x) (W x) ∧
        ∀ w ∈ W x, ψ x w ∈ B x ∧ φ x (ψ x w) = w) ∧
      (∀ p, horizontalProj n (configurationPosition p
          (centredMap P c (Fin.append b e') C.centre u₀)) ∈
        W (chartPoint P c (Fin.append b e') u₀ p)) ∧
      ∀ r, ∀ᶠ w in 𝓝 (extChartAt (𝓡 n) (y₀ r) (y₀ r)),
        ψ (P.incl (σ (y₀ r))) (horizontalProj n (extChartAt (𝓡∂ (n + 1))
          (C.centre (Sum.inr (Fin.castAdd m r)))
            (P.incl (σ ((extChartAt (𝓡 n) (y₀ r)).symm w))))) = w := by
  classical
  set f : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun r w =>
    horizontalProj n (extChartAt (𝓡∂ (n + 1)) (C.centre (Sum.inr (Fin.castAdd m r)))
      (P.incl (σ ((extChartAt (𝓡 n) (y₀ r)).symm w)))) with hf
  set h₀ : Fin k → EuclideanSpace ℝ (Fin n) := fun r => extChartAt (𝓡 n) (y₀ r) (y₀ r) with hh₀
  have hpt : ∀ r, (extChartAt (𝓡 n) (y₀ r)).symm (h₀ r) = y₀ r := fun r =>
    (extChartAt (𝓡 n) (y₀ r)).left_inv (mem_extChartAt_source _)
  have hchart : ∀ r, ∃ (B W : Set (EuclideanSpace ℝ (Fin n))) (Λ : ℝ)
      (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      B ∈ 𝓝 (h₀ r) ∧ HasDistortionBound (f r) (fderiv ℝ (f r)) B Λ ∧
        (∀ a ∈ B, DifferentiableAt ℝ (f r) a) ∧ IsOpen W ∧ f r (h₀ r) ∈ W ∧
        ContDiffOn ℝ 1 ψ W ∧ ∀ w ∈ W, ψ w ∈ B ∧ f r (ψ w) = w := by
    intro r
    set z := C.centre (Sum.inr (Fin.castAdd m r))
    set T := (extChartAt (𝓡 n) (y₀ r)).target ∩ (extChartAt (𝓡 n) (y₀ r)).symm ⁻¹'
      ((P.incl ∘ σ) ⁻¹' (extChartAt (𝓡∂ (n + 1)) z).source)
    have hTo : IsOpen T := (continuousOn_extChartAt_symm (y₀ r)).isOpen_inter_preimage
      (isOpen_extChartAt_target (y₀ r))
      ((isOpen_extChartAt_source z).preimage (P.smooth_incl.comp h.smooth).continuous)
    have hfT : ContDiffOn ℝ ∞ (f r) T := (horizontalProj n).contDiff.comp_contDiffOn
      ((contMDiff_iff.1 (P.smooth_incl.comp h.smooth)).2 (y₀ r) z)
    have h0T : h₀ r ∈ T := by
      refine ⟨(extChartAt (𝓡 n) (y₀ r)).map_source (mem_extChartAt_source _), ?_⟩
      show P.incl (σ ((extChartAt (𝓡 n) (y₀ r)).symm (h₀ r))) ∈
        (extChartAt (𝓡∂ (n + 1)) z).source
      rw [hpt, ← hy r]
      exact C.source_mem u₀ hu₀ (Sum.inr (Fin.castAdd m r))
    -- the differential at the point is injective
    set T' := seamTransition (n := n) σ (y₀ r) (b r)
    have hbr : u₀.2 (Fin.castAdd m r) ∈ (extChartAt (𝓡 n) (b r)).target := by
      simpa using C.boundary_mem u₀ hu₀ (Fin.castAdd m r)
    have hbs : σ ((extChartAt (𝓡 n) (y₀ r)).symm (h₀ r)) ∈ (extChartAt (𝓡 n) (b r)).source := by
      rw [hpt, ← hy r]
      simpa [boundaryPoints] using (extChartAt (𝓡 n) (b r)).map_target hbr
    have hT' : T' (h₀ r) = u₀.2 (Fin.castAdd m r) := by
      show extChartAt (𝓡 n) (b r) (σ _) = _
      rw [hpt, ← hy r, boundaryPoints, Fin.append_left]
      exact (extChartAt (𝓡 n) (b r)).right_inv hbr
    set up : EuclideanSpace ℝ (Fin n) → ConfigurationVector n K (k + m) := fun a =>
      (u₀.1, Function.update u₀.2 (Fin.castAdd m r) a)
    have hup : up (u₀.2 (Fin.castAdd m r)) = u₀ := by simp [up]
    have hupd : HasFDerivAt up ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ]
          (Fin K → EuclideanSpace ℝ (Fin (n + 1)))).prod
        (ContinuousLinearMap.pi (Pi.single (Fin.castAdd m r)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))))) (u₀.2 (Fin.castAdd m r)) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_update u₀.2 _)
    have hmem : s ∈ map up (𝓝 (u₀.2 (Fin.castAdd m r))) := by
      refine (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun a => ?_⟩) hs
      · nth_rewrite 2 [← hup]
        exact hupd.continuousAt
      · exact fun v => extChartAt_target_subset_range (c v) (C.bulk_mem u₀ hu₀ v)
    have hd : HasFDerivWithinAt (centredMap P c (Fin.append b e') C.centre) (C.deriv u₀) s
        (up (u₀.2 (Fin.castAdd m r))) := hup.symm ▸ C.hasFDerivWithinAt u₀ hu₀
    have hcomp := (hd.comp (u₀.2 (Fin.castAdd m r)) hupd.hasFDerivWithinAt
      (mapsTo_preimage up s)).hasFDerivAt hmem
    let L : ConfigurationVector n K (k + m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.proj (Fin.castAdd m r)).comp (ContinuousLinearMap.snd ℝ _ _)
    have hχ := (L.hasFDerivAt.comp _ hcomp)
    rw [← hT'] at hχ
    have hfd := hχ.comp (h₀ r) (h.hasFDerivAt_seamTransition
      ((extChartAt (𝓡 n) (y₀ r)).map_source (mem_extChartAt_source _)) hbs)
    have heq : f r =ᶠ[𝓝 (h₀ r)] (⇑L ∘ centredMap P c (Fin.append b e') C.centre ∘ up) ∘
        T' := by
      have hev : ∀ᶠ w in 𝓝 (h₀ r),
          σ ((extChartAt (𝓡 n) (y₀ r)).symm w) ∈ (extChartAt (𝓡 n) (b r)).source :=
        ((h.smooth.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' h0T.1)
          ).eventually_mem ((isOpen_extChartAt_source (b r)).mem_nhds hbs))
      filter_upwards [hev] with w hw
      simp only [Function.comp_apply, L, centredMap, up, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, boundaryPoints,
        Function.update_self, Fin.append_left, T', seamTransition]
      rw [(extChartAt (𝓡 n) (b r)).left_inv hw]
    have hinj : Injective (fderiv ℝ (f r) (h₀ r)) := by
      rw [(hfd.congr_of_eventuallyEq heq).fderiv]
      intro w w' hww'
      have key := congrArg (C.invDeriv (Fin.castAdd m r) (u₀.2 (Fin.castAdd m r))) hww'
      simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, C.invDeriv_deriv u₀ hu₀] at key
      exact (LinearMap.equivOfDetNeZero _ (h.det_seamTransitionDeriv_ne_zero
        ((extChartAt (𝓡 n) (y₀ r)).map_source (mem_extChartAt_source _)) hbs)).injective
          (by simpa [hh₀] using key)
    obtain ⟨B, W, Λ, ψ, hB, hBT, hdist, hW, hWm, hψ, hψW⟩ :=
      exists_horizontalChart hTo (hfT.of_le (WithTop.coe_le_coe.2 le_top : (2 : ℕ∞) ≤ (∞ : WithTop ℕ∞))) h0T hinj
    exact ⟨B, W, Λ, ψ, hB, hdist, fun a ha =>
      ((hfT a (hBT ha)).differentiableWithinAt (by simp)).differentiableAt
        (hTo.mem_nhds (hBT ha)), hW, hWm, hψ, hψW⟩
  choose B W Λ ψ hB hdist hdiff hW hWm hψ hψW using hchart
  set sel : P.M → Option (Fin k) := fun x =>
    if hx : ∃ r, P.incl (σ (y₀ r)) = x then some hx.choose else none with hsel
  have hselr : ∀ r, ∃ r', sel (P.incl (σ (y₀ r))) = some r' ∧ y₀ r' = y₀ r ∧ f r' = f r := by
    intro r
    have hx : ∃ r', P.incl (σ (y₀ r')) = P.incl (σ (y₀ r)) := ⟨r, rfl⟩
    have hy' : y₀ hx.choose = y₀ r := h.injective (P.isBoundary.2.1.injective hx.choose_spec)
    have hcen : C.centre (Sum.inr (Fin.castAdd m hx.choose)) =
        C.centre (Sum.inr (Fin.castAdd m r)) := by
      by_contra hne
      exact C.separated u₀ hu₀ _ _ hne (congrArg P.incl (by rw [hy, hy, hy']))
    exact ⟨hx.choose, dif_pos hx, hy', funext fun w => by simp only [hf, hy', hcen]⟩
  refine ⟨fun x => (sel x).elim id f, fun x => (sel x).elim id ψ, fun x => (sel x).elim univ B,
    fun x => (sel x).elim univ W, fun x => (sel x).elim 1 Λ, fun x => ?_, fun p => ?_, fun r => ?_⟩
  · rcases hx : sel x with _ | r
    · simp only [hx, Option.elim_none]
      exact ⟨hasDistortionBound_id, fun a _ => differentiableAt_id, isOpen_univ, contDiff_id.contDiffOn,
        fun w _ => ⟨mem_univ _, rfl⟩⟩
    · simp only [hx, Option.elim_some]
      exact ⟨hdist r, hdiff r, hW r, hψ r, hψW r⟩
  · simp only [hsel]
    split
    · rename_i hx
      set r := hx.choose
      have hxr : P.incl (σ (y₀ r)) = chartPoint P c (Fin.append b e') u₀ p := hx.choose_spec
      show _ ∈ W r
      convert hWm r using 1
      simp only [hf, hpt]
      rw [C.position u₀ hu₀ p, ← hxr]
      have hcen : C.centre p = C.centre (Sum.inr (Fin.castAdd m r)) := by
        by_contra hne
        exact C.separated u₀ hu₀ _ _ hne (hxr.symm.trans (congrArg P.incl (hy r).symm))
      rw [hcen]
    · exact mem_univ _
  · obtain ⟨r', hr', hy', hff⟩ := hselr r
    have hev : ∀ᶠ w in 𝓝 (h₀ r'), f r' w ∈ W r' ∧ w ∈ B r' :=
      ((hdiff r' _ (mem_of_mem_nhds (hB r'))).continuousAt.eventually_mem
        ((hW r').mem_nhds (hWm r'))).and (hB r')
    rw [show extChartAt (𝓡 n) (y₀ r) (y₀ r) = h₀ r' by simp only [hh₀, hy']]
    filter_upwards [hev] with w hw
    simp only [hr', Option.elim_some]
    show ψ r' (f r w) = w
    rw [← hff]
    obtain ⟨hmemB, hval⟩ := hψW r' _ hw.1
    have hle := (((hdist r').2 _ hmemB).2 w hw.2).1
    rw [hval, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle

end QuantisationTheory.BVBFV
