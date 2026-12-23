/-
Forms at the corner read in two charts of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerCharts

/-!
# The band read in charts

In charts of the seam at both feet a pull-back along a map of heights, an integral along a stage
and a differential cut off by a function of the heights are read by the readings of the forms.
Where both heights exceed the width the squashed form does not see the width.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.cornerModel`,
  `QuantisationTheory.BVBFV.SeamRegularisation.CornerCoordinates`: model and coordinates.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.formInChartB_eq_chartReading`
* `QuantisationTheory.BVBFV.SeamRegularisation.chartReading_stageIntegral`
* `QuantisationTheory.BVBFV.SeamRegularisation.chartReading_extDeriv_smul`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.chartReading_frozenWidth`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- The model of pairs of seam points, heights and width. -/
abbrev cornerModel (k : ℕ) :=
  ((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)

/-- Their coordinates. -/
abbrev CornerCoordinates (k : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] {s s' : S}
  {v : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} {h : ℝ × ℝ × ℝ}

/-- The inverse of two charts with the heights is smooth over the charts. -/
theorem contMDiffAt_pairChart (hv : v ∈ (extChartAt (𝓡 k) s).target ×ˢ
      (extChartAt (𝓡 k) s').target) (h : ℝ × ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, CornerCoordinates k) (cornerModel k) ∞
      (Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id) (v, h) := by
  have hsymm : ∀ {r : S} {x : EuclideanSpace ℝ (Fin k)}, x ∈ (extChartAt (𝓡 k) r).target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (extChartAt (𝓡 k) r).symm x :=
    fun {r x} hx => (contMDiffOn_extChartAt_symm r).contMDiffAt
      ((isOpen_extChartAt_target r).mem_nhds hx)
  exact ((((hsymm hv.1).comp (v, h) (f := fun z : (CornerCoordinates k) => z.1.1)
    contDiffAt_fst.fst.contMDiffAt).prodMk ((hsymm hv.2).comp (v, h)
    (f := fun z : (CornerCoordinates k) => z.1.2) contDiffAt_fst.snd.contMDiffAt)).prodMk
      contDiffAt_snd.contMDiffAt)

omit [IsManifold (𝓡 k) ∞ S] in
/-- The reading of a difference. -/
theorem chartReading_sub (Φ Φ' : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ) :
    chartReading s s' (Φ - Φ') = chartReading s s' Φ - chartReading s s' Φ' :=
  funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl

omit [IsManifold (𝓡 k) ∞ S] in
/-- The reading of a sum. -/
theorem chartReading_add (Φ Φ' : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ) :
    chartReading s s' (Φ + Φ') = chartReading s s' Φ + chartReading s s' Φ' :=
  funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl

/-- Over the charts the reading is the form read in the chart of the pair and the heights. -/
theorem formInChartB_eq_chartReading (h₀ : ℝ × ℝ × ℝ) (hv : v ∈ (extChartAt (𝓡 k) s).target ×ˢ
      (extChartAt (𝓡 k) s').target)
    (D : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.formInChartB (cornerModel k) ((s, s'), h₀) D (v, h) = chartReading s s' D (v, h) := by
  set θ := extChartAt (cornerModel k) ((s, s'), h₀)
  have hθ : θ = ((extChartAt (𝓡 k) s).prod (extChartAt (𝓡 k) s')).prod
      (PartialEquiv.refl (ℝ × ℝ × ℝ)) := by
    rw [show θ = extChartAt (cornerModel k) ((s, s'), h₀) from rfl, extChartAt_prod,
        extChartAt_prod,
      extChartAt_model_space_eq_id]
  have hsymm : ∀ x : (CornerCoordinates k), θ.symm x =
      Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id x := fun x => by
    rw [hθ]; rfl
  have ht : (v, h) ∈ θ.target := by
    rw [hθ]; exact ⟨hv, mem_univ h⟩
  refine ContinuousAlternatingMap.ext fun u => ?_
  refine (formInChart_apply _ _ _ _).trans ?_
  refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm
  show D (θ.symm (v, h)) _ = D _ _
  rw [hsymm]
  refine congrArg _ (funext fun i => ?_)
  have hsrc : θ.symm (v, h) ∈ (chartAt (ModelProd (ModelProd (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin k))) (ℝ × ℝ × ℝ)) ((s, s'), h₀)).source := by
    rw [← extChartAt_source (I := (cornerModel k))]
    exact θ.map_target ht
  have hder := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := (cornerModel k)) hsrc
  rw [θ.right_inv ht, ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    show (θ.symm : (CornerCoordinates k) → (S × S) × (ℝ × ℝ × ℝ)) = _ from funext hsymm] at hder
  rw [← hder]
  rfl

/-- **A pull-back along a map of heights**, read in the charts. -/
theorem chartReading_pullback_heights (hv : v ∈ (extChartAt (𝓡 k) s).target ×ˢ
      (extChartAt (𝓡 k) s').target) {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : DifferentiableAt ℝ g h)
    (D : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ)
    (u : Fin q → CornerCoordinates k) :
    chartReading s s' (Manifold.pullback (cornerModel k) (cornerModel k) (Prod.map id g) D) (v, h)
        u =
      chartReading s s' D (v, g h) fun i => ((u i).1, fderiv ℝ g h (u i).2) := by
  set pc : (CornerCoordinates k) → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id
  set G : (CornerCoordinates k) → (CornerCoordinates k) := Prod.map id g
  have hpc : ∀ h, MDifferentiableAt 𝓘(ℝ, CornerCoordinates k) (cornerModel k) pc (v, h) := fun h =>
    (contMDiffAt_pairChart hv h).mdifferentiableAt (by simp)
  have hgm : MDifferentiableAt (cornerModel k) (cornerModel k) (Prod.map id g : (S × S) × (ℝ × ℝ ×
      ℝ) → _)
      (pc (v, h)) :=
    mdifferentiableAt_fst.prodMk (MDifferentiableAt.comp (g := g) (pc (v, h))
      (show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g (pc (v, h)).2 from
        hg.mdifferentiableAt) mdifferentiableAt_snd)
  have hG : HasFDerivAt G ((ContinuousLinearMap.id ℝ _).prodMap (fderiv ℝ g h)) (v, h) :=
    (hasFDerivAt_id v).prodMap (v, h) hg.hasFDerivAt
  have e : chartReading s s' (Manifold.pullback (cornerModel k) (cornerModel k) (Prod.map id g) D)
      (v, h) =
      (show (CornerCoordinates k) [⋀^Fin q]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, CornerCoordinates k) 𝓘(ℝ, CornerCoordinates k) G (chartReading s s'
            D) (v, h)) :=
    (pullback_pullback_at (g := pc) (h := Prod.map id g) hgm (hpc h) D).trans
      (pullback_pullback_at (g := G) (h := pc) (hpc (g h))
        hG.differentiableAt.mdifferentiableAt D).symm
  rw [e]
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_eq_fderiv, hG.fderiv]
  rfl

/-- **An integral along a stage**, read in the charts. -/
theorem chartReading_stageIntegral (hv : v ∈ (extChartAt (𝓡 k) s).target ×ˢ
      (extChartAt (𝓡 k) s').target) {W : Set ((S × S) × (ℝ × ℝ × ℝ))}
    {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hΦ : IsSmoothFormOn (cornerModel k) W Φ) {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ᶠ y in 𝓝 h, ∀ τ, ContDiffAt ℝ ∞ f (y, τ))
    (hW : ∀ τ, (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s').symm v.2), f (h, τ)) ∈ W)
    (u : Fin q → CornerCoordinates k) :
    chartReading s s' (stageIntegral Φ f) (v, h) u =
      ∫ τ in (0 : ℝ)..1, chartReading s s' Φ (v, f (h, τ))
        (Fin.cons (0, fderiv ℝ f (h, τ) (0, 1))
          fun i => ((u i).1, fderiv ℝ f (h, τ) ((u i).2, 0))) := by
  set pc : (CornerCoordinates k) → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id
  have hpc : ∀ h, MDifferentiableAt 𝓘(ℝ, CornerCoordinates k) (cornerModel k) pc (v, h) := fun h =>
    (contMDiffAt_pairChart hv h).mdifferentiableAt (by simp)
  set σ := Manifold.pullback ((cornerModel k).prod 𝓘(ℝ)) (cornerModel k) (liftHeights f) Φ
  obtain ⟨O, hOf, hO, hhO⟩ := eventually_nhds_iff.1 hf
  have hlift : ∀ y : ((S × S) × (ℝ × ℝ × ℝ)) × ℝ, y.1.2 ∈ O →
      ContMDiffAt ((cornerModel k).prod 𝓘(ℝ)) (cornerModel k) ∞ (liftHeights f) y := fun y hy =>
    contMDiffAt_liftHeights (hOf _ hy y.2)
  have hσ : IsSmoothFormOn ((cornerModel k).prod 𝓘(ℝ)) ({pc (v, h)} ×ˢ (univ : Set ℝ)) σ := by
    rintro x ⟨hx1 : x.1 = pc (v, h), -⟩
    refine contDiffWithinAt_formInChart_pullback ?_ (hΦ _ ?_)
    · have hoO : IsOpen {y : ((S × S) × (ℝ × ℝ × ℝ)) × ℝ | y.1.2 ∈ O} :=
        hO.preimage (continuous_snd.comp continuous_fst)
      exact eventually_of_mem (hoO.mem_nhds (by show x.1.2 ∈ O; rw [hx1]; exact hhO)) hlift
    · show (x.1.1, f (x.1.2, x.2)) ∈ W
      rw [hx1]
      exact hW x.2
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  refine (timeIntegral_apply hσ (mem_singleton _) BoundarylessManifold.isInteriorPoint _).trans ?_
  refine intervalIntegral.integral_congr fun τ _ => ?_
  set T : (CornerCoordinates k) × ℝ → ((S × S) × (ℝ × ℝ × ℝ)) × ℝ := Prod.map pc id
  set F : (CornerCoordinates k) × ℝ → (CornerCoordinates k) := fun z => (z.1.1, f (z.1.2, z.2))
  have hfd : DifferentiableAt ℝ f (h, τ) := (hOf h hhO τ).differentiableAt (by simp)
  have hFd : HasFDerivAt F (((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ (CornerCoordinates k) ℝ)).prod ((fderiv ℝ f (h, τ)).comp
      (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ (CornerCoordinates k)
          ℝ)).prod
        (ContinuousLinearMap.snd ℝ (CornerCoordinates k) ℝ)))) ((v, h), τ) :=
    (hasFDerivAt_fst.comp _ hasFDerivAt_fst).prodMk
      (HasFDerivAt.comp (g := f) (f := fun z : (CornerCoordinates k) × ℝ => (z.1.2, z.2)) ((v, h),
          τ)
        hfd.hasFDerivAt ((hasFDerivAt_snd.comp _ hasFDerivAt_fst).prodMk hasFDerivAt_snd))
  have hTd : HasMFDerivAt 𝓘(ℝ, (CornerCoordinates k) × ℝ) ((cornerModel k).prod 𝓘(ℝ)) T ((v, h), τ)
      (((mfderiv 𝓘(ℝ, CornerCoordinates k) (cornerModel k) pc (v, h)).comp
          (ContinuousLinearMap.fst ℝ (CornerCoordinates k) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (CornerCoordinates k) ℝ)) :=
    (HasMFDerivAt.comp (g := pc) (f := Prod.fst) ((v, h), τ) (hpc h).hasMFDerivAt
      hasFDerivAt_fst.hasMFDerivAt).prodMk hasFDerivAt_snd.hasMFDerivAt
  have e : (show ((CornerCoordinates k) × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from
      Manifold.pullback 𝓘(ℝ, (CornerCoordinates k) × ℝ) ((cornerModel k).prod 𝓘(ℝ)) T σ ((v, h),
          τ)) =
      (show ((CornerCoordinates k) × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, (CornerCoordinates k) × ℝ) 𝓘(ℝ, CornerCoordinates k) F
            (chartReading s s' Φ) ((v, h), τ)) :=
    (pullback_pullback_at (g := T) (h := liftHeights f)
      ((hlift (T ((v, h), τ)) hhO).mdifferentiableAt (by simp)) hTd.mdifferentiableAt Φ).trans
    (pullback_pullback_at (g := F) (h := pc) (hpc _)
      hFd.differentiableAt.mdifferentiableAt Φ).symm
  set w : Fin (q + 1) → CornerCoordinates k × ℝ := Fin.cons (0, 1) fun i => (u i, 0) with hw
  have e' := DFunLike.congr_fun e w
  refine Eq.trans ?_ (e'.trans ?_)
  · refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm
    refine congrArg _ (funext (Fin.cases ?_ fun i => ?_))
    · simp only [hTd.mfderiv, hw, Fin.cons_zero]
      exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, CornerCoordinates k) (cornerModel k) pc (v, h))).symm
          rfl
    · simp only [hTd.mfderiv, hw, Fin.cons_succ]
      rfl
  · refine (Manifold.pullback_apply _ _ _ _).trans ?_
    rw [mfderiv_eq_fderiv, hFd.fderiv]
    refine congrArg _ (funext (Fin.cases ?_ fun i => ?_))
    · simp only [hw, Fin.cons_zero]
      rfl
    · simp only [hw, Fin.cons_succ]
      rfl

/-- **A differential cut off by a function of the heights**, read in the charts. -/
theorem chartReading_extDeriv_smul (hv : v ∈ (extChartAt (𝓡 k) s).target ×ˢ
      (extChartAt (𝓡 k) s').target) {W : Set ((S × S) × (ℝ × ℝ × ℝ))}
    {η : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel k) z [⋀^Fin q]→L[ℝ] ℝ}
    (hη : IsSmoothFormOn (cornerModel k) W η)
    (hW : (((extChartAt (𝓡 k) s).symm v.1, (extChartAt (𝓡 k) s').symm v.2), h) ∈ W)
    {c : ℝ × ℝ × ℝ → ℝ} (hc : DifferentiableAt ℝ c h) (u : Fin (q + 1) → CornerCoordinates k) :
    chartReading s s' (Manifold.extDeriv (cornerModel k) fun y => c y.2 • η y) (v, h) u =
      ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
          (fderiv ℝ c h (u i).2 * chartReading s s' η (v, h) (i.removeNth u)) +
        c h * chartReading s s' (Manifold.extDeriv (cornerModel k) η) (v, h) u := by
  set pc : (CornerCoordinates k) → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id
  have hpc : MDifferentiableAt 𝓘(ℝ, CornerCoordinates k) (cornerModel k) pc (v, h) :=
    (contMDiffAt_pairChart hv h).mdifferentiableAt (by simp)
  have hcm : MDifferentiableAt (cornerModel k) 𝓘(ℝ) (fun y : (S × S) × (ℝ × ℝ × ℝ) => c y.2) (pc
      (v, h)) :=
    MDifferentiableAt.comp (g := c) (pc (v, h))
      (show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) c (pc (v, h)).2 from hc.mdifferentiableAt)
      mdifferentiableAt_snd
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [hη.extDeriv_smul_fun_apply (show pc (v, h) ∈ W from hW) hcm]
  refine (ContinuousAlternatingMap.add_apply _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [wedgeOne_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
    rw [differential_apply hcm]
    refine congrArg₂ (fun a b : ℝ => a * b) ?_ ((Manifold.pullback_apply _ _ _ _).trans rfl).symm
    have hl := mfderiv_comp_apply (g := fun y : (S × S) × (ℝ × ℝ × ℝ) => c y.2) (f := pc) (v, h)
      hcm hpc (u i)
    refine hl.symm.trans ?_
    show mfderiv 𝓘(ℝ, CornerCoordinates k) 𝓘(ℝ) (fun z : (CornerCoordinates k) => c z.2) (v, h) (u
        i) = _
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt (fun z : (CornerCoordinates k) => c z.2)
        ((fderiv ℝ c h).comp (ContinuousLinearMap.snd ℝ _ _)) (v, h) :=
      hc.hasFDerivAt.comp (v, h) hasFDerivAt_snd
    rw [hd.fderiv]
    rfl
  · exact congrArg (c h * ·) (Manifold.pullback_apply _ _ _ _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S}
  {t : M → ℝ} {δ : ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- **Where both heights exceed the width** the squashed form is that at any other such width,
with the velocity of the width forgotten. -/
theorem IsSeamCollar.chartReading_frozenWidth (hC : IsSeamCollar (k := k) seam V B p t δ)
    (hv : v ∈ (extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target)
    (hh : h ∈ heightDomain δ) (ha : h.2.2 < |h.1|) (hb : h.2.2 < |h.2.1|) {w₀ : ℝ}
    (hw₀ : w₀ ∈ Ioo 0 (δ / 8)) (ha₀ : w₀ < |h.1|) (hb₀ : w₀ < |h.2.1|) (u : Fin q →
        CornerCoordinates k) :
    chartReading s s' (Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
        (collarPoint B) R)
        (v, h) u =
      chartReading s s'
        (Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R)
        (v, (h.1, h.2.1, w₀)) fun i => ((u i).1, ((u i).2.1, (u i).2.2.1, 0)) := by
  set pc : (CornerCoordinates k) → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id
  set ℓ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (y.1, y.2.1, w₀) with hℓ
  set D := Manifold.pullback (cornerModel k) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R
  have hℓd : HasFDerivAt ℓ ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0)) h :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp h hasFDerivAt_snd).prodMk
      (hasFDerivAt_const w₀ h))
  have hh₀ : ℓ h ∈ heightDomain δ := ⟨hh.1, hh.2.1, hw₀⟩
  have hℓm : MDifferentiableAt (cornerModel k) (cornerModel k) (Prod.map id ℓ : (S × S) × (ℝ × ℝ ×
      ℝ) → _)
      (pc (v, h)) :=
    mdifferentiableAt_fst.prodMk (MDifferentiableAt.comp (g := ℓ) (pc (v, h))
      (show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ℓ (pc (v, h)).2 from
        hℓd.differentiableAt.mdifferentiableAt) mdifferentiableAt_snd)
  have heq : (fun y => collarPoint B (Prod.map id ℓ y)) =ᶠ[𝓝 (pc (v, h))]
      (collarPoint B : (S × S) × (ℝ × ℝ × ℝ) → M × M) := by
    have hcont : Continuous fun y : (S × S) × (ℝ × ℝ × ℝ) => y.2.2.2 := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < (pc (v, h)).2.2.2
        from hh.2.2.1)),
      (isOpen_lt hcont (by fun_prop : Continuous fun y : (S × S) × (ℝ × ℝ × ℝ) =>
        |y.2.1|)).mem_nhds (show (pc (v, h)).2.2.2 < |(pc (v, h)).2.1| from ha),
      (isOpen_lt hcont (by fun_prop : Continuous fun y : (S × S) × (ℝ × ℝ × ℝ) =>
        |y.2.2.1|)).mem_nhds (show (pc (v, h)).2.2.2 < |(pc (v, h)).2.2.1| from hb),
      (isOpen_lt continuous_const (by fun_prop : Continuous fun y : (S × S) × (ℝ × ℝ × ℝ) =>
        |y.2.1|)).mem_nhds (show w₀ < |(pc (v, h)).2.1| from ha₀),
      (isOpen_lt continuous_const (by fun_prop : Continuous fun y : (S × S) × (ℝ × ℝ × ℝ) =>
        |y.2.2.1|)).mem_nhds (show w₀ < |(pc (v, h)).2.2.1| from hb₀)] with y h0 h1 h2 h3 h4
    simp only [collarPoint, hℓ, Prod.map, id_eq]
    rw [signedSquash_of_le_abs h0 (le_of_lt h1), signedSquash_of_le_abs h0 (le_of_lt h2),
      signedSquash_of_le_abs hw₀.1 (le_of_lt h3), signedSquash_of_le_abs hw₀.1 (le_of_lt h4)]
  have hD : D (pc (v, h)) = Manifold.pullback (cornerModel k) (cornerModel k) (Prod.map id ℓ) D
      (pc (v, h)) :=
    (Manifold.pullback_eq_of_eventuallyEq R heq).symm.trans
      (pullback_pullback_at (g := Prod.map id ℓ) (h := collarPoint B)
        ((hC.contMDiffAt_collarPoint (z := Prod.map id ℓ (pc (v, h))) hh₀).mdifferentiableAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp)) hℓm R).symm
  have e : chartReading s s' D (v, h) =
      chartReading s s' (Manifold.pullback (cornerModel k) (cornerModel k) (Prod.map id ℓ) D) (v,
          h) :=
    Manifold.pullback_apply_congr (I := 𝓘(ℝ, CornerCoordinates k)) (f := pc) hD
  rw [e, chartReading_pullback_heights hv hℓd.differentiableAt, hℓd.fderiv]
  rfl

end QuantisationTheory.BVBFV.SeamRegularisation

end
