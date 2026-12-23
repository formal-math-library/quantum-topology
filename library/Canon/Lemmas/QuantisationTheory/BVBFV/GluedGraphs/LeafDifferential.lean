/-
The differential of a representative of the first piece carried to the second.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GluingExact
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.KernelBases
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeListDeriv
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.LeafChart
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreDeriv

/-!
# A representative carried across the seam

The propagator of the second piece and a representative `χ` of the first, integrated over the seam
point, give a form on the second piece off the seam, smooth up to the boundary.  As `χ` is closed,
its differential is that of the propagator under the integral: the sum of the representatives of
the second piece of the next degree, weighted by the integrals over the seam of their duals
against `χ`.

## Main definitions

* `QuantisationTheory.BVBFV.seamProduct`: the integral over the seam of two representatives.
* `QuantisationTheory.BVBFV.leafFormA`: the representative carried across.

## Main results

* `QuantisationTheory.BVBFV.isSmoothFormOn_leafFormA`: smoothness.
* `QuantisationTheory.BVBFV.extDeriv_legSnd`: the differential of the propagator in coordinates.
* `QuantisationTheory.BVBFV.extDeriv_leafFormA`: the differential.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- The seam in the second piece is closed. -/
theorem isClosed_range_seamPointSnd : IsClosed (range (seamPointSnd G)) :=
  (isCompact_range (contMDiff_seamPointSnd G).continuous).isClosed

/-- The seam in the first piece is closed. -/
theorem isClosed_range_seamPointFst : IsClosed (range (seamPointFst G)) :=
  (isCompact_range (contMDiff_seamPointFst G).continuous).isClosed

/-- The integral over the seam of the `B`-representative `k` of the second piece times the
`A`-representative `r` of the first. -/
def seamProduct (k : c₂.gaugeData.Res) (r : c₁.gaugeData.Res) : ℝ :=
  seamFibre G.seamOrientation 0 (fun s =>
    [representativeAt (c₂.gaugeData.chiDual k) (seamPointSnd G s)
      ((seamTangentSnd G s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))),
    representativeAt (c₁.gaugeData.chi r) (seamPointFst G s)
      ((seamTangentFst G s).comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))])
    Fin.elim0

/-- The representative carried across the seam, as a form on the second piece. -/
def leafFormA (r : c₁.gaugeData.Res) : (x : P₂.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ :=
  fun x => seamFibre G.seamOrientation (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x)

/-- The two factors of the leaf in the coordinates of the point. -/
def leafReadingA (r : c₁.gaugeData.Res) (x₀ : P₂.M) (u : PointVector n) (s : G.S) :
    List (HomForm (PointVector n × SeamVector n)) :=
  let x := (extChartAt (𝓡∂ (n + 1)) x₀).symm u
  (crossLeafA G c₁ c₂ r x s).map
    (·.comp ((tangentCoordChange (𝓡∂ (n + 1)) x₀ x x).prodMap
      (ContinuousLinearMap.id ℝ (SeamVector n))))

/-- The representative on the seam in coordinates of the seam point, as a form in both. -/
def leafFactorA (r : c₁.gaugeData.Res) (c : G.S) : PointVector n × SeamVector n →
    (PointVector n × SeamVector n) [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ := fun p =>
  (Manifold.formInChartB (𝓡 n) c
    (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r)) p.2
    ).compContinuousLinearMap (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))

/-- The reading of the two factors is their product in coordinates. -/
theorem seamReading_leafReadingA (r : c₁.gaugeData.Res) (x₀ : P₂.M) (c : G.S) {u : PointVector n}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) {z : SeamVector n}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    seamReading (c₁.gaugeData.deg r) (leafReadingA G c₁ c₂ r x₀ u) c z =
      wedgeForm (c₁.gaugeData.deg r + n) [(⟨n, legSnd G c₂ x₀ c (u, z)⟩ :
          HomForm (PointVector n × SeamVector n)),
        ⟨c₁.gaugeData.deg r, leafFactorA G c₁ r c (u, z)⟩] := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, leafReadingA, ← wedgeValue_map_comp, List.map_map]
  refine congrArg (fun l => wedgeValue l v) ?_
  simp only [crossLeafA, List.map_cons, List.map_nil, Function.comp_apply, HomForm.comp,
    propagatorAt, representativeAt, leafFactorA, formInChartB_representative G]
  rw [legSnd_eq G c₂ ((extChartAt (𝓡∂ (n + 1)) x₀).map_target hu)
    ((extChartAt (𝓡 n) c).map_target hz)]
  rfl

/-- The representative on the seam is smooth in coordinates. -/
theorem contDiffOn_leafFactorA (r : c₁.gaugeData.Res) (c : G.S) :
    ContDiffOn ℝ ∞ (leafFactorA G c₁ r c) (univ ×ˢ (extChartAt (𝓡 n) c).target) := by
  have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₁.gaugeData.chi r) :=
    (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))).contDiff.comp_contDiffOn
      (((hχ.pullback (contMDiff_seamPointFst G)) c).comp contDiff_snd.contDiffOn
        fun p (hp : p ∈ univ ×ˢ (extChartAt (𝓡 n) c).target) => hp.2)

/-- The two factors are smooth in coordinates off the seam, points of the boundary included. -/
theorem contDiffOn_seamReading_leafReadingA (r : c₁.gaugeData.Res) (x₀ : P₂.M) (c : G.S)
    {s : Set (PointVector n)} (hs : s ⊆ (extChartAt (𝓡∂ (n + 1)) x₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) x₀).symm ⁻¹' (range (seamPointSnd G))ᶜ) :
    ContDiffOn ℝ ∞ (fun p : PointVector n × SeamVector n =>
        seamReading (c₁.gaugeData.deg r) (leafReadingA G c₁ c₂ r x₀ p.1) c p.2)
      (s ×ˢ (extChartAt (𝓡 n) c).target) := by
  let d : Bool → ℕ := fun b => bif b then n else c₁.gaugeData.deg r
  let a : ∀ b, PointVector n × SeamVector n →
      (PointVector n × SeamVector n) [⋀^Fin (d b)]→L[ℝ] ℝ := fun b p => match b with
    | true => legSnd G c₂ x₀ c p
    | false => leafFactorA G c₁ r c p
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ ∞ (a b) (s ×ˢ (extChartAt (𝓡 n) c).target) := by
    intro b _
    cases b
    · exact (contDiffOn_leafFactorA G c₁ r c).mono (prod_mono (subset_univ _) subset_rfl)
    · refine contDiffOn_formInChartB_pullback gf₂.isPropagator.1
        (contMDiff_id.prodMap (contMDiff_seamPointSnd G)) (x₀, c) ?_ fun z hz => ?_
      · rw [extChartAt_prod]
        exact prod_mono (fun u hu => (hs hu).1) subset_rfl
      · rw [extChartAt_prod]
        exact fun h => (hs hz.1).2 ⟨_, h.symm⟩
  exact (contDiffOn_wedgeForm d a (N := c₁.gaugeData.deg r + n) [true, false] ha).congr
    fun p hp => seamReading_leafReadingA G c₁ c₂ r x₀ c (hs hp.1).1 hp.2

/-- The leaf in coordinates is the integral of the two factors in coordinates. -/
theorem formInChartB_leafFormA (r : c₁.gaugeData.Res) (x₀ : P₂.M) {u : PointVector n}
    (hu : (extChartAt (𝓡∂ (n + 1)) x₀).symm u ∉ range (seamPointSnd G)) :
    Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (leafFormA G c₁ c₂ r) u =
      seamFibre G.seamOrientation (c₁.gaugeData.deg r) (leafReadingA G c₁ c₂ r x₀ u) :=
  (seamFibre_crossLeafA_comp G c₁ c₂ r hu _).symm

/-- **The representative carried across is smooth off the seam**, up to the boundary. -/
theorem isSmoothFormOn_leafFormA (r : c₁.gaugeData.Res) :
    Manifold.IsSmoothFormOn (𝓡∂ (n + 1)) (range (seamPointSnd G))ᶜ (leafFormA G c₁ c₂ r) := by
  intro x hx
  obtain ⟨O, hO, hxO, hOsub⟩ := exists_isOpen_coordinates (isClosed_range_seamPointSnd G) hx
  rw [range_pointModel] at hOsub ⊢
  have hmem : extChartAt (𝓡∂ (n + 1)) x x ∈
      {u : PointVector n | 0 ≤ EuclideanSpace.proj (0 : Fin (n + 1)) u} :=
    range_pointModel.subset (mem_range_self _)
  have h := contDiffOn_seamFibre_halfSpace (oS := G.seamOrientation)
    (q := c₁.gaugeData.deg r) (EuclideanSpace.proj (0 : Fin (n + 1)))
    (e := EuclideanSpace.single (0 : Fin (n + 1)) 1) (by simp) hO
    fun c => contDiffOn_seamReading_leafReadingA G c₁ c₂ r x c hOsub
  refine ((h.congr fun u hu => formInChartB_leafFormA G c₁ c₂ r x (hOsub hu).2) _
    ⟨hxO, hmem⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)) self_mem_nhdsWithin

/-- **The differential of the propagator at a seam point in coordinates**, at interior points. -/
theorem extDeriv_legSnd (x₀ : P₂.M) (c : G.S) {u : PointVector n} (hu : u ∈ interiorTarget x₀)
    {z : SeamVector n} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    extDeriv (legSnd G c₂ x₀ c) (u, z) = ∑ k : c₂.gaugeData.Res,
      ((-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k)) • wedgeForm (n + 1)
        [HomForm.comp ⟨_, Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (c₂.gaugeData.chi k) u⟩
            (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n)),
          HomForm.comp ⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1))
              (seamPointSnd G) (c₂.gaugeData.chiDual k)) z⟩
            (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))] := by
  set J := (𝓡∂ (n + 1)).prod (𝓡 n)
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set f : P₂.M × G.S → P₂.M × P₂.M := Prod.map id (seamPointSnd G)
  have hfd : ContMDiff J II ∞ f := contMDiff_id.prodMap (contMDiff_seamPointSnd G)
  have hV : IsOpen (f ⁻¹' {p | p.1 ≠ p.2}) :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.preimage hfd.continuous
  have hη : Manifold.IsSmoothFormOn II {p : P₂.M × P₂.M | p.1 ≠ p.2} c₂.gaugeData.eta :=
    fun p hp => gf₂.isPropagator.1.contDiffWithinAt p hp
  set θ := Manifold.pullback J II f c₂.gaugeData.eta
  have hθ : Manifold.IsSmoothFormOn J (f ⁻¹' {p | p.1 ≠ p.2}) θ :=
    hη.pullback hV (fun p _ => hfd p) fun _ h => h
  have ht : (u, z) ∈ (extChartAt J (x₀, c)).target := by
    rw [extChartAt_prod]
    exact ⟨hu.1, hz⟩
  have hsymm : (extChartAt J (x₀, c)).symm (u, z) =
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm u, (extChartAt (𝓡 n) c).symm z) := by
    rw [extChartAt_prod]; rfl
  have hp : (extChartAt J (x₀, c)).symm (u, z) ∈ f ⁻¹' {p | p.1 ≠ p.2} := by
    rw [hsymm]
    exact symm_ne_incl hu _
  have hrange : range J ∈ 𝓝 (u, z) := mem_of_superset
    ((isOpen_interiorTarget x₀).prod (isOpen_extChartAt_target c) |>.mem_nhds ⟨hu, hz⟩)
    fun w hw => by
      rw [ModelWithCorners.range_prod]
      exact ⟨extChartAt_target_subset_range x₀ hw.1.1, extChartAt_target_subset_range c hw.2⟩
  have h := Manifold.formInChart_extDeriv_of_differentiableWithinAt (η := θ) (x₀, c) ht
    ((hθ _ hp).differentiableWithinAt (by simp))
  rw [extDerivWithin, fderivWithin_of_mem_nhds hrange] at h
  refine h.symm.trans (ContinuousAlternatingMap.ext fun w => ?_)
  rw [Manifold.formInChart_apply, hη.extDeriv_pullback hV (fun p _ => hfd p) (fun _ h => h) hp]
  generalize (extChartAt J (x₀, c)).symm (u, z) = p at hsymm
  subst hsymm
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  have hx := (extChartAt (𝓡∂ (n + 1)) x₀).map_target hu.1
  have hs := (extChartAt (𝓡 n) c).map_target hz
  have hne : (extChartAt (𝓡∂ (n + 1)) x₀).symm u ≠
      seamPointSnd G ((extChartAt (𝓡 n) c).symm z) := symm_ne_incl hu _
  generalize hxu : (extChartAt (𝓡∂ (n + 1)) x₀).symm u = x at hx hne
  generalize hsz : (extChartAt (𝓡 n) c).symm z = s at hs hne
  refine (c₂.extDeriv_propagator (x, seamPointSnd G s) hne _).trans ?_
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeForm_apply]
  refine congrArg (_ * ·) ?_
  have hv : ∀ v : PointVector n × SeamVector n,
      mfderiv J II f (x, s) (tangentCoordChange J (x₀, c) (x, s) (x, s) v) =
        ((tangentCoordChange (𝓡∂ (n + 1)) x₀ x x).prodMap
          ((seamTangentSnd G s).comp (tangentCoordChange (𝓡 n) c s s))) v := fun v => by
    rw [tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡 n) (p := (x₀, c)) (q := (x, s))
      (z := (x, s)) ⟨hx, mem_extChartAt_source x⟩ ⟨hs, mem_extChartAt_source s⟩]
    rw [mfderiv_prodMap (p := (x, s)) mdifferentiableAt_id
      ((contMDiff_seamPointSnd G).mdifferentiableAt (by simp)), mfderiv_id]
    rfl
  refine (congrArg (crossValue (c₂.gaugeData.chi k x)
    (c₂.gaugeData.chiDual k (seamPointSnd G s))) (funext fun i => hv (w i))).trans ?_
  refine (crossValue_comp _ _
    ((tangentCoordChange (𝓡∂ (n + 1)) x₀ x x).comp
      (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n)))
    (((seamTangentSnd G s).comp (tangentCoordChange (𝓡 n) c s s)).comp
      (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))) w).trans ?_
  subst hxu
  subst hsz
  rw [formInChartB_representative G]
  rfl

/-- The representatives on the seam are closed in coordinates. -/
theorem extDeriv_leafFactorA (r : c₁.gaugeData.Res) (c : G.S) (u : PointVector n)
    {z : SeamVector n} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    extDeriv (leafFactorA G c₁ r c) (u, z) = 0 := by
  have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₁.gaugeData.chi r) :=
    (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1
  set θ := Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r)
  have hθ : Manifold.IsSmoothForm (𝓡 n) θ := hχ.pullback (contMDiff_seamPointFst G)
  have h0 : Manifold.extDeriv (𝓡 n) θ = 0 := by
    rw [Manifold.extDeriv_pullback hχ (contMDiff_seamPointFst G),
      show Manifold.extDeriv (𝓡∂ (n + 1)) (c₁.gaugeData.chi r) = 0 from
        P₁.extDeriv_eq_zero (gf₁.repA _ (c₁.basisA r.1 r.2)), Manifold.pullback_zero]
  have hd : extDeriv (Manifold.formInChartB (𝓡 n) c θ) z = 0 := by
    have h := Manifold.formInChart_extDeriv hθ c hz
    rw [(𝓡 n).range_eq_univ, extDerivWithin_univ, h0, Manifold.formInChart_zero] at h
    exact h.symm
  have hfun : leafFactorA G c₁ r c = fun p => (Manifold.formInChartB (𝓡 n) c θ
      p.2).compContinuousLinearMap (fderiv ℝ Prod.snd p) := funext fun p => by
    rw [fderiv_snd]; rfl
  rw [hfun, _root_.extDeriv_pullback (r := ∞)
    (((hθ c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hz)).differentiableAt (by simp))
    contDiffAt_snd (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out), hd]
  exact ContinuousAlternatingMap.ext fun _ => rfl

/-- The integral over the seam of two representatives, in charts. -/
theorem seamProduct_eq_sum (k : c₂.gaugeData.Res) (r : c₁.gaugeData.Res) :
    seamProduct G c₁ c₂ k r = ∑ c ∈ seamCharts (n := n) (S := G.S),
      ∫ z, (extChartAt (𝓡 n) c).target.indicator (fun z =>
        seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) * wedgeValue
          [(⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1))
              (seamPointSnd G) (c₂.gaugeData.chiDual k)) z⟩ : HomForm (SeamVector n)),
            ⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1))
              (seamPointFst G) (c₁.gaugeData.chi r)) z⟩]
          fun a => EuclideanSpace.single a (1 : ℝ)) z := by
  rw [seamProduct, seamFibre_eq_sum, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine ((ContinuousAlternatingMap.apply ℝ (PointVector n) ℝ
    (Fin.elim0 : Fin 0 → PointVector n)).integral_comp_comm (integrable_seamDensity
      (continuousOn_seamReading_representatives G 0 (gf₂.repB _ (c₂.basisB k.1 k.2)).1.2.1
        (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1 c))).symm.trans
    (integral_congr_ae (Eventually.of_forall fun z => ?_))
  show seamDensity _ 0 _ c z Fin.elim0 = _
  by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
  swap
  · simp only [seamDensity, indicator_of_notMem hz]
    rfl
  simp only [seamDensity, indicator_of_mem hz, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine congrArg (HMul.hMul (seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z))) ?_
  rw [secondSlot_apply, seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    wedgeForm_apply, ← wedgeValue_map_comp, formInChartB_representative G,
    formInChartB_representative G]
  refine Eq.trans (b := wedgeValue
      (([⟨_, (show PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg k)]→L[ℝ] ℝ from
            c₂.gaugeData.chiDual k (seamPointSnd G ((extChartAt (𝓡 n) c).symm z))
          ).compContinuousLinearMap ((seamTangentSnd G ((extChartAt (𝓡 n) c).symm z)).comp
            (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
              ((extChartAt (𝓡 n) c).symm z)))⟩,
        ⟨_, (show PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ from
            c₁.gaugeData.chi r (seamPointFst G ((extChartAt (𝓡 n) c).symm z))
          ).compContinuousLinearMap ((seamTangentFst G ((extChartAt (𝓡 n) c).symm z)).comp
            (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
              ((extChartAt (𝓡 n) c).symm z)))⟩] : List (HomForm (SeamVector n))).map
        (·.comp (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))))
      (pairFrame (Fin.elim0 : Fin 0 → PointVector n) fun a => EuclideanSpace.single a (1 : ℝ)))
    rfl ((wedgeValue_map_comp _ _ _).trans ?_)
  rw [wedgeValue_congr_cast _ (Nat.zero_add n).symm]
  refine congrArg (wedgeValue _) (funext fun i => ?_)
  show (pairFrame (Fin.elim0 : Fin 0 → PointVector n) _ (Fin.cast _ i)).2 = _
  rw [show Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i from Fin.ext (by simp)]
  exact congrArg Prod.snd (Fin.append_right _ _ i)

/-- Vectors of the point followed by the coordinate vectors of the seam point. -/
theorem sumElim_appendSlots {q : ℕ} (v : Fin (q + 1) → PointVector n)
    (h : q + 1 + n = q + n + 1) :
    Sum.elim (ContinuousLinearMap.inl ℝ (PointVector n) (SeamVector n) ∘ v)
        (fun a => (0, EuclideanSpace.single a 1)) ∘ (ContinuousAlternatingMap.appendSlots h).symm =
      pairFrame v (fun a => EuclideanSpace.single a 1) ∘ Fin.cast h.symm := by
  funext i
  obtain ⟨j, rfl⟩ := (ContinuousAlternatingMap.appendSlots h).surjective i
  rcases j with j | j <;>
    simp [ContinuousAlternatingMap.appendSlots, pairFrame, Fin.cast_cast]

/-- The differential at interior points. -/
theorem extDeriv_leafFormA_of_isInteriorPoint (r : c₁.gaugeData.Res) {x : P₂.M}
    (hi : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (leafFormA G c₁ c₂ r) x =
      ∑ k : c₂.gaugeData.Res, if h : c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1 then
        ((-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k) * seamProduct G c₁ c₂ k r) •
          castForm h (c₂.gaugeData.chi k) x else 0 := by
  set q := c₁.gaugeData.deg r
  set U := interiorTarget x
  set ζ := extChartAt (𝓡∂ (n + 1)) x x with hζdef
  have hζ : ζ ∈ U := mem_interiorTarget (mem_extChartAt_source x) hi
  have hU : IsOpen U := isOpen_interiorTarget x
  have hUs : U ⊆ (extChartAt (𝓡∂ (n + 1)) x).target ∩
      (extChartAt (𝓡∂ (n + 1)) x).symm ⁻¹' (range (seamPointSnd G))ᶜ := fun u hu =>
    ⟨hu.1, fun ⟨s, hs⟩ => symm_ne_incl hu _ hs.symm⟩
  refine ContinuousAlternatingMap.ext fun (v : Fin (q + 1) → PointVector n) => ?_
  have h1 : Manifold.extDeriv (𝓡∂ (n + 1)) (leafFormA G c₁ c₂ r) x v =
      extDeriv (fun u => seamFibre G.seamOrientation q (leafReadingA G c₁ c₂ r x u)) ζ v := by
    show extDerivWithin (Manifold.formInChartB (𝓡∂ (n + 1)) x (leafFormA G c₁ c₂ r))
      (range (𝓡∂ (n + 1))) ζ v = _
    rw [extDerivWithin, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hζ.2)]
    exact congrArg (fun a : PointVector n [⋀^Fin (q + 1)]→L[ℝ] ℝ => a v)
      (Filter.EventuallyEq.extDeriv_eq (eventually_of_mem (hU.mem_nhds hζ) fun u hu =>
        formInChartB_leafFormA G c₁ c₂ r x (hUs hu).2))
  rw [h1, extDeriv_seamFibre hU
    (fun c => contDiffOn_seamReading_leafReadingA G c₁ c₂ r x c hUs) hζ v]
  -- the value at the point and the integrand over the seam of each representative
  set A : c₂.gaugeData.Res → ℝ := fun k =>
    (-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k) *
      if h : c₂.gaugeData.deg k = q + 1 then castForm h (c₂.gaugeData.chi k) x v else 0 with hA
  set B : c₂.gaugeData.Res → G.S → SeamVector n → ℝ := fun k c z => wedgeValue
    [(⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
      (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual k)) z⟩ :
        HomForm (SeamVector n)),
    ⟨_, Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
      (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r)) z⟩]
    fun a => EuclideanSpace.single a (1 : ℝ) with hB
  have hpt : ∀ c : G.S, ∀ z ∈ (extChartAt (𝓡 n) c).target,
      extDeriv (fun p : PointVector n × SeamVector n =>
          seamReading q (leafReadingA G c₁ c₂ r x p.1) c p.2) (ζ, z)
          (Sum.elim (ContinuousLinearMap.inl ℝ (PointVector n) (SeamVector n) ∘ v)
            (fun a => (0, EuclideanSpace.single a 1)) ∘ (ContinuousAlternatingMap.appendSlots
              (show q + 1 + n = q + n + 1 by omega)).symm) =
        ∑ k : c₂.gaugeData.Res, A k * B k c z := by
    intro c z hz
    let L : List (FormField (PointVector n × SeamVector n)) :=
      [⟨n, legSnd G c₂ x c⟩, ⟨q, leafFactorA G c₁ r c⟩]
    have hn' := (hU.prod (isOpen_extChartAt_target (I := 𝓡 n) c)).mem_nhds
      (show (ζ, z) ∈ U ×ˢ (extChartAt (𝓡 n) c).target from ⟨hζ, hz⟩)
    rw [Filter.EventuallyEq.extDeriv_eq (ω₂ := fun p => wedgeForm (q + n)
      (L.map fun a => a.at' p)) (eventually_of_mem hn' fun p hp =>
        seamReading_leafReadingA G c₁ c₂ r x c hp.1.1 hp.2),
      ← extDerivWithin_univ]
    refine (congrArg _ (sumElim_appendSlots v (by omega))).trans ?_
    rw [extDerivWithin_wedgeForm L uniqueDiffWithinAt_univ (fun a ha => ?_)
      (show totalDegree L = q + n by simp [L, totalDegree, add_comm])]
    swap
    · refine DifferentiableAt.differentiableWithinAt ?_
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ((contDiffOn_legSnd G c₂ x c).contDiffAt hn').differentiableAt (by simp)
      · exact ((contDiffOn_leafFactorA G c₁ r c).contDiffAt
          (mem_of_superset hn' (prod_mono (subset_univ _) subset_rfl))).differentiableAt (by simp)
    refine (Fin.sum_univ_two _).trans ?_
    simp only [L, List.set_cons_zero, List.set_cons_succ, List.map_cons, List.map_nil,
      FormField.derivWithin, FormField.at', extDerivWithin_univ, extDeriv_legSnd G c₂ x c hζ hz,
      extDeriv_leafFactorA G c₁ r c ζ hz, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Fin.val_zero, Fin.val_one, List.take_zero, pow_zero, one_mul,
      totalDegree, List.sum_nil]
    rw [wedgeValue_eq_zero_of_mem (l := [⟨n, legSnd G c₂ x c (ζ, z)⟩, ⟨q + 1, 0⟩])
      (q := q + 1) (by simp), mul_zero, add_zero,
      wedgeValue_cons_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← wedgeValue_congr_cast]
    refine (congrArg (_ * ·) ((wedgeValue_merge [] [_] _ _ (by
      show c₂.gaugeData.deg k + (n + 1 - c₂.gaugeData.deg k) = n + 1
      have : (k.1 : ℕ) < n + 2 := k.1.2
      change (k.1 : ℕ) + (n + 1 - (k.1 : ℕ)) = n + 1
      omega) _).symm.trans (wedgeValue_fst_pair (fun hk => ?_) _ _ _ v _))).trans ?_
    · have hk' : (k.1 : ℕ) = q + 1 := hk
      have : (k.1 : ℕ) < n + 2 := k.1.2
      change n + 1 - (k.1 : ℕ) + q = n
      omega
    simp only [hA, hB]
    rw [mul_assoc]
    refine congrArg (_ * ·) ?_
    by_cases hk : c₂.gaugeData.deg k = q + 1
    · rw [dif_pos hk, dif_pos hk]
      exact congrArg (· * _)
        ((Manifold.formInChart_self x _ _).trans (castForm_apply hk _ x v).symm)
    · rw [dif_neg hk, dif_neg hk, zero_mul]
  have hint : ∀ k c, Integrable fun z => (extChartAt (𝓡 n) c).target.indicator
      (fun z => seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) * B k c z)
        z := by
    intro k c
    refine integrable_indicator_seamPointWeight_mul c ?_
    let d : Bool → ℕ := fun b => bif b then n + 1 - c₂.gaugeData.deg k else q
    let a : ∀ b, SeamVector n → SeamVector n [⋀^Fin (d b)]→L[ℝ] ℝ := fun b z =>
      match b with
      | true => Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
          (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual k)) z
      | false => Manifold.formInChartB (𝓡 n) c (Manifold.pullback (𝓡 n)
          (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r)) z
    have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) (extChartAt (𝓡 n) c).target := by
      intro b _
      cases b
      · exact contDiffOn_zero.2 (((gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1.pullback
          (contMDiff_seamPointFst G)) c).continuousOn
      · exact contDiffOn_zero.2 (((gf₂.repB _ (c₂.basisB k.1 k.2)).1.2.1.pullback
          (contMDiff_seamPointSnd G)) c).continuousOn
    exact ((continuous_eval_const fun a => EuclideanSpace.single a (1 : ℝ)).comp_continuousOn
      (contDiffOn_wedgeForm d a (N := n) [true, false] ha).continuousOn).congr fun z _ =>
        (wedgeForm_apply [_, _] _).symm
  refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply _ _).symm
  calc _ = ∑ c ∈ seamCharts (n := n), ∫ z, ∑ k, A k *
        (extChartAt (𝓡 n) c).target.indicator (fun z =>
          seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) * B k c z) z := by
        refine Finset.sum_congr rfl fun c _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
        · simp only [indicator_of_mem hz]
          refine (congrArg (_ * ·) (hpt c z hz)).trans ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
        · simp only [indicator_of_notMem hz, mul_zero, Finset.sum_const_zero]
    _ = ∑ k, A k * seamProduct G c₁ c₂ k r := by
        rw [Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun k _ => (hint k c).const_mul _,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [seamProduct_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hA]
        by_cases hk : c₂.gaugeData.deg k = q + 1
        · rw [dif_pos hk, dif_pos hk]
          exact mul_right_comm _ _ _
        · rw [dif_neg hk, dif_neg hk, mul_zero, zero_mul]
          rfl

/-- **The differential of the representative carried across the seam.** -/
theorem extDeriv_leafFormA (r : c₁.gaugeData.Res) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd G)) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (leafFormA G c₁ c₂ r) x =
      ∑ k : c₂.gaugeData.Res, if h : c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1 then
        ((-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k) * seamProduct G c₁ c₂ k r) •
          castForm h (c₂.gaugeData.chi k) x else 0 := by
  set g := fun k : c₂.gaugeData.Res => if h : c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1 then
    ((-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k) * seamProduct G c₁ c₂ k r) •
      castForm h (c₂.gaugeData.chi k) else 0
  have hU : IsOpen (range (seamPointSnd G))ᶜ := (isClosed_range_seamPointSnd G).isOpen_compl
  have hg : ∀ y, (∑ k, g k) y = ∑ k : c₂.gaugeData.Res,
      if h : c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1 then
        ((-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k) * seamProduct G c₁ c₂ k r) •
          castForm h (c₂.gaugeData.chi k) y else 0 := fun y => by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1
    · simp only [g, dif_pos h, Pi.smul_apply]
    · simp only [g, dif_neg h, Pi.zero_apply]
  rw [← hg]
  refine eq_of_eq_interior hU ((isSmoothFormOn_leafFormA G c₁ c₂ r).extDeriv hU)
    (Manifold.isSmoothFormOn_sum _ fun k _ => ?_)
    (fun y _ hy => (extDeriv_leafFormA_of_isInteriorPoint G c₁ c₂ r hy).trans (hg y).symm) hx
  by_cases h : c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1
  · simp only [g, dif_pos h]
    exact (((isSmoothForm_castForm h (gf₂.repA _ (c₂.basisA k.1 k.2)).1.2.1)
      ).isSmoothFormOn _).smul _
  · simp only [g, dif_neg h]
    exact Manifold.isSmoothFormOn_zero

end QuantisationTheory.BVBFV
