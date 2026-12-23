/-
The propagator between the pieces of a glued manifold is smooth at interior points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedData
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreSmooth

/-!
# Smoothness of the propagator between the pieces

An interior point of a piece differs from every seam point, so the two propagators joined at a seam
point are smooth in the points and the seam point, and their fibre integral is smooth in the
coordinates of the two points.

## Main definitions

* `QuantisationTheory.BVBFV.crossReading`: the fibre integral in coordinates of the two points.

## Main results

* `QuantisationTheory.BVBFV.contDiffOn_formInChartB_pullback`: pull-backs avoiding the diagonal.
* `QuantisationTheory.BVBFV.contDiffOn_crossReading`: smoothness.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Pullback

variable {n q : ℕ} {P : PolarisedManifold n} {η : P.PairForm q}
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold J ∞ X] {f : X → P.M × P.M}

/-- **A propagator pulled back by a map avoiding the diagonal is smooth** in the coordinates of a
chart, points of the boundary included. -/
theorem contDiffOn_formInChartB_pullback (hη : IsSmoothOnTwoPoints P η)
    (hf : ContMDiff J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ f) (x₀ : X) {s : Set EX}
    (hst : s ⊆ (extChartAt J x₀).target)
    (hoff : ∀ z ∈ s, (f ((extChartAt J x₀).symm z)).1 ≠ (f ((extChartAt J x₀).symm z)).2) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB J x₀
      (Manifold.pullback J ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η)) s := by
  intro z₀ hz₀
  set I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set y₀ := f ((extChartAt J x₀).symm z₀) with hy₀
  set g := f ∘ (extChartAt J x₀).symm
  set t := (extChartAt J x₀).target
  have hg : ContMDiffOn 𝓘(ℝ, EX) I ∞ g t :=
    hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
  have hO : IsOpen ((extChartAt I y₀).source ∩ {x | x.1 ≠ x.2}) :=
    (isOpen_extChartAt_source y₀).inter (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hg.continuousOn _ hO
  set s' := t ∩ V with hs'
  have hs'g : ∀ z ∈ s', g z ∈ (extChartAt I y₀).source ∩ {x | x.1 ≠ x.2} := fun z hz =>
    ((Set.ext_iff.1 hVeq z).2 ⟨hz.2, hz.1⟩).1
  have hu : UniqueDiffOn ℝ s' := (uniqueDiffOn_extChartAt_target x₀).inter hV
  have hz' : z₀ ∈ s' := ⟨hst hz₀,
    ((Set.ext_iff.1 hVeq z₀).1 ⟨⟨mem_extChartAt_source y₀, hoff z₀ hz₀⟩, hst hz₀⟩).1⟩
  have hmap : ContDiffOn ℝ ∞ (extChartAt I y₀ ∘ g) s' :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := I) (x := y₀)).comp
      (hg.mono inter_subset_left) fun z hz => by simpa [extChartAt_source] using (hs'g z hz).1)
  have hmain : ContDiffOn ℝ ∞ (fun z => (Manifold.formInChartB I y₀ η
      ((extChartAt I y₀ ∘ g) z)).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I y₀ ∘ g) s' z)) s' :=
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (((hη.1 y₀).comp hmap fun z hz => ⟨(extChartAt I y₀).map_source (hs'g z hz).1, by
        show ((extChartAt I y₀).symm (extChartAt I y₀ (g z))).1 ≠
          ((extChartAt I y₀).symm (extChartAt I y₀ (g z))).2
        rw [(extChartAt I y₀).left_inv (hs'g z hz).1]
        exact (hs'g z hz).2⟩).prodMk (hmap.fderivWithin hu (by simp)))
  refine ((hmain.congr fun z hz => ?_) z₀ hz').mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz'.2))) fun w hw => ⟨hst hw.1, hw.2⟩)
  rw [formInChartB_pullback_apply_eq (I' := I) (y₀ := y₀) hz.1 (hs'g z hz).1
    (hf.mdifferentiableAt (by simp)) η, fderivWithin_inter (hV.mem_nhds hz.2)]
  exact congrArg _ (fderivWithin_congr_set (extChartAt_target_eventuallyEq_of_mem hz.1)).symm

end Pullback

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- The seam in the first piece is smooth. -/
theorem contMDiff_seamPointFst : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (seamPointFst G) :=
  P₁.smooth_incl.comp G.seam₁_spec.1

/-- The seam in the second piece is smooth. -/
theorem contMDiff_seamPointSnd : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (seamPointSnd G) :=
  P₂.smooth_incl.comp G.seam₂_spec.1

/-- The forms joined at a seam point on the coordinate vectors of the two points. -/
def crossEdgesInChart (x₀ : P₂.M) (y₀ : P₁.M) (ζ : PointVector n × PointVector n) (s : G.S) :
    List (HomForm ((PointVector n × PointVector n) × SeamVector n)) :=
  let x := (extChartAt (𝓡∂ (n + 1)) x₀).symm ζ.1
  let y := (extChartAt (𝓡∂ (n + 1)) y₀).symm ζ.2
  (crossEdges G c₁ c₂ x y s).map (·.comp
    (((tangentCoordChange (𝓡∂ (n + 1)) x₀ x x).prodMap
      (tangentCoordChange (𝓡∂ (n + 1)) y₀ y y)).prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))

/-- **The propagator between the pieces in coordinates of the two points.** -/
def crossReading (x₀ : P₂.M) (y₀ : P₁.M) (ζ : PointVector n × PointVector n) :
    (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ :=
  seamFibre G.seamOrientation n (crossEdgesInChart G c₁ c₂ x₀ y₀ ζ)

/-- The coordinates of interior points of a chart. -/
def interiorTarget {P : PolarisedManifold n} (x₀ : P.M) : Set (PointVector n) :=
  (extChartAt (𝓡∂ (n + 1)) x₀).target ∩ interior (range (𝓡∂ (n + 1)))

/-- They form an open set. -/
theorem isOpen_interiorTarget {P : PolarisedManifold n} (x₀ : P.M) :
    IsOpen (interiorTarget x₀) := by
  have h : interiorTarget x₀ = interior (range (𝓡∂ (n + 1))) ∩
      (𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) x₀).target := by
    rw [interiorTarget, extChartAt_target]
    ext u
    constructor
    · exact fun h => ⟨h.2, h.1.1⟩
    · exact fun h => ⟨⟨h.2, interior_subset h.1⟩, h.1⟩
  rw [h]
  exact isOpen_interior.inter ((chartAt _ x₀).open_target.preimage (𝓡∂ (n + 1)).continuous_symm)

/-- They are not coordinates of points of the boundary. -/
theorem symm_ne_incl {P : PolarisedManifold n} {x₀ : P.M} {u : PointVector n}
    (hu : u ∈ interiorTarget x₀) (z : P.N) : (extChartAt (𝓡∂ (n + 1)) x₀).symm u ≠ P.incl z := by
  intro h
  have hb := isBoundaryPoint_incl P z
  rw [← h] at hb
  refine ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb ?_
  have hsrc := (extChartAt (𝓡∂ (n + 1)) x₀).map_target hu.1
  rw [extChartAt_source] at hsrc
  rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp)
    (chart_mem_atlas _ x₀) hsrc]
  show (extChartAt (𝓡∂ (n + 1)) x₀) ((extChartAt (𝓡∂ (n + 1)) x₀).symm u) ∈ _
  rw [(extChartAt (𝓡∂ (n + 1)) x₀).right_inv hu.1]
  exact interior_maximal inter_subset_left (isOpen_interiorTarget x₀) hu

/-- The propagator from a point of the second piece to a seam point, in coordinates. -/
def legSnd (x₀ : P₂.M) (c : G.S) :
    PointVector n × SeamVector n → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ :=
  Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, c) (Manifold.pullback
    ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map id (seamPointSnd G) : P₂.M × G.S → P₂.M × P₂.M) c₂.gaugeData.eta)

/-- The propagator from a seam point to a point of the first piece, in coordinates. -/
def legFst (y₀ : P₁.M) (c : G.S) :
    SeamVector n × PointVector n → (SeamVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ :=
  Manifold.formInChartB ((𝓡 n).prod (𝓡∂ (n + 1))) (c, y₀) (Manifold.pullback
    ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map (seamPointFst G) id : G.S × P₁.M → P₁.M × P₁.M) c₁.gaugeData.eta)

/-- It is smooth at interior points. -/
theorem contDiffOn_legSnd (x₀ : P₂.M) (c : G.S) :
    ContDiffOn ℝ ∞ (legSnd G c₂ x₀ c) (interiorTarget x₀ ×ˢ (extChartAt (𝓡 n) c).target) := by
  refine contDiffOn_formInChartB_pullback gf₂.isPropagator.1
    (contMDiff_id.prodMap (contMDiff_seamPointSnd G)) _
    (by rw [extChartAt_prod]; exact prod_mono inter_subset_left subset_rfl) fun z hz => ?_
  rw [extChartAt_prod]
  exact symm_ne_incl hz.1 _

/-- It is smooth at interior points. -/
theorem contDiffOn_legFst (y₀ : P₁.M) (c : G.S) :
    ContDiffOn ℝ ∞ (legFst G c₁ y₀ c) ((extChartAt (𝓡 n) c).target ×ˢ interiorTarget y₀) := by
  refine contDiffOn_formInChartB_pullback gf₁.isPropagator.1
    ((contMDiff_seamPointFst G).prodMap contMDiff_id) _
    (by rw [extChartAt_prod]; exact prod_mono subset_rfl inter_subset_left) fun z hz => ?_
  rw [extChartAt_prod]
  exact (symm_ne_incl hz.2 _).symm

/-- The vectors of the point of the second piece and of the seam point. -/
def pairVectorSnd : (PointVector n × PointVector n) × SeamVector n →L[ℝ]
    PointVector n × SeamVector n :=
  (ContinuousLinearMap.fst ℝ (PointVector n) (PointVector n)).prodMap
    (ContinuousLinearMap.id ℝ (SeamVector n))

/-- The vectors of the seam point and of the point of the first piece. -/
def pairVectorFst : (PointVector n × PointVector n) × SeamVector n →L[ℝ]
    SeamVector n × PointVector n :=
  (ContinuousLinearMap.snd ℝ (PointVector n × PointVector n) (SeamVector n)).prod
    ((ContinuousLinearMap.snd ℝ (PointVector n) (PointVector n)).comp
      (ContinuousLinearMap.fst ℝ (PointVector n × PointVector n) (SeamVector n)))

/-- The value of the propagator in coordinates. -/
theorem legSnd_eq {x₀ : P₂.M} {c : G.S} {u : PointVector n} {z : SeamVector n}
    (hx : (extChartAt (𝓡∂ (n + 1)) x₀).symm u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (hs : (extChartAt (𝓡 n) c).symm z ∈ (extChartAt (𝓡 n) c).source) :
    legSnd G c₂ x₀ c (u, z) =
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from c₂.gaugeData.eta
        ((extChartAt (𝓡∂ (n + 1)) x₀).symm u, seamPointSnd G ((extChartAt (𝓡 n) c).symm z))
      ).compContinuousLinearMap
        ((tangentCoordChange (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm u)
            ((extChartAt (𝓡∂ (n + 1)) x₀).symm u)).prodMap
          ((seamTangentSnd G ((extChartAt (𝓡 n) c).symm z)).comp
            (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
              ((extChartAt (𝓡 n) c).symm z)))) := by
  rw [legSnd, Manifold.formInChartB, show (extChartAt ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, c)).symm
    (u, z) = ((extChartAt (𝓡∂ (n + 1)) x₀).symm u, (extChartAt (𝓡 n) c).symm z) by
      rw [extChartAt_prod]; rfl]
  generalize (extChartAt (𝓡∂ (n + 1)) x₀).symm u = x at hx ⊢
  generalize (extChartAt (𝓡 n) c).symm z = s at hs ⊢
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  have hv : ∀ w : PointVector n × SeamVector n,
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map id (seamPointSnd G) : P₂.M × G.S → P₂.M × P₂.M) (x, s)
          (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, c) (x, s) (x, s) w) =
        ((tangentCoordChange (𝓡∂ (n + 1)) x₀ x x).prodMap
          ((seamTangentSnd G s).comp (tangentCoordChange (𝓡 n) c s s))) w := fun w => by
    rw [tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡 n) (p := (x₀, c)) (q := (x, s))
      (z := (x, s)) ⟨hx, mem_extChartAt_source x⟩ ⟨hs, mem_extChartAt_source s⟩]
    rw [mfderiv_prodMap (p := (x, s)) mdifferentiableAt_id
      ((contMDiff_seamPointSnd G).mdifferentiableAt (by simp)), mfderiv_id]
    rfl
  exact congrArg (c₂.gaugeData.eta (x, seamPointSnd G s)) (funext fun i => hv (v i))

/-- The value of the propagator in coordinates. -/
theorem legFst_eq {y₀ : P₁.M} {c : G.S} {w : PointVector n} {z : SeamVector n}
    (hs : (extChartAt (𝓡 n) c).symm z ∈ (extChartAt (𝓡 n) c).source)
    (hy : (extChartAt (𝓡∂ (n + 1)) y₀).symm w ∈ (extChartAt (𝓡∂ (n + 1)) y₀).source) :
    legFst G c₁ y₀ c (z, w) =
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from c₁.gaugeData.eta
        (seamPointFst G ((extChartAt (𝓡 n) c).symm z), (extChartAt (𝓡∂ (n + 1)) y₀).symm w)
      ).compContinuousLinearMap
        (((seamTangentFst G ((extChartAt (𝓡 n) c).symm z)).comp
            (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
              ((extChartAt (𝓡 n) c).symm z))).prodMap
          (tangentCoordChange (𝓡∂ (n + 1)) y₀ ((extChartAt (𝓡∂ (n + 1)) y₀).symm w)
            ((extChartAt (𝓡∂ (n + 1)) y₀).symm w))) := by
  rw [legFst, Manifold.formInChartB, show (extChartAt ((𝓡 n).prod (𝓡∂ (n + 1))) (c, y₀)).symm
    (z, w) = ((extChartAt (𝓡 n) c).symm z, (extChartAt (𝓡∂ (n + 1)) y₀).symm w) by
      rw [extChartAt_prod]; rfl]
  generalize (extChartAt (𝓡∂ (n + 1)) y₀).symm w = y at hy ⊢
  generalize (extChartAt (𝓡 n) c).symm z = s at hs ⊢
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  have hv : ∀ u : SeamVector n × PointVector n,
      mfderiv ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map (seamPointFst G) id : G.S × P₁.M → P₁.M × P₁.M) (s, y)
          (tangentCoordChange ((𝓡 n).prod (𝓡∂ (n + 1))) (c, y₀) (s, y) (s, y) u) =
        (((seamTangentFst G s).comp (tangentCoordChange (𝓡 n) c s s)).prodMap
          (tangentCoordChange (𝓡∂ (n + 1)) y₀ y y)) u := fun u => by
    rw [tangentCoordChange_prod (I := 𝓡 n) (J := 𝓡∂ (n + 1)) (p := (c, y₀)) (q := (s, y))
      (z := (s, y)) ⟨hs, mem_extChartAt_source s⟩ ⟨hy, mem_extChartAt_source y⟩,
      mfderiv_prodMap (p := (s, y)) ((contMDiff_seamPointFst G).mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
    rfl
  exact congrArg (c₁.gaugeData.eta (seamPointFst G s, y)) (funext fun i => hv (v i))

/-- The joined forms read in the charts are the product of the two propagators in coordinates. -/
theorem seamReading_crossEdgesInChart (x₀ : P₂.M) (y₀ : P₁.M) (c : G.S)
    {ζ : PointVector n × PointVector n} {z : SeamVector n}
    (hx : ζ.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hy : ζ.2 ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target)
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    seamReading n (crossEdgesInChart G c₁ c₂ x₀ y₀ ζ) c z = wedgeForm (n + n)
      [(⟨n, (legSnd G c₂ x₀ c (ζ.1, z)).compContinuousLinearMap pairVectorSnd⟩ :
          HomForm ((PointVector n × PointVector n) × SeamVector n)),
        ⟨n, (legFst G c₁ y₀ c (z, ζ.2)).compContinuousLinearMap pairVectorFst⟩] := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, crossEdgesInChart, ← wedgeValue_map_comp, List.map_map]
  refine congrArg (fun l => wedgeValue l v) ?_
  simp only [crossEdges, List.map_cons, List.map_nil, Function.comp_apply, HomForm.comp,
    propagatorAt]
  have hxs : (extChartAt (𝓡∂ (n + 1)) x₀).symm ζ.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source :=
    (extChartAt (𝓡∂ (n + 1)) x₀).map_target hx
  have hys : (extChartAt (𝓡∂ (n + 1)) y₀).symm ζ.2 ∈ (extChartAt (𝓡∂ (n + 1)) y₀).source :=
    (extChartAt (𝓡∂ (n + 1)) y₀).map_target hy
  have hzs : (extChartAt (𝓡 n) c).symm z ∈ (extChartAt (𝓡 n) c).source :=
    (extChartAt (𝓡 n) c).map_target hz
  rw [legSnd_eq G c₂ hxs hzs, legFst_eq G c₁ hzs hys]
  rfl

/-- **The propagator between the pieces is smooth** at interior points. -/
theorem contDiffOn_crossReading (x₀ : P₂.M) (y₀ : P₁.M) :
    ContDiffOn ℝ ∞ (crossReading G c₁ c₂ x₀ y₀) (interiorTarget x₀ ×ˢ interiorTarget y₀) := by
  refine contDiffOn_seamFibre ((isOpen_interiorTarget x₀).prod (isOpen_interiorTarget y₀))
    fun c => ?_
  set U := interiorTarget x₀ ×ˢ interiorTarget y₀
  let a : Bool → (PointVector n × PointVector n) × SeamVector n →
      ((PointVector n × PointVector n) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ := fun b p =>
    bif b then (legSnd G c₂ x₀ c (p.1.1, p.2)).compContinuousLinearMap pairVectorSnd
    else (legFst G c₁ y₀ c (p.2, p.1.2)).compContinuousLinearMap pairVectorFst
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ ∞ (a b) (U ×ˢ (extChartAt (𝓡 n) c).target) := by
    intro b _
    cases b
    · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorFst).contDiff
        |>.comp_contDiffOn ((contDiffOn_legFst G c₁ y₀ c).comp
          (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
            fun p (hp : p ∈ U ×ˢ (extChartAt (𝓡 n) c).target) => ⟨hp.2, hp.1.2⟩)
    · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorSnd).contDiff
        |>.comp_contDiffOn ((contDiffOn_legSnd G c₂ x₀ c).comp
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
            fun p (hp : p ∈ U ×ˢ (extChartAt (𝓡 n) c).target) => ⟨hp.1.1, hp.2⟩)
  refine ((contDiffOn_wedgeForm (fun _ : Bool => n) a (N := n + n) [true, false] ha)).congr
    fun p hp => ?_
  rw [seamReading_crossEdgesInChart G c₁ c₂ x₀ y₀ c hp.1.1.1 hp.1.2.1 hp.2]
  simp only [List.map_cons, List.map_nil, a, cond_true, cond_false]

end QuantisationTheory.BVBFV
