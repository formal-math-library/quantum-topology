/-
The map of a thickened fat graph which collapses an edge that is no loop.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.Chart
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Collapsing an edge inside the thickening

An edge with two different ends has a disc about it, in which it can be collapsed to a point by
a map homotopic to the identity.  A map which is constant on the edge factors through this one.

* `Surface.FatGraph.exists_collapseMap`: the collapse of the edge.
-/

noncomputable section

open Set unitInterval Topology

namespace Surface

namespace FatGraph

variable {G : FatGraph} {e : G.Dart}

instance : CompactSpace rectangle :=
  isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)

/-- The chart, into the rectangle. -/
def chartMap (e : G.Dart) : C(Corner e × I × I, rectangle) :=
  ⟨fun q => ⟨cornerChart q, cornerChart_mem q⟩, continuous_cornerChart.subtype_mk _⟩

theorem isQuotientMap_chartMap : IsQuotientMap (chartMap e) :=
  (chartMap e).continuous.isClosedMap.isQuotientMap (chartMap e).continuous fun v =>
    (exists_cornerChart_eq v.2).imp fun _ hq => Subtype.ext hq

theorem exists_chart_inverse : ∃ J : C(rectangle, G.Thickening),
    ∀ q : Corner e × I × I, J (chartMap e q) = stripMk (cornerPoint q) := by
  let f : C(Corner e × I × I, G.Thickening) :=
    ⟨fun q => stripMk (cornerPoint q),
      (continuous_quot_mk : Continuous (Quot.mk G.StripGlue)).comp continuous_cornerPoint⟩
  have hf : Function.FactorsThrough f (chartMap e) := fun q q' hq =>
    stripMk_eq_of_cornerChart_eq (congrArg Subtype.val hq)
  exact ⟨(isQuotientMap_chartMap (e := e)).lift f hf, fun q =>
    congrFun (congrArg DFunLike.coe
      ((isQuotientMap_chartMap (e := e)).lift_comp f hf)) q⟩

/-- A map given on the chart and one given on the thickening, equal on the frame of the chart,
make one map. -/
theorem exists_glue (he : ¬ G.SameVertex e (G.τ e)) {Z : Type*} [TopologicalSpace Z]
    (k : C(rectangle, Z)) (b : C(G.Thickening, Z))
    (h : ∀ q : Corner e × I × I, cornerPoint q ∉ innerCorners e →
      k (chartMap e q) = b (stripMk (cornerPoint q))) :
    ∃ r : C(G.Thickening, Z),
      (∀ q : Corner e × I × I, r (stripMk (cornerPoint q)) = k (chartMap e q)) ∧
      ∀ z, z ∉ range (cornerPoint (e := e)) → r (stripMk z) = b (stripMk z) := by
  classical
  let π : C(Corner e × I × I, range (cornerPoint (e := e))) :=
    ⟨rangeFactorization cornerPoint, continuous_cornerPoint.subtype_mk _⟩
  have hπ : IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous fun z => by
      obtain ⟨q, hq⟩ := z.2; exact ⟨q, Subtype.ext hq⟩
  have hkπ : Function.FactorsThrough (k.comp (chartMap e)) π := fun q q' hq =>
    congrArg k (Subtype.ext (cornerChart_eq_of_cornerPoint_eq he (congrArg Subtype.val hq)))
  let kD := hπ.lift (k.comp (chartMap e)) hkπ
  have hkD : ∀ q, kD (π q) = k (chartMap e q) := fun q =>
    congrFun (congrArg DFunLike.coe (hπ.lift_comp (k.comp (chartMap e)) hkπ)) q
  let f : G.Dart × I × NNReal → Z := fun z =>
    if hz : z ∈ range (cornerPoint (e := e)) then kD ⟨z, hz⟩ else b (stripMk z)
  have hfq : ∀ q, f (cornerPoint q) = k (chartMap e q) := fun q => by
    rw [← hkD]; exact dif_pos (mem_range_self q)
  have hfout : EqOn f (fun z => b (stripMk z)) (innerCorners e)ᶜ := fun z hz => by
    by_cases hzD : z ∈ range (cornerPoint (e := e))
    · obtain ⟨q, rfl⟩ := hzD
      rw [hfq]; exact h q hz
    · exact dif_neg hzD
  have hD : IsClosed (range (cornerPoint (e := e))) :=
    (isCompact_range continuous_cornerPoint).isClosed
  have hfD : ContinuousOn f (range (cornerPoint (e := e))) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact kD.continuous.congr fun z => by
      show kD z = dite _ _ _
      rw [dif_pos z.2]
  have hfO : ContinuousOn f (innerCorners e)ᶜ :=
    ((b.continuous.comp continuous_quot_mk).continuousOn).congr hfout
  have hfc : Continuous f := by
    rw [← continuousOn_univ]
    refine (hfD.union_of_isClosed hfO hD (isOpen_innerCorners e).isClosed_compl).mono fun z _ => ?_
    by_cases hz : z ∈ innerCorners e
    · exact .inl (innerCorners_subset hz)
    · exact .inr hz
  have hstep : ∀ z z', stripMk z = stripMk z' →
      (∀ q : Corner e × I × I, cornerPoint q = z →
        ∃ q' : Corner e × I × I, cornerPoint q' = z' ∧ cornerChart q' = cornerChart q) →
      (∀ q : Corner e × I × I, cornerPoint q = z' → z ∈ range (cornerPoint (e := e))) →
      f z = f z' := by
    intro z z' hzz hto hfrom
    by_cases hz : z ∈ range (cornerPoint (e := e))
    · obtain ⟨q, rfl⟩ := hz
      obtain ⟨q', rfl, hc⟩ := hto q rfl
      rw [hfq, hfq, show chartMap e q' = chartMap e q from Subtype.ext hc]
    · have hz' : z' ∉ range (cornerPoint (e := e)) := fun ⟨q, hq⟩ => hz (hfrom q hq)
      show dite _ _ _ = dite _ _ _
      rw [dif_neg hz, dif_neg hz', hzz]
  let r : C(G.Thickening, Z) := ⟨Quot.lift f <| by
      rintro _ _ (⟨d, x⟩ | ⟨d, y⟩)
      · refine hstep _ _ (stripMk_bottom d x) (fun q hq => exists_corner_bottom hq)
          fun q hq => ?_
        obtain ⟨q', hq', -⟩ := exists_corner_bottom hq
        rw [G.τ_τ, symm_symm] at hq'
        exact ⟨q', hq'⟩
      · refine hstep _ _ (stripMk_side d y)
          (fun q hq => exists_corner_side_iff.1 ⟨q, hq, rfl⟩) fun q hq => ?_
        obtain ⟨q', hq', -⟩ := exists_corner_side_iff.2 ⟨q, hq, rfl⟩
        exact ⟨q', hq'⟩,
    continuous_quot_lift _ hfc⟩
  exact ⟨r, hfq, fun z hz => dif_neg hz⟩

/-- The collapse of the segment, on the rectangle. -/
def collapseRect : C(rectangle, rectangle) :=
  ⟨fun v => ⟨collapseSegment v, collapseSegment_mem v.2⟩,
    (continuous_collapseSegment.comp continuous_subtype_val).subtype_mk _⟩

theorem isQuotientMap_collapseRect : IsQuotientMap collapseRect :=
  collapseRect.continuous.isClosedMap.isQuotientMap collapseRect.continuous fun v => by
    obtain ⟨u, hu, h⟩ := exists_collapseSegment_eq v.2
    exact ⟨⟨u, hu⟩, Subtype.ext h⟩

/-- The collapse is fixed on the frame of the chart. -/
theorem collapseRect_frame {q : Corner e × I × I} (hq : cornerPoint q ∉ innerCorners e) :
    collapseRect (chartMap e q) = chartMap e q :=
  Subtype.ext (collapseSegment_of_boundary (cornerChart_boundary hq))

/-- An edge with two ends is collapsed to a point by a map of the thickening onto itself which is
homotopic to the identity and through which the maps constant on the edge factor. -/
theorem exists_collapseMap (he : ¬ G.SameVertex e (G.τ e)) :
    ∃ p : C(G.Thickening, G.Thickening), Function.Surjective p ∧
      (∀ x, p (Thickening.mk e x 0) = p (Thickening.mk e 0 0)) ∧
      p.Homotopic (ContinuousMap.id _) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (q : C(G.Thickening, Z)),
        (∀ x, q (Thickening.mk e x 0) = q (Thickening.mk e 0 0)) →
          ∃ g : C(G.Thickening, Z), g.comp p = q := by
  obtain ⟨J, hJ⟩ := exists_chart_inverse (e := e)
  obtain ⟨p, hpD, hpO⟩ := exists_glue he (J.comp collapseRect) (ContinuousMap.id _) fun q hq => by
    show J (collapseRect (chartMap e q)) = _
    rw [collapseRect_frame hq, hJ]
    rfl
  have hseg : ∀ x : I, ∃ q : Corner e × I × I, stripMk (cornerPoint q) = Thickening.mk e x 0 ∧
      cornerChart q = (2 * (x : ℝ), 0) := fun x =>
    (exists_corner_segment x).imp fun q hq => ⟨by rw [hq.1]; rfl, hq.2⟩
  refine ⟨p, fun z => ?_, fun x => ?_, ?_, fun {Z} _ q hq => ?_⟩
  · induction z using Quot.ind with
    | mk z => ?_
    by_cases hz : z ∈ range (cornerPoint (e := e))
    · obtain ⟨c, rfl⟩ := hz
      obtain ⟨u, hu⟩ := isQuotientMap_collapseRect.surjective (chartMap e c)
      obtain ⟨c₀, rfl⟩ := (isQuotientMap_chartMap (e := e)).surjective u
      refine ⟨stripMk (cornerPoint c₀), (hpD c₀).trans ?_⟩
      show J (collapseRect (chartMap e c₀)) = _
      rw [hu, hJ]
      rfl
    · exact ⟨stripMk z, hpO z hz⟩
  · obtain ⟨a, ha, ha'⟩ := hseg x
    obtain ⟨c, hc, hc'⟩ := hseg 0
    rw [← ha, ← hc, hpD, hpD]
    refine congrArg J (Subtype.ext ?_)
    show collapseSegment (cornerChart a) = collapseSegment (cornerChart c)
    rw [ha', hc', collapseSegment_segment ⟨by linarith [x.2.1], by linarith [x.2.2]⟩,
      Icc.coe_zero, mul_zero, collapseSegment_segment ⟨le_rfl, by norm_num⟩]
  · have hmem : ∀ (v : rectangle) (t : I),
        (1 - (t : ℝ)) • (collapseRect v : ℝ × ℝ) + (t : ℝ) • (v : ℝ × ℝ) ∈ rectangle := fun v t =>
      ((convex_Icc (-1 : ℝ) 3).prod (convex_Icc (-1 : ℝ) 1)) (collapseRect v).2 v.2
        (by linarith [t.2.2]) t.2.1 (by ring)
    let k : C(rectangle, C(I, G.Thickening)) := ContinuousMap.curry
      ⟨fun vt => J ⟨_, hmem vt.1 vt.2⟩, J.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (continuous_subtype_val.comp (collapseRect.continuous.comp continuous_fst))).add
          ((continuous_subtype_val.comp continuous_snd).smul
            (continuous_subtype_val.comp continuous_fst))) _)⟩
    let b : C(G.Thickening, C(I, G.Thickening)) := ContinuousMap.curry ⟨Prod.fst, continuous_fst⟩
    obtain ⟨Φ, hΦD, hΦO⟩ := exists_glue he k b fun c hc => ContinuousMap.ext fun t => by
      show J ⟨_, _⟩ = stripMk (cornerPoint c)
      rw [← hJ c]
      refine congrArg J (Subtype.ext ?_)
      show (1 - (t : ℝ)) • (collapseRect (chartMap e c) : ℝ × ℝ) + (t : ℝ) • _ = _
      rw [collapseRect_frame hc, ← add_smul, sub_add_cancel, one_smul]
    refine ⟨{ toFun := fun y => Φ y.2 y.1
              continuous_toFun :=
                continuous_eval.comp ((Φ.continuous.comp continuous_snd).prodMk continuous_fst)
              map_zero_left := fun z => ?_
              map_one_left := fun z => ?_ }⟩
    all_goals
      induction z using Quot.ind with
      | mk z => ?_
      by_cases hz : z ∈ range (cornerPoint (e := e))
    · obtain ⟨c, rfl⟩ := hz
      show Φ (stripMk (cornerPoint c)) 0 = p (stripMk (cornerPoint c))
      rw [hΦD, hpD]
      exact congrArg J (Subtype.ext (by simp))
    · show Φ (stripMk z) 0 = p (stripMk z)
      rw [hΦO z hz, hpO z hz]
      rfl
    · obtain ⟨c, rfl⟩ := hz
      show Φ (stripMk (cornerPoint c)) 1 = stripMk (cornerPoint c)
      rw [hΦD, ← hJ c]
      exact congrArg J (Subtype.ext (by simp))
    · show Φ (stripMk z) 1 = stripMk z
      rw [hΦO z hz]
      rfl
  · have hJx : ∀ v : rectangle, (v : ℝ × ℝ).1 ∈ Icc (0 : ℝ) 2 → (v : ℝ × ℝ).2 = 0 →
        q (J v) = q (Thickening.mk e 0 0) := fun v hv hv' => by
      obtain ⟨c, hc, hc'⟩ := hseg ⟨(v : ℝ × ℝ).1 / 2, by linarith [hv.1], by linarith [hv.2]⟩
      have hcv : chartMap e c = v := Subtype.ext (by
        show cornerChart c = _
        rw [hc']; exact Prod.ext (by show 2 * ((v : ℝ × ℝ).1 / 2) = _; ring) hv'.symm)
      rw [← hcv, hJ, hc, hq]
    have hkf : Function.FactorsThrough (q.comp J) collapseRect := fun u v huv => by
      rcases collapseSegment_eq v.2 (congrArg Subtype.val huv) with h | ⟨h₁, h₂, h₃, h₄⟩
      · exact congrArg (q.comp J) (Subtype.ext h)
      · exact (hJx u h₁ h₂).trans (hJx v h₃ h₄).symm
    let k := isQuotientMap_collapseRect.lift (q.comp J) hkf
    have hk : ∀ v, k (collapseRect v) = q (J v) := fun v =>
      congrFun (congrArg DFunLike.coe (isQuotientMap_collapseRect.lift_comp (q.comp J) hkf)) v
    obtain ⟨g, hgD, hgO⟩ := exists_glue he k q fun c hc => by
      rw [← collapseRect_frame hc, hk, hJ]
    refine ⟨g, ContinuousMap.ext fun z => ?_⟩
    induction z using Quot.ind with
    | mk z => ?_
    by_cases hz : z ∈ range (cornerPoint (e := e))
    · obtain ⟨c, rfl⟩ := hz
      obtain ⟨c₁, hc₁⟩ := (isQuotientMap_chartMap (e := e)).surjective (collapseRect (chartMap e c))
      show g (p (stripMk (cornerPoint c))) = q (stripMk (cornerPoint c))
      rw [hpD, ContinuousMap.comp_apply, ← hc₁, hJ, hgD, hc₁, hk, hJ]
    · show g (p (stripMk z)) = q (stripMk z)
      rw [hpO z hz]
      exact hgO z hz

end FatGraph

end Surface

end
