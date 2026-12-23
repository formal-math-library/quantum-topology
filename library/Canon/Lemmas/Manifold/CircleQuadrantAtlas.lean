import Canon.Lemmas.Manifold.FlatTorusAtlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The circle as a manifold on the half line

The circle is charted on the half line away from its end, with translations as changes of charts.

## Main definitions

* `TorusMeridianLongitude.S`: the circle, with this atlas.
* `TorusMeridianLongitude.std1`: the standard orientation of the line.
-/

noncomputable section

namespace TorusMeridianLongitude

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

open Set Topology Filter Manifold LagrangianTorusModel
open scoped ContDiff

def S : Type := T

instance : TopologicalSpace S := inferInstanceAs (TopologicalSpace T)

instance : CompactSpace S := inferInstanceAs (CompactSpace T)

instance : T2Space S := inferInstanceAs (T2Space T)

instance : ConnectedSpace S :=
  Function.Surjective.connectedSpace (f := fun x : ℝ ↦ ((x : T) : S))
    (fun θ ↦ ⟨rep 0 θ, coe_rep 0 θ⟩) (AddCircle.continuous_mk' 1)

def pt1 (t : ℝ) : (EuclideanSpace ℝ (Fin 1)) := WithLp.toLp 2 fun _ ↦ t

@[simp] lemma pt1_apply (t : ℝ) (i : Fin 1) : pt1 t i = t := rfl

lemma E1_ext {u v : (EuclideanSpace ℝ (Fin 1))} (h : u 0 = v 0) : u = v := by
  ext i
  rw [Subsingleton.elim i 0]
  exact h

lemma mem_range_quadrant {z : (EuclideanSpace ℝ (Fin 1))} (hz : 0 ≤ z 0) : z ∈ range (modelWithCornersEuclideanQuadrant 1) :=
  ⟨⟨z, fun i ↦ by rw [Subsingleton.elim i 0]; exact hz⟩, rfl⟩

lemma val_symm_quadrant {z : (EuclideanSpace ℝ (Fin 1))} (hz : 0 ≤ z 0) : (((modelWithCornersEuclideanQuadrant 1)).symm z).val = z :=
  ((modelWithCornersEuclideanQuadrant 1)).right_inv (mem_range_quadrant hz)

def chart1 (a : ℝ) : OpenPartialHomeomorph S (EuclideanQuadrant 1) where
  toFun θ := ⟨pt1 (rep a θ - a), fun _ ↦ sub_nonneg.2 (rep_mem a θ).1⟩
  invFun v := ((v.val 0 + a : ℝ) : T)
  source := {θ | θ ≠ ((a : ℝ) : T)}
  target := {v | v.val 0 ∈ Ioo (0:ℝ) 1}
  map_source' θ hθ := rep_sub_mem hθ
  map_target' v hv := coe_ne_of_mem ⟨by linarith [hv.1], by linarith [hv.2]⟩
  left_inv' θ _ := by
    change ((rep a θ - a + a : ℝ) : T) = θ
    rw [sub_add_cancel]
    exact coe_rep a θ
  right_inv' v hv := by
    apply Subtype.ext
    apply E1_ext
    change rep a ((v.val 0 + a : ℝ) : T) - a = v.val 0
    rw [rep_coe ⟨by linarith [hv.1], by linarith [hv.2]⟩, add_sub_cancel_right]
  open_source := isOpen_compl_singleton
  open_target :=
    isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    refine continuousOn_of_forall_continuousAt fun θ hθ ↦ ?_
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
    exact (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun _ ↦ (continuousAt_rep hθ).sub continuousAt_const)
  continuousOn_invFun :=
    ((AddCircle.continuous_mk' 1).comp
      (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add
        continuous_const)).continuousOn

instance : ChartedSpace (EuclideanQuadrant 1) S where
  atlas := {e | ∃ a, e = chart1 a}
  chartAt θ := chart1 (ctr θ)
  mem_chart_source θ := ne_ctr θ
  chart_mem_atlas _ := ⟨_, rfl⟩

lemma chartAt_S (θ : S) : chartAt (EuclideanQuadrant 1) θ = chart1 (ctr θ) := rfl

lemma trans1_eventuallyEq (a b : ℝ) {z : (EuclideanSpace ℝ (Fin 1))} (hz : 0 < z 0)
    (h : ((z 0 + a : ℝ) : T) ≠ ((b : ℝ) : T)) :
    ∃ c : (EuclideanSpace ℝ (Fin 1)), ∀ᶠ w in 𝓝 z, (modelWithCornersEuclideanQuadrant 1) (chart1 b ((chart1 a).symm (((modelWithCornersEuclideanQuadrant 1)).symm w))) = w + c := by
  obtain ⟨k, hk⟩ := rep_eventuallyEq h
  refine ⟨pt1 (a - k - b), ?_⟩
  have t1 := (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).add
    continuous_const).tendsto z).eventually hk
  have t2 : ∀ᶠ w in 𝓝 z, 0 < w 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.eventually
      (lt_mem_nhds hz)
  filter_upwards [t1, t2] with w hw1 hw2
  have hv : (((modelWithCornersEuclideanQuadrant 1)).symm w).val = w := val_symm_quadrant hw2.le
  apply E1_ext
  change rep b (((((modelWithCornersEuclideanQuadrant 1)).symm w).val 0 + a : ℝ) : T) - b = w 0 + (a - k - b)
  rw [hv]
  have hw1' : rep b ((w 0 + a : ℝ) : T) = w 0 + a - k := hw1
  rw [hw1']
  ring

instance : IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ S := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  obtain ⟨⟨h1, h2⟩, hzr⟩ := hz
  have hz0 : (((modelWithCornersEuclideanQuadrant 1)).symm z).val = z := ((modelWithCornersEuclideanQuadrant 1)).right_inv hzr
  have hpos : 0 < z 0 := by
    have : 0 < (((modelWithCornersEuclideanQuadrant 1)).symm z).val 0 := h1.1
    rwa [hz0] at this
  have h2' : ((z 0 + a : ℝ) : T) ≠ ((b : ℝ) : T) := by
    have : (chart1 a).symm (((modelWithCornersEuclideanQuadrant 1)).symm z) ∈ (chart1 b).source := h2
    change (((((modelWithCornersEuclideanQuadrant 1)).symm z).val 0 + a : ℝ) : T) ≠ _ at this
    rwa [hz0] at this
  obtain ⟨c, hc⟩ := trans1_eventuallyEq a b hpos h2'
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    hc).contDiffWithinAt

lemma extChartAt_S_self (θ : S) : extChartAt (modelWithCornersEuclideanQuadrant 1) θ θ = pt1 (1 / 2) := by
  apply E1_ext
  change rep (ctr θ) θ - ctr θ = 1 / 2
  exact rep_ctr θ

lemma tangentCoordChange_S (p y : S) (hy : y ∈ (chartAt (EuclideanQuadrant 1) p).source) :
    tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [tangentCoordChange_def]
  set z := extChartAt (modelWithCornersEuclideanQuadrant 1) y y
  have hz : z = pt1 (1 / 2) := extChartAt_S_self y
  have hpos : 0 < z 0 := by rw [hz]; norm_num
  have hzr : z ∈ range (modelWithCornersEuclideanQuadrant 1) := mem_range_quadrant hpos.le
  have hne : ((z 0 + ctr y : ℝ) : T) ≠ ((ctr p : ℝ) : T) := by
    have e : ((z 0 + ctr y : ℝ) : T) = y := by
      change ((rep (ctr y) y - ctr y + ctr y : ℝ) : T) = y
      rw [sub_add_cancel]
      exact coe_rep _ y
    rw [e]
    exact hy
  obtain ⟨c, hc⟩ := trans1_eventuallyEq (ctr y) (ctr p) hpos hne
  have hf : (extChartAt (modelWithCornersEuclideanQuadrant 1) p ∘ (extChartAt (modelWithCornersEuclideanQuadrant 1) y).symm) =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 1)] z] fun w ↦ w + c := by
    filter_upwards [nhdsWithin_le_nhds hc] with w hw
    exact hw
  exact (((hasFDerivAt_id z).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq hf
    (hf.eq_of_nhdsWithin hzr)).fderivWithin (((modelWithCornersEuclideanQuadrant 1)).uniqueDiffOn _ hzr)

def std1 : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation

lemma orientation_coordChange_S (o : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1)) (p : S) :
    ∀ᶠ y in 𝓝 p, ∀ e : (EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 1)), ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y →
      Orientation.map (Fin 1) e o = o := by
  filter_upwards [(chartAt (EuclideanQuadrant 1) p).open_source.mem_nhds
    (mem_chart_source _ p)] with y hy e he
  have : e = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)) := LinearEquiv.ext fun v ↦ by
    have hv := congrFun he v
    rw [tangentCoordChange_S p y hy] at hv
    exact hv
  rw [this, Orientation.map_refl]
  rfl

/-- The base point of the circle. -/
def base : S := (0 : T)

end TorusMeridianLongitude
