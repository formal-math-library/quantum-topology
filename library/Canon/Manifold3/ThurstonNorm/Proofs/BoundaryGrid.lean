/-
Retracting levels of the resolutions of a transverse pair on the boundary of a cover.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.SubtypeChart
import Canon.Lemmas.Topology.Grid.Flow
import Canon.Lemmas.Topology.Grid.LocalModel
import Canon.Manifold3.ThurstonNorm.Proofs.PairLift
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Levels of the resolutions on the boundary

A component of the boundary of a covering space meets the crossing of a lifted transverse pair in
isolated points, and there the lift is regular. So if the levels of the height of weights one and
one are retracts of a simply connected component, so are those of all positive weights.

## Main results

* `Circle.IsTransversePair.isRetractOf_boundary_level_of_one_one`
-/

noncomputable section

open scoped Topology Manifold ContDiff Real
open Set Topology

universe u

namespace Circle

open Topology.Grid

/-- The hyperplane that bounds the half space. -/
private abbrev HalfSpaceEdge : Type :=
  {q : EuclideanHalfSpace 3 // q.val 0 = 0}

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
variable {X : Type u} [TopologicalSpace X] {π' : X → N}

/-- The points over the boundary are the boundary points of the covering space. -/
theorem preimage_boundary_eq (hπ : IsLocalHomeomorph π') :
    π' ⁻¹' (𝓡∂ 3).boundary N = TopManifold.boundary 3 X := by
  ext x
  obtain ⟨e₁, hx, rfl⟩ := hπ x
  rw [mem_preimage, ← TopManifold.boundary_eq_modelBoundary,
    TopManifold.mem_boundary_iff_of_mem_source (chartAt (EuclideanHalfSpace 3) (e₁ x))
      (mem_chart_source _ _),
    TopManifold.mem_boundary_iff_of_mem_source (e₁.trans (chartAt (EuclideanHalfSpace 3) (e₁ x)))
      ⟨hx, mem_chart_source _ _⟩]
  rfl

/-- A chart of the covering space restricts to a chart of a component of the boundary. -/
private theorem exists_boundaryChart (hπ : IsLocalHomeomorph π') {x₁ : X}
    (y : ↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁))
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace 3)) (hy : (y : X) ∈ e.source) :
    ∃ c : OpenPartialHomeomorph ↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁)
        HalfSpaceEdge,
      y ∈ c.source ∧ (e y).val 0 = 0 ∧
        ∀ z ∈ c.source, (z : X) ∈ e.source ∧ (c z).1 = e z := by
  let B := π' ⁻¹' (𝓡∂ 3).boundary N
  let E := connectedComponentIn B x₁
  have hbd : ∀ z ∈ e.source, z ∈ B ↔ (e z).val 0 = 0 := fun z hz => by
    rw [show B = TopManifold.boundary 3 X from preimage_boundary_eq hπ,
      TopManifold.mem_boundary_iff_of_mem_source e hz]
  have hy0 : (e y).val 0 = 0 := (hbd _ hy).1 (connectedComponentIn_subset _ _ y.2)
  obtain ⟨O, hO, hOT⟩ := (IsInducing.subtypeVal.isOpen_iff).1 e.open_target
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (e y).val (hOT.ge (e.map_source hy))
  set V : Set (EuclideanHalfSpace 3) := {q | q.val ∈ Metric.ball (e y).val r}
  have hVo : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
  have hVT : V ⊆ e.target := fun q hq => hOT.le (hrO hq)
  set U := e.source ∩ e ⁻¹' V
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source hVo
  let P : Set (EuclideanHalfSpace 3) := V ∩ {q | q.val 0 = 0}
  have hP : IsPreconnected P := by
    have hval : IsInducing (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
      IsInducing.subtypeVal
    rw [← hval.isPreconnected_image,
      show (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) '' P =
        Metric.ball (e y).val r ∩ {v : EuclideanSpace ℝ (Fin 3) | v 0 = 0} from Subset.antisymm
          (image_subset_iff.2 fun q hq => hq)
          fun v hv => ⟨⟨v, hv.2.ge⟩, hv, rfl⟩]
    exact ((convex_ball _ r).inter (convex_hyperplane
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear 0)).isPreconnected
  have hPE : e.symm '' P ⊆ E := by
    rw [show E = connectedComponentIn B y from connectedComponentIn_eq y.2]
    refine (hP.image _ (e.continuousOn_symm.mono fun q hq => hVT hq.1)).subset_connectedComponentIn
      ⟨e y, ⟨Metric.mem_ball_self hr, hy0⟩, e.left_inv hy⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (hbd _ (e.map_target (hVT hq.1))).2 (by rw [e.right_inv (hVT hq.1)]; exact hq.2)
  refine ⟨TopManifold.subtypeChart (p := (· ∈ E))
    (q := fun q : EuclideanHalfSpace 3 => q.val 0 = 0) e e.symm U V y ⟨e y, hy0⟩ hU hVo
    (fun z hz hzU => ⟨(hbd z hzU.1).1 (connectedComponentIn_subset _ _ hz), hzU.2⟩)
    (fun q hq hqV => ⟨hPE ⟨q, ⟨hqV, hq⟩, rfl⟩, e.map_target (hVT hqV),
      show e (e.symm q) ∈ V by rwa [e.right_inv (hVT hqV)]⟩)
    (fun z _ hz => e.left_inv hz.1) (fun q _ hq => e.right_inv (hVT hq))
    (e.continuousOn.mono fun z hz => hz.2.1)
    (e.continuousOn_symm.mono fun q hq => hVT hq.2),
    ⟨hy, Metric.mem_ball_self hr⟩, hy0, fun z hz => ⟨hz.1, ?_⟩⟩
  exact congrArg Subtype.val (dif_pos (show (z : X) ∈ U from hz))

/-- The image of a half space boundary is a hyperplane. -/
private theorem range_boundary_val :
    range (fun q : HalfSpaceEdge => q.1.val) = {v : EuclideanSpace ℝ (Fin 3) | v 0 = 0} :=
  Subset.antisymm (range_subset_iff.2 fun q => q.2) fun v hv => ⟨⟨⟨v, hv.ge⟩, hv⟩, rfl⟩

/-- A component of the boundary of a covering space is locally path connected. -/
theorem locallyPathConnectedSpace_component_boundary (hπ : IsLocalHomeomorph π') (x₁ : X) :
    LocallyPathConnectedSpace ↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) := by
  have : LocallyPathConnectedSpace {v : EuclideanSpace ℝ (Fin 3) | v 0 = 0} := (convex_hyperplane
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear 0).locallyPathConnectedSpace
  let ν : HalfSpaceEdge ≃ₜ {v : EuclideanSpace ℝ (Fin 3) | v 0 = 0} :=
    { toFun := fun q => ⟨q.1.val, q.2⟩
      invFun := fun v => ⟨⟨v.1, v.2.ge⟩, v.2⟩
      left_inv := fun q => rfl
      right_inv := fun v => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : LocallyPathConnectedSpace HalfSpaceEdge := ν.isOpenEmbedding.locallyPathConnectedSpace
  choose e he using fun x : X => (hπ x)
  choose c hc _ _ using fun y => exists_boundaryChart hπ (x₁ := x₁) y
    ((e y).trans (chartAt (EuclideanHalfSpace 3) (e y y)))
    ⟨(he y).1, mem_chart_source _ _⟩
  let _ : ChartedSpace HalfSpaceEdge ↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) :=
    { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := fun y => ⟨y, rfl⟩ }
  exact ChartedSpace.locallyPathConnectedSpace HalfSpaceEdge _

variable [IsManifold (𝓡∂ 3) ∞ N] {f g : C(N, Circle)}

/-- The restriction of the lift of a transverse pair to a component of the boundary is regular,
and meets each corner in isolated points. -/
theorem IsTransversePair.isRegular_boundary (h : IsTransversePair f g) (hπ : IsLocalHomeomorph π')
    (τ : C(X, ℝ × ℝ)) (hf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
    (hg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) (x₁ : X) :
    let τE : C(↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁), ℝ × ℝ) :=
      τ.comp ⟨Subtype.val, continuous_subtype_val⟩
    Grid.IsRegular τE ∧ ∀ z, DiscreteTopology ↥(τE ⁻¹' {corner z}) := by
  intro τE
  refine ⟨isRegular_of_forall_exists_chart (j := fun q : HalfSpaceEdge => q.1.val)
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    (by
      rw [range_boundary_val]
      exact convex_hyperplane
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear 0)
    fun y => ?_, fun z => discreteTopology_iff_isOpen_singleton.2 fun y => ?_⟩
  · obtain ⟨e, hxe, hsq, hco, hsd⟩ := h.exists_gridChart hπ τ hf hg y.1
    obtain ⟨c, hyc, hy0, hc⟩ := exists_boundaryChart hπ y e hxe
    refine ⟨c, hyc, fun i => ?_, fun z => ?_, fun i z hz hi => ?_⟩
    · obtain ⟨C, hC, hCs⟩ := hsq i
      exact ⟨C, hC, fun w hw => (hc w hw).2.symm ▸ hCs w.1 (hc w hw).1⟩
    · obtain ⟨C, hC, hCs⟩ := hco z
      exact ⟨C, hC, fun w hw => (hc w hw).2.symm ▸ hCs w.1 (hc w hw).1⟩
    · obtain ⟨C, hC, hcl, hCs⟩ := hsd i z hz hi
      refine ⟨C, hC, ?_, fun w hw => (hc w hw).2.symm ▸ hCs w.1 (hc w hw).1⟩
      show (c y).1.val ∈ _
      rw [(hc y hyc).2]
      refine closure_mono ?_ hcl
      rintro v ⟨⟨hvC, -⟩, hv⟩
      exact ⟨hvC, range_boundary_val ▸ (show v 0 = 0 from hv.trans hy0)⟩
  · obtain ⟨e, i, k, hxe, hik, hi, hk, he⟩ := h.exists_cornerChart hπ τ hf hg (x := y.1.1) y.2
    obtain ⟨c, hyc, -, hc⟩ := exists_boundaryChart hπ y.1 e hxe
    suffices ({y} : Set ↥(τE ⁻¹' {corner z})) = Subtype.val ⁻¹' c.source by
      rw [this]; exact c.open_source.preimage continuous_subtype_val
    refine Subset.antisymm (singleton_subset_iff.2 hyc) fun w hw => Subtype.ext ?_
    refine c.injOn hw hyc (Subtype.ext (Subtype.ext (PiLp.ext fun l => ?_)))
    obtain ⟨wi, wk⟩ := (he w.1 (hc _ hw).1).1 w.2
    obtain ⟨yi, yk⟩ := (he y.1 (hc _ hyc).1).1 y.2
    rw [← (hc _ hw).2] at wi wk
    rw [← (hc _ hyc).2] at yi yk
    have : l = 0 ∨ l = i ∨ l = k :=
      (show ∀ a b c : Fin 3, b ≠ c → b ≠ 0 → c ≠ 0 → a = 0 ∨ a = b ∨ a = c by decide)
        l i k hik hi hk
    rcases this with rfl | rfl | rfl
    · rw [(c w).2, (c y).2]
    · rw [wi, yi]
    · rw [wk, yk]

/-- **On a simply connected component of the boundary all levels retract when those of weights
one and one do.** -/
theorem IsTransversePair.isRetractOf_boundary_level_of_one_one (h : IsTransversePair f g)
    [SecondCountableTopology X] [T2Space X] [NormalSpace X] (hπ : IsLocalHomeomorph π')
    (τ : C(X, ℝ × ℝ)) (hf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
    (hg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) {x₁ : X}
    [SimplyConnectedSpace ↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁)]
    {Φ : Flow ℝ X} {δ α : ℝ} (hα : 0 < α) (hfst : ∀ x, IsRising δ α fun s => (τ (Φ s x)).1)
    (hsnd : ∀ x, IsRising δ α fun s => (τ (Φ s x)).2) {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2)
    (hwδ : w < δ) (h11 : ∀ c : ℤ, (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ ∩
      {x | heightFn τ hw hw' 1 1 x = c + 1 / 2}).IsRetractOf
        (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {t : ℝ} {c : ℤ}
    (ht : t ∈ Ioo ((c : ℝ) - 1 + (p + q) / 2) (c + (p + q) / 2)) :
    (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ ∩
      {x | heightFn τ hw hw' p q x = t}).IsRetractOf
        (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) := by
  set E := connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ with hEdef
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  have := locallyPathConnectedSpace_component_boundary hπ x₁
  -- the flow keeps the component
  have hinv : IsInvariant Φ E := fun s x hx => by
    have horb : range (fun s => Φ s x) ⊆ π' ⁻¹' (𝓡∂ 3).boundary N := by
      rintro _ ⟨s, rfl⟩
      rw [preimage_boundary_eq hπ, ← TopManifold.preimage_boundary (Φ.toHomeomorph s).symm,
        mem_preimage, Flow.toHomeomorph_symm_apply, ← Φ.map_add, neg_add_cancel,
        Φ.map_zero_apply, ← preimage_boundary_eq hπ]
      exact connectedComponentIn_subset _ _ hx
    rw [hEdef, connectedComponentIn_eq hx]
    exact (isPreconnected_range (Φ.continuous continuous_id continuous_const))
      |>.subset_connectedComponentIn ⟨0, Φ.map_zero_apply x⟩ horb ⟨s, rfl⟩
  let ΦE : Flow ℝ E := Φ.restrict hinv
  let τE : C(↥E, ℝ × ℝ) := τ.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨hreg, hdisc⟩ := h.isRegular_boundary hπ τ hf hg x₁
  -- retracts of the component are retracts of the subspace
  have hsub : ∀ A : Set X, (E ∩ A).IsRetractOf E ↔
      ((Subtype.val : ↥E → X) ⁻¹' A).IsRetractOf univ := fun A => by
    constructor
    · rintro ⟨-, r, hr, hrm, hre⟩
      refine ⟨subset_univ _, fun y => ⟨r y, (hrm y.2).1⟩, Continuous.continuousOn ?_,
        fun y _ => (hrm y.2).2, fun y hy => Subtype.ext (hre ⟨y.2, hy⟩)⟩
      exact (continuousOn_iff_continuous_domRestrict.1 hr).subtype_mk _
    · rintro ⟨-, r, hr, hrm, hre⟩
      classical
      let r' : X → X := fun x => if hx : x ∈ E then (r ⟨x, hx⟩).1 else x
      have hr' : E.domRestrict r' = fun y => (r y).1 := funext fun y => dif_pos y.2
      refine ⟨inter_subset_left, r', ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict, hr']
        exact continuous_subtype_val.comp (continuousOn_univ.1 hr)
      · rw [show r' x = _ from dif_pos hx]
        exact ⟨(r ⟨x, hx⟩).2, hrm (mem_univ _)⟩
      · rw [show r' x = _ from dif_pos hx.1]
        exact congrArg Subtype.val (hre (x := ⟨x, hx.1⟩) hx.2)
  have hstair : ∀ c : ℤ, (staircase τE 1 1 c).IsRetractOf univ := fun c =>
    (isRetractOf_level_iff_isRetractOf_staircase (τ := τE) (Φ := ΦE) hα (fun x => hfst x.1)
      (fun x => hsnd x.1) hw hw' hwδ one_pos one_pos (t := c + 1 / 2) (c := c)
      ⟨by push_cast; linarith, by push_cast; linarith⟩).1 ((hsub _).1 (h11 c))
  have hline : ∀ z y, τE y = corner z →
      TietzeExtension.{u} (connectedComponentIn (τE ⁻¹' {τE y}) y) := fun z y hy => by
    rw [hy]
    have := hdisc z
    have : Unique ↥(connectedComponentIn (τE ⁻¹' {corner z}) y) := by
      rw [connectedComponentIn_eq_image (show y ∈ τE ⁻¹' {corner z} from hy),
        connectedComponent_eq_singleton, image_singleton]
      exact uniqueSingleton _
    infer_instance
  have hend : HasRetractingEnds τE := hasRetractingEnds_of_isRetractOf_staircase hreg hline hstair
  have := hreg.locallyConnectedSpace_square
  exact (hsub _).2 ((isRetractOf_level_iff_isRetractOf_staircase (τ := τE) (Φ := ΦE) hα
    (fun x => hfst x.1) (fun x => hsnd x.1) hw hw' hwδ hp hq ht).2
      (hend.isRetractOf_staircase hp hq))

end Circle
