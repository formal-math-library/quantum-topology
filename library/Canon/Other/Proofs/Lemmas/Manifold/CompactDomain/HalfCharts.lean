import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Subsets cut out by half-space charts

A subset of a manifold that is, in a smooth chart round each of its points, the half where the
first coordinate is not negative is a manifold with boundary, smoothly included, whose interior
points are the interior points of the subset.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {L : Set M}

open scoped Classical in
/-- A chart in which a subset is the upper half, restricted to the subset. -/
def halfChart (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (p : L)
    (h : ∀ y ∈ e.source, y ∈ L ↔ 0 ≤ e y 0) :
    OpenPartialHomeomorph L (EuclideanHalfSpace n) where
  toFun y := (𝓡∂ n).symm (e y)
  invFun q := if hq : e.symm q.val ∈ L then ⟨e.symm q.val, hq⟩ else p
  source := Subtype.val ⁻¹' e.source
  target := Subtype.val ⁻¹' e.target
  map_source' y hy := by
    have hr : e y ∈ range (𝓡∂ n) := by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact (h y hy).1 y.2
    show ((𝓡∂ n).symm (e y)).val ∈ e.target
    rw [show ((𝓡∂ n).symm (e y)).val = e y from (𝓡∂ n).right_inv hr]
    exact e.map_source hy
  map_target' q hq := by
    have hL : e.symm q.val ∈ L := (h _ (e.map_target hq)).2 (by rw [e.right_inv hq]; exact q.2)
    simp only [dif_pos hL, mem_preimage]
    exact e.map_target hq
  left_inv' y hy := by
    have hr : e y ∈ range (𝓡∂ n) := by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact (h y hy).1 y.2
    have hv : e.symm ((𝓡∂ n).symm (e y)).val = (y : M) := by
      rw [show ((𝓡∂ n).symm (e y)).val = e y from (𝓡∂ n).right_inv hr, e.left_inv hy]
    have hL : e.symm ((𝓡∂ n).symm (e y)).val ∈ L := by rw [hv]; exact y.2
    simp only [dif_pos hL]
    exact Subtype.ext hv
  right_inv' q hq := by
    have hL : e.symm q.val ∈ L := (h _ (e.map_target hq)).2 (by rw [e.right_inv hq]; exact q.2)
    simp only [dif_pos hL, e.right_inv hq]
    exact (𝓡∂ n).left_inv q
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := (𝓡∂ n).continuous_symm.comp_continuousOn
    (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy)
  continuousOn_invFun := by
    refine Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 ?_
    refine (e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ hq => hq).congr
      fun q hq => ?_
    have hL : e.symm q.val ∈ L := (h _ (e.map_target hq)).2 (by rw [e.right_inv hq]; exact q.2)
    simp only [Function.comp_apply, dif_pos hL]

open scoped Classical in
/-- A subset that is the upper half in a smooth chart round each of its points is a manifold with
boundary, smoothly included, whose interior points are the interior points of the subset, and
any retraction onto it is smooth within the subset. -/
theorem exists_isManifold_of_halfCharts
    (h : ∀ x ∈ L, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source ∧
      ContMDiffOn I (𝓡 n) ∞ e e.source ∧ ContMDiffOn (𝓡 n) I ∞ e.symm e.target ∧
      ∀ y ∈ e.source, y ∈ L ↔ 0 ≤ e y 0) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace n) L, IsManifold (𝓡∂ n) ∞ L ∧
      ContMDiff (𝓡∂ n) I ∞ (Subtype.val : L → M) ∧
      (∀ x : L, (𝓡∂ n).IsInteriorPoint x ↔ (x : M) ∈ interior L) ∧
      ∀ r : M → L, (∀ x : L, r x = x) → ContMDiffOn I (𝓡∂ n) ∞ r L := by
  choose e hes hsm hsymm hiff using fun x : L => h x x.2
  let c : L → OpenPartialHomeomorph L (EuclideanHalfSpace n) := fun x => halfChart (e x) x (hiff x)
  let cs : ChartedSpace (EuclideanHalfSpace n) L :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun x => hes x
      chart_mem_atlas := fun x => mem_range_self x }
  have hM : IsManifold (𝓡∂ n) ∞ L := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hT : ContDiffOn ℝ ∞ (e b ∘ (e a).symm) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      contMDiffOn_iff_contDiffOn.1 ((hsm b).comp ((hsymm a).mono inter_subset_left)
        inter_subset_right)
    have hmem : ∀ z ∈ (𝓡∂ n).symm ⁻¹' ((c a).symm ≫ₕ c b).source ∩ range (𝓡∂ n),
        ((c a).symm ((𝓡∂ n).symm z) : M) = (e a).symm z ∧
          z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source := by
      rintro z ⟨⟨hz, hzb⟩, hzr⟩
      have hz' : z ∈ (e a).target := by
        have : ((𝓡∂ n).symm z).val ∈ (e a).target := hz
        rwa [show ((𝓡∂ n).symm z).val = z from (𝓡∂ n).right_inv hzr] at this
      have hL : (e a).symm ((𝓡∂ n).symm z).val ∈ L := by
        rw [show ((𝓡∂ n).symm z).val = z from (𝓡∂ n).right_inv hzr]
        refine (hiff a _ ((e a).map_target hz')).2 ?_
        rw [(e a).right_inv hz']
        rwa [range_modelWithCornersEuclideanHalfSpace] at hzr
      have hv : ((c a).symm ((𝓡∂ n).symm z) : M) = (e a).symm z := by
        show ((dite _ _ _ : L) : M) = _
        rw [dif_pos hL]
        exact congrArg (e a).symm ((𝓡∂ n).right_inv hzr)
      refine ⟨hv, hz', ?_⟩
      show (e a).symm z ∈ (e b).source
      rw [← hv]
      exact hzb
    refine (hT.mono fun z hz => (hmem z hz).2).congr fun z hz => ?_
    obtain ⟨hv, -, hzb⟩ := hmem z hz
    show (𝓡∂ n) ((𝓡∂ n).symm (e b ((c a).symm ((𝓡∂ n).symm z) : M))) = e b ((e a).symm z)
    rw [hv, (𝓡∂ n).right_inv]
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (hiff b _ hzb).1 (hv ▸ ((c a).symm ((𝓡∂ n).symm z)).2)
  refine ⟨cs, hM, fun x => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun r hr y hy => ?_⟩
  · refine (ContMDiffOn.contMDiffAt ?_ ((c x).open_source.mem_nhds (hes x)))
    have hmodel : ContMDiffOn (𝓡∂ n) (𝓡 n) ∞ (fun y => (𝓡∂ n) (c x y)) (c x).source :=
      (𝓡∂ n).contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := x))
    have hr : ∀ y ∈ (c x).source, (𝓡∂ n) (c x y) = e x y := fun y hy =>
      (𝓡∂ n).right_inv (by
        rw [range_modelWithCornersEuclideanHalfSpace]; exact (hiff x y hy).1 y.2)
    exact ((hsymm x).comp hmodel fun y hy => by
      show (𝓡∂ n) (c x y) ∈ (e x).target
      rw [hr y hy]
      exact (e x).map_source hy).congr fun y hy => by
        show (y : M) = (e x).symm ((𝓡∂ n) (c x y))
        rw [hr y hy, (e x).left_inv hy]
  · have hx' : ((𝓡∂ n).symm (e x x) : EuclideanHalfSpace n).val ∈ interior (range (𝓡∂ n)) := hx
    rw [interior_range_modelWithCornersEuclideanHalfSpace,
      show ((𝓡∂ n).symm (e x x)).val = e x x from (𝓡∂ n).right_inv (by
        rw [range_modelWithCornersEuclideanHalfSpace]; exact (hiff x x (hes x)).1 x.2)] at hx'
    have hO : IsOpen ((e x).source ∩ e x ⁻¹' {z | 0 < z 0}) :=
      (e x).continuousOn.isOpen_inter_preimage (e x).open_source
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
    exact mem_interior.2 ⟨_, fun y hy => (hiff x y hy.1).2
      (le_of_lt (show 0 < e x y 0 from hy.2)), hO,
      hes x, hx'⟩
  · have he0 : e x x ∈ range (𝓡∂ n) := by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact (hiff x x (hes x)).1 x.2
    show ((𝓡∂ n).symm (e x x) : EuclideanHalfSpace n).val ∈ interior (range (𝓡∂ n))
    rw [show ((𝓡∂ n).symm (e x x)).val = e x x from (𝓡∂ n).right_inv he0,
      interior_range_modelWithCornersEuclideanHalfSpace]
    by_contra h0
    have h0' : e x x 0 = 0 := le_antisymm (not_lt.1 h0) ((hiff x x (hes x)).1 x.2)
    have hW : IsOpen (e x '' ((e x).source ∩ interior L)) :=
      (e x).isOpen_image_of_subset_source ((e x).open_source.inter isOpen_interior)
        inter_subset_left
    have hline : Continuous fun t : ℝ => e x x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ) :=
      by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hline) 0
      (show e x x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈
          e x '' ((e x).source ∩ interior L) by
        rw [zero_smul, add_zero]; exact ⟨x, ⟨hes x, hx⟩, rfl⟩)
    obtain ⟨y, ⟨hys, hy⟩, hye⟩ := hball (show -(δ / 2) ∈ Metric.ball (0 : ℝ) δ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
      linarith)
    have := (hiff x y hys).1 (interior_subset hy)
    rw [hye] at this
    simp [h0'] at this
    linarith
  · set x : L := ⟨y, hy⟩
    have hcont : ContinuousWithinAt r L y := by
      refine ContinuousOn.continuousWithinAt ?_ hy
      rw [Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
      exact continuousOn_id.congr fun z hz => congrArg Subtype.val (hr ⟨z, hz⟩)
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont, ((hsm x).contMDiffAt
      ((e x).open_source.mem_nhds (hes x))).contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hy⟩
    filter_upwards [nhdsWithin_le_nhds ((e x).open_source.mem_nhds (hes x)),
      self_mem_nhdsWithin] with z hz hzL
    show (𝓡∂ n) (c (r y) (r z)) = e x z
    rw [hr ⟨z, hzL⟩, hr x]
    exact (𝓡∂ n).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hiff x z hz).1 hzL)

end Canon
