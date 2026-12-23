/-
Manifolds with boundary cut out of a boundaryless manifold.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Subdomains of a manifold

A subset `K` of a manifold `M` modelled on `ℝⁿ` is a manifold with boundary as soon as each of
its points lies in a smooth chart of `M` which carries `K` onto the half-space `{z | 0 ≤ z 0}`.
This is the analogue of `Manifold.DomainChart` for an ambient manifold in place of a normed space.

## Main definitions

* `Manifold.SubdomainChart n K`: a chart of `M` which flattens `K`.
* `Manifold.SubdomainChart.chartedSpace h`: the atlas on `K` that such charts give.

## Main results

* `Manifold.SubdomainChart.isManifold`, `Manifold.SubdomainChart.contMDiff_val`.
* `Manifold.SubdomainChart.contMDiffWithinAt_of_comp_val`: maps into `K`.
* `Manifold.SubdomainChart.bijective_mfderiv_val`: the differential of the inclusion.
* `Manifold.SubdomainChart.isBoundaryPoint_iff`, `isInteriorPoint_of_mem_interior`: boundary.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

variable (n) in
/-- A smooth chart of `M` in which the subset `K` is the half-space of nonnegative first
coordinate. -/
structure SubdomainChart (K : Set M) where
  /-- The chart. -/
  toFlat : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡 n) ∞ toFlat toFlat.source
  contMDiffOn_symm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ toFlat.symm toFlat.target
  mem_iff : ∀ x ∈ toFlat.source, x ∈ K ↔ 0 ≤ toFlat x 0

namespace SubdomainChart

variable {K : Set M}

open Classical in
/-- The chart of `K` given by a flattening chart, with a point of `K` as default value. -/
def chart (c : SubdomainChart n K) (p : K) : OpenPartialHomeomorph K (EuclideanHalfSpace n) where
  toFun x := (𝓡∂ n).symm (c.toFlat x)
  invFun y := if hy : y.1 ∈ c.toFlat.target then
    ⟨c.toFlat.symm y.1, (c.mem_iff _ (c.toFlat.map_target hy)).2
      (by rw [c.toFlat.right_inv hy]; exact y.2)⟩ else p
  source := {x | (x : M) ∈ c.toFlat.source}
  target := {y | y.1 ∈ c.toFlat.target}
  map_source' x hx := by
    show (𝓡∂ n) ((𝓡∂ n).symm (c.toFlat x)) ∈ c.toFlat.target
    rw [(𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]
                             exact (c.mem_iff x hx).1 x.2)]
    exact c.toFlat.map_source hx
  map_target' y hy := by
    simp only [mem_ofPred_eq] at hy ⊢
    rw [dif_pos hy]
    exact c.toFlat.map_target hy
  left_inv' x hx := by
    have e : ((𝓡∂ n).symm (c.toFlat x)).1 = c.toFlat x :=
      (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]
                           exact (c.mem_iff x hx).1 x.2)
    rw [dif_pos (show ((𝓡∂ n).symm (c.toFlat x)).1 ∈ c.toFlat.target by
      rw [e]; exact c.toFlat.map_source hx)]
    exact Subtype.ext ((congrArg c.toFlat.symm e).trans (c.toFlat.left_inv hx))
  right_inv' y hy := by
    simp only [mem_ofPred_eq] at hy
    rw [dif_pos hy]
    show (𝓡∂ n).symm (c.toFlat (c.toFlat.symm y.1)) = y
    rw [c.toFlat.right_inv hy]
    exact (𝓡∂ n).left_inv y
  open_source := c.toFlat.open_source.preimage continuous_subtype_val
  open_target := c.toFlat.open_target.preimage continuous_subtype_val
  continuousOn_toFun := (𝓡∂ n).continuous_symm.comp_continuousOn
    (c.toFlat.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (c.toFlat.continuousOn_symm.comp continuous_subtype_val.continuousOn
      fun _ hy => hy).congr fun y hy => ?_
    simp only [Function.comp_apply]
    rw [dif_pos (show y.1 ∈ c.toFlat.target from hy)]

omit [IsManifold (𝓡 n) ∞ M] in
/-- On its domain the chart is the flattening chart. -/
theorem chart_apply (c : SubdomainChart n K) (p : K) {x : K} (hx : (x : M) ∈ c.toFlat.source) :
    (𝓡∂ n) (c.chart p x) = c.toFlat x :=
  (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]
                       exact (c.mem_iff x hx).1 x.2)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The inverse of the chart is the inverse of the flattening chart. -/
theorem chart_symm_val (c : SubdomainChart n K) (p : K) {y : EuclideanHalfSpace n}
    (hy : y.1 ∈ c.toFlat.target) : ((c.chart p).symm y : M) = c.toFlat.symm y.1 := by
  simp [chart, hy]

variable (h : ∀ x : K, ∃ c : SubdomainChart n K, (x : M) ∈ c.toFlat.source)

/-- The atlas on `K` of the flattening charts. -/
@[reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace n) K where
  atlas := {e | ∃ (c : SubdomainChart n K) (p : K), e = c.chart p}
  chartAt x := (h x).choose.chart x
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas x := ⟨(h x).choose, x, rfl⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The atlas of the flattening charts is smooth. -/
theorem isManifold :
    letI := chartedSpace h
    IsManifold (𝓡∂ n) ∞ K := by
  let _ := chartedSpace h
  refine isManifold_of_contDiffOn (𝓡∂ n) ∞ K ?_
  rintro e e' ⟨c, p, rfl⟩ ⟨c', p', rfl⟩
  have hs : ContDiffOn ℝ ∞ (c'.toFlat ∘ c.toFlat.symm)
      (c.toFlat.target ∩ c.toFlat.symm ⁻¹' c'.toFlat.source) :=
    contMDiffOn_iff_contDiffOn.1
      (c'.contMDiffOn.comp (c.contMDiffOn_symm.mono inter_subset_left) fun z hz => hz.2)
  have key : ∀ z ∈ (𝓡∂ n).symm ⁻¹' ((c.chart p).symm.trans (c'.chart p')).source ∩
      range (𝓡∂ n), ((𝓡∂ n).symm z).1 = z ∧ z ∈ c.toFlat.target ∧
        c.toFlat.symm z ∈ c'.toFlat.source := by
    rintro z ⟨⟨hz1, hz2⟩, hzr⟩
    have he : ((𝓡∂ n).symm z).1 = z := (𝓡∂ n).right_inv hzr
    have h1 : ((𝓡∂ n).symm z).1 ∈ c.toFlat.target := hz1
    have h2 : ((c.chart p).symm ((𝓡∂ n).symm z) : M) ∈ c'.toFlat.source := hz2
    rw [c.chart_symm_val p h1, he] at h2
    exact ⟨he, he ▸ h1, h2⟩
  refine (hs.mono fun z hz => ⟨(key z hz).2.1, (key z hz).2.2⟩).congr fun z hz => ?_
  obtain ⟨he, h1, h2⟩ := key z hz
  have hy : ((𝓡∂ n).symm z).1 ∈ c.toFlat.target := he.symm ▸ h1
  show (𝓡∂ n) (c'.chart p' ((c.chart p).symm ((𝓡∂ n).symm z))) = c'.toFlat (c.toFlat.symm z)
  rw [c'.chart_apply p' (by rw [c.chart_symm_val p hy, he]; exact h2), c.chart_symm_val p hy, he]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The inclusion of `K` is smooth. -/
theorem contMDiff_val :
    letI := chartedSpace h
    ContMDiff (𝓡∂ n) (𝓡 n) ∞ (Subtype.val : K → M) := by
  let _ := chartedSpace h
  have : IsManifold (𝓡∂ n) ∞ K := isManifold h
  intro x
  set c := (h x).choose
  have hxs : (x : M) ∈ c.toFlat.source := (h x).choose_spec
  have hext : ∀ y : K, extChartAt (𝓡∂ n) x y = (𝓡∂ n) (c.chart x y) := fun y => rfl
  have h1 : ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ (extChartAt (𝓡∂ n) x) x := contMDiffAt_extChartAt
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.toFlat.symm (extChartAt (𝓡∂ n) x x) := by
    rw [hext, c.chart_apply x hxs]
    exact c.contMDiffOn_symm.contMDiffAt (c.toFlat.open_target.mem_nhds (c.toFlat.map_source hxs))
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (c.toFlat.open_source.mem_nhds hxs)] with y hy
  rw [Function.comp_apply, hext, c.chart_apply x hy, c.toFlat.left_inv hy]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A map into `K` is smooth within a set as soon as it is so as a map into `M`. -/
theorem contMDiffWithinAt_of_comp_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H' X] {f : X → K} {s : Set X} {x : X}
    (hf : ContMDiffWithinAt J (𝓡 n) ∞ ((Subtype.val : K → M) ∘ f) s x) :
    letI := chartedSpace h
    ContMDiffWithinAt J (𝓡∂ n) ∞ f s x := by
  let _ := chartedSpace h
  rw [contMDiffWithinAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hf.continuousWithinAt, ?_⟩
  set c := (h (f x)).choose
  have hxs : (f x : M) ∈ c.toFlat.source := (h (f x)).choose_spec
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.toFlat (f x : M) :=
    c.contMDiffOn.contMDiffAt (c.toFlat.open_source.mem_nhds hxs)
  refine (h2.comp_contMDiffWithinAt x hf).congr_of_eventuallyEq ?_ (c.chart_apply (f x) hxs)
  filter_upwards [hf.continuousWithinAt.eventually (c.toFlat.open_source.mem_nhds hxs)] with y hy
  exact c.chart_apply (f x) hy

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of the inclusion is bijective. -/
theorem bijective_mfderiv_val (x : K) :
    letI := chartedSpace h
    Function.Bijective (mfderiv (𝓡∂ n) (𝓡 n) (Subtype.val : K → M) x) := by
  let _ := chartedSpace h
  have : IsManifold (𝓡∂ n) ∞ K := isManifold h
  have : IsManifold (𝓡∂ n) 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  set c := (h x).choose
  have hxs : (x : M) ∈ c.toFlat.source := (h x).choose_spec
  have hval : MDifferentiableAt (𝓡∂ n) (𝓡 n) (Subtype.val : K → M) x :=
    (contMDiff_val h x).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt (𝓡 n) (𝓡 n) c.toFlat (x : M) :=
    (c.contMDiffOn.contMDiffAt (c.toFlat.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
  have heq : (extChartAt (𝓡∂ n) x : K → EuclideanSpace ℝ (Fin n)) =ᶠ[𝓝 x]
      c.toFlat ∘ (Subtype.val : K → M) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (c.toFlat.open_source.mem_nhds hxs)] with y hy
    exact c.chart_apply x hy
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ n) (mem_extChartAt_source x)
  have hcomp : mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) x) x =
      (mfderiv (𝓡 n) (𝓡 n) c.toFlat (x : M)).comp
        (mfderiv (𝓡∂ n) (𝓡 n) (Subtype.val : K → M) x) := by
    rw [heq.mfderiv_eq]
    exact mfderiv_comp x hG hval
  have hi : Function.Injective (mfderiv (𝓡∂ n) (𝓡 n) (Subtype.val : K → M) x) := fun v w hvw => by
    apply A.injective
    have h3 : ∀ u, A u = mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) x) x u :=
      fun u => by rw [← hA]; rfl
    rw [h3, h3, hcomp]
    exact congrArg (mfderiv (𝓡 n) (𝓡 n) c.toFlat (x : M)) hvw
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) (x : M)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hd : Module.finrank ℝ (TangentSpace (𝓡∂ n) x) =
      Module.finrank ℝ (TangentSpace (𝓡 n) (x : M)) := rfl
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- A point of `K` is a boundary point exactly when a flattening chart puts it on the edge. -/
theorem isBoundaryPoint_iff (c : SubdomainChart n K) (x : K)
    (hx : (x : M) ∈ c.toFlat.source) :
    letI := chartedSpace h
    (𝓡∂ n).IsBoundaryPoint x ↔ c.toFlat x 0 = 0 := by
  let _ := chartedSpace h
  have : IsManifold (𝓡∂ n) ∞ K := isManifold h
  have : IsManifold (𝓡∂ n) 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have h0 : 0 ≤ c.toFlat x 0 := (c.mem_iff x hx).1 x.2
  have he : (c.chart x).extend (𝓡∂ n) x = c.toFlat x := c.chart_apply x hx
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    (𝓡∂ n).isInteriorPoint_iff_of_mem_atlas one_ne_zero (e := c.chart x)
      (show c.chart x ∈ {e | ∃ (c : SubdomainChart n K) (p : K), e = c.chart p} from ⟨c, x, rfl⟩)
      hx,
    OpenPartialHomeomorph.extend_target, interior_inter,
    interior_range_modelWithCornersEuclideanHalfSpace, he]
  refine ⟨fun hni => le_antisymm (le_of_not_gt fun hpos => hni ⟨?_, hpos⟩) h0, ?_⟩
  · rw [((c.chart x).open_target.preimage (𝓡∂ n).continuous_symm).interior_eq, mem_preimage,
      ← he]
    show (𝓡∂ n).symm ((𝓡∂ n) (c.chart x x)) ∈ _
    rw [(𝓡∂ n).left_inv]
    exact (c.chart x).map_source hx
  · exact fun e hi => absurd hi.2 (by simp [e])

omit [IsManifold (𝓡 n) ∞ M] in
/-- An interior point of `K` in `M` is an interior point of the manifold `K`. -/
theorem isInteriorPoint_of_mem_interior {x : K} (hx : (x : M) ∈ interior K) :
    letI := chartedSpace h
    (𝓡∂ n).IsInteriorPoint x := by
  let _ := chartedSpace h
  refine ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => ?_
  obtain ⟨c, hc⟩ := h x
  have h0 : c.toFlat x 0 = 0 := (isBoundaryPoint_iff h c x hc).1 hb
  set z : ℝ → EuclideanSpace ℝ (Fin n) := fun t => c.toFlat x - t • EuclideanSpace.single 0 1
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (c.toFlat x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp [z])).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, htt, htK⟩ := (eventually_mem_nhdsWithin.and
    ((hz.eventually (c.toFlat.open_target.mem_nhds (c.toFlat.map_source hc))).and
      ((((c.toFlat.continuousAt_symm (c.toFlat.map_source hc)).tendsto.comp hz).eventually
        (isOpen_interior.mem_nhds (by rwa [c.toFlat.left_inv hc])))))).exists
  have h1 : 0 ≤ z t 0 := by
    have := (c.mem_iff _ (c.toFlat.map_target htt)).1 (interior_subset htK)
    rwa [c.toFlat.right_inv htt] at this
  simp [z, h0] at h1
  exact absurd h1 (not_le.2 (mem_Ioi.1 ht))

/-- A chart of `M` shifted into the open half-space flattens `K` near each of its interior
points. -/
theorem exists_of_mem_interior {x : M} (hx : x ∈ interior K) :
    ∃ c : SubdomainChart n K, x ∈ c.toFlat.source := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  set b : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 - e x with hb
  let T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.addRight b
  set U : Set M := interior K ∩ (e.source ∩ e ⁻¹' {z | 0 < (z + b) 0}) with hU
  have hUo : IsOpen U := isOpen_interior.inter (e.isOpen_inter_preimage
    (isOpen_lt continuous_const (by fun_prop)))
  refine ⟨⟨(e.trans T.toOpenPartialHomeomorph).restrOpen U hUo, ?_, ?_, ?_⟩, ?_⟩
  · have h1 : ContMDiff (𝓡 n) (𝓡 n) ∞ fun z => z + b := (contDiff_id.add contDiff_const).contMDiff
    exact h1.comp_contMDiffOn ((contMDiffOn_chart (x := x)).mono fun y hy => hy.1.1)
  · have h1 : ContMDiff (𝓡 n) (𝓡 n) ∞ fun z => z + -b := (contDiff_id.add contDiff_const).contMDiff
    exact (contMDiffOn_chart_symm (x := x)).comp h1.contMDiffOn fun y hy => hy.1.2
  · intro y hy
    exact ⟨fun _ => (le_of_lt hy.2.2.2 : 0 ≤ (e y + b) 0), fun _ => interior_subset hy.2.1⟩
  · refine ⟨⟨mem_chart_source _ x, trivial⟩, hx, mem_chart_source _ x, ?_⟩
    simp [hb, e]

end SubdomainChart

end Manifold
