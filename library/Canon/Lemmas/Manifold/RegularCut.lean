/-
Pieces of a manifold with boundary cut out along regular levels in the interior.
-/
import Canon.Lemmas.Manifold.RegularSublevelChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Cutting a manifold with boundary along regular levels

A subset `K` of a manifold `M` with boundary which, near each of its points, is either everything
or the set where a smooth function is nonnegative, with nonzero differential at its zero and the
point in the interior of `M`, is again a manifold with boundary.  Its boundary consists of the
boundary points of `M` in it and of the points of which it is no neighbourhood.  This is the
analogue of `Manifold.SubdomainChart` for an ambient manifold with boundary.

## Main definitions

* `Manifold.PieceChart I J K`: a parametrisation of an open piece of `K`.

## Main results

* `Manifold.exists_manifold_cut`: the manifold with boundary.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section PieceChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A parametrisation of the piece `K ∩ source` of the subset `K` of a manifold by the part of
the open set `domain` in the range of the model `I`, smooth up to the edge, with a smooth
retraction. -/
structure PieceChart (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (K : Set M) where
  /-- The open subset of the manifold in which `K` is parametrised. -/
  source : Set M
  /-- The open set of parameters. -/
  domain : Set E
  /-- The retraction onto the parameters. -/
  coord : M → E
  /-- The parametrisation. -/
  param : E → M
  isOpen_source : IsOpen source
  isOpen_domain : IsOpen domain
  contMDiffOn_coord : ContMDiffOn J 𝓘(ℝ, E) ∞ coord source
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, E) J ∞ param (domain ∩ range I)
  coord_mem : ∀ x ∈ K ∩ source, coord x ∈ domain ∩ range I
  param_mem : ∀ z ∈ domain ∩ range I, param z ∈ K ∩ source
  param_coord : ∀ x ∈ K ∩ source, param (coord x) = x
  coord_param : ∀ z ∈ domain ∩ range I, coord (param z) = z

namespace PieceChart

variable {I : ModelWithCorners ℝ E H} {K : Set M}

open Classical in
/-- The chart of `K` given by a parametrisation, with a point of `K` as default value. -/
def chart (c : PieceChart I J K) (p : K) : OpenPartialHomeomorph K H where
  toFun x := I.symm (c.coord x)
  invFun y :=
    if h : I y ∈ c.domain then ⟨c.param (I y), (c.param_mem _ ⟨h, mem_range_self y⟩).1⟩ else p
  source := {x | (x : M) ∈ c.source}
  target := {y | I y ∈ c.domain}
  map_source' x hx := by
    show I (I.symm (c.coord x)) ∈ c.domain
    rw [I.right_inv (c.coord_mem x ⟨x.2, hx⟩).2]
    exact (c.coord_mem x ⟨x.2, hx⟩).1
  map_target' y hy := by
    simp only [mem_ofPred_eq] at hy ⊢
    rw [dif_pos hy]
    exact (c.param_mem _ ⟨hy, mem_range_self y⟩).2
  left_inv' x hx := by
    have h := c.coord_mem x ⟨x.2, hx⟩
    have hI : I (I.symm (c.coord x)) = c.coord x := I.right_inv h.2
    rw [dif_pos (hI.symm ▸ h.1 : I (I.symm (c.coord x)) ∈ c.domain)]
    exact Subtype.ext ((congrArg c.param hI).trans (c.param_coord x ⟨x.2, hx⟩))
  right_inv' y hy := by
    simp only [mem_ofPred_eq] at hy
    rw [dif_pos hy]
    show I.symm (c.coord (c.param (I y))) = y
    rw [c.coord_param _ ⟨hy, mem_range_self y⟩, I.left_inv]
  open_source := c.isOpen_source.preimage continuous_subtype_val
  open_target := c.isOpen_domain.preimage I.continuous
  continuousOn_toFun := I.continuous_symm.comp_continuousOn
    (c.contMDiffOn_coord.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (c.contMDiffOn_param.continuousOn.comp I.continuous.continuousOn
      fun y hy => ⟨hy, mem_range_self y⟩).congr fun y hy => ?_
    simp only [Function.comp_apply]
    rw [dif_pos (show I y ∈ c.domain from hy)]

/-- On its domain the chart is the retraction. -/
theorem chart_apply (c : PieceChart I J K) (p : K) {x : K} (hx : (x : M) ∈ c.source) :
    I (c.chart p x) = c.coord x :=
  I.right_inv (c.coord_mem x ⟨x.2, hx⟩).2

/-- The inverse of the chart is the parametrisation. -/
theorem chart_symm_val (c : PieceChart I J K) (p : K) {z : E} (hz : z ∈ c.domain ∩ range I) :
    ((c.chart p).symm (I.symm z) : M) = c.param z := by
  have h : I (I.symm z) ∈ c.domain := by rw [I.right_inv hz.2]; exact hz.1
  simpa [chart, h] using congrArg c.param (I.right_inv hz.2)

variable (h : ∀ x : K, ∃ c : PieceChart I J K, (x : M) ∈ c.source)

/-- The atlas on `K` of the charts given by parametrisations. -/
@[reducible]
def chartedSpace : ChartedSpace H K where
  atlas := {e | ∃ (c : PieceChart I J K) (p : K), e = c.chart p}
  chartAt x := (h x).choose.chart x
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas x := ⟨(h x).choose, x, rfl⟩

/-- The atlas given by parametrisations is smooth. -/
theorem isManifold :
    letI := chartedSpace h
    IsManifold I ∞ K := by
  let _ := chartedSpace h
  refine isManifold_of_contDiffOn I ∞ K ?_
  rintro e e' ⟨c, p, rfl⟩ ⟨c', p', rfl⟩
  have key : ∀ z ∈ I.symm ⁻¹' ((c.chart p).symm.trans (c'.chart p')).source ∩ range I,
      (z ∈ c.domain ∩ range I) ∧ c.param z ∈ c'.source := by
    rintro z ⟨⟨hz1, hz2⟩, hzr⟩
    have h1 : z ∈ c.domain ∩ range I := by
      have : I (I.symm z) ∈ c.domain := hz1
      rw [I.right_inv hzr] at this
      exact ⟨this, hzr⟩
    refine ⟨h1, ?_⟩
    have : ((c.chart p).symm (I.symm z) : M) ∈ c'.source := hz2
    rwa [c.chart_symm_val p h1] at this
  have hs : ContDiffOn ℝ ∞ (c'.coord ∘ c.param)
      ((c.domain ∩ range I) ∩ c.param ⁻¹' c'.source) :=
    contMDiffOn_iff_contDiffOn.1
      (c'.contMDiffOn_coord.comp (c.contMDiffOn_param.mono inter_subset_left) fun _ hz => hz.2)
  refine (hs.mono fun z hz => ⟨(key z hz).1, (key z hz).2⟩).congr fun z hz => ?_
  obtain ⟨h1, h2⟩ := key z hz
  have hx : (((c.chart p).symm (I.symm z) : K) : M) ∈ c'.source := by
    rwa [c.chart_symm_val p h1]
  show I (c'.chart p' ((c.chart p).symm (I.symm z))) = c'.coord (c.param z)
  rw [c'.chart_apply p' hx, c.chart_symm_val p h1]

/-- The inclusion of `K` is smooth. -/
theorem contMDiff_val :
    letI := chartedSpace h
    ContMDiff I J ∞ (Subtype.val : K → M) := by
  let _ := chartedSpace h
  have : IsManifold I ∞ K := isManifold h
  intro x
  set c := (h x).choose
  have hxs : (x : M) ∈ c.source := (h x).choose_spec
  have hx : c.coord x ∈ c.domain ∩ range I := c.coord_mem x ⟨x.2, hxs⟩
  have he : ∀ y : K, (y : M) ∈ c.source → extChartAt I x y = c.coord y :=
    fun y hy => c.chart_apply x hy
  have hsrc : ∀ᶠ y : K in 𝓝 x, (y : M) ∈ c.source :=
    continuous_subtype_val.continuousAt.eventually (c.isOpen_source.mem_nhds hxs)
  have h2 : ContMDiffWithinAt 𝓘(ℝ, E) J ∞ c.param (c.domain ∩ range I) (extChartAt I x x) := by
    rw [he x hxs]
    exact c.contMDiffOn_param _ hx
  have h3 : ContMDiffWithinAt I J ∞ (c.param ∘ extChartAt I x) {y : K | (y : M) ∈ c.source} x :=
    h2.comp x (contMDiffAt_extChartAt (I := I) (n := ∞) (x := x)).contMDiffWithinAt fun y hy => by
      show extChartAt I x y ∈ _
      rw [he y hy]
      exact c.coord_mem y ⟨y.2, hy⟩
  refine (h3.contMDiffAt hsrc).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with y hy
  rw [Function.comp_apply, he y hy, c.param_coord y ⟨y.2, hy⟩]

/-- A map into `K` is smooth within a set as soon as it is so as a map into the manifold. -/
theorem contMDiffWithinAt_of_comp_val {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H'' X] {f : X → K} {s : Set X} {x : X}
    (hf : ContMDiffWithinAt J' J ∞ ((Subtype.val : K → M) ∘ f) s x) :
    letI := chartedSpace h
    ContMDiffWithinAt J' I ∞ f s x := by
  let _ := chartedSpace h
  rw [contMDiffWithinAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hf.continuousWithinAt, ?_⟩
  set c := (h (f x)).choose
  have hxs : (f x : M) ∈ c.source := (h (f x)).choose_spec
  have h2 : ContMDiffAt J 𝓘(ℝ, E) ∞ c.coord (f x : M) :=
    c.contMDiffOn_coord.contMDiffAt (c.isOpen_source.mem_nhds hxs)
  refine (h2.comp_contMDiffWithinAt x hf).congr_of_eventuallyEq ?_ (c.chart_apply (f x) hxs)
  filter_upwards [hf.continuousWithinAt.eventually (c.isOpen_source.mem_nhds hxs)] with y hy
  exact c.chart_apply (f x) hy

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_val (x : K) :
    letI := chartedSpace h
    Function.Injective (mfderiv I J (Subtype.val : K → M) x) := by
  let _ := chartedSpace h
  have : IsManifold I ∞ K := isManifold h
  have : IsManifold I 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  set c := (h x).choose
  have hxs : (x : M) ∈ c.source := (h x).choose_spec
  have hval : MDifferentiableAt I J (Subtype.val : K → M) x :=
    (contMDiff_val h x).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt J 𝓘(ℝ, E) c.coord (x : M) :=
    (c.contMDiffOn_coord.contMDiffAt (c.isOpen_source.mem_nhds hxs)).mdifferentiableAt (by simp)
  have heq : (extChartAt I x : K → E) =ᶠ[𝓝 x] c.coord ∘ (Subtype.val : K → M) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (c.isOpen_source.mem_nhds hxs)] with y hy
    exact c.chart_apply x hy
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
  have hcomp : mfderiv I 𝓘(ℝ, E) (extChartAt I x) x =
      (mfderiv J 𝓘(ℝ, E) c.coord (x : M)).comp
        (mfderiv I J (Subtype.val : K → M) x) := by
    rw [heq.mfderiv_eq, mfderiv_comp x hG hval]
  intro v w hvw
  apply A.injective
  have h3 : ∀ u, A u = mfderiv I 𝓘(ℝ, E) (extChartAt I x) x u := fun u => by rw [← hA]; rfl
  rw [h3, h3, hcomp]
  exact congrArg (mfderiv J 𝓘(ℝ, E) c.coord (x : M)) hvw

/-- A point is interior exactly when a parametrisation puts it in the interior of the range of
the model. -/
theorem isInteriorPoint_iff (c : PieceChart I J K) (x : K) (hx : (x : M) ∈ c.source) :
    letI := chartedSpace h
    I.IsInteriorPoint x ↔ c.coord x ∈ interior (range I) := by
  let _ := chartedSpace h
  have : IsManifold I ∞ K := isManifold h
  have : IsManifold I 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (e := c.chart x)
    (show c.chart x ∈ {e | ∃ (c : PieceChart I J K) (p : K), e = c.chart p} from ⟨c, x, rfl⟩) hx,
    OpenPartialHomeomorph.extend_target, interior_inter]
  have he : (c.chart x).extend I x = c.coord x := c.chart_apply x hx
  rw [he]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  rw [((c.chart x).open_target.preimage I.continuous_symm).interior_eq, mem_preimage]
  have hc := c.coord_mem x ⟨x.2, hx⟩
  show I (I.symm (c.coord x)) ∈ c.domain
  rw [I.right_inv hc.2]
  exact hc.1

end PieceChart

end PieceChart

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {K : Set M}

/-- Near a point of which it is a neighbourhood, `K` is parametrised by the chart of the
manifold. -/
theorem exists_pieceChart_of_mem_nhds {x : M} (hx : K ∈ 𝓝 x) :
    ∃ c : PieceChart (𝓡∂ n) (𝓡∂ n) K, x ∈ c.source ∧ c.coord = extChartAt (𝓡∂ n) x := by
  set e := chartAt (EuclideanHalfSpace n) x
  set O := e.source ∩ interior K with hO
  have hOo : IsOpen O := e.open_source.inter isOpen_interior
  refine ⟨{
    source := O
    domain := (𝓡∂ n).symm ⁻¹' (e '' O)
    coord := extChartAt (𝓡∂ n) x
    param := (extChartAt (𝓡∂ n) x).symm
    isOpen_source := hOo
    isOpen_domain := (e.isOpen_image_of_subset_source hOo inter_subset_left).preimage
      (𝓡∂ n).continuous_symm
    contMDiffOn_coord := contMDiffOn_extChartAt.mono fun y hy => hy.1
    contMDiffOn_param := (contMDiffOn_extChartAt_symm x).mono ?_
    coord_mem := ?_
    param_mem := ?_
    param_coord := ?_
    coord_param := ?_ },
    ⟨mem_chart_source _ x, mem_interior_iff_mem_nhds.2 hx⟩, rfl⟩
  · rintro z ⟨⟨y, hy, hyz⟩, hzr⟩
    rw [extChartAt_target]
    exact ⟨show (𝓡∂ n).symm z ∈ e.target from hyz ▸ e.map_source hy.1, hzr⟩
  · rintro y ⟨-, hy⟩
    exact ⟨⟨y, hy, ((𝓡∂ n).left_inv _).symm⟩, mem_range_self _⟩
  · rintro z ⟨⟨y, hy, hyz⟩, hzr⟩
    have he : (extChartAt (𝓡∂ n) x).symm z = y := by
      show e.symm ((𝓡∂ n).symm z) = y
      rw [← hyz, e.left_inv hy.1]
    rw [he]
    exact ⟨interior_subset hy.2, hy⟩
  · rintro y ⟨-, hy⟩
    exact (extChartAt (𝓡∂ n) x).left_inv (by rw [extChartAt_source]; exact hy.1)
  · rintro z ⟨⟨y, hy, hyz⟩, hzr⟩
    refine (extChartAt (𝓡∂ n) x).right_inv ?_
    rw [extChartAt_target]
    exact ⟨show (𝓡∂ n).symm z ∈ e.target from hyz ▸ e.map_source hy.1, hzr⟩

/-- Near an interior point at which it is cut out by a regular inequality, `K` is parametrised
with the point on the edge. -/
theorem exists_pieceChart_of_regular {x : M} (hx : (𝓡∂ n).IsInteriorPoint x) {h : M → ℝ}
    {O : Set M} (hO : O ∈ 𝓝 x) (hh : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h O) (h0 : h x = 0)
    (hd : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x ≠ 0) (hK : ∀ y ∈ O, y ∈ K ↔ 0 ≤ h y) :
    ∃ c : PieceChart (𝓡∂ n) (𝓡∂ n) K, x ∈ c.source ∧
      c.coord x ∉ interior (range (𝓡∂ n)) := by
  set φ := extChartAt (𝓡∂ n) x with hφ
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  -- an open set of coordinates over `O`
  obtain ⟨P, hPt, hP, hxP⟩ : ∃ P ⊆ φ.target ∩ φ.symm ⁻¹' interior O, IsOpen P ∧ φ x ∈ P := by
    refine mem_nhds_iff.1 (inter_mem (mem_interior_iff_mem_nhds.1
      ((𝓡∂ n).isInteriorPoint_iff.1 hx)) ?_)
    exact extChartAt_preimage_mem_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hO))
  set g : EuclideanSpace ℝ (Fin n) → ℝ := h ∘ φ.symm with hg
  have hgs : ContDiffOn ℝ ∞ g P :=
    contMDiffOn_iff_contDiffOn.1 ((hh.comp ((contMDiffOn_extChartAt_symm x).mono
      fun z hz => (hPt hz).1) fun z hz => interior_subset (s := O) (hPt hz).2))
  have hgd : fderiv ℝ g (φ x) ≠ 0 := fun e => hd <| by
    have heq : h =ᶠ[𝓝 x] g ∘ φ := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓡∂ n) x).mem_nhds hxs] with y hy
      simp only [hg, Function.comp_apply]
      rw [hφ, (extChartAt (𝓡∂ n) x).left_inv hy]
    have hg1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) g (φ x) :=
      ((hgs.contDiffAt (hP.mem_nhds hxP)).differentiableAt (by simp)).mdifferentiableAt
    have hφ1 : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ x :=
      (contMDiffAt_extChartAt (n := 1)).mdifferentiableAt one_ne_zero
    rw [heq.mfderiv_eq, mfderiv_comp x hg1 hφ1, mfderiv_eq_fderiv, e]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨c, hc⟩ := DomainChart.exists_of_regular (K := {z | 0 ≤ g z})
    (finrank_euclideanSpace_fin (𝕜 := ℝ)) hP hxP hgs hgd fun _ _ => Iff.rfl
  have hgK : ∀ z ∈ P, φ.symm z ∈ K ↔ 0 ≤ g z := fun z hz => hK _ (interior_subset (s := O) (hPt hz).2)
  have hmemP : ∀ y ∈ φ.source, φ y ∈ P → y ∈ K → 0 ≤ g (φ y) := fun y hy hyP hyK => by
    refine (hgK _ hyP).1 ?_
    rwa [φ.left_inv hy]
  refine ⟨{
    source := φ.source ∩ φ ⁻¹' (c.source ∩ P)
    domain := c.domain ∩ c.param ⁻¹' P
    coord := c.coord ∘ φ
    param := φ.symm ∘ c.param
    isOpen_source := isOpen_extChartAt_preimage' _ (c.isOpen_source.inter hP)
    isOpen_domain := c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hP
    contMDiffOn_coord := ?_
    contMDiffOn_param := ?_
    coord_mem := ?_
    param_mem := ?_
    param_coord := ?_
    coord_param := ?_ }, ⟨hxs, hc, hxP⟩, ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.2 c.contDiffOn_coord).comp
      (contMDiffOn_extChartAt.mono fun y hy => by rw [← extChartAt_source (𝓡∂ n)]; exact hy.1)
      fun y hy => hy.2.1
  · exact (contMDiffOn_extChartAt_symm x).comp
      (contMDiffOn_iff_contDiffOn.2 (c.contDiffOn_param.mono fun z hz => hz.1.1))
      fun z hz => (hPt hz.1.2).1
  · rintro y ⟨hyK, hy, hyc, hyP⟩
    have hm : φ y ∈ {z | 0 ≤ g z} ∩ c.source := ⟨hmemP y hy hyP hyK, hyc⟩
    refine ⟨⟨(c.coord_mem _ hm).1, ?_⟩, (c.coord_mem _ hm).2⟩
    show c.param (c.coord (φ y)) ∈ P
    rw [c.param_coord _ hm]
    exact hyP
  · rintro z ⟨⟨hz, hzP⟩, hzr⟩
    have hp := c.param_mem z ⟨hz, hzr⟩
    refine ⟨(hgK _ hzP).2 hp.1, φ.map_target (hPt hzP).1, ?_⟩
    show φ (φ.symm (c.param z)) ∈ c.source ∩ P
    rw [φ.right_inv (hPt hzP).1]
    exact ⟨hp.2, hzP⟩
  · rintro y ⟨hyK, hy, hyc, hyP⟩
    show φ.symm (c.param (c.coord (φ y))) = y
    rw [c.param_coord _ ⟨hmemP y hy hyP hyK, hyc⟩, φ.left_inv hy]
  · rintro z ⟨⟨hz, hzP⟩, hzr⟩
    show c.coord (φ (φ.symm (c.param z))) = z
    rw [φ.right_inv (hPt hzP).1, c.coord_param z ⟨hz, hzr⟩]
  · -- the zero of a regular function is no interior point of its nonnegative set
    intro hi
    have h00 : g (φ x) = 0 := by simp only [hg, Function.comp_apply]; rw [φ.left_inv hxs, h0]
    have hxK : φ x ∈ {z | 0 ≤ g z} := h00.ge
    have hcm := c.coord_mem _ ⟨hxK, hc⟩
    have hmin : IsLocalMin (g ∘ c.param) (c.coord (φ x)) := by
      filter_upwards [c.isOpen_domain.mem_nhds hcm.1, mem_interior_iff_mem_nhds.1 hi]
        with z hz hzr
      show g (c.param (c.coord (φ x))) ≤ g (c.param z)
      rw [c.param_coord _ ⟨hxK, hc⟩, h00]
      exact (c.param_mem z ⟨hz, hzr⟩).1
    have hpar : DifferentiableAt ℝ c.param (c.coord (φ x)) :=
      (c.contDiffOn_param.contDiffAt (c.isOpen_domain.mem_nhds hcm.1)).differentiableAt (by simp)
    have hco : DifferentiableAt ℝ c.coord (φ x) :=
      (c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hc)).differentiableAt (by simp)
    have hgd' : DifferentiableAt ℝ g (φ x) :=
      (hgs.contDiffAt (hP.mem_nhds hxP)).differentiableAt (by simp)
    have hid : (c.coord ∘ c.param) =ᶠ[𝓝 (c.coord (φ x))] id := by
      filter_upwards [c.isOpen_domain.mem_nhds hcm.1, mem_interior_iff_mem_nhds.1 hi]
        with z hz hzr
      exact c.coord_param z ⟨hz, hzr⟩
    have hpx : c.param (c.coord (φ x)) = φ x := c.param_coord _ ⟨hxK, hc⟩
    have hA : (fderiv ℝ c.coord (φ x)).comp (fderiv ℝ c.param (c.coord (φ x))) =
        ContinuousLinearMap.id ℝ _ := by
      have := hid.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (by rw [hpx]; exact hco) hpar, hpx, fderiv_id] at this
      exact this
    have hinj : Function.Injective (fderiv ℝ c.param (c.coord (φ x))) := fun a b hab => by
      have := congrArg (fderiv ℝ c.coord (φ x)) hab
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hA] at this
    have hsurj := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ c.param (c.coord (φ x))).toLinearMap)).1 hinj
    have hz0 := hmin.fderiv_eq_zero
    rw [fderiv_comp _ (by rw [hpx]; exact hgd') hpar, hpx] at hz0
    refine hgd (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, hw⟩ := hsurj v
    have := DFunLike.congr_fun hz0 w
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [show fderiv ℝ c.param (c.coord (φ x)) w = v from hw] at this
    exact this

/-- **Cutting a manifold with boundary.**  A subset which near each of its points is a
neighbourhood or is cut out by a regular inequality at an interior point is a manifold with
boundary: the inclusion is smooth with bijective differentials, its boundary points are the
boundary points of the manifold and the points of which it is no neighbourhood, and maps into it
are smooth if they are so into the manifold. -/
theorem exists_manifold_cut
    (hK : ∀ x ∈ K, K ∈ 𝓝 x ∨ (𝓡∂ n).IsInteriorPoint x ∧ ∃ (h : M → ℝ) (O : Set M), O ∈ 𝓝 x ∧
      ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h O ∧ h x = 0 ∧ mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x ≠ 0 ∧
      ∀ y ∈ O, y ∈ K ↔ 0 ≤ h y) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace n) K) (_ : IsManifold (𝓡∂ n) ∞ K),
      ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (Subtype.val : K → M) ∧
      (∀ x, Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) (Subtype.val : K → M) x)) ∧
      (∀ x : K, (𝓡∂ n).IsBoundaryPoint x ↔ (𝓡∂ n).IsBoundaryPoint (x : M) ∨ K ∉ 𝓝 (x : M)) ∧
      ∀ {E' H' X : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
        {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] {f : X → K}
        {s : Set X} {y : X}, ContMDiffWithinAt J (𝓡∂ n) ∞ ((Subtype.val : K → M) ∘ f) s y →
          ContMDiffWithinAt J (𝓡∂ n) ∞ f s y := by
  have hc : ∀ x : K, ∃ c : PieceChart (𝓡∂ n) (𝓡∂ n) K, (x : M) ∈ c.source := fun x => by
    rcases hK x x.2 with h | ⟨hi, h, O, hO, hh, h0, hd, hiff⟩
    · exact (exists_pieceChart_of_mem_nhds h).imp fun c hc => hc.1
    · exact (exists_pieceChart_of_regular hi hO hh h0 hd hiff).imp fun c hc => hc.1
  let _ := PieceChart.chartedSpace hc
  refine ⟨PieceChart.chartedSpace hc, PieceChart.isManifold hc, PieceChart.contMDiff_val hc,
    fun x => ⟨PieceChart.injective_mfderiv_val hc x, ?_⟩, fun x => ?_, ?_⟩
  · have : FiniteDimensional ℝ (TangentSpace (𝓡∂ n) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    have : FiniteDimensional ℝ (TangentSpace (𝓡∂ n) (x : M)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓡∂ n) (𝓡∂ n) (Subtype.val : K → M) x).toLinearMap) rfl).1
        (PieceChart.injective_mfderiv_val hc x)
  · rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    by_cases hx : K ∈ 𝓝 (x : M)
    · obtain ⟨c, hcx, hcc⟩ := exists_pieceChart_of_mem_nhds (n := n) hx
      rw [PieceChart.isInteriorPoint_iff hc c x hcx, hcc, or_iff_left (not_not.2 hx)]
      exact Iff.rfl
    · rcases hK x x.2 with h | ⟨hi, h, O, hO, hh, h0, hd, hiff⟩
      · exact absurd h hx
      · obtain ⟨c, hcx, hcc⟩ := exists_pieceChart_of_regular hi hO hh h0 hd hiff
        rw [PieceChart.isInteriorPoint_iff hc c x hcx]
        exact iff_of_true hcc (Or.inr hx)
  · intro E' H' X _ _ _ J _ _ f s y hf
    exact PieceChart.contMDiffWithinAt_of_comp_val hc hf

end Manifold

end
