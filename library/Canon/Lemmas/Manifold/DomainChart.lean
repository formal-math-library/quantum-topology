/-
Manifolds with boundary or corners cut out of a normed space.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Domains of a normed space with smooth coordinates

A subset `K` of a normed space `V`, which may be infinite-dimensional, is a manifold modelled on
`I : ModelWithCorners ℝ E H` as soon as near each of its points it is parametrised by the part of
an open subset of `E` in the range of `I`, by a smooth map with a smooth retraction defined on an
open subset of `V`.  The inclusion into `V` then realises it as a smooth domain.

## Main definitions

* `Manifold.DomainChart I K`: such a parametrisation of a piece of `K`.
* `Manifold.DomainChart.chartedSpace h`: the atlas on `K` given by them.
* `Manifold.DomainChart.prod`, `Manifold.DomainChart.congr`, `Manifold.DomainChart.changeModel`:
  products, restriction to an open set where two subsets agree, and change of the model by a
  linear isomorphism.

## Main results

* `Manifold.DomainChart.isManifold`, `Manifold.DomainChart.isSmoothDomain`,
  `Manifold.DomainChart.injective_mfderiv_val`, `Manifold.DomainChart.isInteriorPoint_iff`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A parametrisation of the piece `K ∩ source` of `K` by the part of the open set `domain` of
`E` in the range of the model `I`, smooth, with a smooth retraction. -/
structure DomainChart (I : ModelWithCorners ℝ E H) (K : Set V) where
  /-- The open subset of the space in which `K` is parametrised. -/
  source : Set V
  /-- The open set of parameters. -/
  domain : Set E
  /-- The retraction onto the parameters. -/
  coord : V → E
  /-- The parametrisation. -/
  param : E → V
  isOpen_source : IsOpen source
  isOpen_domain : IsOpen domain
  contDiffOn_coord : ContDiffOn ℝ ∞ coord source
  contDiffOn_param : ContDiffOn ℝ ∞ param domain
  coord_mem : ∀ x ∈ K ∩ source, coord x ∈ domain ∩ range I
  param_mem : ∀ z ∈ domain ∩ range I, param z ∈ K ∩ source
  param_coord : ∀ x ∈ K ∩ source, param (coord x) = x
  coord_param : ∀ z ∈ domain ∩ range I, coord (param z) = z

namespace DomainChart

variable {I : ModelWithCorners ℝ E H} {K K' : Set V}

open Classical in
/-- The chart of `K` given by a parametrisation, with a point of `K` as default value. -/
def chart (c : DomainChart I K) (p : K) : OpenPartialHomeomorph K H where
  toFun x := I.symm (c.coord x)
  invFun y :=
    if h : I y ∈ c.domain then ⟨c.param (I y), (c.param_mem _ ⟨h, mem_range_self y⟩).1⟩ else p
  source := {x | (x : V) ∈ c.source}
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
    (c.contDiffOn_coord.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (c.contDiffOn_param.continuousOn.comp I.continuous.continuousOn fun _ hy => hy).congr
      fun y hy => ?_
    simp only [Function.comp_apply]
    rw [dif_pos (show I y ∈ c.domain from hy)]

/-- On its domain the chart is the retraction. -/
theorem chart_apply (c : DomainChart I K) (p : K) {x : K} (hx : (x : V) ∈ c.source) :
    I (c.chart p x) = c.coord x :=
  I.right_inv (c.coord_mem x ⟨x.2, hx⟩).2

/-- The inverse of the chart is the parametrisation. -/
theorem chart_symm_val (c : DomainChart I K) (p : K) {z : E} (hz : z ∈ c.domain ∩ range I) :
    ((c.chart p).symm (I.symm z) : V) = c.param z := by
  have h : I (I.symm z) ∈ c.domain := by rw [I.right_inv hz.2]; exact hz.1
  simpa [chart, h] using congrArg c.param (I.right_inv hz.2)

variable (h : ∀ x : K, ∃ c : DomainChart I K, (x : V) ∈ c.source)

/-- The atlas on `K` of the charts given by parametrisations. -/
@[reducible]
def chartedSpace : ChartedSpace H K where
  atlas := {e | ∃ (c : DomainChart I K) (p : K), e = c.chart p}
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
    have : ((c.chart p).symm (I.symm z) : V) ∈ c'.source := hz2
    rwa [c.chart_symm_val p h1] at this
  have hs : ContDiffOn ℝ ∞ (c'.coord ∘ c.param) (c.domain ∩ c.param ⁻¹' c'.source) :=
    c'.contDiffOn_coord.comp (c.contDiffOn_param.mono inter_subset_left) fun _ hz => hz.2
  refine (hs.mono fun z hz => ⟨(key z hz).1.1, (key z hz).2⟩).congr fun z hz => ?_
  obtain ⟨h1, h2⟩ := key z hz
  have hx : (((c.chart p).symm (I.symm z) : K) : V) ∈ c'.source := by
    rwa [c.chart_symm_val p h1]
  show I (c'.chart p' ((c.chart p).symm (I.symm z))) = c'.coord (c.param z)
  rw [c'.chart_apply p' hx, c.chart_symm_val p h1]

/-- The inclusion of `K` is smooth. -/
theorem contMDiff_val :
    letI := chartedSpace h
    ContMDiff I 𝓘(ℝ, V) ∞ (Subtype.val : K → V) := by
  let _ := chartedSpace h
  intro x
  set c := (h x).choose
  have hxs : (x : V) ∈ c.source := (h x).choose_spec
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hx : c.coord x ∈ c.domain ∩ range I := c.coord_mem x ⟨x.2, hxs⟩
  have he : extChartAt I x x = c.coord x := c.chart_apply x hxs
  rw [he]
  have h1 : ContDiffWithinAt ℝ ∞ c.param (range I) (c.coord x) :=
    (c.contDiffOn_param.contDiffAt (c.isOpen_domain.mem_nhds hx.1)).contDiffWithinAt
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (c.isOpen_domain.mem_nhds hx.1),
      self_mem_nhdsWithin] with z hz hzr
    exact c.chart_symm_val x ⟨hz, hzr⟩
  · exact c.chart_symm_val x hx

/-- A map into `K` is smooth at a point as soon as it is so as a map into the space. -/
theorem contMDiffAt_of_comp_val {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {X : Type}
    [TopologicalSpace X] [ChartedSpace H' X] (f : X → K) (x : X)
    (hf : ContMDiffAt J 𝓘(ℝ, V) ∞ ((Subtype.val : K → V) ∘ f) x) :
    letI := chartedSpace h
    ContMDiffAt J I ∞ f x := by
  let _ := chartedSpace h
  rw [contMDiffAt_iff_target]
  have hc : ContinuousAt f x := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt
  refine ⟨hc, ?_⟩
  set c := (h (f x)).choose
  have hxs : (f x : V) ∈ c.source := (h (f x)).choose_spec
  have hs : ∀ᶠ y in 𝓝 x, (f y : V) ∈ c.source :=
    (continuous_subtype_val.continuousAt.comp hc).eventually (c.isOpen_source.mem_nhds hxs)
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ c.coord (f x : V) :=
    (c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hxs)).contMDiffAt
  refine (ContMDiffAt.comp x h2 hf).congr_of_eventuallyEq ?_
  filter_upwards [hs] with y hy
  exact c.chart_apply (f x) hy

/-- The inclusion realises `K` as a smooth domain. -/
theorem isSmoothDomain :
    letI := chartedSpace h
    IsSmoothDomain I (Subtype.val : K → V) := by
  let _ := chartedSpace h
  exact ⟨Subtype.val_injective, contMDiff_val h, fun J => contMDiffAt_of_comp_val h J⟩

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_val (x : K) :
    letI := chartedSpace h
    Function.Injective (mfderiv I 𝓘(ℝ, V) (Subtype.val : K → V) x) := by
  let _ := chartedSpace h
  have : IsManifold I ∞ K := isManifold h
  have : IsManifold I 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  set c := (h x).choose
  have hxs : (x : V) ∈ c.source := (h x).choose_spec
  have hval : MDifferentiableAt I 𝓘(ℝ, V) (Subtype.val : K → V) x :=
    (contMDiff_val h x).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) c.coord (x : V) :=
    ((c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hxs)).differentiableAt
      (by simp)).mdifferentiableAt
  have heq : (extChartAt I x : K → E) =ᶠ[𝓝 x] c.coord ∘ (Subtype.val : K → V) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (c.isOpen_source.mem_nhds hxs)] with y hy
    exact c.chart_apply x hy
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
  have hcomp : mfderiv I 𝓘(ℝ, E) (extChartAt I x) x =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) c.coord (x : V)).comp
        (mfderiv I 𝓘(ℝ, V) (Subtype.val : K → V) x) := by
    rw [heq.mfderiv_eq, mfderiv_comp x hG hval]
  intro v w hvw
  apply A.injective
  have h3 : ∀ u, A u = mfderiv I 𝓘(ℝ, E) (extChartAt I x) x u := fun u => by rw [← hA]; rfl
  rw [h3, h3, hcomp]
  show mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) c.coord (x : V) (mfderiv I 𝓘(ℝ, V) (Subtype.val : K → V) x v) = _
  rw [hvw]
  rfl

/-- A point is interior exactly when a parametrisation puts it in the interior of the range of
the model. -/
theorem isInteriorPoint_iff (c : DomainChart I K) (x : K) (hx : (x : V) ∈ c.source) :
    letI := chartedSpace h
    I.IsInteriorPoint x ↔ c.coord x ∈ interior (range I) := by
  let _ := chartedSpace h
  have : IsManifold I ∞ K := isManifold h
  have : IsManifold I 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (e := c.chart x) (show c.chart x ∈ {e | ∃ (c : DomainChart I K) (p : K), e = c.chart p} from ⟨c, x, rfl⟩) hx,
    OpenPartialHomeomorph.extend_target, interior_inter]
  have he : (c.chart x).extend I x = c.coord x := c.chart_apply x hx
  rw [he]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  rw [((c.chart x).open_target.preimage I.continuous_symm).interior_eq, mem_preimage]
  have hc := c.coord_mem x ⟨x.2, hx⟩
  show I (I.symm (c.coord x)) ∈ c.domain
  rw [I.right_inv hc.2]
  exact hc.1

/-- A parametrisation restricted to an open set in which two subsets agree is a parametrisation
of the other subset. -/
def congr (c : DomainChart I K) {W : Set V} (hW : IsOpen W) (hK : ∀ x ∈ W, x ∈ K ↔ x ∈ K') :
    DomainChart I K' where
  source := c.source ∩ W
  domain := c.domain ∩ c.param ⁻¹' W
  coord := c.coord
  param := c.param
  isOpen_source := c.isOpen_source.inter hW
  isOpen_domain := c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hW
  contDiffOn_coord := c.contDiffOn_coord.mono inter_subset_left
  contDiffOn_param := c.contDiffOn_param.mono inter_subset_left
  coord_mem x hx := by
    have hx' : x ∈ K ∩ c.source := ⟨(hK x hx.2.2).2 hx.1, hx.2.1⟩
    refine ⟨⟨(c.coord_mem x hx').1, ?_⟩, (c.coord_mem x hx').2⟩
    rw [mem_preimage, c.param_coord x hx']
    exact hx.2.2
  param_mem z hz :=
    ⟨(hK _ hz.1.2).1 (c.param_mem z ⟨hz.1.1, hz.2⟩).1, (c.param_mem z ⟨hz.1.1, hz.2⟩).2, hz.1.2⟩
  param_coord x hx := c.param_coord x ⟨(hK x hx.2.2).2 hx.1, hx.2.1⟩
  coord_param z hz := c.coord_param z ⟨hz.1.1, hz.2⟩

/-- Read through a linear isomorphism which matches the ranges of two models, a parametrisation
for the first is one for the second. -/
def changeModel (c : DomainChart I K) {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') (L : E ≃L[ℝ] E')
    (hL : ∀ z, z ∈ range I ↔ L z ∈ range I') : DomainChart I' K where
  source := c.source
  domain := L.symm ⁻¹' c.domain
  coord x := L (c.coord x)
  param z := c.param (L.symm z)
  isOpen_source := c.isOpen_source
  isOpen_domain := c.isOpen_domain.preimage L.symm.continuous
  contDiffOn_coord := L.contDiff.comp_contDiffOn c.contDiffOn_coord
  contDiffOn_param := c.contDiffOn_param.comp L.symm.contDiff.contDiffOn fun _ hz => hz
  coord_mem x hx := by
    refine ⟨?_, (hL _).1 (c.coord_mem x hx).2⟩
    rw [mem_preimage, L.symm_apply_apply]
    exact (c.coord_mem x hx).1
  param_mem z hz := c.param_mem _ ⟨hz.1, (hL _).2 (by rw [L.apply_symm_apply]; exact hz.2)⟩
  param_coord x hx := by rw [L.symm_apply_apply, c.param_coord x hx]
  coord_param z hz := by
    rw [c.coord_param _ ⟨hz.1, (hL _).2 (by rw [L.apply_symm_apply]; exact hz.2)⟩,
      L.apply_symm_apply]

/-- Parametrisations of two subsets give one of their product, for the product of the models. -/
def prod (c : DomainChart I K) {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {V' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {L : Set V'} (c' : DomainChart J L) :
    DomainChart (I.prod J) (K ×ˢ L) where
  source := c.source ×ˢ c'.source
  domain := c.domain ×ˢ c'.domain
  coord := Prod.map c.coord c'.coord
  param := Prod.map c.param c'.param
  isOpen_source := c.isOpen_source.prod c'.isOpen_source
  isOpen_domain := c.isOpen_domain.prod c'.isOpen_domain
  contDiffOn_coord := c.contDiffOn_coord.prodMap c'.contDiffOn_coord
  contDiffOn_param := c.contDiffOn_param.prodMap c'.contDiffOn_param
  coord_mem x hx := by
    have h₁ := c.coord_mem x.1 ⟨hx.1.1, hx.2.1⟩
    have h₂ := c'.coord_mem x.2 ⟨hx.1.2, hx.2.2⟩
    rw [ModelWithCorners.range_prod]
    exact ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩
  param_mem z hz := by
    rw [ModelWithCorners.range_prod] at hz
    have h₁ := c.param_mem z.1 ⟨hz.1.1, hz.2.1⟩
    have h₂ := c'.param_mem z.2 ⟨hz.1.2, hz.2.2⟩
    exact ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩
  param_coord x hx :=
    Prod.ext (c.param_coord x.1 ⟨hx.1.1, hx.2.1⟩) (c'.param_coord x.2 ⟨hx.1.2, hx.2.2⟩)
  coord_param z hz := by
    rw [ModelWithCorners.range_prod] at hz
    exact Prod.ext (c.coord_param z.1 ⟨hz.1.1, hz.2.1⟩) (c'.coord_param z.2 ⟨hz.1.2, hz.2.2⟩)

end DomainChart

end Manifold
