/-
Charts on the plane and on the sphere `OnePoint ℂ`, for building examples of curve diagrams.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Order.Field
import Canon.Lemmas.MarkedSurface.NoCircleInArc

/-!
# Charts on the plane and on the sphere

Examples of curve diagrams need explicit charts.  This file provides them on the plane `ℂ` and
on the sphere `OnePoint ℂ`, in a form that does not mention diagrams: a chart is produced from
an open set `V` of the plane, a homeomorphism `φ` of the plane and a pointwise description of a
subset `K` on `V`.

* `MarkedSurface.image_inter_source_eq_iff`: a chart carries `K` onto `A` if and only if it
  does so pointwise.
* `MarkedSurface.exists_chart_of_forall`: restricting a chart and following it by a
  homeomorphism.
* `MarkedSurface.sphereInv`: the inversion `z ↦ z⁻¹` of the sphere, a homeomorphism.
* `MarkedSurface.exists_chart_plane`, `MarkedSurface.exists_chart_sphere_coe`,
  `MarkedSurface.exists_chart_sphere_infty`: charts at a point of the plane, at a finite point
  of the sphere and at its point at infinity.
* `MarkedSurface.exists_chart_upper`: charts at an interior point of the closed upper
  half-plane.
-/

open Topology Filter OnePoint

namespace MarkedSurface

section general

variable {S T T' : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace T']

/-- A chart `e` carries the part of `K` in its source onto the part of `A` in its target if and
only if, on the source, membership in `K` is membership of the image point in `A`. -/
theorem image_inter_source_eq_iff (e : OpenPartialHomeomorph S T) {K : Set S} {A : Set T} :
    e '' (K ∩ e.source) = A ∩ e.target ↔ ∀ x ∈ e.source, (x ∈ K ↔ e x ∈ A) := by
  constructor
  · intro h x hx
    constructor
    · intro hxK
      have : e x ∈ A ∩ e.target := h ▸ Set.mem_image_of_mem e ⟨hxK, hx⟩
      exact this.1
    · intro hxA
      have : e x ∈ e '' (K ∩ e.source) := h ▸ ⟨hxA, e.map_source hx⟩
      obtain ⟨y, ⟨hyK, hy⟩, hyx⟩ := this
      rwa [← e.injOn hy hx hyx]
  · intro h
    ext w
    constructor
    · rintro ⟨x, ⟨hxK, hx⟩, rfl⟩
      exact ⟨(h x hx).1 hxK, e.map_source hx⟩
    · rintro ⟨hwA, hw⟩
      refine ⟨e.symm w, ⟨(h _ (e.map_target hw)).2 ?_, e.map_target hw⟩, e.right_inv hw⟩
      rwa [e.right_inv hw]

/-- Building a chart from a given one: restrict the chart `e₀` to the preimage of an open set
`V` and follow it by a homeomorphism `φ`.  If on that preimage membership in `K` is membership
of the image point in `A`, the new chart carries `K` onto `A`. -/
theorem exists_chart_of_forall (e₀ : OpenPartialHomeomorph S T) {p : S} (hp : p ∈ e₀.source)
    {V : Set T} (hV : IsOpen V) (hpV : e₀ p ∈ V) (φ : T ≃ₜ T') {K : Set S} {A : Set T'}
    (h : ∀ x ∈ e₀.source, e₀ x ∈ V → (x ∈ K ↔ φ (e₀ x) ∈ A)) :
    ∃ e : OpenPartialHomeomorph S T', p ∈ e.source ∧ e p = φ (e₀ p) ∧
      e '' (K ∩ e.source) = A ∩ e.target := by
  refine ⟨(e₀.trans (OpenPartialHomeomorph.ofSet V hV)).transHomeomorph φ, ?_, rfl, ?_⟩
  · simp [hp, hpV]
  · rw [image_inter_source_eq_iff]
    intro x hx
    have hx' : x ∈ e₀.source ∧ e₀ x ∈ V := by simpa using hx
    exact h x hx'.1 hx'.2

/-- A chart at a point `z₀` of a space `T` itself: an open neighbourhood `V` of `z₀` followed
by a homeomorphism `φ`. -/
theorem exists_chart_self {z₀ : T} {V : Set T} (hV : IsOpen V) (hz₀ : z₀ ∈ V) (φ : T ≃ₜ T')
    {K : Set T} {A : Set T'} (h : ∀ z ∈ V, (z ∈ K ↔ φ z ∈ A)) :
    ∃ e : OpenPartialHomeomorph T T', z₀ ∈ e.source ∧ e z₀ = φ z₀ ∧
      e '' (K ∩ e.source) = A ∩ e.target :=
  exists_chart_of_forall (OpenPartialHomeomorph.refl T) (Set.mem_univ _) hV hz₀ φ
    fun x _ hx => h x hx

end general

/-! ### The sphere -/

/-- Inversion `z ↦ z⁻¹` of the sphere `OnePoint ℂ`, exchanging `0` and `∞`, as a function. -/
noncomputable def sphereInvFun (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) fun z => if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ)

theorem sphereInvFun_infty : sphereInvFun ∞ = ((0 : ℂ) : OnePoint ℂ) := rfl

theorem sphereInvFun_zero : sphereInvFun ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [sphereInvFun]

theorem sphereInvFun_coe {z : ℂ} (hz : z ≠ 0) :
    sphereInvFun (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [sphereInvFun, hz]

theorem sphereInvFun_involutive : Function.Involutive sphereInvFun := by
  intro x
  induction x using OnePoint.rec with
  | infty => rw [sphereInvFun_infty, sphereInvFun_zero]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [sphereInvFun_zero, sphereInvFun_infty]
    · rw [sphereInvFun_coe hz, sphereInvFun_coe (inv_ne_zero hz), inv_inv]

theorem continuous_sphereInvFun : Continuous sphereInvFun := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [sphereInvFun_infty, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (Bornology.cobounded ℂ)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.tendsto _).comp tendsto_inv₀_cobounded
    refine h1.congr' ?_
    have h0 : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ Bornology.cobounded ℂ :=
      Bornology.isBounded_def.1 Bornology.isBounded_singleton
    filter_upwards [h0] with z hz
    exact (sphereInvFun_coe (by simpa using hz)).symm
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      change Tendsto (fun x : ℂ => sphereInvFun ↑x) (𝓝 0)
        (𝓝 (sphereInvFun ((0 : ℂ) : OnePoint ℂ)))
      rw [sphereInvFun_zero]
      have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) :=
        (OnePoint.tendsto_coe_infty (X := ℂ)).comp
          ((tendsto_inv₀_nhdsNE_zero (α := ℂ)).mono_right
            (Metric.cobounded_eq_cocompact.le.trans Filter.coclosedCompact_eq_cocompact.ge))
      rw [← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      constructor
      · refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (sphereInvFun_coe hz).symm
      · rw [tendsto_pure_left]
        intro s hs
        rw [sphereInvFun_zero]
        exact mem_of_mem_nhds hs
    · have h1 : ContinuousAt (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (sphereInvFun_coe hw).symm

/-- Inversion `z ↦ z⁻¹` of the sphere `OnePoint ℂ`, exchanging `0` and `∞`, as a
homeomorphism. -/
noncomputable def sphereInv : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := sphereInvFun
  invFun := sphereInvFun
  left_inv := sphereInvFun_involutive
  right_inv := sphereInvFun_involutive
  continuous_toFun := continuous_sphereInvFun
  continuous_invFun := continuous_sphereInvFun

/-- Inversion of the sphere sends `∞` to `0`. -/
theorem sphereInv_infty : sphereInv ∞ = ((0 : ℂ) : OnePoint ℂ) := rfl

/-- Inversion of the sphere sends `0` to `∞`. -/
theorem sphereInv_zero : sphereInv ((0 : ℂ) : OnePoint ℂ) = ∞ := sphereInvFun_zero

/-- Inversion of the sphere sends a nonzero complex number `z` to `z⁻¹`. -/
theorem sphereInv_coe {z : ℂ} (hz : z ≠ 0) :
    sphereInv (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := sphereInvFun_coe hz

/-- Inversion of the sphere is an involution. -/
theorem sphereInv_sphereInv (x : OnePoint ℂ) : sphereInv (sphereInv x) = x :=
  sphereInvFun_involutive x

/-- The chart of the sphere `OnePoint ℂ` on the complement of `∞`, the inverse of the inclusion
of the plane. -/
noncomputable def finiteChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

/-- The finite chart of the sphere is defined at all finite points. -/
theorem coe_mem_finiteChart_source (z : ℂ) : (z : OnePoint ℂ) ∈ finiteChart.source :=
  ⟨z, Set.mem_univ z, rfl⟩

/-- The finite chart of the sphere sends the point `z` to `z`. -/
theorem finiteChart_coe (z : ℂ) : finiteChart (z : OnePoint ℂ) = z :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).left_inv
    (Set.mem_univ z)

/-- The points in the source of the finite chart of the sphere are the finite points. -/
theorem exists_coe_of_mem_finiteChart_source {x : OnePoint ℂ} (hx : x ∈ finiteChart.source) :
    ∃ z : ℂ, (z : OnePoint ℂ) = x := by
  obtain ⟨z, -, hz⟩ := hx
  exact ⟨z, hz⟩

/-- A chart of the plane at `z₀`: an open neighbourhood `V` of `z₀` followed by a homeomorphism
`φ` of the plane that sends `z₀` to `0`. -/
theorem exists_chart_plane {z₀ : ℂ} {V : Set ℂ} (hV : IsOpen V) (hz₀ : z₀ ∈ V) (φ : ℂ ≃ₜ ℂ)
    (hφ : φ z₀ = 0) {K A : Set ℂ} (h : ∀ z ∈ V, (z ∈ K ↔ φ z ∈ A)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z₀ ∈ e.source ∧ e z₀ = 0 ∧
      e '' (K ∩ e.source) = A ∩ e.target := by
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_self hV hz₀ φ h
  exact ⟨e, h1, h2.trans hφ, h3⟩

/-- A chart of the sphere at the finite point `z₀`: an open neighbourhood `V` of `z₀` in the
plane followed by a homeomorphism `φ` of the plane that sends `z₀` to `0`. -/
theorem exists_chart_sphere_coe {z₀ : ℂ} {V : Set ℂ} (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (φ : ℂ ≃ₜ ℂ) (hφ : φ z₀ = 0) {K : Set (OnePoint ℂ)} {A : Set ℂ}
    (h : ∀ z ∈ V, ((z : OnePoint ℂ) ∈ K ↔ φ z ∈ A)) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, (z₀ : OnePoint ℂ) ∈ e.source ∧
      e (z₀ : OnePoint ℂ) = 0 ∧ e '' (K ∩ e.source) = A ∩ e.target := by
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_of_forall finiteChart (coe_mem_finiteChart_source z₀)
    hV (by rwa [finiteChart_coe]) φ (K := K) (A := A) (by
      intro x hx hxV
      obtain ⟨z, rfl⟩ := exists_coe_of_mem_finiteChart_source hx
      rw [finiteChart_coe] at hxV ⊢
      exact h z hxV)
  exact ⟨e, h1, by rw [h2, finiteChart_coe, hφ], h3⟩

/-- A chart of the sphere at `∞`: the inversion, an open neighbourhood `V` of `0` in the plane
and a homeomorphism `φ` of the plane that fixes `0`. -/
theorem exists_chart_sphere_infty {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V)
    (φ : ℂ ≃ₜ ℂ) (hφ : φ 0 = 0) {K : Set (OnePoint ℂ)} {A : Set ℂ}
    (h : ∀ z ∈ V, (sphereInv (z : OnePoint ℂ) ∈ K ↔ φ z ∈ A)) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, ∞ ∈ e.source ∧ e ∞ = 0 ∧
      e '' (K ∩ e.source) = A ∩ e.target := by
  have hmem : ∞ ∈ (sphereInv.transOpenPartialHomeomorph finiteChart).source := by
    change sphereInv ∞ ∈ finiteChart.source
    rw [sphereInv_infty]
    exact coe_mem_finiteChart_source 0
  have hval : sphereInv.transOpenPartialHomeomorph finiteChart ∞ = 0 := by
    change finiteChart (sphereInv ∞) = 0
    rw [sphereInv_infty, finiteChart_coe]
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_of_forall
    (sphereInv.transOpenPartialHomeomorph finiteChart) hmem hV (by rwa [hval]) φ (K := K)
    (A := A) (by
      intro x hx hxV
      have hx' : sphereInv x ∈ finiteChart.source := hx
      obtain ⟨z, hz⟩ := exists_coe_of_mem_finiteChart_source hx'
      have hxz : x = sphereInv (z : OnePoint ℂ) := by rw [hz, sphereInv_sphereInv]
      have hval' : sphereInv.transOpenPartialHomeomorph finiteChart x = z := by
        change finiteChart (sphereInv x) = z
        rw [← hz, finiteChart_coe]
      rw [hval'] at hxV ⊢
      rw [hxz]
      exact h z hxV)
  exact ⟨e, h1, by rw [h2, hval, hφ], h3⟩

/-- The finite chart of the sphere is defined exactly at the finite points. -/
theorem finiteChart_source : finiteChart.source = Set.range ((↑) : ℂ → OnePoint ℂ) :=
  Set.image_univ

/-- The finite chart of the sphere is onto the plane. -/
theorem finiteChart_target : finiteChart.target = Set.univ := rfl

/-! ### Subsets of the sphere of the form `A ∪ {∞}` -/

/-- A finite point `z` lies in `A ∪ {∞}` if and only if `z` lies in `A`. -/
theorem coe_mem_image_coe_union_infty {A : Set ℂ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ ((↑) '' A ∪ {∞} : Set (OnePoint ℂ)) ↔ z ∈ A := by
  constructor
  · rintro (⟨w, hw, hwz⟩ | h)
    · rwa [← OnePoint.coe_injective hwz]
    · exact absurd h (OnePoint.coe_ne_infty z)
  · exact fun h => Or.inl ⟨z, h, rfl⟩

/-- The point `∞` lies in `A ∪ {∞}`. -/
theorem infty_mem_image_coe_union_infty {A : Set ℂ} :
    ∞ ∈ ((↑) '' A ∪ {∞} : Set (OnePoint ℂ)) := Or.inr rfl

/-- The inversion of the sphere sends the finite point `z` into `A ∪ {∞}` if and only if `z` is
`0` or `z⁻¹` lies in `A`. -/
theorem sphereInv_coe_mem_image_coe_union_infty {A : Set ℂ} {z : ℂ} :
    sphereInv (z : OnePoint ℂ) ∈ ((↑) '' A ∪ {∞} : Set (OnePoint ℂ)) ↔ z = 0 ∨ z⁻¹ ∈ A := by
  by_cases hz : z = 0
  · subst hz
    rw [sphereInv_zero]
    exact ⟨fun _ => Or.inl rfl, fun _ => infty_mem_image_coe_union_infty⟩
  · rw [sphereInv_coe hz, coe_mem_image_coe_union_infty]
    exact ⟨Or.inr, fun h => h.resolve_left hz⟩

/-- If `A` is a closed subset of the plane, then `A ∪ {∞}` is a compact subset of the sphere. -/
theorem isCompact_image_coe_union_infty {A : Set ℂ} (hA : IsClosed A) :
    IsCompact ((↑) '' A ∪ {∞} : Set (OnePoint ℂ)) := by
  refine IsClosed.isCompact ?_
  rw [OnePoint.isClosed_iff_of_mem infty_mem_image_coe_union_infty]
  convert hA using 1
  ext z
  exact coe_mem_image_coe_union_infty

/-- Outside the finite chart, a subset of the sphere of the form `A ∪ {∞}` is the point `∞`. -/
theorem image_coe_union_infty_diff_finiteChart_source {A : Set ℂ} :
    ((↑) '' A ∪ {∞} : Set (OnePoint ℂ)) \ finiteChart.source = {∞} := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, iff_true]
    refine ⟨infty_mem_image_coe_union_infty, ?_⟩
    rw [finiteChart_source]
    exact OnePoint.infty_notMem_range_coe
  | coe z =>
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, iff_false, not_and,
      not_not]
    exact fun _ => coe_mem_finiteChart_source z

/-! ### The closed upper half-plane -/

/-- The chart of the closed upper half-plane on its interior: the inclusion into the plane,
restricted to the open upper half-plane. -/
noncomputable def upperChart : OpenPartialHomeomorph {z : ℂ | 0 ≤ z.im} ℂ where
  toFun := Subtype.val
  invFun := fun w => if h : 0 ≤ w.im then ⟨w, h⟩ else ⟨0, le_refl (0 : ℝ)⟩
  source := {z | 0 < (z : ℂ).im}
  target := {w | 0 < w.im}
  map_source' := fun _ hz => hz
  map_target' := fun w hw => by
    have hw' : 0 < w.im := hw
    simpa [hw'.le] using hw'
  left_inv' := fun z _ => by
    have hz : 0 ≤ (z : ℂ).im := z.2
    simp [hz]
  right_inv' := fun w hw => by
    have hw' : 0 < w.im := hw
    simp [hw'.le]
  open_source := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const Complex.continuous_im
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun w : {w : ℂ | 0 < w.im} =>
        (⟨(w : ℂ), le_of_lt (show 0 < (w : ℂ).im from w.2)⟩ : {z : ℂ | 0 ≤ z.im}) :=
      Continuous.subtype_mk continuous_subtype_val _
    convert hc using 1
    funext w
    have hw : 0 < (w : ℂ).im := w.2
    simp [Set.domRestrict, hw.le]

/-- A planar chart of the closed upper half-plane at an interior point `z₀`: an open
neighbourhood `V` of `z₀` in the plane followed by a homeomorphism `φ` of the plane that sends
`z₀` to `0`. -/
theorem exists_chart_upper {z₀ : {z : ℂ | 0 ≤ z.im}} (hz₀ : 0 < (z₀ : ℂ).im) {V : Set ℂ}
    (hV : IsOpen V) (hz₀V : (z₀ : ℂ) ∈ V) (φ : ℂ ≃ₜ ℂ) (hφ : φ z₀ = 0)
    {K : Set {z : ℂ | 0 ≤ z.im}} {A : Set ℂ}
    (h : ∀ z : {z : ℂ | 0 ≤ z.im}, 0 < (z : ℂ).im → (z : ℂ) ∈ V → (z ∈ K ↔ φ z ∈ A)) :
    ∃ e : OpenPartialHomeomorph {z : ℂ | 0 ≤ z.im} ℂ, z₀ ∈ e.source ∧ e z₀ = 0 ∧
      e '' (K ∩ e.source) = A ∩ e.target := by
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_of_forall upperChart (p := z₀) hz₀ hV hz₀V φ
    (K := K) (A := A) fun x hx hxV => h x hx hxV
  exact ⟨e, h1, h2.trans hφ, h3⟩

/-! ### Charts that straighten two subsets at once -/

/-- A chart of the sphere at the finite point `z₀` that carries two subsets `K₁`, `K₂` onto
`A₁`, `A₂` at once. -/
theorem exists_chart_sphere_coe_pair {z₀ : ℂ} {V : Set ℂ} (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (φ : ℂ ≃ₜ ℂ) (hφ : φ z₀ = 0) {K₁ K₂ : Set (OnePoint ℂ)} {A₁ A₂ : Set ℂ}
    (h₁ : ∀ z ∈ V, ((z : OnePoint ℂ) ∈ K₁ ↔ φ z ∈ A₁))
    (h₂ : ∀ z ∈ V, ((z : OnePoint ℂ) ∈ K₂ ↔ φ z ∈ A₂)) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, (z₀ : OnePoint ℂ) ∈ e.source ∧
      e (z₀ : OnePoint ℂ) = 0 ∧ e '' (K₁ ∩ e.source) = A₁ ∩ e.target ∧
      e '' (K₂ ∩ e.source) = A₂ ∩ e.target := by
  refine ⟨(finiteChart.trans (OpenPartialHomeomorph.ofSet V hV)).transHomeomorph φ, ?_, ?_, ?_,
    ?_⟩
  · simp [coe_mem_finiteChart_source, finiteChart_coe, hz₀]
  · change φ (finiteChart (z₀ : OnePoint ℂ)) = 0
    rw [finiteChart_coe, hφ]
  · rw [image_inter_source_eq_iff]
    intro x hx
    have hx' : x ∈ finiteChart.source ∧ finiteChart x ∈ V := by simpa using hx
    obtain ⟨z, rfl⟩ := exists_coe_of_mem_finiteChart_source hx'.1
    have hz : z ∈ V := by simpa [finiteChart_coe] using hx'.2
    change _ ↔ φ (finiteChart (z : OnePoint ℂ)) ∈ A₁
    rw [finiteChart_coe]
    exact h₁ z hz
  · rw [image_inter_source_eq_iff]
    intro x hx
    have hx' : x ∈ finiteChart.source ∧ finiteChart x ∈ V := by simpa using hx
    obtain ⟨z, rfl⟩ := exists_coe_of_mem_finiteChart_source hx'.1
    have hz : z ∈ V := by simpa [finiteChart_coe] using hx'.2
    change _ ↔ φ (finiteChart (z : OnePoint ℂ)) ∈ A₂
    rw [finiteChart_coe]
    exact h₂ z hz

/-- A chart of the sphere at `∞` that carries two subsets `K₁`, `K₂` onto `A₁`, `A₂` at
once. -/
theorem exists_chart_sphere_infty_pair {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V)
    (φ : ℂ ≃ₜ ℂ) (hφ : φ 0 = 0) {K₁ K₂ : Set (OnePoint ℂ)} {A₁ A₂ : Set ℂ}
    (h₁ : ∀ z ∈ V, (sphereInv (z : OnePoint ℂ) ∈ K₁ ↔ φ z ∈ A₁))
    (h₂ : ∀ z ∈ V, (sphereInv (z : OnePoint ℂ) ∈ K₂ ↔ φ z ∈ A₂)) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ, ∞ ∈ e.source ∧ e ∞ = 0 ∧
      e '' (K₁ ∩ e.source) = A₁ ∩ e.target ∧ e '' (K₂ ∩ e.source) = A₂ ∩ e.target := by
  have hval : ∀ x, sphereInv.transOpenPartialHomeomorph finiteChart x =
      finiteChart (sphereInv x) := fun _ => rfl
  have hsrc : ∀ x, x ∈ (sphereInv.transOpenPartialHomeomorph finiteChart).source ↔
      sphereInv x ∈ finiteChart.source := fun _ => Iff.rfl
  have key : ∀ (K : Set (OnePoint ℂ)) (A : Set ℂ),
      (∀ z ∈ V, (sphereInv (z : OnePoint ℂ) ∈ K ↔ φ z ∈ A)) →
      ∀ x ∈ (((sphereInv.transOpenPartialHomeomorph finiteChart).trans
        (OpenPartialHomeomorph.ofSet V hV)).transHomeomorph φ).source,
      (x ∈ K ↔ (((sphereInv.transOpenPartialHomeomorph finiteChart).trans
        (OpenPartialHomeomorph.ofSet V hV)).transHomeomorph φ) x ∈ A) := by
    intro K A h x hx
    have hx' : sphereInv x ∈ finiteChart.source ∧ finiteChart (sphereInv x) ∈ V := by
      simpa [hval] using hx
    obtain ⟨z, hz⟩ := exists_coe_of_mem_finiteChart_source hx'.1
    have hzV : z ∈ V := by
      have := hx'.2
      rwa [← hz, finiteChart_coe] at this
    have hxz : x = sphereInv (z : OnePoint ℂ) := by rw [hz, sphereInv_sphereInv]
    change _ ↔ φ (finiteChart (sphereInv x)) ∈ A
    rw [← hz, finiteChart_coe, hxz]
    exact h z hzV
  refine ⟨((sphereInv.transOpenPartialHomeomorph finiteChart).trans
    (OpenPartialHomeomorph.ofSet V hV)).transHomeomorph φ, ?_, ?_, ?_, ?_⟩
  · have : sphereInv ∞ ∈ finiteChart.source ∧ finiteChart (sphereInv ∞) ∈ V := by
      rw [sphereInv_infty, finiteChart_coe]
      exact ⟨coe_mem_finiteChart_source 0, h0⟩
    simpa [hval] using this
  · change φ (finiteChart (sphereInv ∞)) = 0
    rw [sphereInv_infty, finiteChart_coe, hφ]
  · rw [image_inter_source_eq_iff]
    exact key K₁ A₁ h₁
  · rw [image_inter_source_eq_iff]
    exact key K₂ A₂ h₂

/-! ### A height function on the sphere -/

/-- The function `z ↦ 1 / (1 + ‖z‖)` on the sphere `OnePoint ℂ`, with value `0` at `∞`. -/
noncomputable def sphereHeight (x : OnePoint ℂ) : ℝ :=
  x.elim 0 fun z => (1 + ‖z‖)⁻¹

/-- The height of `∞` is `0`. -/
theorem sphereHeight_infty : sphereHeight ∞ = 0 := rfl

/-- The height of the finite point `z` is `1 / (1 + ‖z‖)`. -/
theorem sphereHeight_coe (z : ℂ) : sphereHeight (z : OnePoint ℂ) = (1 + ‖z‖)⁻¹ := rfl

/-- The height function of the sphere is continuous. -/
theorem continuous_sphereHeight : Continuous sphereHeight := by
  rw [OnePoint.continuous_iff]
  constructor
  · change Tendsto (fun z : ℂ => (1 + ‖z‖)⁻¹) (coclosedCompact ℂ) (𝓝 0)
    rw [Filter.coclosedCompact_eq_cocompact]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := ℂ)))
  · change Continuous fun z : ℂ => (1 + ‖z‖)⁻¹
    exact (continuous_const.add continuous_norm).inv₀ fun z =>
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne'

/-- The height function of the sphere is injective on the closed positive real half-line
together with `∞`. -/
theorem injOn_sphereHeight_ray :
    Set.InjOn sphereHeight ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) := by
  have hnorm : ∀ z : ℂ, z.im = 0 ∧ 0 ≤ z.re → ‖z‖ = z.re := by
    rintro z ⟨him, hre⟩
    have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre, Complex.ofReal_re]
  have hpos : ∀ z : ℂ, (0 : ℝ) < (1 + ‖z‖)⁻¹ := fun z => by positivity
  intro x hx y hy hxy
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      rw [sphereHeight_infty, sphereHeight_coe] at hxy
      exact absurd hxy (hpos w).ne
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      rw [sphereHeight_infty, sphereHeight_coe] at hxy
      exact absurd hxy (hpos z).ne'
    | coe w =>
      have hz := coe_mem_image_coe_union_infty.1 hx
      have hw := coe_mem_image_coe_union_infty.1 hy
      rw [sphereHeight_coe, sphereHeight_coe, inv_inj, hnorm z hz, hnorm w hw] at hxy
      have hre : z.re = w.re := by linarith
      rw [Complex.ext hre (hz.1.trans hw.1.symm)]

/-! ### Loops inside the real great circle -/

/-- The function `x ↦ re (1 / x)` on the sphere is continuous away from `0`. -/
theorem continuousOn_re_finiteChart_sphereInv :
    ContinuousOn (fun x : OnePoint ℂ => (finiteChart (sphereInv x)).re)
      {((0 : ℂ) : OnePoint ℂ)}ᶜ := by
  refine Complex.continuous_re.comp_continuousOn
    (finiteChart.continuousOn.comp sphereInv.continuous.continuousOn fun x hx => ?_)
  have hne : sphereInv x ≠ ∞ := by
    intro h
    apply hx
    rw [← sphereInv_sphereInv x, h, sphereInv_infty]
    rfl
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hne
  rw [← hy]
  exact coe_mem_finiteChart_source y

/-- The function `x ↦ re (1 / x)` is injective on the real great circle without `0`. -/
theorem injOn_re_finiteChart_sphereInv :
    Set.InjOn (fun x : OnePoint ℂ => (finiteChart (sphereInv x)).re)
      (((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) \ {((0 : ℂ) : OnePoint ℂ)}) := by
  have key : ∀ x ∈ (((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ)) \
      {((0 : ℂ) : OnePoint ℂ)}), ∃ a : ℂ, sphereInv x = (a : OnePoint ℂ) ∧ a.im = 0 := by
    rintro x ⟨hx, hx0⟩
    induction x using OnePoint.rec with
    | infty => exact ⟨0, sphereInv_infty, rfl⟩
    | coe z =>
      have hz : z.im = 0 := coe_mem_image_coe_union_infty.1 hx
      have hz0 : z ≠ 0 := fun h => hx0 (by rw [h]; rfl)
      exact ⟨z⁻¹, sphereInv_coe hz0, by simp [Complex.inv_im, hz]⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, ha0⟩ := key x hx
  obtain ⟨b, hb, hb0⟩ := key y hy
  simp only [ha, hb, finiteChart_coe] at hxy
  have hab : a = b := Complex.ext hxy (ha0.trans hb0.symm)
  rw [← sphereInv_sphereInv x, ← sphereInv_sphereInv y, ha, hb, hab]

/-! ### Loops inside lines and rays on the sphere

For tests of the relations of the skein algebra: the closed positive real half-line with `∞`, an
arc, contains the boundary circle of no embedded disc, and the boundary circle of an embedded
disc that lies in the real great circle passes through `0`. -/

/-- The closed positive real half-line with `∞` contains the boundary circle of no embedded
disc. -/
theorem not_image_circle_subset_ray {f : Metric.closedBall (0 : ℂ) 1 → OnePoint ℂ}
    (hf : Continuous f) (hfi : Function.Injective f) :
    ¬ f '' {w | ‖(w : ℂ)‖ = 1} ⊆
      ((↑) '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} ∪ {∞} : Set (OnePoint ℂ)) :=
  not_image_unit_circle_subset_of_injOn hf hfi continuous_sphereHeight.continuousOn
    injOn_sphereHeight_ray

/-- If the boundary circle of an embedded disc lies in the real great circle of the sphere, it
passes through `0`: the real great circle without `0` is an arc. -/
theorem zero_mem_of_image_circle_subset_realCircle {f : Metric.closedBall (0 : ℂ) 1 → OnePoint ℂ}
    (hf : Continuous f) (hfi : Function.Injective f)
    (hsub : f '' {w | ‖(w : ℂ)‖ = 1} ⊆
      ((↑) '' {z : ℂ | z.im = 0} ∪ {∞} : Set (OnePoint ℂ))) :
    ((0 : ℂ) : OnePoint ℂ) ∈ f '' {w | ‖(w : ℂ)‖ = 1} := by
  by_contra h0
  refine not_image_unit_circle_subset_of_injOn hf hfi
    (continuousOn_re_finiteChart_sphereInv.mono ?_) injOn_re_finiteChart_sphereInv ?_
  · exact fun x hx => hx.2
  · exact fun x hx => ⟨hsub hx, fun hx0 => h0 (hx0 ▸ hx)⟩

end MarkedSurface
