/-
Orders of forms given by their coefficients in the charts.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DivisorDegree

/-!
# Orders of forms

For a family of coefficients transforming as a form, meromorphic at the centre of each chart, the
order is read in any chart, the points of nonzero order of a form which is nowhere locally zero
are finitely many, and two such forms have the same total order: their ratio is a function.
The derivatives of a function in the charts are such a family.

## Main definitions

* `StableMappingClass.Moduli.IsMeromorphicFamily`, `formOrder`.

## Main results

* `StableMappingClass.Moduli.finsum_formOrder_eq`.
* `StableMappingClass.Moduli.formOrder_ne_top`.
* `StableMappingClass.Moduli.isMeromorphicFamily_deriv`.
-/

open Complex Set Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The chart at a point, as a member of the atlas. -/
abbrev chartMem (x : X) : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩

/-- A family of coefficients transforming as a form, meromorphic at the centres of the charts. -/
structure IsMeromorphicFamily (θ : atlas ℂ X → ℂ → ℂ) : Prop where
  /-- The coefficient in the chart at a point is meromorphic at the point. -/
  meromorphicAt : ∀ x : X, _root_.MeromorphicAt (θ (chartMem x)) (chartAt ℂ x x)
  /-- The coefficients transform by the derivative of the change of charts. -/
  transform : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
    θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z

/-- The order of a family at a point, read in the chart at the point. -/
def formOrder (θ : atlas ℂ X → ℂ → ℂ) (x : X) : WithTop ℤ :=
  meromorphicOrderAt (θ (chartMem x)) (chartAt ℂ x x)

variable {θ η : atlas ℂ X → ℂ → ℂ}

omit [RiemannSurface X] in
/-- Holomorphic forms are meromorphic families. -/
theorem isMeromorphicFamily_of_mem (hθ : θ ∈ RiemannSurface.holomorphicOneForms X) :
    IsMeromorphicFamily θ :=
  ⟨fun x => ((hθ (chartMem x) (chartMem x)).1.analyticAt ((chartAt ℂ x).open_target.mem_nhds
    (mem_chart_target ℂ x))).meromorphicAt, fun e e' => (hθ e e').2.2⟩

/-- The derivatives of a meromorphic function in the charts are a meromorphic family. -/
theorem isMeromorphicFamily_deriv {f : X → ℂ} (hf : RiemannSurface.MeromorphicOn f univ) :
    IsMeromorphicFamily fun e : atlas ℂ X => deriv (f ∘ e.1.symm) := by
  refine ⟨fun x => (hf x trivial).deriv, fun e e' z hz => ?_⟩
  have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := by
    simpa [OpenPartialHomeomorph.trans_source] using hz
  have hev : f ∘ e'.1.symm =ᶠ[𝓝 z] (f ∘ e.1.symm) ∘ (e'.1.symm.trans e.1) := by
    filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with y hy
    simp only [Function.comp_apply, symm_transition e e' hy]
  by_cases hd : DifferentiableAt ℂ (f ∘ e.1.symm) ((e'.1.symm.trans e.1) z)
  · rw [hev.deriv_eq, deriv_comp _ hd (differentiableAt_transition e e' hz)]
  · rw [deriv_zero_of_not_differentiableAt hd, zero_mul]
    refine deriv_zero_of_not_differentiableAt fun hd' => hd ?_
    have hw : (e'.1.symm.trans e.1) z ∈ (e.1.symm.trans e'.1).source := by
      simp [e.1.map_source hz'.2, e.1.left_inv hz'.2, e'.1.map_target hz'.1]
    have hback : (e.1.symm.trans e'.1) ((e'.1.symm.trans e.1) z) = z := by
      simp [e.1.left_inv hz'.2, e'.1.right_inv hz'.1]
    refine (DifferentiableAt.comp ((e'.1.symm.trans e.1) z) (hback.symm ▸ hd')
      (differentiableAt_transition e' e hw)).congr_of_eventuallyEq ?_
    filter_upwards [(e.1.symm.trans e'.1).open_source.mem_nhds hw] with y hy
    simp only [Function.comp_apply, symm_transition e' e hy]

omit [RiemannSurface X] in
/-- The chart at a nearby point reads the transition. -/
theorem mem_transition_source {x y : X} (hy : y ∈ (chartAt ℂ x).source) :
    chartAt ℂ y y ∈ ((chartMem y).1.symm.trans (chartMem x).1).source ∧
      ((chartMem y).1.symm.trans (chartMem x).1) (chartAt ℂ y y) = chartAt ℂ x y := by
  have h := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  exact ⟨by simp [h, hy],
    by simp [h]⟩

/-- The order is read in any chart about the point. -/
theorem IsMeromorphicFamily.formOrder_eq (hθ : IsMeromorphicFamily θ) {x y : X}
    (hy : y ∈ (chartAt ℂ x).source) :
    formOrder θ y = meromorphicOrderAt (θ (chartMem x)) (chartAt ℂ x y) := by
  obtain ⟨hz, hwy⟩ := mem_transition_source hy
  set w := (chartMem y).1.symm.trans (chartMem x).1 with hw
  have hwa : AnalyticAt ℂ w (chartAt ℂ y y) :=
    (differentiableOn_transition (chartMem x) (chartMem y)).analyticAt (w.open_source.mem_nhds hz)
  have hd := deriv_transition_ne_zero (chartMem x) (chartMem y) hz
  have hev : θ (chartMem y) =ᶠ[𝓝 (chartAt ℂ y y)] (θ (chartMem x) ∘ w) * deriv w := by
    filter_upwards [w.open_source.mem_nhds hz] with z hz'
    exact hθ.transform (chartMem x) (chartMem y) z hz'
  have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero (f := θ (chartMem x)) hwa hd
  have hm : MeromorphicAt (θ (chartMem x) ∘ w) (chartAt ℂ y y) := by
    refine ((hθ.meromorphicAt y).div hwa.deriv.meromorphicAt).congr ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (w.open_source.mem_nhds hz)] with z hz'
    simp only [Pi.div_apply, Function.comp_apply,
      hθ.transform (chartMem x) (chartMem y) z hz']
    exact mul_div_cancel_right₀ _ (deriv_transition_ne_zero (chartMem x) (chartMem y) hz')
  have h0 : meromorphicOrderAt (deriv w) (chartAt ℂ y y) = 0 := by
    rw [hwa.deriv.meromorphicOrderAt_eq, hwa.deriv.analyticOrderAt_eq_zero.2 hd]
    rfl
  rw [formOrder, meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_mul hm hwa.deriv.meromorphicAt, h0, add_zero, hcomp, hwy]

/-- A form which is not zero near a point has order zero next to it; one which is zero near a point
has order `⊤` next to it. -/
theorem IsMeromorphicFamily.eventually_formOrder (hθ : IsMeromorphicFamily θ) (x : X) :
    (formOrder θ x = ⊤ → ∀ᶠ y in 𝓝 x, formOrder θ y = ⊤) ∧
      (formOrder θ x ≠ ⊤ → ∀ᶠ y in 𝓝 x, y ≠ x → formOrder θ y = 0) := by
  have hcont := (chartAt ℂ x).continuousAt (mem_chart_source ℂ x)
  have hsrc := (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  constructor <;> intro h
  · have h' := eventually_nhdsWithin_iff.1
      (eventually_nhdsNE_eventually_nhds_iff.2 (meromorphicOrderAt_eq_top_iff.1 h))
    filter_upwards [hcont.eventually h', hsrc] with y hy hys
    rcases eq_or_ne y x with rfl | hne
    · exact h
    · rw [hθ.formOrder_eq hys, meromorphicOrderAt_eq_top_iff]
      exact (hy fun he => hne ((chartAt ℂ x).injOn hys (mem_chart_source ℂ x) he)).filter_mono
        nhdsWithin_le_nhds
  · have h' := eventually_nhdsWithin_iff.1 ((hθ.meromorphicAt x).eventually_analyticAt.and
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hθ.meromorphicAt x)).1 h))
    filter_upwards [hcont.eventually h', hsrc] with y hy hys hne
    obtain ⟨ha, h0⟩ := hy fun he => hne ((chartAt ℂ x).injOn hys (mem_chart_source ℂ x) he)
    rw [hθ.formOrder_eq hys, ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2 h0]
    rfl

/-- On a connected surface a form which is not zero near one point is zero near no point. -/
theorem IsMeromorphicFamily.formOrder_ne_top [PreconnectedSpace X] (hθ : IsMeromorphicFamily θ)
    {x₀ : X} (h₀ : formOrder θ x₀ ≠ ⊤) (x : X) : formOrder θ x ≠ ⊤ := by
  intro hx
  have hopen : IsOpen {y | formOrder θ y = ⊤} :=
    isOpen_iff_mem_nhds.2 fun y hy => (hθ.eventually_formOrder y).1 hy
  have hclosed : IsClosed {y | formOrder θ y = ⊤} :=
    ⟨isOpen_iff_mem_nhds.2 fun y hy => ((hθ.eventually_formOrder y).2 hy).mono fun z hz hzy => by
      rcases eq_or_ne z y with rfl | hne
      · exact hy hzy
      · simp [hz hne] at hzy⟩
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h
  · exact (h ▸ hx : x ∈ (∅ : Set X))
  · exact h₀ (h.ge (mem_univ x₀) : x₀ ∈ {y | formOrder θ y = ⊤})

/-- The points of nonzero order of a form which is zero near no point are finitely many. -/
theorem IsMeromorphicFamily.finite_formOrder_ne_zero [CompactSpace X] (hθ : IsMeromorphicFamily θ)
    (hne : ∀ x, formOrder θ x ≠ ⊤) : {x | formOrder θ x ≠ 0}.Finite := by
  classical
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _
    fun x => (hθ.eventually_formOrder x).2 (hne x)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
  by_contra hyt
  exact hy (hx fun h => hyt (h ▸ hxt))

/-- The quotient of two forms is a meromorphic function, whose orders are the differences of
theirs. -/
theorem exists_ratio (hθ : IsMeromorphicFamily θ) (hη : IsMeromorphicFamily η)
    (hη' : ∀ x, formOrder η x ≠ ⊤) :
    ∃ h : X → ℂ, RiemannSurface.MeromorphicOn h univ ∧
      (∀ x, RiemannSurface.order h x + formOrder η x = formOrder θ x) ∧
      ∀ x, h ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] θ (chartMem x) / η (chartMem x) := by
  set h : X → ℂ := fun x =>
    θ (chartMem x) (chartAt ℂ x x) / η (chartMem x) (chartAt ℂ x x)
  have hev : ∀ x, h ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)]
      θ (chartMem x) / η (chartMem x) := fun x => by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with w hw
    set y := (chartAt ℂ x).symm w with hy
    obtain ⟨hz, hwy⟩ := mem_transition_source (x := x) (y := y) ((chartAt ℂ x).map_target hw)
    have hr : chartAt ℂ x y = w := (chartAt ℂ x).right_inv hw
    show θ (chartMem y) (chartAt ℂ y y) / η (chartMem y) (chartAt ℂ y y) =
      θ (chartMem x) w / η (chartMem x) w
    rw [hθ.transform (chartMem x) (chartMem y) _ hz, hη.transform (chartMem x) (chartMem y) _ hz,
      hwy, hr, mul_div_mul_right _ _ (deriv_transition_ne_zero (chartMem x) (chartMem y) hz)]
  have hmer : RiemannSurface.MeromorphicOn h univ := fun x _ =>
    ((hθ.meromorphicAt x).div (hη.meromorphicAt x)).congr
      ((hev x).filter_mono nhdsWithin_le_nhds).symm
  have hord : ∀ x, RiemannSurface.order h x + formOrder η x = formOrder θ x := fun x => by
    rw [RiemannSurface.order, formOrder, formOrder,
      meromorphicOrderAt_congr ((hev x).filter_mono nhdsWithin_le_nhds),
      ← meromorphicOrderAt_mul ((hθ.meromorphicAt x).div (hη.meromorphicAt x))
        (hη.meromorphicAt x)]
    refine meromorphicOrderAt_congr ?_
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (hη.meromorphicAt x)).1 (hη' x)] with w hw
    simp [div_mul_cancel₀ _ hw]
  exact ⟨h, hmer, hord, hev⟩

/-- **All forms have the same total order.** -/
theorem finsum_formOrder_eq [CompactSpace X] (hθ : IsMeromorphicFamily θ)
    (hη : IsMeromorphicFamily η) (hθ' : ∀ x, formOrder θ x ≠ ⊤) (hη' : ∀ x, formOrder η x ≠ ⊤) :
    ∑ᶠ x, (formOrder θ x).untop₀ = ∑ᶠ x, (formOrder η x).untop₀ := by
  obtain ⟨h, hmer, hord, -⟩ := exists_ratio hθ hη hη'
  have hne : ∀ x, RiemannSurface.order h x ≠ ⊤ := fun x htop => by
    have := hord x
    rw [htop, top_add] at this
    exact hθ' x this.symm
  have h0 := finsum_order_eq_zero hmer hne
  have hsum : ∀ x, (formOrder θ x).untop₀ =
      (RiemannSurface.order h x).untop₀ + (formOrder η x).untop₀ := fun x => by
    rw [← hord x, WithTop.untop₀_add (hne x) (hη' x)]
  simp only [hsum]
  have hfin₁ : (Function.support fun x => (RiemannSurface.order h x).untop₀).Finite :=
    (finite_setOf_order_ne_zero hmer hne).subset fun x hx h0 => hx (by simp [h0])
  have hfin₂ : (Function.support fun x => (formOrder η x).untop₀).Finite :=
    (hη.finite_formOrder_ne_zero hη').subset fun x hx h0 => hx (by simp [h0])
  rw [finsum_add_distrib hfin₁ hfin₂, h0, zero_add]

end StableMappingClass.Moduli
