/-
Orders of meromorphic functions and of holomorphic forms on components of a Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormOrder

/-!
# Orders along components

A meromorphic function that vanishes identically near one point of a component does so near every
point of it; if it does nowhere, its zeros and poles on a compact component are finitely many.
The order of a holomorphic form does not depend on the chart.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
variable {f : X → ℂ} {x y : X}

/-- A function identically zero near a point is so near every nearby point. -/
theorem eventually_order_eq_top (h : RiemannSurface.order f x = ⊤) :
    ∀ᶠ z in 𝓝 x, RiemannSurface.order f z = ⊤ := by
  set φ := chartAt ℂ x
  have hxs : x ∈ φ.source := mem_chart_source ℂ x
  have htend : Tendsto φ (𝓝 x) (𝓝 (φ x)) := (φ.continuousAt hxs).tendsto
  have h0 := eventually_nhdsWithin_iff.1 (meromorphicOrderAt_eq_top_iff.1 h)
  filter_upwards [htend.eventually h0.eventually_nhds, φ.open_source.mem_nhds hxs] with z hz hzs
  rw [order_eq_meromorphicOrderAt f hzs, meromorphicOrderAt_eq_top_iff]
  by_cases hzx : φ z = φ x
  · rw [hzx]
    exact meromorphicOrderAt_eq_top_iff.1 h
  · exact eventually_nhdsWithin_of_eventually_nhds
      ((hz.and (eventually_ne_nhds hzx)).mono fun w hw => hw.1 hw.2)

/-- A function identically zero near one point of a component is so near every point of it. -/
theorem order_eq_top_of_mem_connectedComponent (hf : RiemannSurface.MeromorphicOn f univ)
    (h : RiemannSurface.order f x = ⊤) (hy : y ∈ connectedComponent x) :
    RiemannSurface.order f y = ⊤ := by
  have hclopen : IsClopen {z : X | RiemannSurface.order f z = ⊤} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      isOpen_iff_mem_nhds.2 fun z hz => eventually_order_eq_top hz⟩
    filter_upwards [eventually_order_eq_zero hf hz] with w hw
    by_cases hwz : w = z
    · exact hwz ▸ hz
    · intro htop
      exact absurd (htop.symm.trans (hw hwz)) WithTop.top_ne_coe
  exact hclopen.connectedComponent_subset h hy

/-- On a compact component without identically vanishing germs the zeros and poles are finitely
many. -/
theorem finite_order_ne_zero [CompactSpace X] (hf : RiemannSurface.MeromorphicOn f univ)
    (h : RiemannSurface.order f x ≠ ⊤) :
    {z ∈ connectedComponent x | RiemannSurface.order f z ≠ 0}.Finite := by
  have hne : ∀ z ∈ connectedComponent x, RiemannSurface.order f z ≠ ⊤ := fun z hz htop =>
    h (order_eq_top_of_mem_connectedComponent hf htop
      (by rw [← connectedComponent_eq hz]; exact mem_connectedComponent))
  have hloc : ∀ z ∈ connectedComponent x, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, w ≠ z → RiemannSurface.order f w = 0 := by
    intro z hz
    obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (eventually_order_eq_zero hf (hne z hz))
    exact ⟨U, hUo, hzU, hU⟩
  choose! U hUo hUz hU using hloc
  obtain ⟨t, htK, ht⟩ := (isClosed_connectedComponent (x := x)).isCompact.elim_nhds_subcover U
    fun z hz => (hUo z hz).mem_nhds (hUz z hz)
  refine t.finite_toSet.subset fun w ⟨hwK, hw⟩ => ?_
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (ht hwK)
  by_contra hwt
  exact hw (hU z (htK z hz) w hwz fun e => hwt (e ▸ hz))

omit [RiemannSurface X] in
/-- The coefficient of a holomorphic form is analytic on the chart. -/
theorem analyticAt_coefficient {η : atlas ℂ X → ℂ → ℂ}
    (hη : η ∈ RiemannSurface.holomorphicOneForms X) (e : atlas ℂ X) {z : ℂ}
    (hz : z ∈ e.1.target) : AnalyticAt ℂ (η e) z :=
  (hη e e).1.analyticAt (e.1.open_target.mem_nhds hz)

/-- The order of a holomorphic form at a point is the same in every chart. -/
theorem meromorphicOrderAt_coefficient {η : atlas ℂ X → ℂ → ℂ}
    (hη : η ∈ RiemannSurface.holomorphicOneForms X) (e e' : atlas ℂ X) {z : ℂ}
    (hz : z ∈ (e'.1.symm.trans e.1).source) :
    meromorphicOrderAt (η e') z = meromorphicOrderAt (η e) ((e'.1.symm.trans e.1) z) := by
  set τ := e'.1.symm.trans e.1
  have hτ : AnalyticAt ℂ τ z :=
    (differentiableOn_transition e e').analyticAt (τ.open_source.mem_nhds hz)
  have hτ' : deriv τ z ≠ 0 := deriv_transition_ne_zero e e' hz
  rw [meromorphicOrderAt_congr (f₂ := fun w => deriv τ w * (η e ∘ τ) w)]
  · exact (meromorphicOrderAt_mul_of_ne_zero (f := η e ∘ τ) hτ.deriv hτ').trans
      (meromorphicOrderAt_comp_of_deriv_ne_zero hτ hτ')
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (τ.open_source.mem_nhds hz)] with w hw
    rw [(hη e e').2.2 w hw, mul_comm]
    rfl

/-- A meromorphic function is meromorphic, with the same order, in every chart. -/
theorem meromorphicAt_of_mem_atlas (hf : RiemannSurface.MeromorphicOn f univ) (e : atlas ℂ X)
    {z : ℂ} (hz : z ∈ e.1.target) :
    MeromorphicAt (f ∘ e.1.symm) z ∧
      meromorphicOrderAt (f ∘ e.1.symm) z = RiemannSurface.order f (e.1.symm z) := by
  set φ : atlas ℂ X := ⟨chartAt ℂ (e.1.symm z), chart_mem_atlas ℂ _⟩
  have hs : e.1.symm z ∈ φ.1.source := mem_chart_source ℂ _
  have hzτ : z ∈ (e.1.symm.trans φ.1).source := by simp [hz, hs]
  have hτ : AnalyticAt ℂ (e.1.symm.trans φ.1) z :=
    (differentiableOn_transition φ e).analyticAt ((e.1.symm.trans φ.1).open_source.mem_nhds hzτ)
  have hτ' := deriv_transition_ne_zero φ e hzτ
  have heq : f ∘ e.1.symm =ᶠ[𝓝 z] (f ∘ φ.1.symm) ∘ (e.1.symm.trans φ.1) := by
    filter_upwards [(e.1.symm.trans φ.1).open_source.mem_nhds hzτ] with w hw
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hw
    simp [φ.1.left_inv hw.2]
  have hm : MeromorphicAt (f ∘ φ.1.symm) ((e.1.symm.trans φ.1) z) := hf (e.1.symm z) trivial
  exact ⟨(hm.comp_analyticAt hτ).congr (heq.filter_mono nhdsWithin_le_nhds).symm,
    (meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds)).trans
      (meromorphicOrderAt_comp_of_deriv_ne_zero hτ hτ')⟩

/-- Cutting a function off on a clopen set keeps it meromorphic; its orders are those of the
function on the set and infinite off it. -/
theorem meromorphicAt_indicator {K : Set X} (hK : IsClopen K)
    (hf : RiemannSurface.MeromorphicAt f y) :
    RiemannSurface.MeromorphicAt (K.indicator f) y ∧
      (y ∈ K → RiemannSurface.order (K.indicator f) y = RiemannSurface.order f y) ∧
        (y ∉ K → RiemannSurface.order (K.indicator f) y = ⊤) := by
  have h := (chartAt ℂ y).continuousAt_symm ((chartAt ℂ y).map_source (mem_chart_source ℂ y))
  rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at h
  by_cases hy : y ∈ K
  · have heq : K.indicator f ∘ (chartAt ℂ y).symm =ᶠ[𝓝[≠] chartAt ℂ y y]
        f ∘ (chartAt ℂ y).symm :=
      (((h.eventually (hK.2.mem_nhds hy)).mono fun w hw =>
        indicator_of_mem hw f)).filter_mono nhdsWithin_le_nhds
    exact ⟨hf.congr heq.symm, fun _ => meromorphicOrderAt_congr heq, fun h => absurd hy h⟩
  · have heq : K.indicator f ∘ (chartAt ℂ y).symm =ᶠ[𝓝[≠] chartAt ℂ y y] 0 :=
      (((h.eventually (hK.1.isOpen_compl.mem_nhds hy)).mono fun w hw =>
        indicator_of_notMem hw f)).filter_mono nhdsWithin_le_nhds
    exact ⟨(MeromorphicAt.const 0 _).congr heq.symm, fun h => absurd h hy,
      fun _ => meromorphicOrderAt_eq_top_iff.2 heq⟩

end StableMappingClass.Moduli
