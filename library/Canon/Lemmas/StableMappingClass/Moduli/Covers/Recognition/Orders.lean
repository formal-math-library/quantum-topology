/-
Orders of functions transported by injective holomorphic maps.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Liftable
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# Orders and injective maps

An injective holomorphic map carries the order of a function to that of its pullback.  A function
is unramified where it is injective nearby, and simply ramified where it is a constant plus the
square of a coordinate.

## Main results

* `StableMappingClass.Moduli.order_apply_eq_of_comp_eqOn`
* `StableMappingClass.Moduli.order_sub_eq_one_of_injOn`
* `StableMappingClass.Moduli.order_sub_eq_two_of_square`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- An injective holomorphic map keeps the order of a function. -/
theorem order_apply_eq_of_comp_eqOn {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {Φ : X → Y} {U : Set X} (hU : IsOpen U)
    (hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ U) (hinj : InjOn Φ U) {f : X → ℂ} {G : Y → ℂ}
    (heq : ∀ x ∈ U, G (Φ x) = f x) {x : X} (hx : x ∈ U) :
    RiemannSurface.order G (Φ x) = RiemannSurface.order f x := by
  set χ := chartAt ℂ (Φ x)
  set W := U ∩ Φ ⁻¹' χ.source
  have hW : IsOpen W := hΦ.continuousOn.isOpen_inter_preimage hU χ.open_source
  have hxW : x ∈ W := ⟨hx, mem_chart_source ℂ _⟩
  obtain ⟨e, he, hsrc, -, hev⟩ := Necks.exists_chart_of_injOn (u := χ ∘ Φ) hW
    ((mdifferentiable_chart (Φ x)).1.comp (hΦ.mono inter_subset_left) fun v hv => hv.2)
    (fun v hv v' hv' h => hinj hv.1 hv'.1 (χ.injOn hv.2 hv'.2 h)) ⟨x, hxW⟩
  have hxe : x ∈ e.source := hsrc.symm ▸ hxW
  rw [order_eq_meromorphicOrderAt_of_mem_atlas G (IsManifold.chart_mem_maximalAtlas (Φ x))
    (mem_chart_source ℂ _), order_eq_meromorphicOrderAt_of_mem_atlas f he hxe,
    show e x = χ (Φ x) from hev x]
  refine meromorphicOrderAt_congr (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
  have hmem0 : χ (Φ x) ∈ e.target := by
    have := e.map_source hxe
    rwa [hev] at this
  filter_upwards [e.open_target.mem_nhds hmem0] with w hw
  have hmem : e.symm w ∈ W := hsrc ▸ e.map_target hw
  have hw' : χ (Φ (e.symm w)) = w := (hev _).symm.trans (e.right_inv hw)
  change G (χ.symm w) = f (e.symm w)
  conv_lhs => rw [← hw', χ.left_inv hmem.2]
  exact heq _ hmem.1

/-- A function is unramified where it is injective nearby. -/
theorem order_sub_eq_one_of_injOn {F : X → ℂ} {V : Set X} (hV : IsOpen V)
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V) (hinj : InjOn F V) {x : X} (hx : x ∈ V) :
    RiemannSurface.order (fun y => F y - F x) x = ((1 : ℤ) : WithTop ℤ) := by
  obtain ⟨e, he, hsrc, -, hev⟩ := Necks.exists_chart_of_injOn hV hF hinj ⟨x, hx⟩
  have hxe : x ∈ e.source := hsrc.symm ▸ hx
  have ha : AnalyticAt ℂ (fun w : ℂ => w - F x) (F x) := analyticAt_id.sub analyticAt_const
  have hmem0 : F x ∈ e.target := hev x ▸ e.map_source hxe
  have hev0 : (fun y => F y - F x) ∘ e.symm =ᶠ[𝓝 (F x)] fun w => w - F x := by
    filter_upwards [e.open_target.mem_nhds hmem0] with w hw
    change F (e.symm w) - F x = w - F x
    rw [← hev, e.right_inv hw]
  have h1 : analyticOrderAt (fun w : ℂ => w - F x) (F x) = 1 :=
    (analyticAt_id (z := F x)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero (by simp)
  rw [order_eq_meromorphicOrderAt_of_mem_atlas _ he hxe, hev,
    meromorphicOrderAt_congr (hev0.filter_mono nhdsWithin_le_nhds), ha.meromorphicOrderAt_eq, h1]
  rfl

/-- A constant plus the square of a coordinate is simply ramified at its centre. -/
theorem order_sub_eq_two_of_square {F ζ : X → ℂ} {V : Set X} (hV : IsOpen V)
    (hζ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ζ V) (hinj : InjOn ζ V) {x : X} (hx : x ∈ V)
    (hζ0 : ζ x = 0) (hF : ∀ y ∈ V, F y = F x + ζ y ^ 2) :
    RiemannSurface.order (fun y => F y - F x) x = ((2 : ℤ) : WithTop ℤ) := by
  obtain ⟨e, he, hsrc, -, hev⟩ := Necks.exists_chart_of_injOn hV hζ hinj ⟨x, hx⟩
  have hxe : x ∈ e.source := hsrc.symm ▸ hx
  have hmem0 : (0 : ℂ) ∈ e.target := by
    have := e.map_source hxe
    rwa [hev, hζ0] at this
  have hev0 : (fun y => F y - F x) ∘ e.symm =ᶠ[𝓝 0] fun w => w ^ 2 := by
    filter_upwards [e.open_target.mem_nhds hmem0] with w hw
    have hmem : e.symm w ∈ V := hsrc ▸ e.map_target hw
    change F (e.symm w) - F x = w ^ 2
    rw [hF _ hmem, add_sub_cancel_left, ← hev, e.right_inv hw]
  rw [order_eq_meromorphicOrderAt_of_mem_atlas _ he hxe, hev, hζ0,
    meromorphicOrderAt_congr (hev0.filter_mono nhdsWithin_le_nhds)]
  refine (meromorphicOrderAt_eq_int_iff (f := fun w : ℂ => w ^ 2)
    ((analyticAt_id (z := (0 : ℂ))).pow 2).meromorphicAt).2
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w => ?_⟩
  simp

end StableMappingClass.Moduli
