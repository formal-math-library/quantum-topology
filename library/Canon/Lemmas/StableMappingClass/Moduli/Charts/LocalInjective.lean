/-
A normalised cover is locally injective off its cut discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Function
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Combination

/-!
# Local injectivity of a cover

A function with a simple pole is injective near it, the value given to it there included, as is
one of local degree one.  So a normalised cover is injective near every point of its core.

## Main results

* `exists_nhds_injOn_of_order_eq_neg_one`, `exists_nhds_injOn_of_order_sub_eq_one`.
* `CoverDiscs.Normalises.exists_nhds_injOn`.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f : X → ℂ} {x : X}

omit [RiemannSurface X] in
/-- A function whose reading in the chart is injective near the point is injective near it. -/
theorem exists_nhds_injOn_of_chart
    (h : ∃ s ∈ 𝓝 (chartAt ℂ x x), InjOn (f ∘ (chartAt ℂ x).symm) s) :
    ∃ V ∈ 𝓝 x, InjOn f V := by
  obtain ⟨s, hs, hinj⟩ := h
  refine ⟨(chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' s, inter_mem
    ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
    (((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds hs),
    fun a ha b hb hab => (chartAt ℂ x).injOn ha.1 hb.1 (hinj ha.2 hb.2 ?_)⟩
  simp only [comp_apply, (chartAt ℂ x).left_inv ha.1, (chartAt ℂ x).left_inv hb.1, hab]

/-- An analytic function with non-zero derivative is injective near the point. -/
theorem exists_nhds_injOn_of_deriv_ne_zero {g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g c)
    (h : deriv g c ≠ 0) : ∃ s ∈ 𝓝 c, InjOn g s :=
  have hs := hg.hasStrictDerivAt.hasStrictFDerivAt_equiv h
  ⟨_, (hs.toOpenPartialHomeomorph g).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    (hs.toOpenPartialHomeomorph g).injOn⟩

/-- A function of local degree one is injective near the point. -/
theorem exists_nhds_injOn_of_order_sub_eq_one
    (hf : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (h : RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)) :
    ∃ V ∈ 𝓝 x, InjOn f V :=
  exists_nhds_injOn_of_chart (exists_nhds_injOn_of_deriv_ne_zero
    (analyticAt_chart (mem_chart_source ℂ x) hf)
    (deriv_comp_symm_ne_zero (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)
      (analyticAt_chart (mem_chart_source ℂ x) hf) h))

/-- A function with a simple pole is injective near it, whatever its value there. -/
theorem exists_nhds_injOn_of_order_eq_neg_one
    (h : RiemannSurface.order f x = ((-1 : ℤ) : WithTop ℤ)) : ∃ V ∈ 𝓝 x, InjOn f V := by
  refine exists_nhds_injOn_of_chart ?_
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = f ∘ (chartAt ℂ x).symm := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = chartAt ℂ x x := ⟨_, rfl⟩
  rw [← hG, ← hc]
  have hord : meromorphicOrderAt G c = ((-1 : ℤ) : WithTop ℤ) := by
    rw [hG, hc, ← order_eq_meromorphicOrderAt f (mem_chart_source ℂ x)]
    exact h
  have hmer : MeromorphicAt G c := by
    by_contra hn
    rw [meromorphicOrderAt_of_not_meromorphicAt hn] at hord
    simp at hord
  obtain ⟨g, hg, hg0, hev⟩ := (meromorphicOrderAt_eq_int_iff hmer).1 hord
  -- the inverse of the function has a simple zero
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℂ, k = fun w => (w - c) / g w := ⟨_, rfl⟩
  have hka : AnalyticAt ℂ k c := hk ▸ (analyticAt_id.sub analyticAt_const).div hg hg0
  have hkd : deriv k c ≠ 0 := by
    have hd : HasDerivAt k ((1 * g c - (c - c) * deriv g c) / g c ^ 2) c :=
      hk ▸ ((hasDerivAt_id c).sub_const c).div hg.differentiableAt.hasDerivAt hg0
    rw [hd.deriv, sub_self, zero_mul, sub_zero, one_mul]
    exact div_ne_zero hg0 (pow_ne_zero 2 hg0)
  obtain ⟨s, hs, hinj⟩ := exists_nhds_injOn_of_deriv_ne_zero hka hkd
  have hev' : ∀ᶠ w in 𝓝 c, (w = c ∨ G w = (w - c) ^ (-1 : ℤ) * g w) ∧ g w ≠ 0 ∧
      ‖w - c‖ * (‖G c‖ + 1) < ‖g w‖ := by
    have h₁ : Continuous fun w : ℂ => ‖w - c‖ * (‖G c‖ + 1) := by fun_prop
    filter_upwards [eventually_nhdsWithin_iff.1 hev, hg.continuousAt.eventually_ne hg0,
      (h₁.continuousAt.eventually_lt hg.continuousAt.norm (by simpa using norm_pos_iff.2 hg0))]
      with w hw hw' hw''
    exact ⟨(em (w = c)).imp_right fun hne => by simpa using hw hne, hw', hw''⟩
  refine ⟨_, inter_mem hs hev', fun a ha b hb hab => ?_⟩
  have key : ∀ w, (w = c ∨ G w = (w - c) ^ (-1 : ℤ) * g w) → g w ≠ 0 →
      ‖w - c‖ * (‖G c‖ + 1) < ‖g w‖ → w ≠ c → G w = (k w)⁻¹ ∧ ‖G c‖ < ‖G w‖ := by
    intro w h₁ h₂ h₃ hne
    have hw : G w = (w - c) ^ (-1 : ℤ) * g w := h₁.resolve_left hne
    refine ⟨by rw [hw, hk, zpow_neg_one, inv_div, div_eq_inv_mul], ?_⟩
    rw [hw, norm_mul, zpow_neg_one, norm_inv, inv_mul_eq_div,
      lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    nlinarith [norm_nonneg (w - c)]
  obtain ⟨has, h₁, h₂, h₃⟩ := ha
  obtain ⟨hbs, h₁', h₂', h₃'⟩ := hb
  rcases eq_or_ne a c with rfl | hac <;> rcases eq_or_ne b a with rfl | hbc
  · rfl
  · exact absurd (key b h₁' h₂' h₃' hbc).2 (by rw [hab]; exact lt_irrefl _)
  · rfl
  · rcases eq_or_ne b c with rfl | hbc'
    · exact absurd (key a h₁ h₂ h₃ hac).2 (by rw [hab]; exact lt_irrefl _)
    · refine hinj has hbs (inv_injective ?_)
      rw [← (key a h₁ h₂ h₃ hac).1, ← (key b h₁' h₂' h₃' hbc').1, hab]

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- A normalised cover is injective near every point of the core. -/
theorem CoverDiscs.Normalises.exists_nhds_injOn (hF : F.Normalises f P r) (x : F.core) :
    ∃ V ∈ 𝓝 (x : C.carrier), InjOn f V := by
  by_cases hx : (x : C.carrier) ∈ P
  · exact exists_nhds_injOn_of_order_eq_neg_one (hF.order_pole _ hx)
  · refine exists_nhds_injOn_of_order_sub_eq_one ?_ (hF.regular _ hx fun j h => ?_)
    · exact (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx).mono hF.mdifferentiableAt
    · have hj : F.center (.inl (.inl j)) ∈ F.core := h ▸ x.2
      exact absurd ((F.symm_mem_core_iff (by simp)).1 hj rfl) (by simp)

end StableMappingClass.Moduli
