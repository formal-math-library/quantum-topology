/-
The sign of a piecewise-linear map at a point of a set, and the signs on the two sides of a facet.
-/
import Canon.Lemmas.PL.AffineGerm
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The sign of a piecewise-linear map at a point

A map `f` of a finite-dimensional real normed space has the sign `ε = ±1` at the point `x` of the
set `C` when it is on `C`, near `x`, a selection among finitely many affine maps whose determinants
have the sign `ε`.  The sign is unique on sets with enough interior points, is locally constant and
multiplies under compositions; an injective continuous selection on a convex set with interior
points has one at every point.

## Main results

* `PL.exists_hasSignWithinAt`: the sign of an injective continuous selection exists.
* `PL.exists_hasSignWithinAt_facet`: if two such maps on a simplex agree on a facet and take no
  other value in common, then their signs at an inner point of the facet are opposite.
-/

open Set Filter Topology Module

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near the point `x` of the set `C` the map `f` is on `C` a selection among finitely many affine
maps whose determinants have the sign `ε`. -/
def HasSignWithinAt (ε : ℤˣ) (f : E → E) (C : Set E) (x : E) : Prop :=
  ∃ A : Finset (E →ᵃ[ℝ] E), (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧
    ∀ᶠ y in 𝓝[C] x, ∃ a ∈ A, f y = a y

namespace HasSignWithinAt

variable {ε ε' δ : ℤˣ} {f g : E → E} {C C' : Set E} {x : E}

/-- The sign on a set is the sign on smaller sets. -/
theorem mono (h : HasSignWithinAt ε f C x) (hC : C' ⊆ C) : HasSignWithinAt ε f C' x :=
  let ⟨A, hA, hf⟩ := h
  ⟨A, hA, nhdsWithin_mono x hC hf⟩

/-- The sign depends only on the germ of the map. -/
theorem congr (h : HasSignWithinAt ε f C x) (hg : g =ᶠ[𝓝[C] x] f) : HasSignWithinAt ε g C x :=
  let ⟨A, hA, hf⟩ := h
  ⟨A, hA, by
    filter_upwards [hf, hg] with y ⟨a, ha, hy⟩ hgy
    exact ⟨a, ha, hgy.trans hy⟩⟩

/-- The sign is locally constant. -/
theorem eventually (h : HasSignWithinAt ε f C x) :
    ∀ᶠ y in 𝓝[C] x, HasSignWithinAt ε f C y := by
  obtain ⟨A, hA, hf⟩ := h
  filter_upwards [eventually_eventually_nhdsWithin.2 hf] with y hy
  exact ⟨A, hA, hy⟩

/-- The sign is multiplied by `δ` when a selection among affine maps of sign `δ` follows. -/
theorem comp (h : HasSignWithinAt ε f C x) {B : Finset (E →ᵃ[ℝ] E)}
    (hB : ∀ b ∈ B, 0 < ((δ : ℤ) : ℝ) * LinearMap.det b.linear)
    (hg : ∀ᶠ y in 𝓝[C] x, ∃ b ∈ B, g y = b (f y)) : HasSignWithinAt (δ * ε) g C x := by
  classical
  obtain ⟨A, hA, hf⟩ := h
  refine ⟨Finset.image₂ (fun b a => b.comp a) B A, fun c hc => ?_, ?_⟩
  · obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc
    have h1 := mul_pos (hB b hb) (hA a ha)
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    push_cast
    linarith
  · filter_upwards [hf, hg] with y ⟨a, ha, hy⟩ ⟨b, hb, hy'⟩
    exact ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, by rw [hy', hy, AffineMap.comp_apply]⟩

variable [FiniteDimensional ℝ E]

/-- A map has at most one sign at a point to which the set has interior points nearby. -/
theorem unique (h : HasSignWithinAt ε f C x) (h' : HasSignWithinAt ε' f C x)
    (hx : x ∈ closure (interior C)) : ε = ε' := by
  obtain ⟨A, hA, hf⟩ := h
  obtain ⟨A', hA', hf'⟩ := h'
  obtain ⟨O, hO, hxO, hOC⟩ := mem_nhdsWithin.1 (hf.and hf')
  obtain ⟨z, hz⟩ := mem_closure_iff.1 hx O hO hxO
  obtain ⟨p, hp, hpp⟩ := exists_affine_eq_of_forall_exists_eq (A ×ˢ A') (W := O ∩ interior C)
    ⟨z, (hO.inter isOpen_interior).interior_eq.symm ▸ hz⟩ fun y hy => by
      obtain ⟨⟨a, ha, hfa⟩, a', ha', hfa'⟩ := hOC ⟨hy.1, interior_subset hy.2⟩
      exact ⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, hfa.symm.trans hfa'⟩
  obtain ⟨ha, ha'⟩ := Finset.mem_product.1 hp
  exact units_eq_of_mul_pos (hA _ ha) (hpp ▸ hA' _ ha')

/-- The sign is multiplied by `δ` when an affine map of sign `δ` precedes. -/
theorem comp_affine (T : E →ᵃ[ℝ] E) (hT : 0 < ((δ : ℤ) : ℝ) * LinearMap.det T.linear)
    (h : HasSignWithinAt ε f C (T x)) (hC : MapsTo T C' C) :
    HasSignWithinAt (ε * δ) (f ∘ T) C' x := by
  classical
  obtain ⟨A, hA, hf⟩ := h
  refine ⟨A.image fun a => a.comp T, fun c hc => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    have h1 := mul_pos (hA a ha) hT
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    push_cast
    linarith
  · filter_upwards [(T.continuous_of_finiteDimensional.continuousWithinAt.tendsto_nhdsWithin
      hC).eventually hf] with y ⟨a, ha, hy⟩
    exact ⟨a.comp T, Finset.mem_image_of_mem _ ha, hy⟩

end HasSignWithinAt

/-- A convex set with interior points has interior points near each of its points. -/
theorem nonempty_interior_ball_inter {C : Set E} (hC : Convex ℝ C) (hCi : (interior C).Nonempty)
    {x : E} (hx : x ∈ C) {r : ℝ} (hr : 0 < r) : (interior (Metric.ball x r ∩ C)).Nonempty := by
  have hxi : x ∈ closure (interior C) := by
    rw [hC.closure_interior_eq_closure_of_nonempty_interior hCi]
    exact subset_closure hx
  rw [interior_inter, Metric.isOpen_ball.interior_eq]
  exact mem_closure_iff.1 hxi _ Metric.isOpen_ball (Metric.mem_ball_self hr)

/-- An injective continuous selection on a convex set with interior points has a sign at each of its
points. -/
theorem exists_hasSignWithinAt [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C)
    (hCi : (interior C).Nonempty) {x : E} (hx : x ∈ C) {f : E → E} {u : Set E} (hu : u ∈ 𝓝[C] x)
    (hf : ContinuousOn f u) (hinj : InjOn f u) (A : Finset (E →ᵃ[ℝ] E))
    (hsel : ∀ y ∈ u, ∃ a ∈ A, f y = a y) : ∃ ε, HasSignWithinAt ε f C x := by
  classical
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhdsWithin_iff.1 hu
  obtain ⟨ε, hε⟩ := exists_sign_of_injOn_of_selection ((convex_ball x r).inter hC)
    (nonempty_interior_ball_inter hC hCi hx hr) (hf.mono hru) (hinj.mono hru) A
    fun y hy => hsel y (hru hy)
  refine ⟨ε, A.filter fun a => 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear,
    fun a ha => (Finset.mem_filter.1 ha).2, ?_⟩
  filter_upwards [inter_mem_nhdsWithin C (Metric.ball_mem_nhds x hr)] with y hy
  obtain ⟨a, ha, hdet, hfa⟩ := hε y ⟨hy.2, hy.1⟩
  exact ⟨a, Finset.mem_filter.2 ⟨ha, hdet⟩, hfa⟩

section Facet

variable {n : ℕ}

/-- The affine map that fixes the facet opposite to the vertex `b 0` of a simplex and takes this
vertex through the point `x` of the facet to the other side. -/
noncomputable def facetReflection (b : AffineBasis (Fin (n + 1)) ℝ E) (x : E) : E →ᵃ[ℝ] E :=
  AffineMap.id ℝ E +
    (LinearMap.toSpanSingleton ℝ E ((2 : ℝ) • (x - b 0))).toAffineMap.comp (b.coord 0)

variable {b : AffineBasis (Fin (n + 1)) ℝ E} {x : E}

/-- A formula for the reflection in a facet. -/
theorem facetReflection_apply (y : E) :
    facetReflection b x y = y + b.coord 0 y • (2 : ℝ) • (x - b 0) :=
  rfl

/-- The reflection in a facet fixes the points of the facet. -/
theorem facetReflection_of_coord_eq_zero {y : E} (hy : b.coord 0 y = 0) :
    facetReflection b x y = y := by
  rw [facetReflection_apply, hy, zero_smul, add_zero]

variable (hx : b.coord 0 x = 0)

include hx in
/-- The linear part of the coordinate is `-1` on the direction of the reflection. -/
theorem linear_coord_sub_basis : (b.coord 0).linear (x - b 0) = -1 := by
  rw [← vsub_eq_sub, AffineMap.linearMap_vsub, vsub_eq_sub, hx, b.coord_apply_eq, zero_sub]

include hx in
/-- The reflection in a facet reverses the orientation. -/
theorem det_facetReflection [FiniteDimensional ℝ E] :
    LinearMap.det (facetReflection b x).linear = -1 := by
  have h : (facetReflection b x).linear =
    LinearMap.transvection (b.coord 0).linear ((2 : ℝ) • (x - b 0)) := rfl
  rw [h, LinearMap.transvection.det, map_smul, linear_coord_sub_basis hx]
  norm_num

include hx in
/-- The reflection in a facet changes the sign of the coordinate that vanishes on the facet. -/
theorem coord_zero_facetReflection (y : E) : b.coord 0 (facetReflection b x y) = -b.coord 0 y := by
  have h := (b.coord 0).map_vadd y (b.coord 0 y • (2 : ℝ) • (x - b 0))
  rw [map_smul, map_smul, linear_coord_sub_basis hx, vadd_eq_add, vadd_eq_add, smul_eq_mul,
    smul_eq_mul] at h
  rw [facetReflection_apply, add_comm y, h]
  ring

include hx in
/-- The reflection in a facet is an involution. -/
theorem facetReflection_facetReflection (y : E) :
    facetReflection b x (facetReflection b x y) = y := by
  rw [facetReflection_apply, coord_zero_facetReflection hx, facetReflection_apply]
  module

/-- **The signs on the two sides of a facet.** Let two injective continuous selections on a simplex,
near an inner point `x` of a facet, agree on the facet and take no other value in common.  Then they
have opposite signs at `x`. -/
theorem exists_hasSignWithinAt_facet [FiniteDimensional ℝ E] {f₁ f₂ : E → E} {u₁ u₂ : Set E}
    (hx0 : b.coord 0 x = 0) (hx : ∀ i, i ≠ 0 → 0 < b.coord i x)
    (hu₁ : u₁ ∈ 𝓝[convexHull ℝ (range b)] x) (hu₂ : u₂ ∈ 𝓝[convexHull ℝ (range b)] x)
    (hf₁ : ContinuousOn f₁ u₁) (hf₂ : ContinuousOn f₂ u₂) (hi₁ : InjOn f₁ u₁) (hi₂ : InjOn f₂ u₂)
    (h : ∀ y ∈ u₁, ∀ z ∈ u₂, f₁ y = f₂ z → b.coord 0 z = 0)
    (h' : ∀ y ∈ u₁ ∩ u₂, b.coord 0 y = 0 → f₁ y = f₂ y) (A₁ A₂ : Finset (E →ᵃ[ℝ] E))
    (hA₁ : ∀ y ∈ u₁, ∃ a ∈ A₁, f₁ y = a y) (hA₂ : ∀ y ∈ u₂, ∃ a ∈ A₂, f₂ y = a y) :
    ∃ ε, HasSignWithinAt ε f₁ (convexHull ℝ (range b)) x ∧
      HasSignWithinAt (-ε) f₂ (convexHull ℝ (range b)) x := by
  classical
  have hcont (i : Fin (n + 1)) : Continuous (b.coord i) :=
    (b.coord i).continuous_of_finiteDimensional
  have hR : Continuous (facetReflection b x) :=
    (facetReflection b x).continuous_of_finiteDimensional
  have hRx : facetReflection b x x = x := facetReflection_of_coord_eq_zero hx0
  have hC : ∀ y, y ∈ convexHull ℝ (range b) ↔ ∀ i, 0 ≤ b.coord i y := fun y => by
    rw [b.convexHull_eq_nonneg_coord]
    rfl
  -- a ball around `x` on which all is as it should be
  have hN₁ : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ 0 → 0 < b.coord i y :=
    eventually_all.2 fun i => by
      by_cases hi : i = 0
      · exact Eventually.of_forall fun y h => absurd hi h
      · exact ((hcont i).continuousAt.eventually (lt_mem_nhds (hx i hi))).mono fun y h _ => h
  have hN₂ : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ 0 → 0 < b.coord i (facetReflection b x y) := by
    have := hR.tendsto x
    rw [hRx] at this
    exact this.eventually hN₁
  have hN₃ : ∀ᶠ y in 𝓝 x, y ∈ convexHull ℝ (range b) → y ∈ u₁ := mem_nhdsWithin_iff_eventually.1 hu₁
  have hN₄ : ∀ᶠ y in 𝓝 x, facetReflection b x y ∈ convexHull ℝ (range b) →
      facetReflection b x y ∈ u₂ := by
    have := hR.tendsto x
    rw [hRx] at this
    exact this.eventually (mem_nhdsWithin_iff_eventually.1 hu₂)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hN₁.and (hN₂.and (hN₃.and hN₄)))
  have hB₁ : ∀ y ∈ Metric.ball x r, 0 ≤ b.coord 0 y → y ∈ u₁ := fun y hy h0 =>
    (hball y hy).2.2.1 ((hC y).2 fun i => by
      by_cases hi : i = 0
      · rw [hi]; exact h0
      · exact ((hball y hy).1 i hi).le)
  have hB₂ : ∀ y ∈ Metric.ball x r, b.coord 0 y ≤ 0 → facetReflection b x y ∈ u₂ := fun y hy h0 =>
    (hball y hy).2.2.2 ((hC _).2 fun i => by
      by_cases hi : i = 0
      · rw [hi, coord_zero_facetReflection hx0]; exact neg_nonneg.2 h0
      · exact ((hball y hy).2.1 i hi).le)
  let F : E → E := fun y => if 0 ≤ b.coord 0 y then f₁ y else f₂ (facetReflection b x y)
  have hF₁ : ∀ y, 0 ≤ b.coord 0 y → F y = f₁ y := fun y hy => if_pos hy
  have hF₂ : ∀ y, b.coord 0 y < 0 → F y = f₂ (facetReflection b x y) := fun y hy =>
    if_neg (not_le.2 hy)
  have hFc : ContinuousOn F (Metric.ball x r) := by
    have hcl : IsClosed {y | 0 ≤ b.coord 0 y} := isClosed_le continuous_const (hcont 0)
    have hcl' : closure {y | ¬ 0 ≤ b.coord 0 y} ⊆ {y | b.coord 0 y ≤ 0} :=
      closure_minimal (fun y hy => (not_le.1 hy).le) (isClosed_le (hcont 0) continuous_const)
    refine ContinuousOn.if (fun y hy => ?_) (hf₁.mono fun y hy => ?_)
      (hf₂.comp hR.continuousOn fun y hy => hB₂ y hy.1 (hcl' hy.2))
    · have h1 : y ∈ {y | 0 ≤ b.coord 0 y} := by
        rw [← hcl.closure_eq]
        exact frontier_subset_closure hy.2
      have h2 : b.coord 0 y ≤ 0 := hcl' (by
        have := hy.2
        rw [frontier_eq_closure_inter_closure] at this
        exact this.2)
      have h0 := le_antisymm h2 h1
      have h3 := hB₂ y hy.1 h2
      rw [facetReflection_of_coord_eq_zero h0] at h3 ⊢
      exact h' y ⟨hB₁ y hy.1 h1, h3⟩ h0
    · have h1 : y ∈ {y | 0 ≤ b.coord 0 y} := by
        rw [← hcl.closure_eq]
        exact hy.2
      exact hB₁ y hy.1 h1
  have hFi : InjOn F (Metric.ball x r) := by
    have key : ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, 0 ≤ b.coord 0 y → b.coord 0 z < 0 →
        F y ≠ F z := fun y hy z hz h1 h2 hyz => by
      rw [hF₁ y h1, hF₂ z h2] at hyz
      have := h y (hB₁ y hy h1) _ (hB₂ z hz h2.le) hyz
      rw [coord_zero_facetReflection hx0] at this
      linarith
    intro y hy z hz hyz
    rcases le_or_gt 0 (b.coord 0 y) with h1 | h1 <;> rcases le_or_gt 0 (b.coord 0 z) with h2 | h2
    · rw [hF₁ y h1, hF₁ z h2] at hyz
      exact hi₁ (hB₁ y hy h1) (hB₁ z hz h2) hyz
    · exact absurd hyz (key y hy z hz h1 h2)
    · exact absurd hyz.symm (key z hz y hy h2 h1)
    · rw [hF₂ y h1, hF₂ z h2] at hyz
      have := hi₂ (hB₂ y hy h1.le) (hB₂ z hz h2.le) hyz
      rw [← facetReflection_facetReflection hx0 y, this, facetReflection_facetReflection hx0]
  obtain ⟨ε, A, hA, hF⟩ := exists_hasSignWithinAt (C := univ) convex_univ
    (by rw [interior_univ]; exact univ_nonempty) (mem_univ x) (f := F)
    (u := Metric.ball x r) (by rw [nhdsWithin_univ]; exact Metric.ball_mem_nhds x hr) hFc hFi
    (A₁ ∪ A₂.image fun a => a.comp (facetReflection b x)) fun y hy => by
      rcases le_or_gt 0 (b.coord 0 y) with h1 | h1
      · obtain ⟨a, ha, hay⟩ := hA₁ y (hB₁ y hy h1)
        exact ⟨a, Finset.mem_union_left _ ha, (hF₁ y h1).trans hay⟩
      · obtain ⟨a, ha, hay⟩ := hA₂ _ (hB₂ y hy h1.le)
        exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha), (hF₂ y h1).trans hay⟩
  have hε : HasSignWithinAt ε F univ x := ⟨A, hA, hF⟩
  refine ⟨ε, (hε.mono (subset_univ _)).congr ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hF₁ y ((hC y).1 hy 0)).symm
  · have h1 : HasSignWithinAt (ε * -1) (F ∘ facetReflection b x) univ x :=
      HasSignWithinAt.comp_affine (facetReflection b x) (by
        rw [det_facetReflection hx0]
        norm_num) (by rw [hRx]; exact hε) (mapsTo_univ _ _)
    rw [mul_neg_one] at h1
    refine (h1.mono (subset_univ _)).congr ?_
    filter_upwards [hu₁, hu₂, self_mem_nhdsWithin] with y hy₁ hy₂ hyC
    rcases ((hC y).1 hyC 0).eq_or_lt with h0 | h0
    · rw [Function.comp_apply, facetReflection_of_coord_eq_zero h0.symm, hF₁ y h0.le]
      exact (h' y ⟨hy₁, hy₂⟩ h0.symm).symm
    · rw [Function.comp_apply, hF₂ _ (by rw [coord_zero_facetReflection hx0]; linarith),
        facetReflection_facetReflection hx0]

end Facet

end PL
