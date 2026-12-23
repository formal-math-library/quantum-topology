import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Surfaces for the Bruschlinsky group: homeomorphisms, sign changes, disjoint unions

`Bruschlinsky.IsSurface κ c sgn` (in `Canon.Lemmas.Topology.Bruschlinsky`) says that a space
with boundary circles `c i` behaves, for its classes of maps to the circle, as a compact
oriented surface.  That file proves that the condition is kept by gluing along circles.  Here are
three other ways of making new surfaces from old ones, each with the rank of the classes of one
component with degree zero along the boundary (`Bruschlinsky.kernelAt`); half of that rank is
the genus.

## Main results

* `Bruschlinsky.IsSurface.of_homeomorph`, `Bruschlinsky.finrank_kernelAt_of_homeomorph`:
  transport along a homeomorphism that matches the components and matches the circles up to
  the degrees of the classes (so up to reparametrisation and reindexing).
* `Bruschlinsky.IsSurface.neg`: all signs may be changed at once.
* `Bruschlinsky.IsSurface.sum`, `Bruschlinsky.finrank_kernelAt_sum_inl`,
  `Bruschlinsky.finrank_kernelAt_sum_inr`: disjoint unions; the classes of `X ⊕ Y` are the
  pairs of a class of `X` and a class of `Y` (`Bruschlinsky.sumRestrict_injective`,
  `Bruschlinsky.sumRestrict_surjective`).
-/

open Module

noncomputable section

namespace Bruschlinsky

/-! ### Transport along a homeomorphism -/

section Transport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map naming the components of a space gives one on a homeomorphic space, after a bijection
of the names. -/
theorem IsComponentMap.of_homeomorph {V V' : Type*} {κ : X → V} {κ' : Y → V'}
    (hκ : IsComponentMap κ) (e : X ≃ₜ Y) (t : V ≃ V') (h : ∀ x, κ' (e x) = t (κ x)) :
    IsComponentMap κ' where
  isLocallyConstant := by
    have hκ' : κ' = t ∘ κ ∘ e.symm := by
      funext y
      rw [Function.comp_apply, Function.comp_apply, ← h, e.apply_symm_apply]
    rw [hκ']
    exact (hκ.isLocallyConstant.comp_continuous e.symm.continuous).comp t
  isConnected_fiber := fun v' => by
    have hs : κ' ⁻¹' {v'} = e '' (κ ⁻¹' {t.symm v'}) := by
      rw [e.image_eq_preimage_symm]
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [Equiv.eq_symm_apply, ← h, e.apply_symm_apply]
    rw [hs]
    exact (hκ.isConnected_fiber _).image _ e.continuous.continuousOn

/-- If a homeomorphism matches two families of circles up to the degrees of the classes, then
the classes with degree zero along one family correspond, by pulling back, to the classes with
degree zero along the other. -/
theorem kernel_eq_map_of_homeomorph {ι ι' : Type*} (e : X ≃ₜ Y) (s : ι ≃ ι')
    {c : ι → C(Circle, X)} {c' : ι' → C(Circle, Y)}
    (hc : ∀ i α, degree (c' (s i)) α = degree (c i) (pullbackEquiv e α)) :
    kernel c' = (kernel c).map (pullbackEquiv e).symm.toLinearMap := by
  ext α
  rw [mem_kernel, Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem_kernel]
  constructor
  · intro h i
    rw [← hc]
    exact h (s i)
  · intro h i'
    obtain ⟨i, rfl⟩ := s.surjective i'
    rw [hc]
    exact h i

/-- The classes supported on the image of a set under a homeomorphism correspond, by pulling
back, to the classes supported on the set. -/
theorem supported_preimage_symm (e : X ≃ₜ Y) (S : Set X) :
    supported (e.symm ⁻¹' S) = (supported S).map (pullbackEquiv e).symm.toLinearMap := by
  ext β
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem_supported, mem_supported,
    pullbackEquiv_apply]
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact ⟨u.comp (e : C(X, Y)), rfl, fun x hx => hu (e x) (by simpa using hx)⟩
  · rintro ⟨w, hw, hw'⟩
    refine ⟨w.comp (e.symm : C(Y, X)), ?_, fun y hy => hw' (e.symm y) hy⟩
    rw [← pullback_cls, hw, ← pullbackEquiv_apply]
    exact (pullbackEquiv e).symm_apply_apply β

/-- **Transport of the rank of a component.**  The rank of the classes of one component with
degree zero along the circles is the same for two spaces related by a homeomorphism that
matches the circles, up to the degrees of the classes, and the component. -/
theorem finrank_kernelAt_of_homeomorph {V V' ι ι' : Type*} (e : X ≃ₜ Y) (s : ι ≃ ι')
    {κ : X → V} {κ' : Y → V'} {c : ι → C(Circle, X)} {c' : ι' → C(Circle, Y)}
    (hc : ∀ i α, degree (c' (s i)) α = degree (c i) (pullbackEquiv e α))
    {v : V} {v' : V'} (hκ : ∀ x, κ' (e x) = v' ↔ κ x = v) :
    finrank ℤ (kernelAt κ' c' v') = finrank ℤ (kernelAt κ c v) := by
  have hs : κ' ⁻¹' {v'} = e.symm ⁻¹' (κ ⁻¹' {v}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← hκ, e.apply_symm_apply]
  have h : kernelAt κ' c' v' = (kernelAt κ c v).map (pullbackEquiv e).symm.toLinearMap := by
    rw [kernelAt, kernelAt, Submodule.map_inf _ (pullbackEquiv e).symm.injective,
      ← kernel_eq_map_of_homeomorph e s hc, ← supported_preimage_symm, hs]
  rw [h]
  exact ((pullbackEquiv e).symm.submoduleMap (kernelAt κ c v)).symm.finrank_eq

/-- **Transport of the surface condition.**  A space homeomorphic to one that behaves as a
surface behaves as a surface, when the homeomorphism matches the names of the components, the
circles up to the degrees of the classes, the components of the circles and their signs. -/
theorem IsSurface.of_homeomorph {V V' ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq V]
    [DecidableEq V'] (e : X ≃ₜ Y) (s : ι ≃ ι') (t : V ≃ V') {κ : X → V} {κ' : Y → V'}
    {c : ι → C(Circle, X)} {c' : ι' → C(Circle, Y)} {sgn : ι → ℤ} {sgn' : ι' → ℤ}
    (h : IsSurface κ c sgn) (hκ : ∀ x, κ' (e x) = t (κ x))
    (hc : ∀ i α, degree (c' (s i)) α = degree (c i) (pullbackEquiv e α))
    (hlab : ∀ i, κ' (c' (s i) 1) = t (κ (c i 1))) (hsgn : ∀ i, sgn' (s i) = sgn i) :
    IsSurface κ' c' sgn' where
  toIsComponentMap := h.toIsComponentMap.of_homeomorph e t hκ
  exists_degree_iff := fun d => by
    have hsum : ∀ v, ∑ i' with κ' (c' i' 1) = t v, sgn' i' * d i' =
        ∑ i with κ (c i 1) = v, sgn i * d (s i) := fun v => by
      simp only [Finset.sum_filter]
      refine (Fintype.sum_equiv s _ _ fun i => ?_).symm
      simp only [hlab, hsgn, t.apply_eq_iff_eq]
    have key := h.exists_degree_iff fun i => d (s i)
    constructor
    · rintro ⟨α, hα⟩ v'
      obtain ⟨v, rfl⟩ := t.surjective v'
      rw [hsum]
      refine key.1 ⟨pullbackEquiv e α, fun i => ?_⟩ v
      rw [← hc]
      exact hα (s i)
    · intro H
      obtain ⟨β, hβ⟩ := key.2 fun v => by
        rw [← hsum]
        exact H (t v)
      refine ⟨(pullbackEquiv e).symm β, fun i' => ?_⟩
      obtain ⟨i, rfl⟩ := s.surjective i'
      rw [hc, LinearEquiv.apply_symm_apply]
      exact hβ i
  finite_kernel := by
    have := h.finite_kernel
    rw [kernel_eq_map_of_homeomorph e s hc]
    exact Module.Finite.map _ _

/-- **Reversal.**  Changing all the signs of the boundary circles keeps the surface
condition. -/
theorem IsSurface.neg {V ι : Type*} [Fintype ι] [DecidableEq V] {κ : X → V}
    {c : ι → C(Circle, X)} {sgn : ι → ℤ} (h : IsSurface κ c sgn) :
    IsSurface κ c fun i => -sgn i where
  toIsComponentMap := h.toIsComponentMap
  exists_degree_iff := fun d => by
    rw [h.exists_degree_iff d]
    refine forall_congr' fun v => ?_
    simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
  finite_kernel := h.finite_kernel

end Transport

/-! ### Disjoint unions -/

section Sum

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A class on each summand comes from one class on the disjoint union. -/
theorem exists_pullback_inl_inr (α : H1 X) (β : H1 Y) :
    ∃ γ : H1 (X ⊕ Y), pullback ⟨Sum.inl, continuous_inl⟩ γ = α ∧
      pullback ⟨Sum.inr, continuous_inr⟩ γ = β := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  obtain ⟨v, rfl⟩ := cls_surjective β
  exact ⟨cls ⟨Sum.elim u v, u.continuous.sumElim v.continuous⟩, rfl, rfl⟩

/-- A class on a disjoint union that vanishes on both summands vanishes. -/
theorem eq_zero_of_pullback_inl_inr {γ : H1 (X ⊕ Y)}
    (h₁ : pullback ⟨Sum.inl, continuous_inl⟩ γ = 0)
    (h₂ : pullback ⟨Sum.inr, continuous_inr⟩ γ = 0) : γ = 0 := by
  obtain ⟨w, rfl⟩ := cls_surjective γ
  rw [pullback_cls, cls_eq_zero_iff] at h₁ h₂
  obtain ⟨F, hF⟩ := h₁
  obtain ⟨G, hG⟩ := h₂
  rw [cls_eq_zero_iff]
  refine ⟨⟨Sum.elim F G, F.continuous.sumElim G.continuous⟩, ?_⟩
  rintro (x | y)
  · exact hF x
  · exact hG y

/-- The restriction of the classes of a disjoint union to the two summands. -/
def sumRestrict (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    H1 (X ⊕ Y) →ₗ[ℤ] H1 X × H1 Y :=
  (pullback ⟨Sum.inl, continuous_inl⟩).prod (pullback ⟨Sum.inr, continuous_inr⟩)

/-- Restriction to the two summands is injective. -/
theorem sumRestrict_injective : Function.Injective (sumRestrict X Y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro γ hγ
  exact eq_zero_of_pullback_inl_inr (congrArg Prod.fst hγ) (congrArg Prod.snd hγ)

/-- Restriction to the two summands is surjective. -/
theorem sumRestrict_surjective : Function.Surjective (sumRestrict X Y) := fun z => by
  obtain ⟨γ, h₁, h₂⟩ := exists_pullback_inl_inr z.1 z.2
  exact ⟨γ, Prod.ext h₁ h₂⟩

/-- The maps naming the components of two spaces name the components of their disjoint
union. -/
theorem IsComponentMap.sumMap {V V' : Type*} {κ : X → V} {κ' : Y → V'} (hκ : IsComponentMap κ)
    (hκ' : IsComponentMap κ') : IsComponentMap (Sum.map κ κ') where
  isLocallyConstant := fun s => by
    rw [isOpen_sum_iff]
    exact ⟨hκ.isLocallyConstant (Sum.inl ⁻¹' s), hκ'.isLocallyConstant (Sum.inr ⁻¹' s)⟩
  isConnected_fiber := by
    rintro (v | v)
    · have h : Sum.map κ κ' ⁻¹' {Sum.inl v} = Sum.inl '' (κ ⁻¹' {v}) := by
        ext (x | y) <;> simp
      rw [h]
      exact (hκ.isConnected_fiber v).image _ continuous_inl.continuousOn
    · have h : Sum.map κ κ' ⁻¹' {Sum.inr v} = Sum.inr '' (κ' ⁻¹' {v}) := by
        ext (x | y) <;> simp
      rw [h]
      exact (hκ'.isConnected_fiber v).image _ continuous_inr.continuousOn

variable {ι ι' : Type*} (c : ι → C(Circle, X)) (c' : ι' → C(Circle, Y))

/-- A class of a disjoint union has degree zero along the circles of both summands exactly
when its two restrictions have degree zero along the circles. -/
theorem mem_kernel_sum {γ : H1 (X ⊕ Y)} :
    γ ∈ kernel (Sum.elim (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
        fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j)) ↔
      pullback ⟨Sum.inl, continuous_inl⟩ γ ∈ kernel c ∧
        pullback ⟨Sum.inr, continuous_inr⟩ γ ∈ kernel c' := by
  rw [mem_kernel, mem_kernel, mem_kernel]
  constructor
  · intro h
    exact ⟨fun i => (degree_pullback ⟨Sum.inl, continuous_inl⟩ (c i) γ).trans (h (Sum.inl i)),
      fun j => (degree_pullback ⟨Sum.inr, continuous_inr⟩ (c' j) γ).trans (h (Sum.inr j))⟩
  · rintro ⟨h₁, h₂⟩ (i | j)
    · exact (degree_pullback ⟨Sum.inl, continuous_inl⟩ (c i) γ).symm.trans (h₁ i)
    · exact (degree_pullback ⟨Sum.inr, continuous_inr⟩ (c' j) γ).symm.trans (h₂ j)

/-- Restriction to the two summands carries the classes of the disjoint union with degree zero
along all the circles onto the pairs of such classes. -/
theorem map_sumRestrict_kernel :
    (kernel (Sum.elim (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
        fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j))).map
      (sumRestrict X Y) = (kernel c).prod (kernel c') := by
  ext z
  rw [Submodule.mem_map, Submodule.mem_prod]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact (mem_kernel_sum c c').1 hγ
  · intro hz
    obtain ⟨γ, h₁, h₂⟩ := exists_pullback_inl_inr z.1 z.2
    refine ⟨γ, (mem_kernel_sum c c').2 ⟨?_, ?_⟩, Prod.ext h₁ h₂⟩
    · rw [h₁]
      exact hz.1
    · rw [h₂]
      exact hz.2

/-- The classes of a disjoint union with degree zero along the circles form a finitely generated
group as soon as they do on both summands, and the ranks add. -/
theorem finite_kernel_sum_and_finrank [Module.Finite ℤ (kernel c)]
    [Module.Finite ℤ (kernel c')] :
    Module.Finite ℤ (kernel (Sum.elim
        (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
        fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j))) ∧
      finrank ℤ (kernel (Sum.elim
        (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
        fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j))) =
        finrank ℤ (kernel c) + finrank ℤ (kernel c') := by
  obtain ⟨hf, hr⟩ := Submodule.finite_prod_and_finrank_eq (kernel c) (kernel c')
  have e := (Submodule.equivMapOfInjective (sumRestrict X Y) sumRestrict_injective _).trans
    (LinearEquiv.ofEq _ _ (map_sumRestrict_kernel c c'))
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, hr]⟩

variable {V V' : Type*} [DecidableEq V] [DecidableEq V'] [Fintype ι] [Fintype ι']

/-- A sum over the circles of a disjoint union that lie on a component of the first summand is
a sum over the circles of the first summand. -/
theorem sum_filter_sum_inl (κ : X → V) (κ' : Y → V') (F : ι ⊕ ι' → ℤ) (v : V) :
    ∑ k with Sum.map κ κ'
        (Sum.elim (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
          (fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j)) k 1) = Sum.inl v,
        F k = ∑ i with κ (c i 1) = v, F (Sum.inl i) := by
  simp only [Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp

/-- A sum over the circles of a disjoint union that lie on a component of the second summand
is a sum over the circles of the second summand. -/
theorem sum_filter_sum_inr (κ : X → V) (κ' : Y → V') (F : ι ⊕ ι' → ℤ) (v : V') :
    ∑ k with Sum.map κ κ'
        (Sum.elim (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
          (fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j)) k 1) = Sum.inr v,
        F k = ∑ j with κ' (c' j 1) = v, F (Sum.inr j) := by
  simp only [Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp

variable {c c'}

/-- **Disjoint unions.**  The disjoint union of two spaces that behave as surfaces behaves as a
surface, with the boundary circles and the signs of both. -/
theorem IsSurface.sum {V V' ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq V]
    [DecidableEq V'] {κ : X → V} {κ' : Y → V'} {c : ι → C(Circle, X)} {c' : ι' → C(Circle, Y)}
    {sgn : ι → ℤ} {sgn' : ι' → ℤ} (h : IsSurface κ c sgn) (h' : IsSurface κ' c' sgn') :
    IsSurface (Sum.map κ κ')
      (Sum.elim (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
        fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j))
      (Sum.elim sgn sgn') where
  toIsComponentMap := h.toIsComponentMap.sumMap h'.toIsComponentMap
  exists_degree_iff := fun d => by
    constructor
    · rintro ⟨γ, hγ⟩ (v | v)
      · rw [sum_filter_sum_inl]
        refine (h.exists_degree_iff fun i => d (Sum.inl i)).1
          ⟨pullback ⟨Sum.inl, continuous_inl⟩ γ, fun i => ?_⟩ v
        rw [degree_pullback]
        exact hγ (Sum.inl i)
      · rw [sum_filter_sum_inr]
        refine (h'.exists_degree_iff fun j => d (Sum.inr j)).1
          ⟨pullback ⟨Sum.inr, continuous_inr⟩ γ, fun j => ?_⟩ v
        rw [degree_pullback]
        exact hγ (Sum.inr j)
    · intro H
      obtain ⟨α, hα⟩ := (h.exists_degree_iff fun i => d (Sum.inl i)).2 fun v => by
        have := H (Sum.inl v)
        rwa [sum_filter_sum_inl] at this
      obtain ⟨β, hβ⟩ := (h'.exists_degree_iff fun j => d (Sum.inr j)).2 fun v => by
        have := H (Sum.inr v)
        rwa [sum_filter_sum_inr] at this
      obtain ⟨γ, rfl, rfl⟩ := exists_pullback_inl_inr α β
      refine ⟨γ, ?_⟩
      rintro (i | j)
      · exact (degree_pullback ⟨Sum.inl, continuous_inl⟩ (c i) γ).symm.trans (hα i)
      · exact (degree_pullback ⟨Sum.inr, continuous_inr⟩ (c' j) γ).symm.trans (hβ j)
  finite_kernel := by
    have := h.finite_kernel
    have := h'.finite_kernel
    exact (finite_kernel_sum_and_finrank c c').1

end Sum

/-! ### The components of a disjoint union -/

section SumComponents

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A class of a disjoint union is supported on a component of the first summand exactly when
its restriction to the first summand is supported there and its restriction to the second
summand is zero. -/
theorem mem_supported_sumMap_inl {V V' : Type*} (κ : X → V) (κ' : Y → V') {γ : H1 (X ⊕ Y)}
    (v : V) :
    γ ∈ supported (Sum.map κ κ' ⁻¹' {Sum.inl v}) ↔
      pullback ⟨Sum.inl, continuous_inl⟩ γ ∈ supported (κ ⁻¹' {v}) ∧
        pullback ⟨Sum.inr, continuous_inr⟩ γ = 0 := by
  constructor
  · rintro ⟨w, rfl, hw⟩
    refine ⟨⟨w.comp ⟨Sum.inl, continuous_inl⟩, rfl,
      fun x hx => hw (Sum.inl x) (by simpa using hx)⟩, ?_⟩
    rw [pullback_cls, cls_eq_zero_iff]
    have h1 : w.comp ⟨Sum.inr, continuous_inr⟩ = 1 :=
      ContinuousMap.ext fun y => hw (Sum.inr y) (by simp)
    rw [h1]
    exact isNull_one
  · rintro ⟨⟨u, hu, hu'⟩, h₂⟩
    refine ⟨⟨Sum.elim u 1, u.continuous.sumElim continuous_const⟩, ?_, ?_⟩
    · apply sumRestrict_injective
      refine Prod.ext hu ?_
      change pullback ⟨Sum.inr, continuous_inr⟩ (cls _) = pullback ⟨Sum.inr, continuous_inr⟩ γ
      rw [h₂]
      exact cls_one
    · rintro (x | y) hx
      · exact hu' x (by simpa using hx)
      · rfl

/-- A class of a disjoint union is supported on a component of the second summand exactly when
its restriction to the second summand is supported there and its restriction to the first
summand is zero. -/
theorem mem_supported_sumMap_inr {V V' : Type*} (κ : X → V) (κ' : Y → V') {γ : H1 (X ⊕ Y)}
    (v : V') :
    γ ∈ supported (Sum.map κ κ' ⁻¹' {Sum.inr v}) ↔
      pullback ⟨Sum.inl, continuous_inl⟩ γ = 0 ∧
        pullback ⟨Sum.inr, continuous_inr⟩ γ ∈ supported (κ' ⁻¹' {v}) := by
  constructor
  · rintro ⟨w, rfl, hw⟩
    refine ⟨?_, ⟨w.comp ⟨Sum.inr, continuous_inr⟩, rfl,
      fun y hy => hw (Sum.inr y) (by simpa using hy)⟩⟩
    rw [pullback_cls, cls_eq_zero_iff]
    have h1 : w.comp ⟨Sum.inl, continuous_inl⟩ = 1 :=
      ContinuousMap.ext fun x => hw (Sum.inl x) (by simp)
    rw [h1]
    exact isNull_one
  · rintro ⟨h₁, ⟨u, hu, hu'⟩⟩
    refine ⟨⟨Sum.elim 1 u, continuous_const.sumElim u.continuous⟩, ?_, ?_⟩
    · apply sumRestrict_injective
      refine Prod.ext ?_ hu
      change pullback ⟨Sum.inl, continuous_inl⟩ (cls _) = pullback ⟨Sum.inl, continuous_inl⟩ γ
      rw [h₁]
      exact cls_one
    · rintro (x | y) hy
      · rfl
      · exact hu' y (by simpa using hy)

/-- **Components of a disjoint union, first summand.**  The rank of the classes of a component
of the first summand of a disjoint union with degree zero along the circles is the rank found in
the first summand. -/
theorem finrank_kernelAt_sum_inl {V V' ι ι' : Type*} (κ : X → V) (κ' : Y → V')
    (c : ι → C(Circle, X)) (c' : ι' → C(Circle, Y)) (v : V) :
    finrank ℤ (kernelAt (Sum.map κ κ')
      (Sum.elim (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
        fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j)) (Sum.inl v)) =
      finrank ℤ (kernelAt κ c v) := by
  rw [(Submodule.equivMapOfInjective (sumRestrict X Y) sumRestrict_injective _).finrank_eq,
    (Submodule.equivMapOfInjective (LinearMap.inl ℤ (H1 X) (H1 Y)) LinearMap.inl_injective
      (kernelAt κ c v)).finrank_eq]
  refine congrArg (fun S : Submodule ℤ (H1 X × H1 Y) => finrank ℤ S) ?_
  ext z
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [kernelAt, Submodule.mem_inf, mem_kernel_sum, mem_supported_sumMap_inl] at hγ
    refine ⟨pullback ⟨Sum.inl, continuous_inl⟩ γ, ⟨hγ.1.1, hγ.2.1⟩, ?_⟩
    exact Prod.ext rfl hγ.2.2.symm
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨γ, h₁, h₂⟩ := exists_pullback_inl_inr α (0 : H1 Y)
    refine ⟨γ, ?_, Prod.ext h₁ h₂⟩
    rw [kernelAt, Submodule.mem_inf, mem_kernel_sum, mem_supported_sumMap_inl]
    refine ⟨⟨?_, ?_⟩, ?_, h₂⟩
    · exact (congrArg (· ∈ kernel c) h₁).mpr hα.1
    · exact (congrArg (· ∈ kernel c') h₂).mpr (kernel c').zero_mem
    · exact (congrArg (· ∈ supported (κ ⁻¹' {v})) h₁).mpr hα.2

/-- **Components of a disjoint union, second summand.**  The rank of the classes of a component
of the second summand of a disjoint union with degree zero along the circles is the rank found
in the second summand. -/
theorem finrank_kernelAt_sum_inr {V V' ι ι' : Type*} (κ : X → V) (κ' : Y → V')
    (c : ι → C(Circle, X)) (c' : ι' → C(Circle, Y)) (v' : V') :
    finrank ℤ (kernelAt (Sum.map κ κ')
      (Sum.elim (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (c i))
        fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (c' j)) (Sum.inr v')) =
      finrank ℤ (kernelAt κ' c' v') := by
  rw [(Submodule.equivMapOfInjective (sumRestrict X Y) sumRestrict_injective _).finrank_eq,
    (Submodule.equivMapOfInjective (LinearMap.inr ℤ (H1 X) (H1 Y)) LinearMap.inr_injective
      (kernelAt κ' c' v')).finrank_eq]
  refine congrArg (fun S : Submodule ℤ (H1 X × H1 Y) => finrank ℤ S) ?_
  ext z
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [kernelAt, Submodule.mem_inf, mem_kernel_sum, mem_supported_sumMap_inr] at hγ
    refine ⟨pullback ⟨Sum.inr, continuous_inr⟩ γ, ⟨hγ.1.2, hγ.2.2⟩, ?_⟩
    exact Prod.ext hγ.2.1.symm rfl
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨γ, h₁, h₂⟩ := exists_pullback_inl_inr (0 : H1 X) β
    refine ⟨γ, ?_, Prod.ext h₁ h₂⟩
    rw [kernelAt, Submodule.mem_inf, mem_kernel_sum, mem_supported_sumMap_inr]
    refine ⟨⟨?_, ?_⟩, h₁, ?_⟩
    · exact (congrArg (· ∈ kernel c) h₁).mpr (kernel c).zero_mem
    · exact (congrArg (· ∈ kernel c') h₂).mpr hβ.1
    · exact (congrArg (· ∈ supported (κ' ⁻¹' {v'})) h₂).mpr hβ.2

end SumComponents

end Bruschlinsky
