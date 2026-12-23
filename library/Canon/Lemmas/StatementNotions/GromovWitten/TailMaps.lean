import Canon.Lemmas.StatementNotions.GromovWitten.PointwiseGluing

/-!
# Moving a tail of a curve

A curve that is the union of a closed part and of a section of a map to a second scheme, where the
map is constant on the closed part, has an endomorphism for each endomorphism of the second scheme
that fixes the value of the constant.

## Main results

* `StatementNotions.GromovWitten.exists_hom_add_sub`: the sum of two maps minus a third.
* `StatementNotions.GromovWitten.exists_hom_of_section`: the moving tail.
-/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace StatementNotions.GromovWitten

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Two morphisms over the field that agree at a closed point agree on the point of the field that
belongs to it. -/
theorem pointOfClosedPoint_comp_eq {U A : Scheme.{u}} (s : U ⟶ Spec (.of k)) (a : A ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [LocallyOfFiniteType a] {β γ : U ⟶ A} (hβ : β ≫ a = s)
    (hγ : γ ≫ a = s) {u : U} (hu : IsClosed {u}) (h : β u = γ u) :
    pointOfClosedPoint s u hu ≫ β = pointOfClosedPoint s u hu ≫ γ := by
  have h1 (q : Spec (.of k)) :
      (pointOfClosedPoint s u hu ≫ β) q = (pointOfClosedPoint s u hu ≫ γ) q := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, pointOfClosedPoint_apply, h]
  exact ext_of_apply_closedPoint_eq a (by simp [hβ]) (by simp [hγ]) (h1 _)

/-- A function on a reduced scheme locally of finite type over an algebraically closed field is zero
if it has the value zero at every closed point. -/
theorem eq_zero_of_forall_pointOfClosedPoint {U : Scheme.{u}} [IsReduced U] (s : U ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (g : Γ(U, ⊤))
    (h : ∀ (u : U) (hu : IsClosed {u}), (pointOfClosedPoint s u hu).appTop g = 0) : g = 0 := by
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace s
  rw [← basicOpen_eq_bot_iff, ← Opens.not_nonempty_iff_eq_bot]
  intro hne
  obtain ⟨u, hu, hu' : IsClosed {u}⟩ :=
    nonempty_inter_closedPoints hne (U.basicOpen g).isOpen.isLocallyClosed
  have h1 : pointOfClosedPoint s u hu' ⁻¹ᵁ U.basicOpen g = ⊥ := by
    rw [Scheme.preimage_basicOpen]
    exact (congrArg _ (h u hu')).trans (Scheme.basicOpen_zero _ _)
  have h2 (q : Spec (.of k)) : q ∈ pointOfClosedPoint s u hu' ⁻¹ᵁ U.basicOpen g := by
    rw [Scheme.Hom.mem_preimage, pointOfClosedPoint_apply]
    exact hu
  rw [h1] at h2
  exact h2 (IsLocalRing.closedPoint k)

/-- Let three morphisms to an affine scheme be given, such that at each closed point the first or
the second agrees with the third. Then there is a morphism that agrees at each closed point with the
other one of the first two. -/
theorem exists_hom_add_sub {U A : Scheme.{u}} [IsAffine A] [IsReduced U] (s : U ⟶ Spec (.of k))
    (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType s] [LocallyOfFiniteType a] {α β γ : U ⟶ A}
    (hα : α ≫ a = s) (hβ : β ≫ a = s) (hγ : γ ≫ a = s)
    (h : ∀ u : U, IsClosed {u} → α u = γ u ∨ β u = γ u) :
    ∃ m : U ⟶ A, m ≫ a = s ∧ ∀ u : U, IsClosed {u} →
      (α u = γ u → m u = β u) ∧ (β u = γ u → m u = α u) := by
  have hmul (x y : Γ(A, ⊤)) :
      (α.appTop x - γ.appTop x) * (β.appTop y - γ.appTop y) = 0 := by
    refine eq_zero_of_forall_pointOfClosedPoint s _ fun u hu ↦ ?_
    rw [map_mul]
    rcases h u hu with h1 | h1
    · have h2 := congr(($(pointOfClosedPoint_comp_eq s a hα hγ hu h1)).appTop x)
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h2
      have h3 : (pointOfClosedPoint s u hu).appTop (α.appTop x - γ.appTop x) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact h2
      rw [h3, zero_mul]
    · have h2 := congr(($(pointOfClosedPoint_comp_eq s a hβ hγ hu h1)).appTop y)
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h2
      have h3 : (pointOfClosedPoint s u hu).appTop (β.appTop y - γ.appTop y) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact h2
      rw [h3, mul_zero]
  let θ : Γ(A, ⊤) →+* Γ(U, ⊤) :=
    { toFun x := α.appTop x + β.appTop x - γ.appTop x
      map_one' := by simp
      map_zero' := by simp
      map_add' x y := by
        simp only [map_add]
        ring
      map_mul' x y := by
        simp only [map_mul]
        linear_combination - hmul x y - hmul y x }
  obtain ⟨m, hm⟩ : ∃ m : U ⟶ A, m.appTop = CommRingCat.ofHom θ := by
    have h1 : A.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(A, ⊤)).inv := by
      rw [← Iso.comp_hom_eq_id, ← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop]
      exact congr(($(A.isoSpec.hom_inv_id)).appTop)
    let Θ : Γ(A, ⊤) ⟶ Γ(U, ⊤) := CommRingCat.ofHom θ
    refine ⟨U.toSpecΓ ≫ Spec.map Θ ≫ A.isoSpec.inv, ?_⟩
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, h1, Scheme.toSpecΓ_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hm' (x : Γ(A, ⊤)) : m.appTop x = α.appTop x + β.appTop x - γ.appTop x := by
    rw [hm]
    rfl
  have hpt {u : U} (hu : IsClosed {u}) {δ : U ⟶ A}
      (h1 : pointOfClosedPoint s u hu ≫ m = pointOfClosedPoint s u hu ≫ δ) : m u = δ u := by
    have h2 (q : Spec (.of k)) : m u = δ u := by
      have h3 := congr($h1 q)
      rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, pointOfClosedPoint_apply] at h3
    exact h2 (IsLocalRing.closedPoint k)
  refine ⟨m, ext_of_isAffine ?_, fun u hu ↦ ⟨fun h1 ↦ hpt hu (ext_of_isAffine ?_),
    fun h1 ↦ hpt hu (ext_of_isAffine ?_)⟩⟩
  · ext x
    have h1 := congr(($hα).appTop x)
    have h2 := congr(($hβ).appTop x)
    have h3 := congr(($hγ).appTop x)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1 h2 h3 ⊢
    rw [hm', h1, h2, h3, add_sub_cancel_right]
  · ext x
    have h2 := congr(($(pointOfClosedPoint_comp_eq s a hα hγ hu h1)).appTop x)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply] at h2 ⊢
    rw [hm', map_sub, map_add, h2, add_sub_cancel_left]
  · ext x
    have h2 := congr(($(pointOfClosedPoint_comp_eq s a hβ hγ hu h1)).appTop x)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply] at h2 ⊢
    rw [hm', map_sub, map_add, h2, add_sub_cancel_right]

/-- Let a scheme be the union of a closed set `Z` and of a section of a map `ζ` that is constant on
`Z`. Then each endomorphism of the target of `ζ` that fixes the constant extends by the identity on
`Z` to an endomorphism of the scheme. -/
theorem exists_hom_of_section {C P : Scheme.{u}} (f : C ⟶ Spec (.of k)) (p : P ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IsSeparated f] [IsReduced C] (ζ : C ⟶ P) (e : P ⟶ C)
    (hζ : ζ ≫ p = f) (he : e ≫ ζ = 𝟙 P) {Z : Set C} (hZ : IsClosed Z)
    (hcov : Z ∪ Set.range e = Set.univ) {p₀ : P} (hZp : ∀ z ∈ Z, ζ z = p₀) {σ : P ⟶ P}
    (hσ : σ ≫ p = p) (hσ₀ : σ p₀ = p₀) :
    ∃ m : C ⟶ C, m ≫ f = f ∧ (∀ z ∈ Z, IsClosed {z} → m z = z) ∧
      ∀ y : P, IsClosed {y} → m (e y) = e (σ y) := by
  classical
  have hp : e ≫ f = p := by rw [← hζ, reassoc_of% he]
  have hζe (y : P) : ζ (e y) = y := by
    rw [← Scheme.Hom.comp_apply, he]
    rfl
  have : IsSeparated (ζ ≫ p) := hζ ▸ inferInstance
  have : IsSeparated ζ := .of_comp ζ p
  have : IsClosedImmersion (e ≫ ζ) := he ▸ inferInstance
  have : IsClosedImmersion e := .of_comp e ζ
  let μ (x : C) : C := if x ∈ Z then x else e (σ (ζ x))
  have hμZ {x : C} (hx : x ∈ Z) : μ x = x := if_pos hx
  have hμe (y : P) : μ (e y) = e (σ y) := by
    by_cases hy : e y ∈ Z
    · have h1 : y = p₀ := by rw [← hZp _ hy, hζe]
      rw [hμZ hy, h1, hσ₀]
    · exact (if_neg hy).trans (by rw [hζe])
  have hcase (x : C) : x ∈ Z ∨ ∃ y, e y = x := (Set.ext_iff.1 hcov x).2 trivial
  obtain ⟨m, hm, hm'⟩ := exists_hom_of_locally f f μ fun x ↦ by
    by_cases hx : x ∈ Set.range e
    · by_cases hxZ : x ∈ Z
      · obtain ⟨A, hA, hxA, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
        let U : C.Opens := A ⊓ (ζ ≫ e) ⁻¹ᵁ A ⊓ (ζ ≫ σ ≫ e) ⁻¹ᵁ A
        have hxU : x ∈ U := by
          obtain ⟨y, rfl⟩ := hx
          have h1 : y = p₀ := by rw [← hZp _ hxZ, hζe]
          refine ⟨⟨hxA, ?_⟩, ?_⟩
          · simpa [hζe] using hxA
          · simpa [hζe, h1, hσ₀] using hxA
        let α : U.toScheme ⟶ A.toScheme := IsOpenImmersion.lift A.ι U.ι (by
          rw [A.range_ι]
          rintro _ ⟨u, rfl⟩
          exact u.2.1.1)
        let β : U.toScheme ⟶ A.toScheme := IsOpenImmersion.lift A.ι (U.ι ≫ ζ ≫ σ ≫ e) (by
          rw [A.range_ι]
          rintro _ ⟨u, rfl⟩
          exact u.2.2)
        let γ : U.toScheme ⟶ A.toScheme := IsOpenImmersion.lift A.ι (U.ι ≫ ζ ≫ e) (by
          rw [A.range_ι]
          rintro _ ⟨u, rfl⟩
          exact u.2.1.2)
        have hα : α ≫ A.ι = U.ι := IsOpenImmersion.lift_fac ..
        have hβ : β ≫ A.ι = U.ι ≫ ζ ≫ σ ≫ e := IsOpenImmersion.lift_fac ..
        have hγ : γ ≫ A.ι = U.ι ≫ ζ ≫ e := IsOpenImmersion.lift_fac ..
        have : IsAffine A.toScheme := hA
        have h1 (u : U.toScheme) (hu : U.ι u ∈ Z) : β u = γ u := by
          refine A.ι.isOpenEmbedding.injective ?_
          rw [← Scheme.Hom.comp_apply, hβ, ← Scheme.Hom.comp_apply, hγ]
          simp only [Scheme.Hom.comp_apply, hZp _ hu, hσ₀]
        have h2 (u : U.toScheme) (hu : U.ι u ∈ Set.range e) : α u = γ u := by
          refine A.ι.isOpenEmbedding.injective ?_
          rw [← Scheme.Hom.comp_apply, hα, ← Scheme.Hom.comp_apply, hγ]
          obtain ⟨y, hy⟩ := hu
          simp only [Scheme.Hom.comp_apply, ← hy, hζe]
        obtain ⟨m, hm, hm'⟩ := exists_hom_add_sub (U.ι ≫ f) (A.ι ≫ f) (α := α) (β := β) (γ := γ)
          (by rw [reassoc_of% hα]) (by rw [reassoc_of% hβ, hp, hσ, hζ])
          (by rw [reassoc_of% hγ, hp, hζ])
          fun u _ ↦ (hcase (U.ι u)).symm.imp (h2 u) (h1 u)
        refine ⟨U, m ≫ A.ι, hxU, by rw [Category.assoc, hm], fun u hu ↦ ?_⟩
        have hu' : IsClosed {u} := by
          have := hu.preimage U.ι.continuous
          rwa [← Set.image_singleton, Set.preimage_image_eq _ U.ι.isOpenEmbedding.injective] at this
        rw [Scheme.Hom.comp_apply]
        rcases hcase (U.ι u) with h | h
        · rw [(hm' u hu').2 (h1 u h), ← Scheme.Hom.comp_apply, hα, hμZ h]
        · obtain ⟨y, hy⟩ := h
          rw [(hm' u hu').1 (h2 u ⟨y, hy⟩), ← Scheme.Hom.comp_apply, hβ, ← hy, hμe]
          simp only [Scheme.Hom.comp_apply, ← hy, hζe]
      · exact ⟨⟨Zᶜ, hZ.isOpen_compl⟩, Scheme.Opens.ι _ ≫ ζ ≫ σ ≫ e, hxZ, by simp [hp, hσ, hζ],
          fun u _ ↦ (if_neg u.2).symm⟩
    · exact ⟨⟨(Set.range e)ᶜ, e.isClosedEmbedding.isClosed_range.isOpen_compl⟩,
        Scheme.Opens.ι _, hx, rfl, fun u _ ↦ (hμZ ((hcase _).resolve_right u.2)).symm⟩
  exact ⟨m, hm, fun z hz hz' ↦ (hm' z hz').trans (hμZ hz), fun y hy ↦ (hm' _ (by
    simpa using e.isClosedEmbedding.isClosedMap _ hy)).trans (hμe y)⟩

end StatementNotions.GromovWitten
