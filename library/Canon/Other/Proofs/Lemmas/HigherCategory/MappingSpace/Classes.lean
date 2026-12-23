import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Homotopy classes of maps of diagrams

Maps of diagrams in one component of a mapping space form a congruence for composition, and maps
into a mapping space are homotopic exactly when the corresponding maps out of tensors lie in one
component. Hence restriction along a map into an injectively fibrant diagram is a weak equivalence
as soon as restriction along all its tensors is a bijection on components.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.mapSpace

variable {J : Type} [SmallCategory J] {W X X' Y Z : J ⥤ SSet.{u}} {K : SSet.{u}}

/-- Composition of a map, as a point of the mapping space, is composition. -/
theorem postcomp_ofHom (u : X ⟶ Y) (g : Y ⟶ Z) :
    (postcomp X g).app _ (ofHom u) = ofHom (u ≫ g) :=
  NatTrans.ext (funext fun j ↦ Category.assoc _ (u.app j) (g.app j))

/-- Composition on the right preserves components. -/
theorem π₀_mk_ofHom_comp_right {u v : X ⟶ Y}
    (h : SSet.π₀.mk (ofHom u) = SSet.π₀.mk (ofHom v)) (g : Y ⟶ Z) :
    SSet.π₀.mk (ofHom (u ≫ g)) = SSet.π₀.mk (ofHom (v ≫ g)) := by
  simpa only [SSet.mapπ₀_mk, postcomp_ofHom] using congrArg (SSet.mapπ₀ (postcomp X g)) h

/-- Composition on the left preserves components. -/
theorem π₀_mk_ofHom_comp_left (f : W ⟶ X) {u v : X ⟶ Y}
    (h : SSet.π₀.mk (ofHom u) = SSet.π₀.mk (ofHom v)) :
    SSet.π₀.mk (ofHom (f ≫ u)) = SSet.π₀.mk (ofHom (f ≫ v)) := by
  simpa only [SSet.mapπ₀_mk, precomp_ofHom] using congrArg (SSet.mapπ₀ (precomp f Y)) h

/-- Homotopic maps of diagrams lie in one component of the mapping space. -/
theorem π₀_mk_ofHom_of_homotopy {u v : X ⟶ Z} (H : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Z)
    (h₀ : ∀ j, SSet.ι₀ ≫ H.app j = u.app j) (h₁ : ∀ j, SSet.ι₁ ≫ H.app j = v.app j) :
    SSet.π₀.mk (ofHom u) = SSet.π₀.mk (ofHom v) := by
  have e₀ := ι₀_precompHomotopy h₀ Z
  have e₁ := ι₁_precompHomotopy h₁ Z
  have hh : IsHomotopic (precomp u Z) (precomp v Z) := IsHomotopic.of_homotopy _ e₀ e₁
  have := hh.π₀_mk_eq (ofHom (𝟙 Z))
  rwa [precomp_ofHom, precomp_ofHom, Category.comp_id, Category.comp_id] at this

/-- Restriction of diagrams preserves components of maps into an injectively fibrant diagram. -/
theorem π₀_mk_ofHom_whiskerLeft {K : Type} [SmallCategory K] (Φ : K ⥤ J)
    (hZ : IsInjectivelyFibrant Z) {u v : X ⟶ Z}
    (h : SSet.π₀.mk (ofHom u) = SSet.π₀.mk (ofHom v)) :
    SSet.π₀.mk (ofHom (Functor.whiskerLeft Φ u)) = SSet.π₀.mk
        (ofHom (Functor.whiskerLeft Φ v)) := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_of_π₀_eq hZ h
  exact π₀_mk_ofHom_of_homotopy (Functor.whiskerLeft Φ H) (fun k ↦ h₀ _) fun k ↦ h₁ _

/-- Maps into a mapping space are homotopic exactly when the maps out of the tensor lie in one
component. -/
theorem isHomotopic_iff_π₀_eq (hZ : IsInjectivelyFibrant Z) (u v : K ⟶ mapSpace X Z) :
    IsHomotopic u v ↔
      SSet.π₀.mk (ofHom (homEquiv u)) = SSet.π₀.mk (ofHom (homEquiv v)) := by
  have hc : ∀ (j : J) (ι : K ⟶ K ⊗ Δ[1]) (κ : X.obj j ⊗ K ⟶ (X.obj j ⊗ K) ⊗ Δ[1])
      (H : K ⊗ Δ[1] ⟶ mapSpace X Z), κ ≫ (α_ (X.obj j) K (Δ[1] : SSet.{u})).hom = X.obj j ◁ ι →
      κ ≫ ((assocEquiv X Z K Δ[1]).symm (homEquiv H)).app j = (homEquiv (ι ≫ H)).app j :=
    fun j ι κ H hκ ↦ by
      rw [homEquiv_comp]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (homEquiv H).app j) hκ)
  constructor
  · intro h
    have := mapSpace.kanComplex (X := X) hZ
    obtain ⟨H, rfl, rfl⟩ := h.exists_homotopy
    exact π₀_mk_ofHom_of_homotopy ((assocEquiv X Z K Δ[1]).symm (homEquiv H))
      (fun j ↦ hc j _ _ H (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by ext <;> simp)))
      (fun j ↦ hc j _ _ H (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by ext <;> simp)))
  · intro h
    obtain ⟨G, h₀, h₁⟩ := exists_homotopy_of_π₀_eq hZ h
    let H := homEquiv.symm (assocEquiv X Z K Δ[1] G)
    have hG : (assocEquiv X Z K Δ[1]).symm (homEquiv H) = G := by simp [H]
    refine .of_homotopy H (homEquiv.injective (NatTrans.ext (funext fun j ↦ ?_)))
      (homEquiv.injective (NatTrans.ext (funext fun j ↦ ?_)))
    · rw [← hc j _ SSet.ι₀ H (CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (by ext <;> simp)), hG]
      exact h₀ j
    · rw [← hc j _ SSet.ι₁ H (CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (by ext <;> simp)), hG]
      exact h₁ j

/-- Restriction corresponds to restriction of the tensor. -/
theorem homEquiv_precomp (f : X ⟶ X') (ψ : K ⟶ mapSpace X' Z) :
    homEquiv (ψ ≫ precomp f Z) = Functor.whiskerRight f (tensorRight K) ≫ homEquiv ψ :=
  rfl

/-- Restriction into an injectively fibrant diagram is a weak equivalence as soon as restriction
along all tensors is bijective on components. -/
theorem isWeakEquivalence_precomp_of_bijective (hZ : IsInjectivelyFibrant Z) (f : X ⟶ X')
    (h : ∀ K : SSet.{u}, Function.Bijective
      (SSet.mapπ₀ (precomp (Functor.whiskerRight f (tensorRight K)) Z))) :
    IsWeakEquivalence (precomp f Z) := by
  obtain ⟨c, hc⟩ := (h (mapSpace X Z)).2 (SSet.π₀.mk (ofHom (homEquiv (𝟙 (mapSpace X Z)))))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := ofHom_surjective φ
  obtain ⟨r, rfl⟩ := homEquiv.surjective g
  rw [SSet.mapπ₀_mk, precomp_ofHom, ← homEquiv_precomp] at hc
  have hr : IsHomotopic (r ≫ precomp f Z) (𝟙 _) := (isHomotopic_iff_π₀_eq hZ _ _).2 hc
  refine IsWeakEquivalence.of_isHomotopic (g := r) ?_ hr
  refine (isHomotopic_iff_π₀_eq hZ _ _).2 ((h (mapSpace X' Z)).1 ?_)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, precomp_ofHom, precomp_ofHom, ← homEquiv_precomp,
    ← homEquiv_precomp, Category.assoc, Category.id_comp, ← isHomotopic_iff_π₀_eq hZ]
  exact (hr.precomp (precomp f Z)).trans (.of_eq (Category.comp_id _))

end Canon.mapSpace
