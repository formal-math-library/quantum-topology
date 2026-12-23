import Canon.Lemmas.StatementNotions.WebsterWilliamson.Localisation

/-!
# Objects with support in closed parts

The sections with support in a closed part and the direct image from the open part are a
localisation of a triangulated category.

## Main results

* `StatementNotions.WebsterWilliamson.IsLocalisation.nonempty_foldr_iso`: the sections with support in
  an intersection of closed parts.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace IsLocalisation

variable {A C : D ⥤ D} {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η) {X Y : D}

include h

theorem isIso_of_isZero_right (hX : IsZero (C.obj X)) : IsIso (τ.app X) := by
  obtain ⟨δ, hδ⟩ := h.1 X
  exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 hX

/-- There are no maps from an object that the second functor of a localisation kills to an object
that the first functor kills. -/
theorem hom_eq_zero (hX : IsZero (C.obj X)) (hY : IsZero (A.obj Y)) (f : X ⟶ Y) : f = 0 := by
  have := h.isIso_of_isZero_right hX
  rw [← cancel_epi (τ.app X), comp_zero]
  exact (τ.naturality f).symm.trans ((congrArg (· ≫ _) (hY.eq_of_tgt (A.map f) 0)).trans zero_comp)

end IsLocalisation

variable {ι : Type*} (F : ι → D ⥤ D)

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [Preadditive D] in
theorem isZero_obj_foldr {G : D ⥤ D} (l : List ι) {X : D} (hX : IsZero (G.obj X))
    (hG : ∀ a X, IsZero (G.obj X) → IsZero (G.obj ((F a).obj X))) :
    IsZero (G.obj (l.foldr (fun a ↦ (F a).obj) X)) := by
  induction l with
  | nil => exact hX
  | cons a l ih => exact hG a _ ih

/-- The sections with support in an intersection of closed parts are the sections with support in
one of them after the other. -/
theorem IsLocalisation.nonempty_foldr_iso {K J : ι → D ⥤ D} {τ : ∀ a, K a ⟶ 𝟭 D}
    {η : ∀ a, 𝟭 D ⟶ J a} (h : ∀ a, IsLocalisation (τ a) (η a))
    (hJ : ∀ a b X, IsZero ((J a).obj X) → IsZero ((J a).obj ((K b).obj X))) {K' J' : D ⥤ D}
    [K'.CommShift ℤ] [K'.IsTriangulated] {τ' : K' ⟶ 𝟭 D} {η' : 𝟭 D ⟶ J'}
    (h' : IsLocalisation τ' η') {l : List ι}
    (hl : ∀ X, IsZero (J'.obj X) ↔ ∀ a ∈ l, IsZero ((J a).obj X)) (X : D) :
    Nonempty (K'.obj X ≅ l.foldr (fun a ↦ (K a).obj) X) := by
  have h₁ (l' : List ι) (hl' : l' ⊆ l) :
      Nonempty (K'.obj (l'.foldr (fun a ↦ (K a).obj) X) ≅ K'.obj X) := by
    induction l' with
    | nil => exact ⟨.refl _⟩
    | cons a l' ih =>
      set Y := l'.foldr (fun a ↦ (K a).obj) X
      obtain ⟨δ, hδ⟩ := (h a).1 Y
      have h₂ : τ'.app ((J a).obj Y) = 0 :=
        (h a).hom_eq_zero ((hl _).1 (h'.2.2 _) a (hl' List.mem_cons_self)) ((h a).2.1 Y) _
      have h₃ : IsZero (K'.obj ((J a).obj Y)) :=
        have := h'.isIso_map_left ((J a).obj Y)
        IsZero.of_epi_eq_zero (K'.map (τ'.app ((J a).obj Y))) (by rw [h₂, K'.map_zero])
      have := (Triangle.isZero₃_iff_isIso₁ _ (K'.map_distinguished _ hδ)).1 h₃
      exact ⟨@asIso _ _ _ _ _ this ≪≫ (ih (List.subset_of_cons_subset hl')).some⟩
  have := h'.isIso_of_isZero_right (X := l.foldr (fun a ↦ (K a).obj) X) <| (hl _).2 fun a ha ↦ by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    rw [List.foldr_append]
    exact isZero_obj_foldr K l₁ ((h a).2.2 _) fun b _ ↦ hJ a b _
  exact ⟨(h₁ l (List.Subset.refl l)).some.symm ≪≫ @asIso _ _ _ _ _ this⟩

end StatementNotions.WebsterWilliamson
