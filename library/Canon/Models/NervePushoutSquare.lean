import Canon.Models.NervePushoutIff

/-!
# Pushout squares in the nerve of a category

A commutative square of a category is a pushout exactly when the two triangles of it in the nerve
form an `SSet.IsPushoutSquare`: the colimit cocone in that definition has the given legs.
-/

universe u

noncomputable section

namespace NervePushout

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SimplicialCategory

variable {C : Type u} [SmallCategory C] {x'' x y'' : C} {gpp : x'' ⟶ x} {fpp : x'' ⟶ y''}

/-- If the square of a pushout cocone is a pushout square of the nerve, the cocone is a colimit. -/
theorem nonempty_isColimit_of_isPushoutSquare (s : PushoutCocone gpp fpp)
    (h : IsPushoutSquare (sqτ₁ s) (sqτ₂ s)) : Nonempty (IsColimit s) := by
  obtain ⟨c, h₂, -, h₁, -, hc⟩ := h
  obtain ⟨t, rfl⟩ : ∃ t : PushoutCocone gpp fpp, coconeVertex t = c :=
    ⟨_, coconeVertex_coconeOfVertex c⟩
  have e₂ := congrArg ((nerve C).δ 0) h₂
  rw [squareTriangle_coconeVertex, δ_app, legsMap_app_one, (sqτ₂ s).d₀] at e₂
  have e₁ := congrArg ((nerve C).δ 0) h₁
  rw [squareTriangle_coconeVertex, δ_app, legsMap_app_one, (sqτ₁ s).d₀] at e₁
  have hl : ComposableArrows.mk₁ t.inl = (ComposableArrows.mk₁ s.inl : ComposableArrows C 1) :=
    (congrArg ComposableArrows.mk₁ (coconeFunctor_leg t _ _)).symm.trans e₂
  have hr : ComposableArrows.mk₁ t.inr = (ComposableArrows.mk₁ s.inr : ComposableArrows C 1) :=
    (congrArg ComposableArrows.mk₁ (coconeFunctor_leg t _ _)).symm.trans e₁
  have hpt : t.pt = s.pt := congrArg (fun F : ComposableArrows C 1 => F.obj 1) hl
  obtain ⟨ht⟩ := isColimit_of_isColimitCocone_coconeVertex t hc
  refine ⟨ht.ofIsoColimit (PushoutCocone.ext (eqToIso hpt) ?_ ?_)⟩
  · have e : t.inl = s.inl ≫ eqToHom hpt.symm :=
      (CategoryTheory.Functor.congr_hom hl (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
        (Category.id_comp _)
    rw [e, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · have e : t.inr = s.inr ≫ eqToHom hpt.symm :=
      (CategoryTheory.Functor.congr_hom hr (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
        (Category.id_comp _)
    rw [e, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The square of a pushout cocone is a pushout square of the nerve exactly when the cocone is a
colimit. -/
theorem isPushoutSquare_nerve_iff (s : PushoutCocone gpp fpp) :
    IsPushoutSquare (sqτ₁ s) (sqτ₂ s) ↔ Nonempty (IsColimit s) :=
  ⟨nonempty_isColimit_of_isPushoutSquare s, fun ⟨hs⟩ => isPushoutSquare_nerve s hs⟩

end NervePushout
