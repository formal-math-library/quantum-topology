import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Squares that reflect universal arrows

A square of functors keeps and reflects a universal arrow `M ⟶ G N` if the functors between the
categories are bijective on the maps out of `M` and out of `N`, and the latter is essentially
surjective.

## Main result

* `CategoryTheory.Functor.IsUniversalArrowTo.map_iff_of_bijective`
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

/-- **Universality in squares** whose functors are bijective on the maps out of the two objects. -/
theorem map_iff_of_bijective {G : D ⥤ C} {G' : D' ⥤ C'} {K : C ⥤ C'} {U : D ⥤ D'} [U.EssSurj]
    (e : G ⋙ K ≅ U ⋙ G') {M : C} {N : D}
    (hK : ∀ A, Function.Bijective (K.map : (M ⟶ A) → (K.obj M ⟶ K.obj A)))
    (hU : ∀ W, Function.Bijective (U.map : (N ⟶ W) → (U.obj N ⟶ U.obj W))) (η : M ⟶ G.obj N) :
    G'.IsUniversalArrowTo (K.map η ≫ e.hom.app N) ↔ G.IsUniversalArrowTo η := by
  have h (W) : (fun φ => (K.map η ≫ e.hom.app N) ≫ G'.map φ) ∘ (fun φ : N ⟶ W => U.map φ) =
      ((Iso.refl (K.obj M)).homCongr (e.app W)) ∘ K.map ∘ fun φ => η ≫ G.map φ :=
    funext fun φ => by
      have hn := e.hom.naturality φ
      dsimp at hn
      simp [Iso.homCongr, ← hn]
  have hW (W) : (Function.Bijective fun φ => (K.map η ≫ e.hom.app N) ≫
      G'.map (φ : U.obj N ⟶ U.obj W)) ↔ Function.Bijective fun φ : N ⟶ W => η ≫ G.map φ :=
    (Function.Bijective.of_comp_iff _ (hU W)).symm.trans (by
      rw [h W, Equiv.comp_bijective]
      exact Function.Bijective.of_comp_iff' (hK _) _)
  refine ⟨fun hη W => (hW W).1 (hη _), fun hη W' => ?_⟩
  have h' : (fun φ : U.obj N ⟶ W' => (K.map η ≫ e.hom.app N) ≫ G'.map φ) =
      (Iso.refl (K.obj M)).homCongr (G'.mapIso (U.objObjPreimageIso W')) ∘
        (fun φ => (K.map η ≫ e.hom.app N) ≫ G'.map φ) ∘
          (Iso.refl (U.obj N)).homCongr (U.objObjPreimageIso W').symm :=
    funext fun φ => by simp [Iso.homCongr, ← Functor.map_comp]
  rw [h', Equiv.comp_bijective, Equiv.bijective_comp]
  exact (hW (U.objPreimage W')).2 (hη _)

end CategoryTheory.Functor.IsUniversalArrowTo
