import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Universal arrows along functors that are bijective on maps

In a square of functors `G ⋙ v ≅ u ⋙ G'` let `v` and `u` be bijective on the maps out of `M` and
`N`.  Then an arrow `M ⟶ G N` is universal when its image is, and its image is when it is and `u`
reaches all objects.

## Main results

* `SatakeTheory.exists_isUniversalArrowTo_of_squares`: universal arrows through two such squares.
-/

open CategoryTheory Category Functor

namespace SatakeTheory

variable {C D C' D' C₀ D₀ : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Category* C₀] [Category* D₀] {G : D ⥤ C} {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'}
  (e : G ⋙ v ≅ u ⋙ G') {M : C} {N : D} {η : M ⟶ G.obj N}
  (hv : ∀ W : D, Function.Bijective (v.map : (M ⟶ G.obj W) → _))
  (hu : ∀ W : D, Function.Bijective (u.map : (N ⟶ W) → _))

include hv hu

/-- On values of `u` an arrow is universal exactly when its image is. -/
theorem bijective_map_iff_of_square (W : D) :
    (Function.Bijective fun φ : u.obj N ⟶ u.obj W =>
      (v.map η ≫ e.hom.app N) ≫ G'.map φ) ↔
        Function.Bijective fun φ : N ⟶ W => η ≫ G.map φ := by
  have h : (fun φ : u.obj N ⟶ u.obj W => (v.map η ≫ e.hom.app N) ≫ G'.map φ) ∘ u.map =
      ((Iso.refl (v.obj M)).homCongr (e.app W)) ∘ v.map ∘ fun φ : N ⟶ W => η ≫ G.map φ :=
    funext fun φ => by
      have hn := e.hom.naturality φ
      dsimp at hn
      simp [Iso.homCongr, ← hn]
  rw [← Function.Bijective.of_comp_iff _ (hu W), h, Equiv.comp_bijective,
    Function.Bijective.of_comp_iff' (hv W)]

/-- An arrow is universal when its image is. -/
theorem isUniversalArrowTo_of_square (h : G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N)) :
    G.IsUniversalArrowTo η := fun W =>
  (bijective_map_iff_of_square e hv hu W).1 (h _)

/-- The image of a universal arrow is universal. -/
theorem isUniversalArrowTo_map_square [u.EssSurj] (h : G.IsUniversalArrowTo η) :
    G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N) := fun W' => by
  have h₁ := (bijective_map_iff_of_square e hv hu (u.objPreimage W')).2 (h _)
  have h' : (fun φ : u.obj N ⟶ W' => (v.map η ≫ e.hom.app N) ≫ G'.map φ) =
      (Iso.refl (v.obj M)).homCongr (G'.mapIso (u.objObjPreimageIso W')) ∘
        (fun φ => (v.map η ≫ e.hom.app N) ≫ G'.map φ) ∘
          (Iso.refl (u.obj N)).homCongr (u.objObjPreimageIso W').symm :=
    funext fun φ => by simp [Iso.homCongr, ← Functor.map_comp]
  rw [h', Equiv.comp_bijective, Equiv.bijective_comp]
  exact h₁

omit hv hu

/-- **Universal arrows through two squares**, where the objects agree in the middle. -/
theorem exists_isUniversalArrowTo_of_squares {G₀ : D₀ ⥤ C₀} {v₀ : C₀ ⥤ C'} {u₀ : D₀ ⥤ D'}
    (e₀ : G₀ ⋙ v₀ ≅ u₀ ⋙ G') {M₀ : C₀} {N₀ : D₀} {η₀ : M₀ ⟶ G₀.obj N₀}
    (h₀ : G₀.IsUniversalArrowTo η₀)
    (hv₀ : ∀ W, Function.Bijective (v₀.map : (M₀ ⟶ G₀.obj W) → _))
    (hu₀ : ∀ W, Function.Bijective (u₀.map : (N₀ ⟶ W) → _))
    (hs : ∀ W', ∃ W, Nonempty (u₀.obj W ≅ W'))
    (e : G ⋙ v ≅ u ⋙ G') (hv : ∀ W, Function.Bijective (v.map : (M ⟶ G.obj W) → _))
    (hu : ∀ W, Function.Bijective (u.map : (N ⟶ W) → _))
    (i : v.obj M ≅ v₀.obj M₀) (j : u.obj N ≅ u₀.obj N₀) :
    ∃ η : M ⟶ G.obj N, G.IsUniversalArrowTo η := by
  have : u₀.EssSurj := ⟨hs⟩
  have h₁ := isUniversalArrowTo_map_square e₀ hv₀ hu₀ h₀
  have h₂ := (IsUniversalArrowTo.precomp_iff i.hom _).2
    ((IsUniversalArrowTo.postcomp_iff j.inv _).2 h₁)
  obtain ⟨η, hη⟩ := (hv N).2 ((i.hom ≫ (v₀.map η₀ ≫ e₀.hom.app N₀) ≫ G'.map j.inv) ≫ e.inv.app N)
  refine ⟨η, isUniversalArrowTo_of_square e hv hu ?_⟩
  have hη' : v.map η ≫ e.hom.app N =
      i.hom ≫ (v₀.map η₀ ≫ e₀.hom.app N₀) ≫ G'.map j.inv := by
    rw [hη, assoc, Iso.inv_hom_id_app]
    exact comp_id _
  exact hη' ▸ h₂

end SatakeTheory
