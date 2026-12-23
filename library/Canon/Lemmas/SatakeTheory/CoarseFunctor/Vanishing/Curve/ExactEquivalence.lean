/-
Equivalences of triangulated categories and triangles without negative extensions.
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Triangles without negative extensions

An equivalence of triangulated categories need not be exact. It takes a distinguished triangle
`A ⟶ B ⟶ C ⟶ A⟦1⟧` with `Hom(A⟦1⟧, C) = 0` to a distinguished one all the same, for a suitable third
morphism.

## Main results

* `SatakeTheory.CoarseFunctor.exists_distinguished_map_of_isEquivalence`
-/

universe v v' u u'

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.CoarseFunctor

/-- An equivalence of triangulated categories, not assumed to be exact, takes the first two
morphisms of a distinguished triangle without negative extensions to those of one. -/
theorem exists_distinguished_map_of_isEquivalence {C : Type u} [Category.{v} C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (E : C ⥤ D) [E.IsEquivalence]
    {T : Triangle C} (hT : T ∈ distTriang C) (h : ∀ f : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, f = 0) :
    ∃ δ, Triangle.mk (E.map T.mor₁) (E.map T.mor₂) δ ∈ distTriang D := by
  have hiso : ∀ {Q R : D} (e : Q ≅ R) {q : E.obj T.obj₂ ⟶ R} {d : R ⟶ (E.obj T.obj₁)⟦(1 : ℤ)⟧}
      {p : E.obj T.obj₂ ⟶ Q}, p ≫ e.hom = q → Triangle.mk (E.map T.mor₁) q d ∈ distTriang D →
      Triangle.mk (E.map T.mor₁) p (e.hom ≫ d) ∈ distTriang D := fun {Q R} e q d p h hR =>
    isomorphic_distinguished _ hR _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e
      ((Category.comp_id _).trans (Category.id_comp _).symm) (h.trans (Category.id_comp _).symm)
      ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))
  obtain ⟨Q, q, d, hQ⟩ : ∃ (Q : C) (q : T.obj₂ ⟶ Q) (d : E.obj Q ⟶ (E.obj T.obj₁)⟦(1 : ℤ)⟧),
      Triangle.mk (E.map T.mor₁) (E.map q) d ∈ distTriang D := by
    obtain ⟨Q, q, d, hQ⟩ := distinguished_cocone_triangle (E.map T.mor₁)
    obtain ⟨q', hq'⟩ := E.map_surjective (q ≫ (E.objObjPreimageIso Q).inv)
    exact ⟨_, q', _, hiso (E.objObjPreimageIso Q) (by simp [hq']) hQ⟩
  have hq : E.map T.mor₁ ≫ E.map q = 0 := comp_distTriang_mor_zero₁₂ _ hQ
  have hd : d ≫ (shiftFunctor D (1 : ℤ)).map (E.map T.mor₁) = 0 := comp_distTriang_mor_zero₃₁ _ hQ
  have hdw : ∀ {X : D} (f : E.obj Q ⟶ X), E.map q ≫ f = 0 → ∃ w, f = d ≫ w :=
    Triangle.yoneda_exact₃ _ hQ
  have hqv : ∀ {X : D} (f : E.obj T.obj₂ ⟶ X), E.map T.mor₁ ≫ f = 0 → ∃ v, f = E.map q ≫ v :=
    Triangle.yoneda_exact₂ _ hQ
  obtain ⟨v, hv⟩ : ∃ v, T.mor₂ = q ≫ v := by
    obtain ⟨g, hg⟩ := hqv (E.map T.mor₂) (by
      rw [← E.map_comp, comp_distTriang_mor_zero₁₂ _ hT, E.map_zero])
    obtain ⟨v, rfl⟩ := E.map_surjective g
    exact ⟨v, E.map_injective (hg.trans (E.map_comp _ _).symm)⟩
  obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ _ hT q (E.map_injective (by
    rw [E.map_comp, E.map_zero, hq]))
  have huv : u ≫ v = 𝟙 _ := by
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ hT (u ≫ v - 𝟙 _) (by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ← hu, ← hv, sub_self])
    rwa [h w, comp_zero, sub_eq_zero] at hw
  have hvu : v ≫ u = 𝟙 _ := by
    obtain ⟨w, hw⟩ := hdw (E.map (𝟙 _ - v ≫ u)) (by
      rw [← E.map_comp, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ← hv, ← hu,
        sub_self, E.map_zero])
    obtain ⟨a, ha⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (w ≫ d)
    obtain ⟨a, rfl⟩ := E.map_surjective a
    have ha0 : a ≫ T.mor₁ = 0 := E.map_injective ((shiftFunctor D (1 : ℤ)).map_injective (by
      rw [E.map_comp, Functor.map_comp, ha, Category.assoc, hd, comp_zero, E.map_zero,
        Functor.map_zero]))
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hT ((shiftFunctor C (1 : ℤ)).map a) (by
      rw [← Functor.map_comp, ha0, Functor.map_zero])
    rw [h g, zero_comp] at hg
    have ha1 : w ≫ d = 0 := by
      rw [← ha, (shiftFunctor C (1 : ℤ)).map_injective (hg.trans (Functor.map_zero _ _ _).symm),
        E.map_zero, Functor.map_zero]
    have h1 : (𝟙 _ - v ≫ u) ≫ (𝟙 _ - v ≫ u) = 𝟙 _ - v ≫ u := by
      simp [reassoc_of% huv]
    have h2 : E.map (𝟙 _ - v ≫ u) = 0 := by
      rw [← h1, E.map_comp, hw, Category.assoc, reassoc_of% ha1, zero_comp, comp_zero]
    exact (sub_eq_zero.1 (E.map_injective (h2.trans (E.map_zero _ _).symm))).symm
  exact ⟨_, hiso (E.mapIso ⟨u, v, huv, hvu⟩) (by simp [← E.map_comp, ← hu]) hQ⟩

end SatakeTheory.CoarseFunctor
