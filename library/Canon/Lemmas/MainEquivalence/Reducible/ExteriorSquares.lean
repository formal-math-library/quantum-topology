import Canon.Lemmas.MainEquivalence.Reducible.ExteriorForms

/-!
# Exterior products and squares of monoidal functors

Let `E` and `J` be monoidal functors whose composite is isomorphic to a composite of `J₀` and `V`.
Both composites take an exterior product to a product, and the two identifications agree.

## Main results

* `MainEquivalence.boxIso_comp_exteriorIso`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {A B C D T W D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* B] [MonoidalCategory B] [BraidedCategory B] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Category* D] [Category* T] [Category* W] [MonoidalCategory W]
  [BraidedCategory W] [Category* D'] [Category* T']
  {E : A ⥤ C} [E.Braided] {J : C ⥤ W} [J.Braided] {J₀ : A ⥤ B} [J₀.Braided] {V : B ⥤ W}
  [V.Braided] (σ : E ⋙ J ≅ J₀ ⋙ V) [NatTrans.IsMonoidal σ.hom]
  {F : D ⥤ C} {G : T ⥤ C} {F' : D' ⥤ A} {G' : T' ⥤ A} {d : D' ⥤ D} {t : T' ⥤ T}
  (ω : F' ⋙ E ≅ d ⋙ F) (θ : G' ⋙ E ≅ t ⋙ G)
  {q : D ⥤ W} {r : T ⥤ W} (ω' : F ⋙ J ≅ q) (θ' : G ⋙ J ≅ r) {q₀ : D' ⥤ B} {r₀ : T' ⥤ B}
  (ω₀ : F' ⋙ J₀ ≅ q₀) (θ₀ : G' ⋙ J₀ ≅ r₀) (ω₁ : q₀ ⋙ V ≅ d ⋙ q) (θ₁ : r₀ ⋙ V ≅ t ⋙ r)

/-- **The two identifications agree**. -/
theorem boxIso_comp_exteriorIso {K : T'} {X : D'}
    (hω : σ.hom.app (F'.obj X) ≫ V.map (ω₀.hom.app X) ≫ ω₁.hom.app X =
      J.map (ω.hom.app X) ≫ ω'.hom.app (d.obj X))
    (hθ : σ.hom.app (G'.obj K) ≫ V.map (θ₀.hom.app K) ≫ θ₁.hom.app K =
      J.map (θ.hom.app K) ≫ θ'.hom.app (t.obj K)) :
    σ.hom.app (G'.obj K ⊗ F'.obj X) ≫ V.map (boxIso θ₀ ω₀ K X).hom ≫ (exteriorIso ω₁ θ₁ K X).hom =
      J.map (exteriorIso ω θ K X).hom ≫ (boxIso θ' ω' (t.obj K) (d.obj X)).hom := by
  have : NatTrans.IsMonoidal σ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal σ.inv)
  have h := inv_app_comp_δ σ.symm (G'.obj K) (F'.obj X)
  simp only [boxIso, exteriorIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [← δ_natural_assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    ← hω, ← hθ]
  simpa using congr($h ≫
    (V.map (θ₀.hom.app K) ≫ θ₁.hom.app K ⊗ₘ V.map (ω₀.hom.app X) ≫ ω₁.hom.app X))

end MainEquivalence
