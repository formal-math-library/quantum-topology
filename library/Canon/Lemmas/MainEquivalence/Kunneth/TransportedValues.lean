import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorValues
import Canon.Lemmas.SatakeTheory.Unique.AdjointEquivalences

/-!
# Values at exterior products, along equivalences

The sections of tensor products with exterior products are tensor products of sections, see
`MainEquivalence.exteriorValuesIso`.  Here the functors live on categories that are equivalent to
monoidal ones.

## Main definitions

* `MainEquivalence.conjugateIso`: functors that are tensor products along an equivalence.
* `MainEquivalence.transportedValuesIso`: the sections at exterior products.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace MainEquivalence

variable {B P P' C C' Z Z' : Type*} [Category* B] [Category* P] [Category* P'] [Category* C]
  [Category* C'] [Category* Z] [Category* Z'] [MonoidalCategory P'] [MonoidalCategory C']
  [MonoidalCategory Z'] {E₀ : P ⥤ P'} {E₁ : C ⥤ C'} {E : Z ⥤ Z'} [E₁.IsEquivalence]
  [E.IsEquivalence] {p : B ⥤ Z} {q : C ⥤ Z} {R : Z ⥤ C} (adj : q ⊣ R) {q' : C' ⥤ Z'} [q'.Monoidal]
  {R' : Z' ⥤ C'} (adj' : q' ⊣ R') [∀ N M, IsIso (adj'.projectionMap N M)]
  (e : E₁ ⋙ q' ≅ q ⋙ E) {T : Z ⥤ Z} {A : Z'} (τ : E ⋙ tensorRight A ≅ T ⋙ E) {T₁ : C ⥤ C} {A₁ : C'}
  (τ₁ : E₁ ⋙ tensorRight A₁ ≅ T₁ ⋙ E₁) {S : P' ⥤ C'} [S.Monoidal] {Γ : C' ⥤ P'} (adjS : S ⊣ Γ)
  [∀ N V, IsIso (adjS.projectionMapRight N V)] {W : P ⥤ C} (w : W ⋙ E₁ ≅ E₀ ⋙ S ⋙ tensorLeft A₁)
  {H : B ⥤ P} (φ : p ⋙ T ⋙ R ≅ H ⋙ W)

/-- A functor that is a tensor product along an equivalence with a monoidal category. -/
def conjugateIso : E.inv ⋙ T ⋙ E ≅ tensorRight A :=
  Functor.isoWhiskerLeft E.inv τ.symm ≪≫
    Functor.isoWhiskerRight E.asEquivalence.counitIso (tensorRight A)

/-- **The sections of `T` at exterior products** are tensor products. -/
def transportedValuesIso :
    (T₁ ⋙ E₁ ⋙ Γ) ⋙ curriedTensor P' ⋙ (Functor.whiskeringLeft _ _ _).obj (H ⋙ E₀) ≅
      ((E₁ ⋙ q') ⋙ curriedTensor Z' ⋙ (Functor.whiskeringLeft _ _ _).obj (p ⋙ E)) ⋙
        (Functor.whiskeringRight _ _ _).obj (E.inv ⋙ T ⋙ E ⋙ R' ⋙ Γ) :=
  have j : R ⋙ E₁ ≅ E ⋙ R' := SatakeTheory.rightAdjointIso adj adj' e
  have φ' : (p ⋙ E) ⋙ (E.inv ⋙ T ⋙ E) ⋙ R' ≅ (H ⋙ E₀) ⋙ S ⋙ tensorLeft A₁ :=
    Functor.isoWhiskerLeft p (Functor.isoWhiskerRight E.asEquivalence.unitIso.symm (T ⋙ E ⋙ R') ≪≫
      Functor.isoWhiskerLeft T j.symm) ≪≫ Functor.isoWhiskerRight φ E₁ ≪≫
        Functor.isoWhiskerLeft H w
  Functor.isoWhiskerRight (Functor.isoWhiskerRight E₁.asEquivalence.unitIso (T₁ ⋙ E₁ ⋙ Γ))
      (curriedTensor P' ⋙ (Functor.whiskeringLeft _ _ _).obj (H ⋙ E₀)) ≪≫
    Functor.isoWhiskerLeft E₁ (exteriorValuesIso adj' (conjugateIso τ) (conjugateIso τ₁) φ' adjS)

end MainEquivalence

end
