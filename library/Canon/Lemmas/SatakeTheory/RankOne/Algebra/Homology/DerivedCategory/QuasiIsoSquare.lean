import Canon.Lemmas.Algebra.Homology.DerivedCategory.DescendSquare
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Squares of functors of complexes

Let `l₀ ⊣ r₀` and `l₁ ⊣ r₁` be adjunctions between exact functors of abelian categories, `M` and
`T` functors of complexes and `e : r₀ ⋙ M ⟶ T ⋙ r₁` a natural map that is a quasi-isomorphism at
the complexes `l₀ K`, as is its mate.  If `M` induces an equivalence of derived categories and the
complexes `l₀ K` and the image of `l₁` generate, then `T` induces an equivalence.

## Main definitions and results

* `SatakeTheory.RankOne.IsQuasiIsoSquare`, `IsQuasiIsoSquare.isEquivalence_descend`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

open CategoryTheory Limits CochainComplex

namespace SatakeTheory.RankOne

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  {l₀ : C ⥤ D} {r₀ : D ⥤ C} [l₀.Additive] [r₀.Additive] {l₁ : C' ⥤ D'} {r₁ : D' ⥤ C'}
  [l₁.Additive] [r₁.Additive] {M : CochainComplex C ℤ ⥤ CochainComplex C' ℤ}
  {T : CochainComplex D ℤ ⥤ CochainComplex D' ℤ}

/-- A natural map of functors of complexes that is a quasi-isomorphism at the complexes `l₀ K`, as
is its mate. -/
structure IsQuasiIsoSquare (adj₀ : l₀ ⊣ r₀) (adj₁ : l₁ ⊣ r₁)
    (e : r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
      T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ)) : Prop where
  mate K : QuasiIso ((adj₁.mapComplexes.homEquiv _ _).symm
    (M.map (adj₀.mapComplexes.unit.app K) ≫ e.app _))
  app K : QuasiIso (e.app ((l₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))

/-- **Such a square makes the derived functor an equivalence.** -/
theorem IsQuasiIsoSquare.isEquivalence_descend [HasDerivedCategory.{w₁} C]
    [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} C'] [HasDerivedCategory.{w₄} D']
    [PreservesFiniteLimits l₀] [PreservesFiniteColimits l₀] [PreservesFiniteLimits r₀]
    [PreservesFiniteColimits r₀] [PreservesFiniteLimits l₁] [PreservesFiniteColimits l₁]
    [PreservesFiniteLimits r₁] [PreservesFiniteColimits r₁] {adj₀ : l₀ ⊣ r₀} {adj₁ : l₁ ⊣ r₁}
    {e : r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
      T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ)} (h : IsQuasiIsoSquare adj₀ adj₁ e)
    [MapsQuasiIsos M] [MapsQuasiIsos T] [T.CommShift ℤ] [MapsConeTriangles T]
    [(descend M).IsEquivalence] (hl₀ : ObjectProperty.TriangulatedGenerates
      (l₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).essImage)
    (hl₁ : ObjectProperty.TriangulatedGenerates l₁.mapDerivedCategory.essImage) :
    (descend T).IsEquivalence :=
  isEquivalence_descend_of_square adj₀ adj₁ e h.mate h.app
    (fun Q _ _ hQ => hl₀ Q fun Y ⟨K, ⟨i⟩⟩ =>
      hQ Y ⟨DerivedCategory.Q.obj K, ⟨l₀.mapDerivedCategoryFactors.app K ≪≫ i⟩⟩) hl₁

/-- The value of `T` at `l₀ X`, in degree zero, is that of `M` at `X` carried along `l₁`. -/
theorem IsQuasiIsoSquare.nonempty_iso_single {E : Type u₅} [Category.{v₅} E] [Abelian E]
    [HasDerivedCategory.{w₁} E] (F : D' ⥤ E) [F.Additive] [F.PreservesHomology]
    {adj₀ : l₀ ⊣ r₀} {adj₁ : l₁ ⊣ r₁}
    {e : r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
      T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ)} (h : IsQuasiIsoSquare adj₀ adj₁ e)
    (X : C) :
    Nonempty (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (T.obj ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).obj (l₀.obj X)))) ≅
      DerivedCategory.Q.obj (((l₁ ⋙ F).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (M.obj ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X)))) := by
  let F' := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let X₀ := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X
  let m := (adj₁.mapComplexes.homEquiv _ _).symm (M.map (adj₀.mapComplexes.unit.app X₀) ≫ e.app _)
  have : QuasiIso m := h.mate X₀
  have : IsIso (DerivedCategory.Q.map (F'.map m)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  exact ⟨DerivedCategory.Q.mapIso (F'.mapIso (T.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex l₀ (ComplexShape.up ℤ) 0).app X).symm)) ≪≫
    (asIso (DerivedCategory.Q.map (F'.map m))).symm⟩

end SatakeTheory.RankOne
