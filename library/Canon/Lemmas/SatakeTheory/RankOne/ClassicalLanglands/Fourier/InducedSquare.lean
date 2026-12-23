import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationPushforward
import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.DerivedCategory.QuasiIsoSquare
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.SpencerAbelian

/-!
# Equivalences out of derived categories of D-modules on an abelian variety

Let `π : S ⟶ B` be flat and affine, `T` a functor from complexes of quasi-coherent D-modules on an
abelian variety `A` to complexes of quasi-coherent modules on `S`, `M` one from complexes of
quasi-coherent modules on `A` to those on `B`, and `e : M (K) ⟶ π_* T (K)` a natural map. If
`M` induces an equivalence, `e` and its mate are quasi-isomorphisms at induced complexes and
inverse images along `π` generate, then `T` induces an equivalence of derived categories.

## Main results

* `ClassicalLanglands.isQuasiIsoSquare_of_terms`
* `ClassicalLanglands.isEquivalence_descend_of_induced`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

section Components

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  {l₀ : C ⥤ D} {r₀ : D ⥤ C} [l₀.Additive] [r₀.Additive] {l₁ : C' ⥤ D'} {r₁ : D' ⥤ C'}
  [l₁.Additive] [r₁.Additive]

/-- A natural map of functors of complexes, for any choice of the zero maps, is a quasi-isomorphism
at the complexes `l₀ K`, as is its mate, if it and every map with the terms of the mate are. -/
theorem isQuasiIsoSquare_of_terms {z₀ : HasZeroMorphisms C} {z₁ : HasZeroMorphisms D}
    {z₂ : HasZeroMorphisms C'} {z₃ : HasZeroMorphisms D'} [CategoryWithHomology C']
    [CategoryWithHomology D'] {_ : l₀.PreservesZeroMorphisms} {_ : r₀.PreservesZeroMorphisms}
    {_ : l₁.PreservesZeroMorphisms} {_ : r₁.PreservesZeroMorphisms} (adj₀ : l₀ ⊣ r₀)
    (adj₁ : l₁ ⊣ r₁) {M : CochainComplex C ℤ ⥤ CochainComplex C' ℤ}
    {T : CochainComplex D ℤ ⥤ CochainComplex D' ℤ}
    (e : r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
      T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ))
    (hmate : ∀ (K : CochainComplex C ℤ) (u : K ⟶ (r₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((l₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)),
      (∀ i, u.f i = adj₀.unit.app (K.X i)) →
      ∀ m : (l₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj (M.obj K) ⟶
        T.obj ((l₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K),
      (∀ i, m.f i = (adj₁.homEquiv _ _).symm ((M.map u ≫ e.app _).f i)) → QuasiIso m)
    (he : ∀ K, QuasiIso (e.app ((l₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
    {M' : @HomologicalComplex ℤ C _ Preadditive.preadditiveHasZeroMorphisms (ComplexShape.up ℤ) ⥤
      @HomologicalComplex ℤ C' _ Preadditive.preadditiveHasZeroMorphisms (ComplexShape.up ℤ)}
    {T' : @HomologicalComplex ℤ D _ Preadditive.preadditiveHasZeroMorphisms (ComplexShape.up ℤ) ⥤
      @HomologicalComplex ℤ D' _ Preadditive.preadditiveHasZeroMorphisms (ComplexShape.up ℤ)}
    {e' : _} (hM : M' ≍ M) (hT : T' ≍ T) (hee : e' ≍ e) :
    IsQuasiIsoSquare (M := M') (T := T') adj₀ adj₁ e' := by
  obtain rfl := Subsingleton.elim Preadditive.preadditiveHasZeroMorphisms z₀
  obtain rfl := Subsingleton.elim Preadditive.preadditiveHasZeroMorphisms z₁
  obtain rfl := Subsingleton.elim Preadditive.preadditiveHasZeroMorphisms z₂
  obtain rfl := Subsingleton.elim Preadditive.preadditiveHasZeroMorphisms z₃
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hT
  obtain rfl := eq_of_heq hee
  refine ⟨fun K => hmate K (adj₀.mapComplexes.unit.app K) (fun _ => rfl) _ fun i => ?_, he⟩
  exact (congr(($(adj₁.mapComplexes.homEquiv_counit _ _ _)).f i)).trans
    (adj₁.homEquiv_counit _ _ _).symm

end Components

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [Smooth A.hom]
  {B S : Scheme.{u}} {π : S ⟶ B} [IsAffineHom π] [Flat π]
  [HasDerivedCategory.{w₁} (Scheme.Modules.qcProp A.left).FullSubcategory]
  [HasDerivedCategory.{w₂} (DModule A)]
  [HasDerivedCategory.{w₃} (Scheme.Modules.qcProp B).FullSubcategory]
  [HasDerivedCategory.{w₄} (Scheme.Modules.qcProp S).FullSubcategory]

/-- A functor of complexes of D-modules compatible with one of complexes of modules that induces
an equivalence induces an equivalence, if inverse images along `π` generate. -/
theorem isEquivalence_descend_of_induced
    {M : CochainComplex (Scheme.Modules.qcProp A.left).FullSubcategory ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp B).FullSubcategory ℤ}
    [CochainComplex.MapsQuasiIsos M] [(CochainComplex.descend M).IsEquivalence]
    {T : CochainComplex (DModule A) ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp S).FullSubcategory ℤ}
    [CochainComplex.MapsQuasiIsos T] [T.CommShift ℤ] [CochainComplex.MapsConeTriangles T]
    {e : (forgetQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
      T ⋙ (Scheme.Modules.qcPushforward π).mapHomologicalComplex (ComplexShape.up ℤ)}
    (h : IsQuasiIsoSquare (induceQuasicoherentAdjunction A)
      (Scheme.Modules.qcPullbackPushforwardAdjunction π) e)
    (hπ : ObjectProperty.TriangulatedGenerates
      (Scheme.Modules.qcPullback π).mapDerivedCategory.essImage) :
    (CochainComplex.descend T).IsEquivalence :=
  h.isEquivalence_descend (triangulatedGenerates_induced_abelianVariety A) hπ

end SatakeTheory.RankOne.ClassicalLanglands

end
