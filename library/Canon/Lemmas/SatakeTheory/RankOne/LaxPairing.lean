import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Total complexes of bifunctors under lax functors

Three functors and a natural map from the values of one bifunctor to the images of the values of
another carry total complexes to total complexes.

## Main definitions

* `SatakeTheory.RankOne.LaxPairing`, `SatakeTheory.RankOne.LaxPairing.total`.

## Main results

* `SatakeTheory.RankOne.LaxPairing.isIso_total`, `SatakeTheory.RankOne.LaxPairing.total_naturality`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace SatakeTheory.RankOne

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {C₁ : Type u₁} {C₂ : Type u₂} {C : Type u₃} {D₁ : Type u₄} {D₂ : Type u₅} {D : Type u₆}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C] [Category.{v₄} D₁] [Category.{v₅} D₂]
  [Category.{v₆} D]

/-- Natural maps from the values of a bifunctor at images to the images of values. -/
structure LaxPairing (H : C₁ ⥤ C₂ ⥤ C) (H' : D₁ ⥤ D₂ ⥤ D) (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂)
    (F : C ⥤ D) where
  /-- The map at two objects. -/
  app (M : C₁) (N : C₂) : (H'.obj (F₁.obj M)).obj (F₂.obj N) ⟶ F.obj ((H.obj M).obj N)
  map_left {M M' : C₁} (a : M ⟶ M') (N : C₂) :
    (H'.map (F₁.map a)).app (F₂.obj N) ≫ app M' N = app M N ≫ F.map ((H.map a).app N)
  map_right (M : C₁) {N N' : C₂} (b : N ⟶ N') :
    (H'.obj (F₁.obj M)).map (F₂.map b) ≫ app M N' = app M N ≫ F.map ((H.obj M).map b)

namespace LaxPairing

attribute [reassoc] map_left map_right

variable {H : C₁ ⥤ C₂ ⥤ C} {H' : D₁ ⥤ D₂ ⥤ D} {F₁ : C₁ ⥤ D₁} {F₂ : C₂ ⥤ D₂} {F : C ⥤ D}
  (τ : LaxPairing H H' F₁ F₂ F)
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive C]
  [HasZeroMorphisms D₁] [HasZeroMorphisms D₂] [Preadditive D]
  [H.PreservesZeroMorphisms] [∀ X, (H.obj X).PreservesZeroMorphisms]
  [H'.PreservesZeroMorphisms] [∀ X, (H'.obj X).PreservesZeroMorphisms]
  [F₁.PreservesZeroMorphisms] [F₂.PreservesZeroMorphisms] [F.Additive]
  {I₁ I₂ J : Type} [DecidableEq J] {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c]
  (K : HomologicalComplex C₁ c₁) (L : HomologicalComplex C₂ c₂) [HasMapBifunctor K L H c]
  [HasMapBifunctor ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L) H' c]

/-- The map of total complexes in one degree. -/
def totalX (j : J) :
    (mapBifunctor ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L)
      H' c).X j ⟶ F.obj ((mapBifunctor K L H c).X j) :=
  mapBifunctorDesc fun p q h ↦ τ.app (K.X p) (L.X q) ≫ F.map (ιMapBifunctor K L H c p q j h)

omit [F.Additive] in
theorem ι_totalX (p : I₁) (q : I₂) (j : J) (h : ComplexShape.π c₁ c₂ c (p, q) = j) :
    ιMapBifunctor ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L)
        H' c p q j h ≫ τ.totalX c K L j =
      τ.app (K.X p) (L.X q) ≫ F.map (ιMapBifunctor K L H c p q j h) :=
  ι_mapBifunctorDesc _ _ _ _

omit [F.Additive] in
theorem ι_totalX_assoc (p : I₁) (q : I₂) (j : J) (h : ComplexShape.π c₁ c₂ c (p, q) = j) {Z : D}
    (g : F.obj ((mapBifunctor K L H c).X j) ⟶ Z) :
    ιMapBifunctor ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L)
        H' c p q j h ≫ τ.totalX c K L j ≫ g =
      τ.app (K.X p) (L.X q) ≫ F.map (ιMapBifunctor K L H c p q j h) ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (τ.ι_totalX c K L p q j h)).trans (Category.assoc _ _ _))

theorem ιOrZero_totalX (p : I₁) (q : I₂) (j : J) :
    ιMapBifunctorOrZero ((F₁.mapHomologicalComplex c₁).obj K)
        ((F₂.mapHomologicalComplex c₂).obj L) H' c p q j ≫ τ.totalX c K L j =
      τ.app (K.X p) (L.X q) ≫ F.map (ιMapBifunctorOrZero K L H c p q j) := by
  by_cases h : ComplexShape.π c₁ c₂ c (p, q) = j
  · rw [ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, ι_totalX]
  · rw [ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h, ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h,
      zero_comp, F.map_zero]
    exact comp_zero.symm

theorem d₁_totalX (p : I₁) (q : I₂) (j : J) :
    mapBifunctor.d₁ ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L)
        H' c p q j ≫ τ.totalX c K L j =
      τ.app (K.X p) (L.X q) ≫ F.map (mapBifunctor.d₁ K L H c p q j) := by
  by_cases h : c₁.Rel p (c₁.next p)
  · rw [mapBifunctor.d₁_eq' _ _ _ _ h, mapBifunctor.d₁_eq' _ _ _ _ h, Units.smul_def,
      Units.smul_def, Preadditive.zsmul_comp, F.map_zsmul, Preadditive.comp_zsmul, Category.assoc,
      ιOrZero_totalX, F.map_comp]
    exact congrArg _ ((τ.map_left_assoc (K.d p (c₁.next p)) (L.X q) _))
  · rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h, mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h,
      zero_comp, F.map_zero]
    exact comp_zero.symm

theorem d₂_totalX (p : I₁) (q : I₂) (j : J) :
    mapBifunctor.d₂ ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L)
        H' c p q j ≫ τ.totalX c K L j =
      τ.app (K.X p) (L.X q) ≫ F.map (mapBifunctor.d₂ K L H c p q j) := by
  by_cases h : c₂.Rel q (c₂.next q)
  · rw [mapBifunctor.d₂_eq' _ _ _ _ _ h, mapBifunctor.d₂_eq' _ _ _ _ _ h, Units.smul_def,
      Units.smul_def, Preadditive.zsmul_comp, F.map_zsmul, Preadditive.comp_zsmul, Category.assoc,
      ιOrZero_totalX, F.map_comp]
    exact congrArg _ ((τ.map_right_assoc (K.X p) (L.d q (c₂.next q)) _))
  · rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h, mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h,
      zero_comp, F.map_zero]
    exact comp_zero.symm

theorem ι_d_totalX (p : I₁) (q : I₂) (j j' : J) (h : ComplexShape.π c₁ c₂ c (p, q) = j) :
    ιMapBifunctor ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L)
        H' c p q j h ≫ (mapBifunctor ((F₁.mapHomologicalComplex c₁).obj K)
          ((F₂.mapHomologicalComplex c₂).obj L) H' c).d j j' ≫ τ.totalX c K L j' =
      τ.app (K.X p) (L.X q) ≫
        F.map (ιMapBifunctor K L H c p q j h ≫ (mapBifunctor K L H c).d j j') := by
  rw [mapBifunctor.d_eq, mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
    mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc, d₁_totalX, d₂_totalX, Preadditive.comp_add,
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, F.map_add, Preadditive.comp_add]
  rfl

/-- **The map of total complexes.** -/
def total :
    mapBifunctor ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L) H' c ⟶
      (F.mapHomologicalComplex c).obj (mapBifunctor K L H c) where
  f := τ.totalX c K L
  comm' j j' _ := mapBifunctor.hom_ext fun p q h ↦
    (τ.ι_totalX_assoc c K L p q j h _).trans
      ((congrArg (τ.app _ _ ≫ ·) (F.map_comp _ _).symm).trans (τ.ι_d_totalX c K L p q j j' h).symm)

/-- The map of total complexes is invertible if the given maps are and the last functor preserves
the sums of the terms. -/
theorem isIso_total (hτ : ∀ p q, IsIso (τ.app (K.X p) (L.X q)))
    (hF : ∀ j, PreservesColimit (Discrete.functor fun i : ComplexShape.π c₁ c₂ c ⁻¹' {j} ↦
      (H.obj (K.X i.1.1)).obj (L.X i.1.2)) F) : IsIso (τ.total c K L) := by
  have (j : J) : IsIso ((τ.total c K L).f j) := by
    let f := fun i : ComplexShape.π c₁ c₂ c ⁻¹' {j} ↦ (H.obj (K.X i.1.1)).obj (L.X i.1.2)
    have : HasCoproduct f := (inferInstance : HasMapBifunctor K L H c) j
    have := hF j
    let hc := isColimitOfHasCoproductOfPreservesColimit F f
    let g : F.obj ((mapBifunctor K L H c).X j) ⟶
        (mapBifunctor ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L)
          H' c).X j :=
      Cofan.IsColimit.desc hc fun i ↦ inv (τ.app (K.X i.1.1) (L.X i.1.2)) ≫
        ιMapBifunctor ((F₁.mapHomologicalComplex c₁).obj K) ((F₂.mapHomologicalComplex c₂).obj L)
          H' c i.1.1 i.1.2 j i.2
    have hg (p : I₁) (q : I₂) (h : ComplexShape.π c₁ c₂ c (p, q) = j) :
        F.map (ιMapBifunctor K L H c p q j h) ≫ g = inv (τ.app (K.X p) (L.X q)) ≫
          ιMapBifunctor ((F₁.mapHomologicalComplex c₁).obj K)
            ((F₂.mapHomologicalComplex c₂).obj L) H' c p q j h :=
      Cofan.IsColimit.fac hc _ ⟨(p, q), h⟩
    have hg' (p : I₁) (q : I₂) (h : ComplexShape.π c₁ c₂ c (p, q) = j) :
        F.map (ιMapBifunctor K L H c p q j h) ≫ g ≫ τ.totalX c K L j =
          F.map (ιMapBifunctor K L H c p q j h) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.totalX c K L j) (hg p q h)).trans
        ((Category.assoc _ _ _).trans ((congrArg (inv (τ.app (K.X p) (L.X q)) ≫ ·)
          (τ.ι_totalX c K L p q j h)).trans (IsIso.inv_hom_id_assoc _ _))))
    exact ⟨g, mapBifunctor.hom_ext fun p q h ↦ (τ.ι_totalX_assoc c K L p q j h g).trans
        ((congrArg (τ.app _ _ ≫ ·) (hg p q h)).trans
          ((IsIso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)),
      Cofan.IsColimit.hom_ext hc _ _ fun i ↦ (hg' i.1.1 i.1.2 i.2).trans (Category.comp_id _).symm⟩
  exact HomologicalComplex.Hom.isIso_of_components _

variable {K L} {K' : HomologicalComplex C₁ c₁} {L' : HomologicalComplex C₂ c₂}
  [HasMapBifunctor K' L' H c]
  [HasMapBifunctor ((F₁.mapHomologicalComplex c₁).obj K') ((F₂.mapHomologicalComplex c₂).obj L')
    H' c]

/-- The map of total complexes is natural. -/
theorem total_naturality (a : K ⟶ K') (b : L ⟶ L') :
    mapBifunctorMap ((F₁.mapHomologicalComplex c₁).map a) ((F₂.mapHomologicalComplex c₂).map b) H' c
        ≫ τ.total c K' L' =
      τ.total c K L ≫ (F.mapHomologicalComplex c).map (mapBifunctorMap a b H c) := by
  refine HomologicalComplex.hom_ext _ _ fun j ↦ mapBifunctor.hom_ext fun p q h ↦ ?_
  have e : (H'.map (F₁.map (a.f p))).app (F₂.obj (L.X q)) ≫
      (H'.obj (F₁.obj (K'.X p))).map (F₂.map (b.f q)) ≫ τ.app (K'.X p) (L'.X q) ≫
        F.map (ιMapBifunctor K' L' H c p q j h) =
      τ.app (K.X p) (L.X q) ≫ F.map (ιMapBifunctor K L H c p q j h) ≫
        F.map ((mapBifunctorMap a b H c).f j) := by
    rw [map_right_assoc, map_left_assoc, ← F.map_comp, ← F.map_comp, ← F.map_comp,
      ι_mapBifunctorMap]
  exact (ι_mapBifunctorMap_assoc _ _ _ _ _ _ _ _ _).trans
    ((congrArg (_ ≫ _ ≫ ·) (τ.ι_totalX c K' L' p q j h)).trans
      (e.trans (τ.ι_totalX_assoc c K L p q j h _).symm))

end LaxPairing

end SatakeTheory.RankOne
