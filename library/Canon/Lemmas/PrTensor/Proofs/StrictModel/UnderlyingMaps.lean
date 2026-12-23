import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.PrTensor.Proofs.Labelling.SmallModel
import Canon.Lemmas.PrTensor.Proofs.StrictModel.ExhaustedMaps
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseSegal

/-!
# Maps out of the underlying fold Segal spaces

The fold Segal spaces underlying the levels of a diagram over finite pointed sets lie between its
globular part and the diagram.  Let a family of maps to a diagram of a larger universe be given.  If
the images of labelled cells of the globular part exhaust this diagram, the underlying fold Segal
spaces map to any completion of those of the target so that the images of the cells exhaust it.

## Main definitions and results

* `Canon.GammaSpace.underlyingGamma`: the underlying fold Segal spaces.
* `Canon.GammaSpace.toUnderlying`, `Canon.GammaSpace.fromUnderlying`: the maps from the globular
  part and to the diagram.
* `Canon.GammaSpace.ofUlift`: a family of maps to a diagram of a larger universe, as a map.
* `Canon.GammaSpace.exists_underlyingTrans`: the maps to completions.
-/

universe u w v a

noncomputable section

open CategoryTheory Opposite
open HigherCat (underlyingSegal underlyingSegalCounit)
open HigherCat.Bridge
open ComparisonTheorems.TCPresentation
open BraidedDualizability.BrTensModel
open BraidedDualizability.BrTensModel.Small (UTrans UHom)
open PrTensor.Labelling (globularTrans)

namespace Canon.GammaSpace

open MultiSimplicialSpace

variable {n : ℕ}

section Underlying

variable (X : GammaSpace.{a} n)

/-- The diagram of the fold Segal spaces underlying the levels of a diagram. -/
abbrev underlyingGamma : GammaSpace.{a} n :=
  toGammaSpace (ofGammaSpace X ⋙ underlyingSegal n)

/-- The map from the globular part to the underlying fold Segal spaces. -/
def toUnderlying : globularGamma X ⟶ underlyingGamma X :=
  (toGammaSpaceOfGammaSpace _).inv ≫ toGammaSpaceMap (completionMap (𝟙 _))

/-- The map from the underlying fold Segal spaces to the diagram. -/
def fromUnderlying : underlyingGamma X ⟶ X :=
  toGammaSpaceMap (Functor.whiskerLeft (ofGammaSpace X) (underlyingSegalCounit n)) ≫
    (toGammaSpaceOfGammaSpace X).hom

/-- Together they are the inclusion of the globular part. -/
theorem toUnderlying_fromUnderlying :
    toUnderlying X ≫ fromUnderlying X = globularInclusion X := by
  refine NatTrans.ext (funext fun p ↦ Eq.trans ?_ (congrArg (fun t ↦ NatTrans.app t p.2)
    (globularToUnderlying_counit n ((ofGammaSpace X).obj (fromCanonGamma.obj p.1)))))
  change (𝟙 _ ≫ ((globularToUnderlying n).app _).app p.2 ≫ 𝟙 _) ≫
    ((underlyingSegalCounit n).app _).app p.2 ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, Category.comp_id]
  rfl

variable {X} {Y : GammaSpace.{a} n}

/-- The underlying fold Segal spaces are functorial in the diagram. -/
def underlyingGammaMap (s : X ⟶ Y) : underlyingGamma X ⟶ underlyingGamma Y :=
  toGammaSpaceMap (Functor.whiskerRight (Functor.whiskerLeft toCanonGamma (Functor.curry.map s))
    (underlyingSegal n))

/-- The maps from the globular parts are natural. -/
theorem toUnderlying_naturality (s : X ⟶ Y) {p : SegalGamma × (MultiSimplex n)ᵒᵖ}
    {d : SimplexCategoryᵒᵖ} (x : ((globularGamma X).obj p).obj d) :
    ((underlyingGammaMap s).app p).app d (((toUnderlying X).app p).app d x) =
      ((toUnderlying Y).app p).app d (((globularTrans (ofHom s)).app p).app d x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((globularToUnderlying n).naturality ((Functor.curry.map s).app p.1)) p.2) d) x).symm

/-- A map from the fold Segal spaces underlying levelwise fold Segal spaces to an injectively
fibrant diagram comes from one of the levels themselves, up to homotopy. -/
theorem exists_π₀_mk_globularInclusion (kX : ∀ p, SSet.KanComplex (X.obj p))
    (hX : ∀ m, HigherCat.IsNFoldSegal ((ofGammaSpace X).obj m)) (hY : IsInjectivelyFibrant Y)
    (g : underlyingGamma X ⟶ Y) : ∃ h : X ⟶ Y,
      SSet.π₀.mk (mapSpace.ofHom (globularInclusion X ≫ h)) =
        SSet.π₀.mk (mapSpace.ofHom (toUnderlying X ≫ g)) := by
  have hw : IsLevelwiseWeakEquivalence (fromUnderlying X) := fun p ↦
    (isWeakEquivalence_iff _).2 ((HigherCat.isWeakEquivalence_underlyingSegalCounit_app_app n
      ((ofGammaSpace X).obj (fromCanonGamma.obj p.1)) (fun K ↦ kX _) (hX _).2 p.2).comp
        (HigherCat.isWeakEquivalence_id _))
  obtain ⟨c, hc⟩ := (mapSpace.isWeakEquivalence_precomp_of_levelwise hw hY).bijective_mapπ₀.2
    (SSet.π₀.mk (mapSpace.ofHom g))
  obtain ⟨h, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨h, rfl⟩ := mapSpace.ofHom_surjective h
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  refine ⟨h, ?_⟩
  rw [← toUnderlying_fromUnderlying, Category.assoc]
  exact mapSpace.π₀_mk_ofHom_comp_left (toUnderlying X) hc

end Underlying

section Universes

/-- Families of maps are equal when their values are. -/
theorem uTrans_ext {J : Type} [SmallCategory J] {Y : J ⥤ SSet.{w}} {Z : J ⥤ SSet.{v}}
    {S T : UTrans Y Z} (h : ∀ j d x, (S.app j).app d x = (T.app j).app d x) : S = T := by
  obtain ⟨S, _⟩ := S
  obtain ⟨T, _⟩ := T
  obtain rfl : S = T := funext fun j ↦ UHom.ext (funext fun d ↦ funext (h j d))
  rfl

/-- A family of maps to a diagram of a larger universe, as a map out of the lift. -/
def ofUlift {J : Type} [SmallCategory J] {Y : J ⥤ SSet.{w}} {Z : J ⥤ SSet.{max w v}}
    (V : UTrans Y Z) : Y ⋙ SSet.uliftFunctor.{v} ⟶ Z where
  app j :=
    { app m := ↾fun y ↦ (V.app j).app m y.down
      naturality _ _ g := by
        ext y
        exact (V.app j).naturality g y.down }
  naturality _ _ f := by
    ext m y
    exact V.natural f m y.down

variable {X : GammaSpace.{w} n}

/-- The globular part of a diagram in that of the lift of the underlying fold Segal spaces. -/
def globularUlift (X : GammaSpace.{w} n) :
    UTrans (globularGamma X) (globularGamma (underlyingGamma X ⋙ SSet.uliftFunctor.{v})) :=
  let D : UTrans (globularGamma X) (globularGamma (globularGamma X)) :=
    { app _ := ⟨fun _ x ↦ ⟨x, fun i j g hj ↦ Subtype.ext (x.2 i j g hj)⟩, fun _ _ ↦ rfl⟩
      natural _ _ _ := rfl }
  compTrans D (globularTrans (compTrans (ofHom (toUnderlying X)) (toUliftDiagram _)))

/-- The lifts of the underlying fold Segal spaces are fold Segal spaces. -/
theorem isNFoldSegal_ulift (kX : ∀ p, SSet.KanComplex (X.obj p))
    (hX : ∀ m, HigherCat.IsNUpleSegal ((ofGammaSpace X).obj m)) (m : HigherCat.SegalGamma) :
    HigherCat.IsNFoldSegal
      ((ofGammaSpace (underlyingGamma X ⋙ SSet.uliftFunctor.{v})).obj m) := by
  have kU : ∀ K, SSet.KanComplex (((ofGammaSpace X ⋙ underlyingSegal n).obj m).obj K) :=
    HigherCat.kanComplex_underlyingSegal_obj n _ fun K ↦ kX _
  refine BraidedDualizability.FFTEngine.isNFoldSegal_of_bijective (compTrans
    (ofHom (toGammaSpaceLevel (ofGammaSpace X ⋙ underlyingSegal n) m).inv)
      (levelTrans (toUliftDiagram (underlyingGamma X)) m)) (fun K d ↦ ?_)
    (HigherCat.isNFoldSegal_underlyingSegal n _ (fun K ↦ kX _) (hX m))
  exact Equiv.ulift.symm.bijective

variable {I : CellLabels.{u} n} {Y Z : GammaSpace.{max w v} n} {U : UTrans X Y}

/-- Let the images of labelled cells of the globular part exhaust an injectively fibrant diagram.
The underlying fold Segal spaces map to any completion of those of this diagram so that the images
of the cells exhaust it. -/
theorem exists_underlyingTrans (kX : ∀ p, SSet.KanComplex (X.obj p))
    (hX : ∀ m, HigherCat.IsNUpleSegal ((ofGammaSpace X).obj m)) (hY : IsInjectivelyFibrant Y)
    (hZ : IsInjectivelyFibrant Z) (j : ofGammaSpace Y ⋙ underlyingSegal n ⟶ ofGammaSpace Z)
    (hj : ∀ m, HigherCat.IsCompletion (j.app m)) {c : Cells I ((globularGamma X).level 1)}
    (hc : (c.map (levelTrans (compTrans (ofHom (globularInclusion X)) U) 1)).IsExhaustive) :
    ∃ W : UTrans (underlyingGamma X) Z,
      (c.map (levelTrans (compTrans (ofHom (toUnderlying X)) W) 1)).IsExhaustive := by
  let g := underlyingGammaMap (ofUlift.{w, v} (compTrans (ofHom (fromUnderlying X)) U)) ≫
    toGammaSpaceMap j ≫ (toGammaSpaceOfGammaSpace Z).hom
  obtain ⟨h, hh⟩ := exists_π₀_mk_globularInclusion
    (fun p ↦ (SSet.Ulift.kanComplex_iff.{v} _).2
      (HigherCat.kanComplex_underlyingSegal_obj n _ (fun K ↦ kX _) p.2))
    (isNFoldSegal_ulift kX hX) hZ g
  have e : compTrans (globularUlift.{w, v} X) (ofHom (toUnderlying _ ≫ g)) =
      compTrans (globularTrans U) (ofHom (fromGlobular j)) := by
    refine uTrans_ext fun p d x ↦ ?_
    have hx : ((globularTrans (ofHom (ofUlift.{w, v} (compTrans (ofHom (fromUnderlying X)) U)))).app
        p).app d (((globularUlift X).app p).app d x) = ((globularTrans U).app p).app d x :=
      Subtype.ext (congrArg ((U.app p).app d) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (toUnderlying_fromUnderlying X) p) d) x))
    exact congrArg (((toGammaSpaceMap j ≫ (toGammaSpaceOfGammaSpace Z).hom).app p).app d)
      ((toUnderlying_naturality _ _).trans (congrArg (((toUnderlying Y).app p).app d) hx))
  let L {A B : GammaSpace.{max w v} n} (φ : A ⟶ B) :=
    ofHom ((Functor.curry.map φ).app (SegalGamma.mk 1))
  have hG : ((c.map (levelTrans (globularTrans U) 1)).map (L (globularInclusion Y))).IsExhaustive :=
    Cells.map_comp (levelTrans (globularTrans U) 1) (L (globularInclusion Y)) c ▸ hc
  have hE := Cells.map_comp (levelTrans (globularTrans U) 1) (L (fromGlobular j)) c ▸
    Cells.IsExhaustive.of_isStrictLabelMap (hY.gammaLevel _)
      (isStrictLabelMap_fromGlobular j hY hZ hj) hG
  have hS : ((c.map (levelTrans (globularUlift.{w, v} X) 1)).map
      (L (toUnderlying _ ≫ g))).IsExhaustive :=
    Cells.map_comp (levelTrans (globularUlift.{w, v} X) 1) (L (toUnderlying _ ≫ g)) c ▸
      (congrArg (fun T ↦ (c.map (levelTrans T 1)).IsExhaustive) e).mpr hE
  exact ⟨compTrans (toUliftDiagram _) (ofHom h),
    (Cells.map_comp (levelTrans (globularUlift.{w, v} X) 1) (L (globularInclusion _ ≫ h)) c).symm ▸
      Cells.IsExhaustive.of_π₀_mk_eq hZ hh.symm hS⟩

end Universes

end Canon.GammaSpace
