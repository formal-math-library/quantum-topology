import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedModules
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.RefinedNotions.ConstantModules.DegreeComplexes

/-!
# Semifree complexes and K-flat complexes

Semifree complexes of modules over a commutative algebra are K-flat, and every K-flat complex has
a functorial semifree resolution.  So localising either at the quasi-isomorphisms gives the same.

## Main definitions and results

* `RefinedNotions.ConstantModules.semifreeToKFlat A`: the inclusion;
* `RefinedNotions.ConstantModules.isLocalizationAt_semifreeToKFlat`: a localisation of the K-flat
  complexes at the quasi-isomorphisms localises the semifree ones.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.DGModule
  ComplementaryLemmas.TensorComplexes CobordismGeneral.Localisation

noncomputable section

namespace RefinedNotions.ConstantModules

section Naturality

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- A dg module is naturally that of its complex. -/
theorem comp_ofComplexIso_inv {M N : DGModule (CommDGAlgCat.ofAlgebra k A).obj} (f : M ⟶ N) :
    f ≫ (ofComplexIso N).inv = (ofComplexIso M).inv ≫ ofComplexMap k (degreeCochainMap f) := by
  refine degreeCochainMap_injective ?_
  show degreeCochainMap (f ≫ toOfComplex (𝟙 _)) =
    degreeCochainMap (toOfComplex (𝟙 _) ≫ ofComplexMap k (degreeCochainMap f))
  rw [degreeCochainMap_comp, degreeCochainMap_comp, degreeCochainMap_toOfComplex,
    degreeCochainMap_toOfComplex, degreeCochainMap_ofComplexMap, Category.id_comp, Category.id_comp,
    Iso.hom_inv_id_assoc]

/-- Maps of dg modules to those of complexes, as maps of complexes. -/
theorem comp_cochainOfComplexIso_inv {M N : DGModule (CommDGAlgCat.ofAlgebra k A).obj}
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} {p : M ⟶ ofComplex k K} {q : N ⟶ ofComplex k L}
    {g : M ⟶ N} {f : K ⟶ L} (h : g ≫ q = p ≫ ofComplexMap k f) :
    degreeCochainMap g ≫ degreeCochainMap q ≫ (cochainOfComplexIso L).inv =
      (degreeCochainMap p ≫ (cochainOfComplexIso K).inv) ≫ f := by
  rw [← Category.assoc, ← degreeCochainMap_comp, h, degreeCochainMap_comp,
    degreeCochainMap_ofComplexMap]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Naturality

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Semifree complexes are K-flat. -/
def semifreeToKFlat : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj ⥤
    (kFlat A).FullSubcategory where
  obj M := ⟨degreeCochain M.toDGModule, by
    have := SemifreeModule.isKProjective_degreeCochain M
    exact CochainComplex.isKFlat_of_isKProjective _⟩
  map f := ObjectProperty.homMk (degreeCochainMap f.hom)
  map_id _ := ObjectProperty.hom_ext _ degreeCochainMap_id
  map_comp f g := ObjectProperty.hom_ext _ (degreeCochainMap_comp f.hom g.hom)

/-- The dg modules of complexes. -/
def ofComplexFunctor :
    CochainComplex (ModuleCat.{u} A) ℤ ⥤ DGModule (CommDGAlgCat.ofAlgebra k A).obj where
  obj := ofComplex k
  map := ofComplexMap k
  map_id K := degreeCochainMap_injective (by
    rw [degreeCochainMap_ofComplexMap, Category.id_comp, Iso.inv_hom_id, degreeCochainMap_id])
  map_comp := ofComplexMap_comp

/-- The semifree resolution of K-flat complexes. -/
def kFlatToSemifree : (kFlat A).FullSubcategory ⥤
    SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj :=
  ((kFlat A).ι ⋙ ofComplexFunctor A) ⋙ resolutionFunctor _

/-- A semifree module maps naturally to the dg module of its complex. -/
def toComplexModule : inducedFunctor SemifreeModule.toDGModule ⟶
    semifreeToKFlat A ⋙ (kFlat A).ι ⋙ ofComplexFunctor A where
  app M := (ofComplexIso M.toDGModule).inv
  naturality _ _ f := comp_ofComplexIso_inv f.hom

/-- The resolution of a K-flat complex maps naturally to it. -/
def kFlatCounit : kFlatToSemifree A ⋙ semifreeToKFlat A ⟶ 𝟭 _ where
  app K := ObjectProperty.homMk
    (degreeCochainMap ((resolutionCounit _).app (ofComplex k K.obj)) ≫
      (cochainOfComplexIso K.obj).inv)
  naturality _ _ f := ObjectProperty.hom_ext _ (comp_cochainOfComplexIso_inv
    ((resolutionCounit _).naturality ((ofComplexFunctor A).map f.hom)))

/-- The map of resolutions of a semifree module and of its complex is a quasi-isomorphism. -/
theorem quasiIsomorphisms_toComplexModule
    (M : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj) :
    SemifreeModuleCat.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k A).obj
      ((resolutionFunctor (CommDGAlgCat.ofAlgebra k A).obj).map ((toComplexModule A).app M)) := by
  refine quasiIsomorphisms_resolutionFunctor_map ?_
  rw [← quasiIso_degreeCochainMap_iff]
  show QuasiIso (degreeCochainMap (toOfComplex (𝟙 _)))
  rw [degreeCochainMap_toOfComplex, Category.id_comp]
  infer_instance

/-- The resolution of a K-flat complex is one. -/
theorem quasiIso_kFlatCounit (K : (kFlat A).FullSubcategory) :
    kFlatQuasiIso A ((kFlatCounit A).app K) := by
  have := (quasiIso_degreeCochainMap_iff _).2
    (quasiIsomorphisms_resolutionCounit_app (ofComplex k K.obj))
  exact (inferInstance : QuasiIso (degreeCochainMap ((resolutionCounit _).app
    (ofComplex k K.obj)) ≫ (cochainOfComplexIso K.obj).inv))

/-- **A localisation of the K-flat complexes localises the semifree ones.** -/
theorem isLocalizationAt_semifreeToKFlat {B : SSet.{u + 1}} [Quasicategory B]
    {l : nerve (kFlat A).FullSubcategory ⟶ B}
    (hl : IsLocalizationAt (nerveEdges (kFlatQuasiIso A)) l) :
    IsLocalizationAt (nerveEdges
      (SemifreeModuleCat.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k A).obj))
        (nerveMap (semifreeToKFlat A) ≫ l) := by
  refine isLocalizationAt_nerveMap_comp_of_natEquiv hl (semifreeToKFlat A) (kFlatToSemifree A)
    (fun M N f hf => (quasiIso_degreeCochainMap_iff f.hom).2 hf)
    (fun K L f hf => have : QuasiIso f.hom := hf
      quasiIsomorphisms_resolutionFunctor_map (quasiIsomorphisms_ofComplexMap f.hom))
    (fun L _ i hi => ?_) ?_
  · have h₁ := natEquiv_nerveMap_comp_of_app (loc := i) hi
      (resolvedCounit (CommDGAlgCat.ofAlgebra k A)) quasiIsomorphisms_resolvedCounit_app
    have h₂ := natEquiv_nerveMap_comp_of_app (loc := i) hi (Functor.whiskerRight (toComplexModule A)
      (resolutionFunctor (CommDGAlgCat.ofAlgebra k A).obj)) (quasiIsomorphisms_toComplexModule A)
    exact natEquiv_trans (natEquiv_symm h₁) h₂
  · have h := natEquiv_nerveMap_comp_of_app (loc := l) hl.1 (kFlatCounit A) (quasiIso_kFlatCounit A)
    exact natEquiv_symm h

end RefinedNotions.ConstantModules
