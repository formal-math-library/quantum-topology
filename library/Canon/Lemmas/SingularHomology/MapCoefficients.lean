/-
Change of the category of coefficients of singular homology along an exact functor.
-/
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Singular homology and functors of coefficients

An additive functor that preserves coproducts and homology commutes with singular homology.

## Main definitions

* `AlgebraicTopology.sigmaConstMapIso F R`: `F (∐_X R) ≅ ∐_X F R`, natural in the set `X`.
* `AlgebraicTopology.singularChainComplexMapIso F R`: the functor applied to singular chains
  with coefficients in `R` gives those with coefficients in `F R`.
* `AlgebraicTopology.singularHomologyMapIso F n R`: the same for `n`-th singular homology.
-/

universe w v v' u u'

open CategoryTheory Limits

noncomputable section

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable [HasCoproducts.{w} C] [HasCoproducts.{w} D]
variable (F : C ⥤ D) [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]

/-- A functor that preserves coproducts commutes with the constant coproducts, naturally in
the index set. -/
def sigmaConstMapIso (R : C) :
    sigmaConst.{w}.obj R ⋙ F ≅ sigmaConst.{w}.obj (F.obj R) :=
  NatIso.ofComponents (fun X => PreservesCoproduct.iso F fun _ : X => R)
    (fun {X Y} f => by
      rw [← cancel_epi (PreservesCoproduct.iso F fun _ : X => R).inv, Iso.inv_hom_id_assoc,
        PreservesCoproduct.inv_hom]
      refine Sigma.hom_ext _ _ fun x => ?_
      show Sigma.ι (fun _ : X => F.obj R) x ≫ sigmaComparison F _ ≫
        F.map (Sigma.map' (g := fun _ : Y => R) f fun _ => 𝟙 R) ≫ _ =
          Sigma.ι (fun _ : X => F.obj R) x ≫ Sigma.map' (g := fun _ : Y => F.obj R) f fun _ => 𝟙 (F.obj R)
      rw [ι_comp_sigmaComparison_assoc, ← F.map_comp_assoc, Sigma.ι_comp_map', Sigma.ι_comp_map',
        Category.id_comp, Category.id_comp,
        ← cancel_mono (PreservesCoproduct.iso F fun _ : Y => R).inv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison])

variable [Preadditive C] [Preadditive D] [F.Additive]

/-- An additive functor that preserves coproducts carries singular chains with coefficients in
`R` to singular chains with coefficients in `F R`. -/
def singularChainComplexMapIso (R : C) :
    (singularChainComplexFunctor C).obj R ⋙ F.mapHomologicalComplex _ ≅
      (singularChainComplexFunctor D).obj (F.obj R) :=
  Functor.isoWhiskerLeft (TopCat.toSSet.{w} ⋙
      (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R))
    (eqToIso (map_alternatingFaceMapComplex F)) ≪≫
  Functor.isoWhiskerLeft TopCat.toSSet.{w}
    (Functor.isoWhiskerRight ((SimplicialObject.whiskering _ _).mapIso (sigmaConstMapIso F R))
      (alternatingFaceMapComplex D))

variable [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology]

/-- An additive functor that preserves coproducts and homology carries singular homology with
coefficients in `R` to that with coefficients in `F R`. -/
def singularHomologyMapIso (n : ℕ) (R : C) :
    (singularHomologyFunctor C n).obj R ⋙ F ≅ (singularHomologyFunctor D n).obj (F.obj R) :=
  NatIso.ofComponents
    (G := ((singularChainComplexFunctor C).obj R ⋙ F.mapHomologicalComplex _) ⋙
      HomologicalComplex.homologyFunctor _ _ n)
    (fun X => ((((singularChainComplexFunctor C).obj R).obj X).sc n).mapHomologyIso F |>.symm)
    (fun f => (ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map
        (((singularChainComplexFunctor C).obj R).map f)) F)) ≪≫
  Functor.isoWhiskerRight (singularChainComplexMapIso F R) (HomologicalComplex.homologyFunctor _ _ n)

end AlgebraicTopology

end
