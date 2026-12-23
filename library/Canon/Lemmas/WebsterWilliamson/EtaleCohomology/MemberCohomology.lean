import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedSingle
import Canon.Lemmas.ComplementaryLemmas.EtalePush.PostComp
import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.Hypercohomology
import Canon.Lemmas.WebsterWilliamson.EtaleCohomology.GlobalSections
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# The cohomology of a Weil sheaf on a variety

Let `X` be a separated scheme locally of finite type over a finite field, regarded as the quotient
of `X` by the trivial group, and `F` an algebraic closure of the field. Without the action of the
Weil group, the cohomology over `F` of a Weil sheaf on `X` is the étale cohomology of its
restriction to the étale site of the base change of `X` to `F`.

## Main definition

* `WebsterWilliamson.SmallSite.derivedSectionsIso X F R n`: the natural isomorphism in degree `n`.
-/

open CategoryTheory Limits AlgebraicGeometry Scheme DerivedCategory ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] (F : Type) [Field F] [Algebra k F] (R : Type) [CommRing R]

section

variable [Algebra.IsAlgebraic k F]

instance : (WeilModule.forget (schemeStack X) F R).PreservesInjectiveObjects where
  injective_obj hI := WeilModule.injective_forget_obj hI

instance : (toEtaleSite X F R).PreservesInjectiveObjects :=
  have := GrothendieckTopology.IsLocallyFlat.preservesMonomorphisms (etaleSiteAdjunction X F R)
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (etaleSiteAdjunction X F R)

/-- If a ring `R` is torsion-free, then the injective sheaves of `R`-modules are injective as
abelian sheaves. -/
instance (Y : Scheme.{0}) [Module.Flat ℤ R] : (abelianSheaf R Y).PreservesInjectiveObjects := by
  let U := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let L := U.asEquivalence.inverse ⋙ ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ R)
  let adj : L ⊣ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} :=
    U.asEquivalence.symm.toAdjunction.comp
      (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (algebraMap ℤ R))
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ R)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.2 ‹_›)
  have : PreservesFiniteLimits L := comp_preservesFiniteLimits _ _
  have : (Sheaf.composeAndSheafify Y.smallEtaleTopology L).PreservesMonomorphisms :=
    inferInstanceAs (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙
      presheafToSheaf _ _).PreservesMonomorphisms
  have : (sheafCompose Y.smallEtaleTopology
      (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Sheaf.adjunction Y.smallEtaleTopology adj)
  infer_instance

end

/-- The cohomology of a Weil sheaf over the algebraic closure, without the action of the Weil group,
is the étale cohomology of its restriction to the étale site. -/
def derivedSectionsIso [IsAlgClosure k F] [Module.Flat ℤ R] (n : ℕ) : Plus.singleFunctor _ 0 ⋙
    WeilModule.derivedSections (schemeStack X) F R n ⋙ repGroup R _ ≅ weilRestriction X F R ⋙
      (baseChange X F).etaleCohomology n ⋙ AddCommGrpCat.uliftFunctor.{1, 0} :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  Functor.isoWhiskerRight (rightDerivedPlusHomologyIso (WeilModule.sections (schemeStack X) F R) n)
      (repGroup R _) ≪≫
    rightDerivedPostcompIso _ _ n ≪≫ rightDerivedMapIso (sectionsIso X F R) n ≪≫
    (rightDerivedCompIso (weilRestriction X F R)
      (wholeSections _ ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) n).symm ≪≫
    Functor.isoWhiskerLeft _ (rightDerivedPostcompIso (wholeSections _) _ n).symm

end WebsterWilliamson.SmallSite
