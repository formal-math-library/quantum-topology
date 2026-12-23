import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.QuotientFunctor

/-!
# The restrictions of sheaves to common zeros

Semi-invariant functions on a quotient stack have common zeros. The restrictions of a sheaf to the
zeros of some of the functions form a cube.

## Main definitions

* `WebsterWilliamson.QuotientStack.zeroParts F R t`: the restrictions.
* `WebsterWilliamson.QuotientStack.zeroPartsIso`: their inverse images for a smooth map.
-/

open CategoryTheory Limits Opposite StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] {ι : Type} (t : ι → SemiInvariant S)

/-- The restrictions of sheaves to the zeros of some semi-invariant functions. -/
def zeroParts : Finset ι ⥤ Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (etaleTopology S F) (ModuleCat.{0} R) where
  obj I := closedPart (noCommonZero_of_hom (t := t) (I := I))
  map f := closedPartMap (noCommonZero_mono (leOfHom f))
  map_id _ := closedPartMap_id _
  map_comp _ _ := (closedPartMap_comp _ _).symm

variable {F R t} in
theorem toClosedPart_zeroParts_map {I I' : Finset ι} (f : I ⟶ I')
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) :
    toClosedPart (noCommonZero_of_hom (t := t) (I := I)) X ≫ ((zeroParts F R t).map f).app X =
      toClosedPart noCommonZero_of_hom X :=
  (toClosedPart_closedPartHom (noCommonZero_mono (leOfHom f)) (𝟙 X)).trans (Category.id_comp _)

section Exact

variable (I : Finset ι)

instance : ((zeroParts F R t).obj I).Additive :=
  inferInstanceAs (closedPart (noCommonZero_of_hom (t := t) (I := I))).Additive

attribute [local instance] hasSheafCompose_forget in
theorem exact_zeroParts : PreservesFiniteLimits ((zeroParts F R t).obj I) ∧
    PreservesFiniteColimits ((zeroParts F R t).obj I) :=
  have : (etaleTopology S F).WEqualsLocallyBijective (ModuleCat.{0} R) :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  exact_closedPart

instance : PreservesFiniteLimits ((zeroParts F R t).obj I) := (exact_zeroParts F R t I).1

instance : PreservesFiniteColimits ((zeroParts F R t).obj I) := (exact_zeroParts F R t I).2

end Exact

section InverseImage

variable {F R t} {φ : Map S T} (hφ : φ.IsSmooth) {t' : ι → SemiInvariant T}
  (h : ∀ i (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    (t' i).value (φ.onPoints x) = (t i).value x) (X : Sheaf (etaleTopology T F) (ModuleCat.{0} R))

include h in
/-- The inverse image of the restriction of a sheaf to the zeros of some functions. -/
theorem isOpenQuotient_inverseImage_toClosedPart (I : Finset ι) :
    IsOpenQuotient (noCommonZero_of_hom (t := t) (I := I))
      ((inverseImage hφ R).map (toClosedPart (noCommonZero_of_hom (t := t') (I := I)) X)) :=
  ((isOpenQuotient_toClosedPart _ X).inverseImage hφ).congr fun q ↦ noCommonZero_chartMap_iff hφ h q

/-- The inverse images of the restrictions of a sheaf to the zeros of some functions. -/
def zeroPartsIso : (zeroParts F R t).flip.obj ((inverseImage hφ R).obj X) ≅
    (zeroParts F R t').flip.obj X ⋙ inverseImage hφ R :=
  NatIso.ofComponents (fun I ↦ (isOpenQuotient_inverseImage_toClosedPart hφ h X I).closedPartIso)
    fun f ↦ (isOpenQuotient_inverseImage_toClosedPart hφ h X _).closedPartHom_comp_closedPartIso_hom
      _ (noCommonZero_mono (leOfHom f)) (((inverseImage hφ R).map_comp _ _).symm.trans
        ((congrArg (inverseImage hφ R).map (toClosedPart_zeroParts_map f X)).trans
          (Category.id_comp _).symm))

end InverseImage

end WebsterWilliamson.QuotientStack
