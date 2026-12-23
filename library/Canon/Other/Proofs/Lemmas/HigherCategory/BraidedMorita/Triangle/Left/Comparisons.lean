import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.Models

/-!
# The central images among the crossing values of the first triangle

For a pairing of `C` with `D` by an equivalence, the central images in the triple composite are
values of the outer embeddings of `C` through triples, and on the central images of `C` the middle
embedding agrees with an outer one by the middle isomorphisms of the composites.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C T : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D) [h.functor.IsEquivalence]
  {P : CentralAlgebra A A} (γP : CentralAlgebraComposition C D P)
  (γT : CentralAlgebraComposition P C T)

/-- The crossing frame of triples in the composite. -/
noncomputable abbrev leftFrame : CrossingFrame C.carrier T.carrier :=
  (twoSidedFrame C.carrier).map (h.tripleProj γP γT)

/-- An image of `A` in `D` is the inverse pairing of its image in the opposite of `C`. -/
noncomputable def rightInverseImage (a : A.carrier) :
    D.rightFunctor.obj a ≅ h.functor.inv.obj (MonoidalOpposite.mop (C.leftFunctor.obj a)) :=
  h.functor.asEquivalence.unitIso.app (D.rightFunctor.obj a) ≪≫
    h.functor.inv.mapIso (h.rightIso.app a)

/-- An image of `B` in `D` is the inverse pairing of its image in the opposite of `C`. -/
noncomputable def leftInverseImage (b : B.carrier) :
    D.leftFunctor.obj b ≅ h.functor.inv.obj (MonoidalOpposite.mop (C.rightFunctor.obj b)) :=
  h.functor.asEquivalence.unitIso.app (D.leftFunctor.obj b) ≪≫
    h.functor.inv.mapIso (h.leftIso.app b)

/-- The first central image in the composite is a value of the second embedding. -/
noncomputable def tripleLeftImageSnd (a : A.carrier) :
    T.leftFunctor.obj a ≅ (h.leftFrame γP γT).snd.obj (C.leftFunctor.obj a) :=
  γT.leftIso.app a ≪≫ γT.proj.mapIso (Iso.prod (γP.leftIso.app a ≪≫
    γP.proj.mapIso (Iso.prod (Iso.refl _) (Functor.Monoidal.εIso h.functor.inv))) (Iso.refl _))

/-- The second central image in the composite is a value of the first embedding. -/
noncomputable def tripleRightImageFst (b : B.carrier) :
    T.rightFunctor.obj b ≅ (h.leftFrame γP γT).fst.obj (C.rightFunctor.obj b) :=
  γT.rightIso.app b ≪≫ γT.proj.mapIso
    (Iso.prod (Functor.Monoidal.εIso (h.pairsInverse ⋙ γP.proj)) (Iso.refl _))

/-- On the first central image, the first embedding agrees with the middle one. -/
noncomputable def tripleLeftImageMid (a : A.carrier) :
    (h.leftFrame γP γT).fst.obj (C.leftFunctor.obj a) ≅
      (h.leftFrame γP γT).mid.obj (C.leftFunctor.obj a) :=
  γT.proj.mapIso (Iso.prod (Functor.Monoidal.εIso (h.pairsInverse ⋙ γP.proj)).symm (Iso.refl _)) ≪≫
    (γT.middle.app a).symm ≪≫ γT.proj.mapIso (Iso.prod (γP.rightIso.app a ≪≫
      γP.proj.mapIso (Iso.prod (Iso.refl _) (h.rightInverseImage a))) (Iso.refl _))

/-- On the second central image, the second embedding agrees with the middle one. -/
noncomputable def tripleRightImageMid (b : B.carrier) :
    (h.leftFrame γP γT).snd.obj (C.rightFunctor.obj b) ≅
      (h.leftFrame γP γT).mid.obj (C.rightFunctor.obj b) :=
  γT.proj.mapIso (Iso.prod
    (γP.proj.mapIso (Iso.prod (Iso.refl _) (Functor.Monoidal.εIso h.functor.inv).symm) ≪≫
      γP.middle.app b ≪≫
        γP.proj.mapIso (Iso.prod (Iso.refl _) (h.leftInverseImage b))) (Iso.refl _))

end Canon.CentralAlgebra.MopPairing
