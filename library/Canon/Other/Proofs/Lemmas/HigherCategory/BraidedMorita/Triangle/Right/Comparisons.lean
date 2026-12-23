import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.Frame

/-!
# The central images among the crossing values

For composites `P` of `C` and `D` and `S` of `D` and `P`, the central images in `S` are values of
the embeddings of `D` through triples, and on the central images of `D` the middle embedding
agrees with the last and with the first by the middle isomorphisms of `P` and of `S`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D S : CentralAlgebra B A} {P : CentralAlgebra A A}

/-- Triples projected to a composite bracketed to the right. -/
abbrev tripleProjRight (γP : CentralAlgebraComposition C D P)
    (γS' : CentralAlgebraComposition D P S) :
    D.carrier × (C.carrier × D.carrier) ⥤ S.carrier :=
  (𝟭 D.carrier).prod γP.proj ⋙ γS'.proj

namespace MopPairing

variable (h : MopPairing C D) (γP : CentralAlgebraComposition C D P)
  (γS' : CentralAlgebraComposition D P S)

/-- The first central image in `S` is a value of the first embedding. -/
noncomputable def leftImageFst (b : B.carrier) :
    S.leftFunctor.obj b ≅ (tripleProjRight γP γS').obj
        (h.tripleFrame.fst.obj (D.leftFunctor.obj b)) :=
  γS'.leftIso.app b ≪≫
    γS'.proj.mapIso (Iso.prod (Iso.refl _) (Functor.Monoidal.εIso γP.proj))

/-- The second central image in `S` is a value of the last embedding. -/
noncomputable def rightImageSnd (a : A.carrier) :
    S.rightFunctor.obj a ≅
      (tripleProjRight γP γS').obj (h.tripleFrame.snd.obj (D.rightFunctor.obj a)) :=
  γS'.rightIso.app a ≪≫ γS'.proj.mapIso (Iso.prod (Iso.refl _) (γP.rightIso.app a))

/-- On the first central image, the last embedding agrees with the middle one. -/
noncomputable def leftImageMid (b : B.carrier) :
    (tripleProjRight γP γS').obj (h.tripleFrame.snd.obj (D.leftFunctor.obj b)) ≅
      (tripleProjRight γP γS').obj (h.tripleFrame.mid.obj (D.leftFunctor.obj b)) :=
  γS'.proj.mapIso (Iso.prod (Iso.refl _) ((γP.middle.app b).symm ≪≫
    γP.proj.mapIso (Iso.prod ((unmopFunctor C.carrier).mapIso (h.leftIso.app b).symm)
      (Iso.refl _))))

/-- On the second central image, the first embedding agrees with the middle one. -/
noncomputable def rightImageMid (a : A.carrier) :
    (tripleProjRight γP γS').obj (h.tripleFrame.fst.obj (D.rightFunctor.obj a)) ≅
      (tripleProjRight γP γS').obj (h.tripleFrame.mid.obj (D.rightFunctor.obj a)) :=
  γS'.proj.mapIso (Iso.prod (Iso.refl _) (Functor.Monoidal.εIso γP.proj).symm) ≪≫
    γS'.middle.app a ≪≫ γS'.proj.mapIso (Iso.prod (Iso.refl _) (γP.leftIso.app a ≪≫
      γP.proj.mapIso (Iso.prod ((unmopFunctor C.carrier).mapIso (h.rightIso.app a).symm)
        (Iso.refl _))))

end MopPairing

end Canon.CentralAlgebra
