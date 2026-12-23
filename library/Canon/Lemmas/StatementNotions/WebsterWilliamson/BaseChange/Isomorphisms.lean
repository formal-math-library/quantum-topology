import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence

/-!
# Isomorphisms of functors on extensions of scalars

## Main definition

* `WebsterWilliamson.ScalarExtension.natIsoOfIsEquivalence`: isomorphisms of linear functors, from
  the source of a functor that becomes an equivalence after extension of scalars.
-/

open CategoryTheory Functor Idempotents

noncomputable section

namespace WebsterWilliamson.ScalarExtension

/-- Let a functor `T` become an equivalence after extension of scalars. An isomorphism of linear
functors only has to be natural for the maps in the source of `T`. -/
def natIsoOfIsEquivalence {R A C D B : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C]
    [Preadditive C] [Linear R C] [Category* D] [Preadditive D] [Linear R D] [Category* B]
    [Preadditive B] [Linear A B] (T : C ⥤ D) [T.Additive] [T.Linear R]
    [(mapKaroubi R A T).IsEquivalence] {G H : Karoubi (ScalarExtension R A D) ⥤ B} [G.Additive]
    [G.Linear A] [H.Additive] [H.Linear A]
    (e : (T ⋙ of R A D ⋙ toKaroubi _) ⋙ G ≅ (T ⋙ of R A D ⋙ toKaroubi _) ⋙ H) : G ≅ H :=
  ((whiskeringLeft _ _ B).obj (mapKaroubi R A T)).preimageIso <|
    karoubiNatIso (F := mapKaroubi R A T ⋙ G) (G := mapKaroubi R A T ⋙ H) <|
      (associator _ _ _).symm ≪≫ isoWhiskerRight (ofKaroubiIso A T) G ≪≫ e ≪≫
        isoWhiskerRight (ofKaroubiIso A T).symm H ≪≫ associator _ _ _

end WebsterWilliamson.ScalarExtension
