import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Basic

/-!
# Interchanging two commuting actions

Two actions on one category commute when their functors commute up to isomorphisms through which
the dots, crossings, units and counits of each action pass.

## Main definitions

* `Canon.TwoKacMoody.Action.Interchange`: the isomorphisms and their laws.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u}

/-- Isomorphisms that let the strands of two actions pass each other. -/
structure Interchange (A B : Action k D I) where
  /-- The interchange of a functor of the first action with one of the second. -/
  iso : ∀ s t, B.G t ⋙ A.G s ≅ A.G s ⋙ B.G t
  dot_left : ∀ i t M, (A.dot i).app ((B.G t).obj M) ≫ (iso (pos i) t).hom.app M =
    (iso (pos i) t).hom.app M ≫ (B.G t).map ((A.dot i).app M)
  dot_right : ∀ s j M, (A.G s).map ((B.dot j).app M) ≫ (iso s (pos j)).hom.app M =
    (iso s (pos j)).hom.app M ≫ (B.dot j).app ((A.G s).obj M)
  cross_left : ∀ i j t M, A.crossApp i j ((B.G t).obj M) ≫
      (A.G (pos j)).map ((iso (pos i) t).hom.app M) ≫
        (iso (pos j) t).hom.app ((A.G (pos i)).obj M) =
    (A.G (pos i)).map ((iso (pos j) t).hom.app M) ≫
      (iso (pos i) t).hom.app ((A.G (pos j)).obj M) ≫ (B.G t).map (A.crossApp i j M)
  cross_right : ∀ s i j M, (A.G s).map (B.crossApp i j M) ≫
      (iso s (pos j)).hom.app ((B.G (pos i)).obj M) ≫
        (B.G (pos j)).map ((iso s (pos i)).hom.app M) =
    (iso s (pos i)).hom.app ((B.G (pos j)).obj M) ≫
      (B.G (pos i)).map ((iso s (pos j)).hom.app M) ≫ B.crossApp i j ((A.G s).obj M)
  unit_left : ∀ i t M, A.unitApp i ((B.G t).obj M) ≫
      (A.G (neg i)).map ((iso (pos i) t).hom.app M) ≫
        (iso (neg i) t).hom.app ((A.G (pos i)).obj M) =
    (B.G t).map (A.unitApp i M)
  counit_left : ∀ i t M, (A.G (pos i)).map ((iso (neg i) t).hom.app M) ≫
      (iso (pos i) t).hom.app ((A.G (neg i)).obj M) ≫ (B.G t).map (A.counitApp i M) =
    A.counitApp i ((B.G t).obj M)
  unit_right : ∀ s i M, (A.G s).map (B.unitApp i M) ≫
      (iso s (neg i)).hom.app ((B.G (pos i)).obj M) ≫
        (B.G (neg i)).map ((iso s (pos i)).hom.app M) =
    B.unitApp i ((A.G s).obj M)
  counit_right : ∀ s i M, (iso s (pos i)).hom.app ((B.G (neg i)).obj M) ≫
      (B.G (pos i)).map ((iso s (neg i)).hom.app M) ≫ B.counitApp i ((A.G s).obj M) =
    (A.G s).map (B.counitApp i M)

end Canon.TwoKacMoody.Action

end
