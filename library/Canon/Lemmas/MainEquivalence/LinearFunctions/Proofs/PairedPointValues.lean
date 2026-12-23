import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedImages
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PointValues

/-!
# The values at a point of pairs of local systems

Two maps `p` and `p'` from `B` to `Z` give two families of local systems over the local systems with
values in `B`.  For two sheaves on `Z`, the values at a point `x` of the curve go to the integral of
the product of the two families over the curve.  This is the fibre at `x` of the product of the
inverse images of the two sheaves on `B`, in its integral.

## Main result

* `MainEquivalence.splitImage_comp_insertValues`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.MainEquivalence SatakeTheory.Tori

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {B Z : Prestack k}

/-- **The values at `x` of two families**, in the integral of their product. -/
theorem splitImage_comp_insertValues {p p' : B ⟶ Z} {A A' : sheafColours Z}
    {C : sheafColours (localSystems X B)}
    (η : (colourPullback (familyValue (localSystemsMap X p))).obj A ⊗
      (colourPullback (familyValue (localSystemsMap X p'))).obj A' ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C) :
    splitImage (localSystemsMap_comp_evaluationAt x p).symm
      (localSystemsMap_comp_evaluationAt x p').symm A A' ≫ insertValues x η =
      insertSheaf x (splitImage (prodMap_localSystemsMap_universal X p).symm
        (prodMap_localSystemsMap_universal X p').symm A A' ≫ η) := by
  have h := map_splitImage_comp (constantPoint_universalMap x B)
    (prodMap_localSystemsMap_universal X p).symm (prodMap_localSystemsMap_universal X p').symm
    (constantPoint_familyValue x (localSystemsMap X p))
    (constantPoint_familyValue x (localSystemsMap X p'))
    (localSystemsMap_comp_evaluationAt x p).symm (localSystemsMap_comp_evaluationAt x p').symm A A'
  have h' : splitImage (constantPoint_familyValue x (localSystemsMap X p))
      (constantPoint_familyValue x (localSystemsMap X p')) A A' ≫ insertValues x η =
        insertPoint x η := by
    simp [splitImage, insertValues]
  refine ((eqToHom_comp_iff _ _ _).1 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ insertValues x η) h.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) h'))))).trans ?_
  rw [insertSheaf, insertPoint, insertPoint, Functor.map_comp, Category.assoc]

end MainEquivalence

end
