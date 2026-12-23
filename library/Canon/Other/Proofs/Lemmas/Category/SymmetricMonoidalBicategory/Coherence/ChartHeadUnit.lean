import Canon.Other.Proofs.Lemmas.Category.Bicategory.OverSquares
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SwapUnitOver

/-!
# The exchange with the unit past a further factor

The square by which an exchange with the unit passes a further factor lies over the product of the
other three factors, by the pentagonators with a unit in the first and in the second place.

## Main results

* `isOver_chartTripleHead_unit`: that square lies over the product without the unit.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatOver

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An inverse over the target, tensored on the right. -/
theorem tensorRight_inv {a b t : M} {f : a ⟶ b} {g : b ⟶ a} (i : WeakInverse f g) {Q : b ⟶ t}
    {P : a ⟶ t} (r : f ≫ Q ≅ P) (k : M) :
    BicatOver.tensorRight (BicatOver.inv i r) k =
      BicatOver.inv (i.tensorRight k) (BicatOver.tensorRight r k) := by
  apply eq_inv_of_isOver_counit
  have h := (isOver_compTensorRight k (BicatOver.inv i r) r).trans
    (((isOver_counit i r).tensorRight k).trans (isOver_tensorId Q (𝟙 k)))
  convert h using 1
  all_goals simp

/-- The bracketing of a unit and three factors over the product of the three, by the left unit
cell. -/
abbrev chartUnitFirstOver (y z x : M) :
    chartTriple unit y z x ≫ (leftUnitor (tensorObj y (tensorObj z x))).hom ≅
      tensorHom (leftUnitor (tensorObj y z)).hom (𝟙 x) ≫ (associator y z x).hom :=
  comp (postComp (leftUnitOver (tensorObj y z) x) (associator y z x).hom)
    (leftUnitorNat (associator y z x).hom)

/-- The bracketing with a unit in the second of four places over the product without it. -/
abbrev chartUnitSecondOver (y z x : M) :
    chartTriple y unit z x ≫ tensorHom (𝟙 y) (leftUnitor (tensorObj z x)).hom ≅
      tensorHom (tensorHom (𝟙 y) (leftUnitor z).hom) (𝟙 x) ≫ (associator y z x).hom :=
  comp (associatorNatSecond y (leftUnitor z).hom x).symm
    (BicatOver.tensorLeft y (leftUnitOver z x))

/-- The square by which an exchange with the unit passes a further factor lies over the product of
the other three factors. -/
theorem isOver_chartTripleHead_unit (y z x : M) :
    IsOver (chartTripleHead y unit z x).hom
      (comp (postComp (BicatOver.tensorRight (swapUnitOver y z) x) (associator y z x).hom)
        (chartUnitFirstOver y z x))
      (comp (chartUnitSecondOver y z x) (swapUnitOver y (tensorObj z x))) := by
  let ia := WeakInverse.ofEquivalence (associator y unit z)
  let ja := WeakInverse.ofEquivalence (associator y unit (tensorObj z x))
  have hj := isZigzag_equivalence (associator y unit (tensorObj z x))
  simp only [IsZigzag, Iso.symm_hom] at hj
  have h₁ := isOver_invert (pentagonator y unit z x) (ia.tensorRight x) ja hj
    (isOver_pentagonator_middleUnit y z x)
  have h₂ := isOver_comp (isOver_associatorNatFirst (braidingOver y) z x)
    (isOver_pentagonator_leftUnit y z x)
  have h₃ := isOver_comp h₁ h₂
  have hc := (isOver_comp₃TensorRight x
    (BicatOver.inv ia (middleUnitOver y z)) (BicatOver.tensorRight (braidingOver y) z)
    (leftUnitOver y z)).postComp (associator y z x).hom
  rw [postComp_comp, postComp_comp, tensorRight_inv, postComp_inv] at hc
  convert ((BicatOver.IsOver.inv_cells
    (η := comp₃TensorRight (associator y unit z).inv (tensorHom (braiding y unit) (𝟙 z))
      (associator unit y z).hom x) hc).whiskerRight (chartUnitFirstOver y z x)).trans h₃ using 1
  rw [chartTripleHead]
  generalize BicatSquare.invert (pentagonator y unit z x) (ia.tensorRight x) ja = I
  generalize BicatSquare.comp I (BicatSquare.comp (associatorNatFirst (braiding y unit) z x)
    (pentagonator unit y z x)) = S
  generalize comp₃TensorRight (associator y unit z).inv (tensorHom (braiding y unit) (𝟙 z))
    (associator unit y z).hom x = c
  simp [BicatSquare.changeSides]

end Canon.SymmetricMonoidalBicategoryData
