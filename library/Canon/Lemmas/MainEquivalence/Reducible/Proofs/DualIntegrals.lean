import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorDuals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductsOfIntegrals

/-!
# Duality for integrals

Let `K` be the integral, over the tuples of points of a proper curve, of the product of a sheaf `W`
that has a dual with a sheaf `P` on the tuples.  Then the maps `K ⊗ A ⟶ Z` are the maps from the
exterior product of `A` with `P` to the product of the dual of `W` with `Z`.  This is natural for
the maps of integrals, and a further factor of `W` acts first.

## Main definitions and results

* `SatakeTheory.MainEquivalence.integralDual`: the duality.
* `SatakeTheory.MainEquivalence.integralDual_map`: it is natural.
* `SatakeTheory.MainEquivalence.evaluate_integralDual_symm`: a further factor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Function MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {T : Prestack k} {m n : ℕ}

/-- The maps to the pullbacks of integrals are universal after tensoring. -/
theorem isTensorUniversal_unit (A : sheafColours (prod T (pointTuples X n))) :
    IsTensorUniversal (colourPullback (prod.fst T (pointTuples X n))) (A := A)
      (X := (integrate X T _).obj A) ((integrateAdjunction X T _).unit.app A) :=
  isTensorUniversal_of_isUniversalArrowTo
    (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _) fun N =>
      ((integrateAdjunction X T _).homEquiv A N).bijective

/-- The integral of the product of a sheaf with a crystal. -/
abbrev integralWith (W : sheafColours (prod T (pointTuples X n)))
    (P : sheafColours (pointTuples X n)) : sheafColours T :=
  (integrate X T _).obj (W ⊗ (colourPullback (prod.snd T (pointTuples X n))).obj P)

variable {W W' : sheafColours (prod T (pointTuples X n))} [ExactPairing W' W]
  {P : sheafColours (pointTuples X n)}

/-- **Duality for integrals.** -/
def integralDual (A Z : sheafColours T) : (integralWith W P ⊗ A ⟶ Z) ≃
    ExteriorHom (𝟙 T) A P (W' ⊗ (colourPullback (prod.fst T (pointTuples X n))).obj Z) :=
  dualHom (isTensorUniversal_unit (W ⊗ (colourPullback (prod.snd T (pointTuples X n))).obj P)) A Z

theorem integralDual_comp {A Z Z' : sheafColours T} (g : integralWith W P ⊗ A ⟶ Z) (f : Z ⟶ Z') :
    integralDual (W' := W') A Z' (g ≫ f) = integralDual A Z g ≫
      (colourPullback (prod.map (𝟙 T) (𝟙 (pointTuples X n)))).map
        (W' ◁ (colourPullback (prod.fst T (pointTuples X n))).map f) :=
  dualHom_comp (isTensorUniversal_unit
    (W ⊗ (colourPullback (prod.snd T (pointTuples X n))).obj P)) g f

theorem integralDual_whiskerLeft {A A' Z : sheafColours T} (f : A' ⟶ A)
    (g : integralWith W P ⊗ A ⟶ Z) : integralDual (W' := W') A' Z (_ ◁ f ≫ g) =
      (colourPullback (prod.fst T (pointTuples X n))).map f ▷ _ ≫ integralDual A Z g :=
  dualHom_whiskerLeft (isTensorUniversal_unit
    (W ⊗ (colourPullback (prod.snd T (pointTuples X n))).obj P)) f g

/-- **Duality is natural** for maps of integrals. -/
theorem integralDual_map {f : pointTuples X m ⟶ pointTuples X n}
    {W₁ W₁' : sheafColours (prod T (pointTuples X m))} [ExactPairing W₁' W₁]
    {P₁ : sheafColours (pointTuples X m)}
    {φ : W₁ ⟶ (colourPullback (prod.map (𝟙 T) f)).obj W}
    {φ' : (colourPullback (prod.map (𝟙 T) f)).obj W' ⟶ W₁'}
    (hφ : φ ▷ (colourPullback (prod.map (𝟙 T) f)).obj W' ≫
      mapPairing (colourPullback (prod.map (𝟙 T) f)) (ε_ W' W) = W₁ ◁ φ' ≫ ε_ W₁' W₁)
    (p : P₁ ⟶ (colourPullback f).obj P) {A Z : sheafColours T} (g : integralWith W P ⊗ A ⟶ Z) :
    integralDual A Z (integralMap f (arrowMul (colourPullback (prod.map (𝟙 T) f)) φ
        (pullCrystals T p)) ▷ A ≫ g) =
      ExteriorHom.along (M := W₁' ⊗ (colourPullback (prod.fst T (pointTuples X m))).obj Z)
        (M' := W' ⊗ (colourPullback (prod.fst T (pointTuples X n))).obj Z) f p
          ((pullProducts φ').app Z) (integralDual A Z g) :=
  dualHom_map (isTensorUniversal_unit (W ⊗ (colourPullback (prod.snd T (pointTuples X n))).obj P))
    (isTensorUniversal_unit (W₁ ⊗ (colourPullback (prod.snd T (pointTuples X m))).obj P₁)) hφ p
      (unit_comp_integralMap (arrowMul (colourPullback (prod.map (𝟙 T) f)) φ (pullCrystals T p))) g

/-- **Duality in two factors.** -/
theorem evaluate_integralDual_symm {V V' : sheafColours (prod T (pointTuples X n))}
    [ExactPairing V' V] {L L' : sheafColours T} [ExactPairing L' L]
    {i : (colourPullback (prod.fst T (pointTuples X n))).obj L ⊗ W ⟶ V}
    {j : V' ⟶ W' ⊗ (colourPullback (prod.fst T (pointTuples X n))).obj L'}
    (h : i ▷ V' ≫ ε_ V' V = (α_ _ _ _).hom ≫
      (colourPullback (prod.fst T (pointTuples X n))).obj L ◁ evaluate j ≫
        mapPairing (colourPullback (prod.fst T (pointTuples X n))) (ε_ L' L)) {A Z : sheafColours T}
    (r : ExteriorHom (𝟙 T) A P (V' ⊗ (colourPullback (prod.fst T (pointTuples X n))).obj Z)) :
    evaluate ((integralDual (W := W) (W' := W') (P := P) A (L' ⊗ Z)).symm (ExteriorHom.along
      (M := W' ⊗ (colourPullback (prod.fst T (pointTuples X n))).obj (L' ⊗ Z)) (𝟙 _)
        (eqToHom (colourPullback_obj_of_id rfl P).symm)
          (eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _) ≫ (splitTensor j).app Z) r)) =
      (α_ _ _ _).inv ≫ multiplyIntegral ((α_ _ _ _).inv ≫ i ▷ _) ▷ A ≫
        (integralDual (W := V) A Z).symm r :=
  evaluate_dualHom_symm
    (isTensorUniversal_unit (W ⊗ (colourPullback (prod.snd T (pointTuples X n))).obj P))
    (isTensorUniversal_unit (V ⊗ (colourPullback (prod.snd T (pointTuples X n))).obj P)) h
    ((arrowMul_unit_comp_multiplyIntegral ((α_ _ _ _).inv ≫
      i ▷ (colourPullback (prod.snd T (pointTuples X n))).obj P)).trans (Category.assoc _ _ _)) r

end SatakeTheory.MainEquivalence

end
