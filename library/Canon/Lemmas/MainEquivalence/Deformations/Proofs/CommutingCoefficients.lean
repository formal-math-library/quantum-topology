import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.MainEquivalence.Deformations.CommutingOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ContinuedDerivations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PullbackSquares
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers

/-!
# Coefficients that commute on integrals of products

Let `σ : S ⟶ Maps(X_dR, W)` be a map and `κ`, `κ'` two maps from the inverse image of the sheaf `T`
to sheaves on `S`.  If the operators with coefficients in `T` on the values at one point become
commuting operators by `κ` and `κ'`, then the same holds for the operators on all products of
crystals and values, on the integrals of products, and for each operator that continues these.

## Main definitions and results

* `SatakeTheory.MainEquivalence.productCoefficients`: maps of coefficients on products with `S`.
* `SatakeTheory.MainEquivalence.ColourProduct.coefficientsCommute`: products.
* `SatakeTheory.MainEquivalence.IsOperatorOn.coefficientsCommute`: integrals of products.
* `SatakeTheory.MainEquivalence.ContinuesDerivation.coefficientsCommute`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry DerivedGeometry.Prestack SatakeTheory.Tori InfinityCat LanglandsSpectral.RankOne
open SSet (hoObj)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section Products

variable {S Z Y Y' : Prestack k} (σ : S ⟶ Z) {T : ColoursQCoh hm Z} {L L' : ColoursQCoh hm S}
  (κ : (pullbackColourMap hm σ).obj T ⟶ L)

/-- A map of coefficients, on the product with a prestack. -/
def productCoefficients (Y : Prestack k) :
    (pullbackColourMap hm (prod.map σ (𝟙 Y))).obj ((pullbackColourMap hm (prod.fst Z Y)).obj T) ⟶
      (pullbackColourMap hm (prod.fst S Y)).obj L :=
  (pullbackSquare hm (prod.map_fst σ (𝟙 Y)).symm).hom.app T ≫
    (pullbackColourMap hm (prod.fst S Y)).map κ

variable {σ κ} {κ' : (pullbackColourMap hm σ).obj T ⟶ L'}

/-- Coefficients that commute over `Y` commute over `Y'`. -/
theorem CoefficientsCommute.restrict {g : Y' ⟶ Y} {a : prod Z Y' ⟶ prod Z Y}
    (w : prod.map (𝟙 S) g ≫ prod.map σ (𝟙 Y) = prod.map σ (𝟙 Y') ≫ a)
    (e : (pullbackColourMap hm a).obj ((pullbackColourMap hm (prod.fst Z Y)).obj T) =
      (pullbackColourMap hm (prod.fst Z Y')).obj T) {M : ColoursQCoh hm (prod Z Y)}
    {θ : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj T}
    (h : CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 Y))) θ
      (productCoefficients σ κ Y) (productCoefficients σ κ' Y)) :
    CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 Y')))
      (withCoefficients (pullbackColourMap hm a) θ (eqToHom e)) (productCoefficients σ κ Y')
        (productCoefficients σ κ' Y') := by
  have key {l : ColoursQCoh hm S} (κ : (pullbackColourMap hm σ).obj T ⟶ l) :=
    coefficients_restrict (pullbackSquare hm w) (pullbackSquare hm (prod.map_fst σ (𝟙 Y)).symm)
      (pullbackSquare hm (prod.map_fst σ (𝟙 Y')).symm)
      (pullbackColourMapOfEq hm (prodMap_id_fst S g)) (pullbackSquare_hom_app hm _)
      (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _)
      (exists_pullbackColourMapOfEq_app hm _) κ e
  exact h.baseChange (pullbackSquare hm w) (key κ) (key κ')

/-- Coefficients that commute over `Y` commute on integrals over `Y`. -/
theorem CoefficientsCommute.of_isUniversalArrowTo
    (hY : IsUniversallyLeftAdjointable (prod.fst Z Y)) {M : ColoursQCoh hm (prod Z Y)}
    {N : ColoursQCoh hm Z} {η : M ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj N}
    (hη : (pullbackColourMap hm (prod.fst Z Y)).IsUniversalArrowTo η)
    {θ : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj T} {g : N ⟶ N ⊗ T}
    (hg : η ≫ withCoefficients (pullbackColourMap hm (prod.fst Z Y)) g (𝟙 _) = θ ≫ η ▷ _)
    (h : CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 Y))) θ
      (productCoefficients σ κ Y) (productCoefficients σ κ' Y)) :
    CoefficientsCommute (pullbackColourMap hm σ) g κ κ' :=
  h.of_universal (pullbackSquare hm (prod.map_fst σ (𝟙 Y)).symm)
    (isUniversalArrowTo_prodMap hm hY σ hη) hg

end Products

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

variable {A : Type*} [Category* A] {X : Over (Spec (CommRingCat.of k))} {W S : Prestack k}
  {V : A ⥤ sheafColours W} {T : sheafColours (localSystems X W)} {σ : S ⟶ localSystems X W}

section Operators

variable {θ : ∀ U : A, (ColourProduct.pointValues X V).obj U ⟶
    (ColourProduct.pointValues X V).obj U ⊗ (colourPullback (forgetTuple X W PUnit)).obj T}
  {L L' : ColoursQCoh hm S} {κ : (pullbackColourMap hm σ).obj T ⟶ L}
  {κ' : (pullbackColourMap hm σ).obj T ⟶ L'}
  (h : ∀ U, CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit))))
    (θ U) (productCoefficients σ κ _) (productCoefficients σ κ' _))

include h

/-- **Coefficients that commute on the values at one point commute on products.** -/
theorem ColourProduct.coefficientsCommute {ι : Type u} (M : ColourProduct A X ι) :
    CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X ι)))) (M.operator θ)
      (productCoefficients σ κ _) (productCoefficients σ κ' _) := by
  induction M with
  | crystal P => exact (coefficientsCommute_zero (W := pullbackColourMap hm _) _ _ :)
  | value i U =>
    have hi : tupleChange X W (fun _ : PUnit => i) =
        prod.map (𝟙 (localSystems X W)) (tuplesDiagonal X fun _ => i) :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
        ((Limits.pullback.lift_fst _ _ _).trans
          ((Category.comp_id _).symm.trans (Limits.pullback.lift_fst _ _ _).symm))
        ((Limits.pullback.lift_snd _ _ _).trans (Limits.pullback.lift_snd _ _ _).symm)))
    exact (h U).restrict ((prodMap_square σ _).trans (congrArg (_ ≫ ·) hi.symm)) _
  | tensor M N hM hN => exact hM.leibniz hN

/-- **Coefficients that commute on the values at one point commute on integrals of products.** -/
theorem IsOperatorOn.coefficientsCommute [IsProper X.hom] {N : sheafColours (localSystems X W)}
    {g : N ⟶ N ⊗ T} (hg : IsOperatorOn θ g) :
    CoefficientsCommute (pullbackColourMap hm σ) g κ κ' := by
  obtain ⟨m, M, η, hη, hg⟩ := hg
  exact (M.coefficientsCommute h).of_isUniversalArrowTo
    (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _) hη hg

end Operators

variable [IsProper X.hom] [MonoidalCategory A] [BraidedCategory A] [Preadditive A] [V.Monoidal]
  {Q : A} {w : NaturalDerivation (𝟭 A) Q}
  {γ : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X W PUnit)).obj T}

/-- **Operators that continue a derivation**: coefficients commute on them if they commute on the
values at one point. -/
theorem ContinuesDerivation.coefficientsCommute {M : ColoursQCoh hm (localSystems X W)}
    {b : M ⟶ M ⊗ T} (hb : ContinuesDerivation V w γ b) {L : ColoursQCoh hm S}
    {κ κ' : (pullbackColourMap hm σ).obj T ⟶ L}
    (h : ∀ U, CoefficientsCommute (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit))))
      (withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) (productCoefficients σ κ _)
        (productCoefficients σ κ' _))
    (hM : HasVectorsFrom (Set.range fun i : ℤ => (toColours _).obj
      ((hoObj (structureSheaf (localSystems X W)))⟦i⟧)) (fun _ g => IsOperatorOn
        (fun U => withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) g)
      (pullbackColourMap hm σ) M) : CoefficientsCommute (pullbackColourMap hm σ) b κ κ' :=
  hb.commute hM κ κ' fun hg => hg.coefficientsCommute h

end SatakeTheory.MainEquivalence

end
