import Canon.Lemmas.MainEquivalence.Commutators.Proofs.FirstOperators
import Canon.Lemmas.MainEquivalence.Deformations.LeibnizIntegrals

/-!
# Operators on tensor products with integrals of products

Let `θ` be the Gysin maps over two labels of maps `w` of representations, and let `β` be a map with
coefficients over one point, on a sheaf `Y` on local systems.  The operators of `w` on an integral
of products and the integral of `β` give an operator on the tensor product, by the Leibniz rule.
It factors through an integral over all points: of the map that the Leibniz rule gives for the
commutator and `β`.

## Main results

* `SatakeTheory.MainEquivalence.exists_comp_leibniz_commutator`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack ClassicalLanglands
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {W : Prestack k} {m : ℕ} {H ℓ : sheafColours (point k)}
  {T' : sheafColours (tuplesDeRham X (Labels.{u} 1))} {τ : 𝟙_ _ ⟶ T'}
  {χ : T' ⟶ (constantColour _).obj ℓ}
  {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}
  {A : Type*} [Category* A] {V : A ⥤ sheafColours W}
  {N : sheafColours (spreadPrestack X W (Labels.{u} 0))} {T : sheafColours (localSystems X W)}
  (t : (atOnePoint X W).obj N ⟶ (colourPullback (forgetTuple X W PUnit)).obj T)
  {ω : ∀ U : A, (labelValues X V).obj U ⟶ (labelValues X V).obj U ⊗ N}
  {θ : ∀ U : A, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
    (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
      (atLabel (⟨0⟩ : Labels.{u} 1)).obj (N ⊗ (constantColour _).obj ℓ)}

/-- **Operators on tensor products with integrals of products** factor through the integrals of the
maps that the Leibniz rule gives for commutators. -/
theorem exists_comp_leibniz_commutator (hc : IsDiagonalClass τ χ h c)
    (hθ : ∀ U, IsGysinOperator τ χ (ω U) (θ U))
    (M : ColourProduct A X (Labels.{u} m)) {I Y F Z : sheafColours (localSystems X W)}
    {η : M.colour V ⟶ (colourPullback (forgetTuple X W (Labels.{u} m))).obj I}
    (hη : (colourPullback (forgetTuple X W (Labels.{u} m))).IsUniversalArrowTo η) {g : I ⟶ I ⊗ T}
    (hg : η ≫ withCoefficients (colourPullback (forgetTuple X W (Labels.{u} m))) g (𝟙 _) =
      M.operator (fun U => pointOperator (ω U) t) ≫ η ▷ _)
    {β : (colourPullback (forgetTuple X W PUnit)).obj Y ⟶
      (colourPullback (forgetTuple X W PUnit)).obj Y ⊗
        (atOnePoint X W).obj (N ⊗ (constantColour _).obj ℓ)} {b : Y ⟶ Y ⊗ T}
    (hβ : IntegratesTo (colourPullback (forgetTuple X W PUnit)) (oneHomology W h)
      ((constantColour _).map c) (oneCoefficients ℓ t) β b)
    {ζ : (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
      ((afterLabel X W m).obj (M.spreadColour (labelValues X V))) ⊗
        (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Y ⟶
          (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj F}
    {ζ' : ((colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
      ((afterLabel X W m).obj (M.spreadColour (labelValues X V))) ⊗
        (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Y) ⊗
          (colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).obj
            ((atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj (N ⊗ (constantColour _).obj ℓ)) ⟶
          (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).obj Z}
    (hζ' : (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).IsUniversalArrowTo ζ')
    {φ : F ⟶ Z} (hφ : ζ ≫ (colourPullback (forgetTuple X W (Labels.{u} (m + 1)))).map φ =
      leibniz (𝟙 _) ((colourPullback (restrictToTuple X W (Labels.{u} (m + 1)))).map
        (M.commutator θ) ≫ δ _ _ _) (𝟙 _) (firstOperator m β) ≫ ζ') :
    ∃ (p : (I ⊗ Y) ⊗ (constantColour _).obj ℓ ⟶ F)
      (p' : Z ⟶ (I ⊗ Y) ⊗ T ⊗ (constantColour _).obj ℓ),
        p ≫ φ ≫ p' = leibniz (𝟙 I) g (𝟙 Y) b ▷ _ ≫ (α_ _ _ _).hom := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := monoidalPreadditive_colours (localSystemsWithTuples X W (Labels.{u} m))
  have := additive_colourPullback (laterLabels X W m)
  have := additive_colourPullback (forgetTuple X W (Labels.{u} m))
  obtain ⟨e, _, he⟩ := exists_colourPullback_square
    (restrictToTuple_spreadDiagonal X W (laterLabel (m := m)))
  obtain ⟨f, -, hf⟩ := areIdentified_colourPullback
    (tupleChange_forgetTuple X W (laterLabel (m := m)))
  obtain ⟨j, hj⟩ := exists_integratesTo_commutator t (isUniversallyLeftAdjointable_diagonal X) hc hθ
    (e := e) (fun M => ⟨_, he M⟩) M
  exact exists_comp_leibniz (isUniversalArrowTo_firstHomology hc.isUniversalArrowTo)
    (e.app _ ≪≫ (colourPullback (laterLabels X W m)).mapIso j) (eqToIso (hf Y).choose.symm)
    hj.of_transportedOperator (integratesTo_firstOperator t hβ (hf Y).choose.symm)
    (isUniversalArrowTo_whiskerRight_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
      (isUniversallyLeftAdjointable_forgetTuple X W m) hη) hg f hζ' hφ

end SatakeTheory.MainEquivalence
