import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SquareArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Graph
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.KernelParts

/-!
# Values at a point as integrals over the curve

Let `x` be a point of a proper scheme `X`.  The value of the universal local system at `x` in a
label, with coefficients in a sheaf on the point, is the integral over `X` of the values in this
label with a crystal, the homology of the coefficients along `x`.

## Main results

* `SatakeTheory.MainEquivalence.exists_labelIntegrals_iso_value`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  _root_.MainEquivalence

open SatakeTheory.Tori (universalMap)

namespace SatakeTheory.MainEquivalence

/-- An object with universal arrows along a section and along its retraction. -/
theorem nonempty_iso_of_comp_iso_id {𝒬 𝒞 : Type*} [Category* 𝒬] [Category* 𝒞] {c : 𝒬 ⥤ 𝒞}
    {p : 𝒞 ⥤ 𝒬} (e : p ⋙ c ≅ 𝟭 𝒞) {A I : 𝒞} {M : 𝒬} {a : A ⟶ c.obj M} (ha : c.IsUniversalArrowTo a)
    {η : M ⟶ p.obj I} (hη : p.IsUniversalArrowTo η) : Nonempty (I ≅ A) := by
  have h := (Functor.IsUniversalArrowTo.comp_iso_iff e _).2
    ((Functor.IsUniversalArrowTo.comp_iff ha η).2 hη)
  have : IsIso ((a ≫ c.map η) ≫ e.hom.app I) := isIso_of_coyoneda_map_bijective _ h
  exact ⟨(asIso ((a ≫ c.map η) ≫ e.hom.app I)).symm⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (x : point k ⟶ schemeDeRham X)

/-- The points of a proper scheme are parts with homology. -/
theorem isUniversallyLeftAdjointable_of_isProper :
    IsUniversallyLeftAdjointable x ∧ SSet.leftFibrations (Hom.points x) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine ⟨isUniversallyLeftAdjointable_toSchemeDeRham
    ⟨inferInstance, inferInstance, inferInstance⟩ x ?_,
    (IsDiscreteLeftFibration.of_comp (isDiscreteLeftFibration_functorDeRham _)
      ((Hom.points_proj x).symm ▸ isDiscreteLeftFibration_point)).leftFibrations⟩
  rw [toPoint_ext (toPoint (point k)) (𝟙 _)]
  exact LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence
    (isPointwiseEquivalence_id _)

variable {B : Prestack k} {𝒱 : Type*} [Category* 𝒱] (V : 𝒱 ⥤ sheafColours B)

/-- **Values at `x`**, with a sheaf on the point, are integrals over the curve. -/
theorem exists_labelIntegrals_iso_value (U : 𝒱) (E : sheafColours (point k)) :
    ∃ Q : sheafColours (schemeDeRham X), Nonempty ((labelIntegrals V (𝟭 𝒱)).obj (U, Q) ≅
      (colourPullback (evaluationAt x B)).obj (V.obj U) ⊗ (colourPullback (toPoint _)).obj E) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hx, hx'⟩ := isUniversallyLeftAdjointable_of_isProper x
  have := isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hx
  have h := (isTensorUniversal_arrowAlong
    (prod.lift_snd (𝟙 (localSystems X B)) (toPoint _ ≫ x)).symm hx hx'
    (Tori.isPullback_toPoint_lift x) ((Adjunction.ofIsRightAdjoint
      (colourPullback x)).isUniversalArrowTo_unit E)).tensorLeft
        ((colourPullback (universalMap X B)).obj (V.obj U))
  obtain ⟨e, -, -⟩ :=
    exists_colourPullback_id (prod.lift_fst (𝟙 (localSystems X B)) (toPoint _ ≫ x))
  obtain ⟨i⟩ := nonempty_iso_of_comp_iso_id e h.isUniversalArrowTo
    ((integrateCurveAdjunction X (localSystems X B)).isUniversalArrowTo_unit _)
  exact ⟨_, ⟨i ≪≫ (eqToIso (colourPullback_obj_of_comp (constantPoint_universalMap x B)
    (V.obj U)).symm ⊗ᵢ Iso.refl _)⟩⟩

end SatakeTheory.MainEquivalence

end
