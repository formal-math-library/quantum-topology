/-
The duals in the quotient of the tilting modules of quantum `sl₂`.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.Spherical
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Links3.Proofs.Category.Semisimplification
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.FPDim
import Canon.TensorCat.QuotientPivotal

/-!
# The duals in the quotient of the tilting modules of quantum `sl₂`

The proofs on the `sl₂` theory divide the tilting modules by the negligible morphisms and make the
quotient a rigid category, `Canon.LusztigSpecialisation.rankOneQuotientRigid`, with the right duals
of the tilting modules and any choice of left duals.  The official quotient by the ideal of
negligible morphisms is rigid by `CategoryTheory.TensorIdeal.Quotient.rigidCategory`.  The two
quotients are equivalent, and the equivalence respects the duals.

## Main result

* `Published3.Links.RankOneQuotientRigid.exists_equivalence`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon (NegligibleQuotient)
open Canon.LusztigSpecialisation

namespace Published3.Links.RankOneQuotientRigid

section Functor

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor carries right duals, with their evaluations and coevaluations, to right
duals. -/
theorem exists_rightDual_iso [RightRigidCategory C] [RightRigidCategory D] (X : C) :
    ∃ φ : F.obj Xᘁ ≅ (F.obj X)ᘁ,
      φ.hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ = μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F ∧
        (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ F.obj X ◁ φ.hom = η_ (F.obj X) (F.obj X)ᘁ := by
  let p := Functor.Monoidal.mapExactPairing F X Xᘁ
  refine ⟨rightDualIso p HasRightDual.exact, ?_, ?_⟩
  · have h := @rightAdjointMate_comp_evaluation D _ _ (F.obj X) (F.obj X) _ ⟨F.obj Xᘁ⟩ (𝟙 _)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    exact h
  · have h := @coevaluation_comp_rightAdjointMate D _ _ (F.obj X) (F.obj X) _ ⟨F.obj Xᘁ⟩ (𝟙 _)
    rw [id_whiskerRight, Category.comp_id] at h
    exact h

/-- A monoidal functor carries left duals, with their evaluations and coevaluations, to left
duals. -/
theorem exists_leftDual_iso [LeftRigidCategory C] [LeftRigidCategory D] (X : C) :
    ∃ φ : F.obj (ᘁX) ≅ ᘁ(F.obj X),
      F.obj X ◁ φ.hom ≫ ε_ (ᘁ(F.obj X)) (F.obj X) = μ F X (ᘁX) ≫ F.map (ε_ (ᘁX) X) ≫ η F ∧
        (ε F ≫ F.map (η_ (ᘁX) X) ≫ δ F (ᘁX) X) ≫ φ.hom ▷ F.obj X =
          η_ (ᘁ(F.obj X)) (F.obj X) := by
  let p := Functor.Monoidal.mapExactPairing F (ᘁX) X
  refine ⟨leftDualIso p HasLeftDual.exact, ?_, ?_⟩
  · have h := @leftAdjointMate_comp_evaluation D _ _ (F.obj X) (F.obj X) _ ⟨F.obj (ᘁX)⟩ (𝟙 _)
    rw [id_whiskerRight, Category.id_comp] at h
    exact h
  · have h := @coevaluation_comp_leftAdjointMate D _ _ (F.obj X) (F.obj X) _ ⟨F.obj (ᘁX)⟩ (𝟙 _)
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    exact h

/-- A monoidal functor between rigid categories respects duals: the image of the right dual of an
object, with its evaluation and coevaluation, is the right dual of the image, and similarly for
left duals. -/
def RespectsDuals [RigidCategory C] [RigidCategory D] : Prop :=
  (∀ X, ∃ φ : F.obj Xᘁ ≅ (F.obj X)ᘁ,
    φ.hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ = μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F ∧
      (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ F.obj X ◁ φ.hom = η_ (F.obj X) (F.obj X)ᘁ) ∧
  ∀ X, ∃ φ : F.obj (ᘁX) ≅ ᘁ(F.obj X),
    F.obj X ◁ φ.hom ≫ ε_ (ᘁ(F.obj X)) (F.obj X) = μ F X (ᘁX) ≫ F.map (ε_ (ᘁX) X) ≫ η F ∧
      (ε F ≫ F.map (η_ (ᘁX) X) ≫ δ F (ᘁX) X) ≫ φ.hom ▷ F.obj X = η_ (ᘁ(F.obj X)) (F.obj X)

/-- Every monoidal functor between rigid categories respects duals. -/
theorem respectsDuals [RigidCategory C] [RigidCategory D] : RespectsDuals F :=
  ⟨exists_rightDual_iso F, exists_leftDual_iso F⟩

end Functor

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

attribute [local instance] rankOneRightRigid rankOnePivotal

/-- The pivotal structure of the tilting modules, as an official pivotal structure. -/
noncomputable local instance pivotal : PivotalCategoryB (RankOneTilting ζ) :=
  (SharedLemmasB.Spherical.pivotalEquiv (RankOneTilting ζ)).symm rankOnePivotal

/-- **The rigid quotient.**  For any left duals of the tilting modules and any left duals of the
quotient of the proofs, this quotient is equivalent to the official one by a linear monoidal functor
under the category of tilting modules, which carries the duals of the official rigid structure, with
their evaluations and coevaluations, to those of the rigid structure of the proofs. -/
theorem exists_equivalence [Canon.IsAdditiveSpherical k (RankOneTilting ζ)]
    [LeftRigidCategory (RankOneTilting ζ)]
    [L : LeftRigidCategory (NegligibleQuotient (RankOneTilting ζ))] :
    letI : RigidCategory (RankOneTilting ζ) := {}
    letI := TensorIdeal.Quotient.rigidCategory (TensorIdeal.negligible k (RankOneTilting ζ))
    letI := rankOneQuotientRigid (k := k) (ζ := ζ)
    ∃ (F : (TensorIdeal.negligible k (RankOneTilting ζ)).Quotient ⥤
        NegligibleQuotient (RankOneTilting ζ)) (_ : F.Monoidal),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧
        (TensorIdeal.negligible k (RankOneTilting ζ)).quotientFunctor ⋙ F =
          NegligibleQuotient.functor (RankOneTilting ζ) ∧
        RespectsDuals F := by
  let _ : RigidCategory (RankOneTilting ζ) := {}
  have : IsSpherical (RankOneTilting ζ) :=
    (SharedLemmasB.Spherical.isSpherical_iff pivotal).1 (inferInstanceAs (Canon.IsSpherical _))
  have key : ∃ (F : (TensorIdeal.negligible k (RankOneTilting ζ)).Quotient ⥤
      NegligibleQuotient (RankOneTilting ζ)) (_ : F.Monoidal),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧ Function.Bijective F.obj ∧
        (TensorIdeal.negligible k (RankOneTilting ζ)).quotientFunctor ⋙ F =
          NegligibleQuotient.functor (RankOneTilting ζ) :=
    exists_semisimplification_equivalence k (RankOneTilting ζ)
  obtain ⟨F, hF, hadd, hlin, heq, -, hcomp⟩ := key
  let _ := rankOneQuotientRigid (k := k) (ζ := ζ)
  exact ⟨F, hF, hadd, hlin, heq, hcomp, respectsDuals F⟩

end Published3.Links.RankOneQuotientRigid
