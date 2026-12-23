/-
Existence and uniqueness of the canonical spherical structure of a unitary fusion category.
-/
import Canon.Lemmas.TensorCat.Unitary.PositiveTwist
import Canon.TensorCat.UnitarySpherical

/-!
# The canonical spherical structure of a unitary fusion category

The dagger and the chosen duals of a unitary fusion category induce at most one pivotal structure.
It exists and is spherical exactly when the duals are standard solutions of the conjugate equations,
and every unitary fusion category has such duals.

## Main results

* `TensorCat.exists_isUnitarySphericalFusion`: every unitary fusion category has duals with a
  canonical spherical structure.
* `TensorCat.existsUnique_isUnitarySphericalFusion_iff`: for given duals there is exactly one, if
  and only if they are standard.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- The pivotal structure that the dagger induces on given duals is unique. -/
theorem IsUnitarySphericalFusion.eq [RightRigidCategory C] {P Q : PivotalCategoryB C}
    (hP : @IsUnitarySphericalFusion C _ _ _ _ _ P _ _)
    (hQ : @IsUnitarySphericalFusion C _ _ _ _ _ Q _ _) : P = Q := by
  have h : P.pivotalIso = Q.pivotalIso := funext fun X => Iso.ext <|
    PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : C)) <|
      (hP.dagger_coevaluation X).symm.trans (hQ.dagger_coevaluation X)
  obtain ⟨i, _, _⟩ := P
  obtain ⟨j, _, _⟩ := Q
  obtain rfl : i = j := h
  rfl

variable [IsCStarFusion C]

/-- A solution of the conjugate equations whose right trace is the Frobenius–Perron trace has this
as its left trace, too. -/
theorem leftTr_eq_fpTrace_of_rightTr_eq_fpTrace {a b : C} (p : ExactPairing a b)
    (h : rightTr p = fpTrace a) : leftTr p = fpTrace a := by
  obtain ⟨b₀, p₀, h₀, hL⟩ := exists_exactPairing_trace_eq_fpTrace a
  let i := rightDualIso p p₀
  have hi := (comp_dagger_eq_id_of_rightTr_eq_fpTrace p₀ p h₀ h
    (PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv p p₀)).1
  have hd : dagger i.hom = i.inv := by
    have h1 : dagger i.inv = i.hom := by
      rw [← Category.id_comp (dagger i.inv), ← i.hom_inv_id, Category.assoc]
      exact (congrArg (i.hom ≫ ·) hi).trans (Category.comp_id _)
    rw [← h1, dagger_dagger]
  have he : p.evaluation' = i.hom ▷ a ≫ p₀.evaluation' :=
    (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation p p₀).symm
  refine (LinearMap.ext fun x => ?_).trans hL
  refine congrArg (endScalar ℂ) (?_ : dagger p.evaluation' ≫ b ◁ (show a ⟶ a from x) ≫
    p.evaluation' = dagger p₀.evaluation' ≫ b₀ ◁ (show a ⟶ a from x) ≫ p₀.evaluation')
  rw [he, dagger_comp, dagger_whiskerRight, hd, Category.assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, i.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- **Existence and uniqueness for given duals.** The dagger and the chosen duals of a unitary
fusion category induce a spherical structure, and then exactly one, if and only if the duals are
standard solutions of the conjugate equations. -/
theorem existsUnique_isUnitarySphericalFusion_iff [RightRigidCategory C] :
    (∃! _ : PivotalCategoryB C, IsUnitarySphericalFusion C) ↔
      ∀ X : C, rightTr (HasRightDual.exact : ExactPairing X (Xᘁ : C)) = fpTrace X := by
  refine ⟨fun ⟨P, hP, _⟩ X => ?_, fun h => ?_⟩
  · obtain ⟨X₀, p₀, h₀, hL⟩ := exists_exactPairing_trace_eq_fpTrace X
    refine rightTr_eq_fpTrace_of_rightTr_eq_leftTr p₀ h₀ hL _ (LinearMap.ext fun f => ?_)
    let q : ExactPairing (Xᘁ : C) X := daggerExactPairing X (Xᘁ : C)
    have hφ : P.pivotalIso X = PivotalCategoryB.isoOfLeftDualPairing q := Iso.ext <|
      PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : C)) <|
        (hP.dagger_coevaluation X).symm.trans
          (PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation q).symm
    have hε : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (P.pivotalIso X).inv =
        dagger (ε_ X (Xᘁ : C)) := by
      rw [hφ]
      exact PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv q HasRightDual.exact
    have h := (hP.leftTrace_eq_rightTrace (show X ⟶ X from f)).symm
    rw [PivotalCategoryB.leftTrace, PivotalCategoryB.rightTrace, comp_whiskerRight,
      Category.assoc, ← hP.dagger_coevaluation, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% hε] at h
    exact congrArg (endScalar ℂ) h
  · obtain ⟨P, hS, hη, -⟩ := exists_isSpherical_dagger_coevaluation h fun X =>
      leftTr_eq_fpTrace_of_rightTr_eq_fpTrace _ (h X)
    have hP : IsUnitarySphericalFusion C := { hS with dagger_coevaluation := hη }
    exact ⟨P, hP, fun Q hQ => hQ.eq hP⟩

/-- **Existence.** Every unitary fusion category has duals with a canonical spherical structure. -/
theorem exists_isUnitarySphericalFusion :
    ∃ (_ : RightRigidCategory C) (_ : PivotalCategoryB C), IsUnitarySphericalFusion C := by
  choose sd sp hR _ using fun a : C => exists_exactPairing_trace_eq_fpTrace a
  let r : RightRigidCategory C := { rightDual := fun X => { rightDual := sd X, exact := sp X } }
  exact ⟨r, (existsUnique_isUnitarySphericalFusion_iff.2 hR).exists⟩

end TensorCat
