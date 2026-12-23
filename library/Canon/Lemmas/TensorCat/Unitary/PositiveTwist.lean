import Canon.Lemmas.TensorCat.CStar.Conjugate.Spherical
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Canon.Lemmas.TensorCat.PositiveSpherical

/-!
# The spherical structure and the positive twist of a C*-fusion category

A unitary fusion category in the sense of C*-categories has a spherical structure with positive
dimensions: for the duals given by standard solutions of the conjugate equations, the dagger of
the coevaluation of an object is an evaluation that makes the dual a two-sided dual, and these
evaluations are natural and compatible with the tensor product, because taking mates commutes
with the dagger and tensor products of standard solutions are standard. The two traces of the
resulting pivotal structure are the Frobenius–Perron trace, so it is spherical and the dimension
of an object is its Frobenius–Perron dimension. When the category is braided, the twist of this
spherical structure is a positive ribbon structure, for every choice of duals.

## Main results

* `TensorCat.exists_isSpherical_dagger_coevaluation`: the spherical structure that the dagger
  induces on standard duals.
* `TensorCat.exists_isSpherical_scalarDim_eq_FPdim_of_isCStarFusion`: a choice of duals and a
  spherical structure whose dimensions are the Frobenius–Perron dimensions.
* `TensorCat.exists_isPositiveTwist_of_isCStarFusion`: a braided C*-fusion category has a
  positive twist.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- **The spherical structure of the dagger.** When the chosen duals of a C*-fusion category are
standard solutions of the conjugate equations, the dagger induces a spherical structure, in which
the dimension of every object is its Frobenius–Perron dimension. -/
theorem exists_isSpherical_dagger_coevaluation [RightRigidCategory C]
    (hR : ∀ X : C, rightTr (HasRightDual.exact : ExactPairing X (Xᘁ : C)) = fpTrace X)
    (hL : ∀ X : C, leftTr (HasRightDual.exact : ExactPairing X (Xᘁ : C)) = fpTrace X) :
    ∃ P : PivotalCategoryB C, IsSpherical C ∧
      (∀ X : C, dagger (η_ X (Xᘁ : C)) =
        (P.pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ∧
      ∀ X : C, PivotalCategoryB.scalarDim ℂ X = (FPdim X : ℂ) := by
  let sp : ∀ X : C, ExactPairing X (Xᘁ : C) := fun X => HasRightDual.exact
  let q : ∀ X : C, ExactPairing (Xᘁ : C) X := fun X => daggerExactPairing X (Xᘁ : C)
  -- mates commute with the dagger, so morphisms slide through the dagger evaluations
  have hn : ∀ {X Y : C} (f : X ⟶ Y),
      f ▷ (Yᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Yᘁ : C) Y (q Y) =
        X ◁ fᘁ ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (q X) := by
    intro X Y f
    have h := dagger_mate (sp X) (sp Y) (hR X) (hR Y) (f := f) (k := fᘁ)
      (coevaluation_comp_rightAdjointMate f).symm
    have h' := congrArg dagger h
    rw [dagger_comp, dagger_comp, dagger_whiskerRight, dagger_whiskerLeft, dagger_dagger,
      dagger_dagger] at h'
    exact h'
  -- tensor products of standard pairings are standard
  have ht : ∀ X Y : C,
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
          @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (q (X ⊗ Y)) =
        @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
          (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (q Y) (q X)) := by
    intro X Y
    let t : ExactPairing (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) :=
      @ExactPairing.tensor C _ _ X Y (Xᘁ : C) (Yᘁ : C) (sp X) (sp Y)
    have hsph : rightTr t = leftTr t :=
      rightTr_tensor_eq_leftTr_tensor (sp X) (sp Y) ((hR X).trans (hL X).symm)
        ((hR Y).trans (hL Y).symm)
    have hTR : rightTr t = fpTrace (X ⊗ Y) :=
      rightTr_eq_fpTrace_of_rightTr_eq_leftTr (sp (X ⊗ Y)) (hR _) (hL _) t hsph
    have hψ : (sp (X ⊗ Y)).coevaluation' ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom =
        t.coevaluation' :=
      PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv t (sp (X ⊗ Y))
    obtain ⟨hu, -⟩ := comp_dagger_eq_id_of_rightTr_eq_fpTrace (sp (X ⊗ Y)) t (hR _) hTR hψ
    have hinv : dagger (rightDualTensorIso X Y).hom = (rightDualTensorIso X Y).inv :=
      calc dagger (rightDualTensorIso X Y).hom
          = (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso X Y).hom ≫
              dagger (rightDualTensorIso X Y).hom := by rw [Iso.inv_hom_id_assoc]
        _ = (rightDualTensorIso X Y).inv := by
            rw [hu]
            exact Category.comp_id _
    have h1 : (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ dagger (sp (X ⊗ Y)).coevaluation' =
        dagger t.coevaluation' := by
      rw [← hψ, dagger_comp, dagger_whiskerLeft, hinv]
    exact h1.trans dagger_tensor_coevaluation
  let P : PivotalCategoryB C := PivotalCategoryB.ofLeftDualPairings q hn ht
  refine ⟨P, ⟨fun {X} f => ?_⟩, fun X =>
    (PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation (q X)).symm, fun X => ?_⟩
  · rw [PivotalCategoryB.leftTrace_ofLeftDualPairings,
      PivotalCategoryB.rightTrace_ofLeftDualPairings]
    change dagger (sp X).evaluation' ≫ (Xᘁ : C) ◁ f ≫ (sp X).evaluation' =
      (sp X).coevaluation' ≫ f ▷ (Xᘁ : C) ≫ dagger (sp X).coevaluation'
    rw [← leftTr_smul_id, ← rightTr_smul_id, hL, hR]
  · have h1 : PivotalCategoryB.dim X = (FPdim X : ℂ) • 𝟙 (𝟙_ C) := by
      change PivotalCategoryB.leftTrace (𝟙 X) = _
      rw [PivotalCategoryB.leftTrace_ofLeftDualPairings]
      change dagger (sp X).evaluation' ≫ (Xᘁ : C) ◁ 𝟙 X ≫ (sp X).evaluation' = _
      rw [← leftTr_smul_id, hL, ← fpTrace_id]
    change endScalar ℂ (PivotalCategoryB.dim X) = _
    rw [h1]
    exact endScalar_smul_id ℂ (id_ne_zero_of_bijective_algebraMap
      (IsFusion.unit_end (k := ℂ) (C := C))) _

/-- **The spherical structure of a C*-fusion category.** A unitary fusion category in the
sense of C*-categories has a choice of duals and a spherical structure for it in which the
dimension of every object is its Frobenius–Perron dimension. -/
theorem exists_isSpherical_scalarDim_eq_FPdim_of_isCStarFusion :
    ∃ (r : RightRigidCategory C) (P : @PivotalCategoryB C _ _ r),
      @IsSpherical C _ _ r P ∧
        ∀ X : C, @PivotalCategoryB.scalarDim C _ _ r ℂ _ _ _ P X = (FPdim X : ℂ) := by
  choose sd sp hR hL using fun a : C => exists_exactPairing_trace_eq_fpTrace a
  let r : RightRigidCategory C := { rightDual := fun X => { rightDual := sd X, exact := sp X } }
  obtain ⟨P, hS, -, hd⟩ := exists_isSpherical_dagger_coevaluation hR hL
  exact ⟨r, P, hS, hd⟩

/-- **The positive twist of a braided C*-fusion category.** A braided unitary fusion category
in the sense of C*-categories has a positive ribbon structure, for every choice of duals. -/
theorem exists_isPositiveTwist_of_isCStarFusion [BraidedCategory C] [r : RightRigidCategory C] :
    ∃ θ : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ := by
  obtain ⟨r₀, P₀, hS, hd⟩ := exists_isSpherical_scalarDim_eq_FPdim_of_isCStarFusion (C := C)
  have h1 : @IsPositiveTwist ℂ _ C _ _ _ _ _ r₀ (RingHom.id ℂ)
    (@pivotalTwist C _ _ _ r₀ P₀.pivotalIso P₀.pivotalIso_naturality) := by
    let _ := r₀
    let _ := P₀
    refine ⟨⟨inferInstance, isRibbon_pivotalTwist_of_isTwist ℂ (isTwist_pivotalTwist C)
      fun X _ => exists_eq_smul_id_of_surjective_algebraMap
        (IsLocallyFinite.bijective_algebraMap_end ℂ X).2⟩, fun a => ?_⟩
    exact ⟨FPdim a.out, FPdim_out_pos a, by
      rw [ribbonScalarDim_pivotalTwist, RingHom.id_apply, hd]⟩
  exact ⟨@pivotalTwist C _ _ _ r₀ P₀.pivotalIso P₀.pivotalIso_naturality,
    (isPositiveTwist_iff_of_rightRigid r₀ r _).1 h1⟩

end TensorCat
