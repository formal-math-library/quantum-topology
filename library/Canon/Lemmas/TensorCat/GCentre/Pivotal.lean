import Canon.Lemmas.DrinfeldCenter.Pivotal
import Canon.Lemmas.TensorCat.GCentre.Dual
import Canon.Lemmas.TensorCat.GCentre.Hom
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.TensorCat.PivotalFunctor

/-!
# Duals and pivotal structure of the `G`-centre

For a pivotal graded category the `G`-centre has the duals of the underlying objects
(`Grading.GCentre.rightRigid`) and the pivotal isomorphisms of the category are morphisms of the
centre (`Grading.GCentre.pivotal`), so the forgetful functor is pivotal and the centre of a
spherical category is spherical.
-/

universe w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory MonoidalCategory

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

variable (γ : Grading G C)

omit [PivotalCategoryB C] in
theorem dual_mem_one (U : C) (hU : γ.component 1 U) : γ.component 1 (Uᘁ : C) :=
  γ.rightDual_mem hU

/-- The right duals of the `G`-centre. -/
@[reducible]
def rightRigid : RightRigidCategory γ.GCentre where
  rightDual A :=
    { rightDual := RelativeCenter.dualObj A (A.1ᘁ : C) (fun U => (Uᘁ : C))
        PivotalCategoryB.leftDualPairing (dual_mem_one γ)
      exact := RelativeCenter.dualPairing A (A.1ᘁ : C) (fun U => (Uᘁ : C))
        PivotalCategoryB.leftDualPairing (dual_mem_one γ) }

section

attribute [local instance] rightRigid

variable {γ}

/-- The underlying object of a right dual. -/
theorem rightDual_fst (A : γ.GCentre) : (Aᘁ : γ.GCentre).1 = (A.1ᘁ : C) :=
  rfl

/-- The half-braiding of a right dual. -/
theorem rightDual_β_hom (A : γ.GCentre) (U : C) (hU : γ.component 1 U) :
    ((Aᘁ : γ.GCentre).2.β U hU).hom = ExactPairing.rotate A.1 (A.1ᘁ : C) (A.2.β U hU).inv :=
  rfl

/-- The underlying morphism of a mate. -/
theorem rightAdjointMate_f {A B : γ.GCentre} (f : A ⟶ B) : (fᘁ).f = ((f.f)ᘁ : _ ⟶ (A.1ᘁ : C)) :=
  rfl

/-- The mate of a half-braiding for the tensor product pairings. -/
theorem rightMate_tensor (A : γ.GCentre) (U : C) (hU : γ.component 1 U) :
    Pivotal.rightMate (A.1 ⊗ U) ((Uᘁ : C) ⊗ (A.1ᘁ : C)) (U ⊗ A.1) ((A.1ᘁ : C) ⊗ (Uᘁ : C))
        (A.2.β U hU).hom =
      ((Aᘁ : γ.GCentre).2.β (Uᘁ : C) (dual_mem_one γ U hU)).hom := by
  rw [rightMate_tensor_eq_rotate_rotate, rightDual_β_hom,
    RelativeHalfBraiding.inv_eq_rotate (D := γ.component 1) A.2 U (Uᘁ : C) hU (dual_mem_one γ U hU)]

/-- The pivotal isomorphism of the underlying object commutes with the half-braidings. -/
theorem pivotalIso_comm (A : γ.GCentre) (U : C) (hU : γ.component 1 U) :
    (PivotalCategoryB.pivotalIso A.1).hom ▷ U ≫
        (((Aᘁ : γ.GCentre)ᘁ : γ.GCentre).2.β U hU).hom =
      (A.2.β U hU).hom ≫ U ◁ (PivotalCategoryB.pivotalIso A.1).hom := by
  have hU' := dual_mem_one γ U hU
  have hU'' := dual_mem_one γ _ hU'
  have h := PivotalCategoryB.comp_tensorHom_pivotalIso (A.2.β U hU).hom
  have e : Pivotal.rightMate ((A.1ᘁ : C) ⊗ (Uᘁ : C)) (((Uᘁ : C)ᘁ : C) ⊗ ((A.1ᘁ : C)ᘁ : C))
      ((Uᘁ : C) ⊗ (A.1ᘁ : C)) (((A.1ᘁ : C)ᘁ : C) ⊗ ((Uᘁ : C)ᘁ : C))
      ((Aᘁ : γ.GCentre).2.β (Uᘁ : C) hU').hom =
        (((Aᘁ : γ.GCentre)ᘁ : γ.GCentre).2.β ((Uᘁ : C)ᘁ : C) hU'').hom :=
    rightMate_tensor (Aᘁ : γ.GCentre) (Uᘁ : C) hU'
  have h' : (A.2.β U hU).hom ≫ ((PivotalCategoryB.pivotalIso U).hom ⊗ₘ
      (PivotalCategoryB.pivotalIso A.1).hom) =
        ((PivotalCategoryB.pivotalIso A.1).hom ⊗ₘ (PivotalCategoryB.pivotalIso U).hom) ≫
          (((Aᘁ : γ.GCentre)ᘁ : γ.GCentre).2.β ((Uᘁ : C)ᘁ : C) hU'').hom := by
    refine h.trans ?_
    rw [rightMate_tensor A U hU]
    exact congrArg (_ ≫ ·) e
  have n : ((A.1ᘁ : C)ᘁ : C) ◁ (PivotalCategoryB.pivotalIso U).hom ≫
      (((Aᘁ : γ.GCentre)ᘁ : γ.GCentre).2.β ((Uᘁ : C)ᘁ : C) hU'').hom =
        (((Aᘁ : γ.GCentre)ᘁ : γ.GCentre).2.β U hU).hom ≫
          (PivotalCategoryB.pivotalIso U).hom ▷ ((A.1ᘁ : C)ᘁ : C) :=
    ((Aᘁ : γ.GCentre)ᘁ : γ.GCentre).2.naturality hU hU'' (PivotalCategoryB.pivotalIso U).hom
  refine (cancel_mono ((PivotalCategoryB.pivotalIso U).hom ▷ ((A.1ᘁ : C)ᘁ : C))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n.symm).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _).symm
  exact (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def _ _).symm).trans
    (h'.symm.trans (congrArg (_ ≫ ·) (MonoidalCategory.tensorHom_def' _ _)))

end

/-- The pivotal structure of the `G`-centre. -/
@[reducible]
def pivotal : letI := rightRigid γ; PivotalCategoryB γ.GCentre :=
  letI := rightRigid γ
  { pivotalIso := fun A =>
      RelativeCenter.isoMk (PivotalCategoryB.pivotalIso A.1) (pivotalIso_comm A)
    pivotalIso_naturality := fun f => GCentre.hom_ext (PivotalCategoryB.pivotalIso_naturality f.f)
    pivotalIso_tensor := fun A B => GCentre.hom_ext (PivotalCategoryB.pivotalIso_tensor A.1 B.1) }

/-- The forgetful functor is pivotal. -/
theorem isPivotalFunctor_forget :
    letI := rightRigid γ
    letI := pivotal γ
    IsPivotalFunctor (GCentre.forget γ) := by
  let _ := rightRigid γ
  let _ := pivotal γ
  intro A
  refine ⟨𝟙 _, ?_, ?_⟩
  · change 𝟙 (A.1ᘁ : C) ▷ A.1 ≫ ε_ A.1 (A.1ᘁ : C) = 𝟙 _ ≫ ε_ A.1 (A.1ᘁ : C) ≫ 𝟙 _
    simp
  · change A.1 ◁ 𝟙 (A.1ᘁ : C) ≫ (PivotalCategoryB.pivotalIso A.1).hom ▷ (A.1ᘁ : C) ≫
        ε_ (A.1ᘁ : C) ((A.1ᘁ : C)ᘁ : C) =
      𝟙 _ ≫ ((PivotalCategoryB.pivotalIso A.1).hom ▷ (A.1ᘁ : C) ≫
        ε_ (A.1ᘁ : C) ((A.1ᘁ : C)ᘁ : C)) ≫ 𝟙 _
    simp

/-- The left trace of an endomorphism of the centre is that of the underlying endomorphism. -/
theorem leftTrace_f {A : γ.GCentre} (f : A ⟶ A) :
    letI := rightRigid γ
    letI := pivotal γ
    (PivotalCategoryB.leftTrace f).f = PivotalCategoryB.leftTrace f.f :=
  rfl

/-- The right trace of an endomorphism of the centre is that of the underlying endomorphism. -/
theorem rightTrace_f {A : γ.GCentre} (f : A ⟶ A) :
    letI := rightRigid γ
    letI := pivotal γ
    (PivotalCategoryB.rightTrace f).f = PivotalCategoryB.rightTrace f.f :=
  rfl

/-- The `G`-centre of a spherical category is spherical. -/
theorem isSpherical [IsSpherical C] :
    letI := rightRigid γ
    letI := pivotal γ
    IsSpherical γ.GCentre :=
  letI := rightRigid γ
  letI := pivotal γ
  ⟨fun f => GCentre.hom_ext (IsSpherical.leftTrace_eq_rightTrace f.f)⟩

end TensorCat.Grading.GCentre
