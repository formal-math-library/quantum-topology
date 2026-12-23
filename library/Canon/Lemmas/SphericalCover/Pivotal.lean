/-
Duals, pivotal structure and sphericity of the spherical cover.
-/
import Canon.Lemmas.SphericalCover.Monoidal
import Canon.TensorCat.Pivotal

/-!
# The spherical cover is a spherical category

The spherical cover `TensorCat.SphericalCover C` of a monoidal category `C` is rigid, pivotal
and spherical.

* `TensorCat.rightMate_coevaluation_twoSided`, `TensorCat.leftMate_evaluation_twoSided` and
  their companions: the mates of the coevaluation and of the evaluation of a two-sided dual are
  the evaluation and the coevaluation of the other pairing, so their two mates agree.
* `TensorCat.SphericalCover.dualObj`: the dual of an object, the two-sided dual with the two
  pairings exchanged; the dual of the dual is the object itself.
* `TensorCat.SphericalCover.instRigidCategory`, `instPivotalCategory`, `instIsSpherical`: the
  duals, the pivotal structure, whose isomorphisms with the double duals are identities, and
  its sphericity: the left and right traces of the pivotal structure are the left and right
  traces of the underlying two-sided dual, which agree by the definition of the objects.
-/

open CategoryTheory MonoidalCategory Pivotal

universe w v u

namespace TensorCat

section TwoSided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The right mate of the coevaluation `𝟙 ⟶ X ⊗ X'` of a two-sided dual, for the tensor
pairing of `X ⊗ X'` with itself, is the evaluation `X ⊗ X' ⟶ 𝟙` of the other pairing. -/
theorem rightMate_coevaluation_twoSided :
    rightMate (𝟙_ C) (𝟙_ C) (X ⊗ X') (X ⊗ X') (η_ X X') = ε_ X' X := by
  symm
  apply CenterInduction.eq_rightMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation]
  have hu : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [hu]
  calc
    _ = η_ X X' ⊗≫ X ◁ (η_ X' X ▷ X' ⊗≫ X' ◁ ε_ X' X) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- The left mate of the coevaluation `𝟙 ⟶ X ⊗ X'` of a two-sided dual, for the tensor
pairing of `X ⊗ X'` with itself, is the evaluation `X ⊗ X' ⟶ 𝟙` of the other pairing. -/
theorem leftMate_coevaluation_twoSided :
    leftMate (𝟙_ C) (𝟙_ C) (X ⊗ X') (X ⊗ X') (η_ X X') = ε_ X' X := by
  symm
  apply CenterInduction.eq_leftMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation]
  have hu : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [hu]
  calc
    _ = η_ X X' ⊗≫ (X ◁ η_ X' X ⊗≫ ε_ X' X ▷ X) ▷ X' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

/-- The right mate of the evaluation `X' ⊗ X ⟶ 𝟙` of a two-sided dual, for the tensor pairing
of `X' ⊗ X` with itself, is the coevaluation `𝟙 ⟶ X' ⊗ X` of the other pairing. -/
theorem rightMate_evaluation_twoSided :
    rightMate (X' ⊗ X) (X' ⊗ X) (𝟙_ C) (𝟙_ C) (ε_ X X') = η_ X' X := by
  symm
  apply CenterInduction.eq_rightMate_of_evaluation
  rw [ExactPairing.tensor_evaluation]
  have hu : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [hu]
  calc
    _ = 𝟙 _ ⊗≫ (η_ X' X ▷ X' ⊗≫ X' ◁ ε_ X' X) ▷ X ⊗≫ ε_ X X' := by monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- The left mate of the evaluation `X' ⊗ X ⟶ 𝟙` of a two-sided dual, for the tensor pairing
of `X' ⊗ X` with itself, is the coevaluation `𝟙 ⟶ X' ⊗ X` of the other pairing. -/
theorem leftMate_evaluation_twoSided :
    leftMate (X' ⊗ X) (X' ⊗ X) (𝟙_ C) (𝟙_ C) (ε_ X X') = η_ X' X := by
  symm
  apply CenterInduction.eq_leftMate_of_evaluation
  rw [ExactPairing.tensor_evaluation]
  have hu : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [hu]
  calc
    _ = 𝟙 _ ⊗≫ X' ◁ (X ◁ η_ X' X ⊗≫ ε_ X' X ▷ X) ⊗≫ ε_ X X' := by monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

/-- If the two traces agree on the endomorphisms of `X`, for a two-sided dual `X'`, they
agree on the endomorphisms of `X'`, with `X` as its two-sided dual. -/
theorem rightTrace_eq_leftTrace_dual
    (h : ∀ f : X ⟶ X, rightTrace X X' f = leftTrace X X' f) (g : X' ⟶ X') :
    rightTrace X' X g = leftTrace X' X g := by
  have h1 : rightTrace X' X g = leftTrace X X' (leftMate X' X X' X g) := by
    rw [← rightTrace_rightMate X X' (leftMate X' X X' X g), rightMate_leftMate]
  have h2 : leftTrace X' X g = rightTrace X X' (rightMate X' X X' X g) := by
    rw [← leftTrace_leftMate X X' (rightMate X' X X' X g), leftMate_rightMate]
  have h3 : rightMate X' X X' X g =
      SquaredNorm.twist X X' X X' (leftMate X' X X' X g) := by
    unfold SquaredNorm.twist
    rw [rightMate_leftMate]
  have h4 := SquaredNorm.leftTrace_comp X X' X X' (leftMate X' X X' X g) (𝟙 X)
  rw [Category.id_comp, Category.comp_id] at h4
  rw [h1, h2, h, h3, ← h4]

end TwoSided

namespace SphericalCover

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The dual of an object of the spherical cover: the two-sided dual, with the underlying
object as its two-sided dual and the two pairings exchanged. -/
def dualObj (A : SphericalCover C) : SphericalCover C where
  obj := A.dual
  dual := A.obj
  pairing := A.copairing
  copairing := A.pairing
  balanced := rightTrace_eq_leftTrace_dual A.obj A.dual A.balanced

/-- The coevaluation of an object of the spherical cover with its dual. -/
def coev (A : SphericalCover C) : 𝟙_ (SphericalCover C) ⟶ A ⊗ dualObj A :=
  ⟨η_ A.obj A.dual, (rightMate_coevaluation_twoSided A.obj A.dual).trans
    (leftMate_coevaluation_twoSided A.obj A.dual).symm⟩

/-- The evaluation of an object of the spherical cover with its dual. -/
def ev (A : SphericalCover C) : dualObj A ⊗ A ⟶ 𝟙_ (SphericalCover C) :=
  ⟨ε_ A.obj A.dual, (rightMate_evaluation_twoSided A.obj A.dual).trans
    (leftMate_evaluation_twoSided A.obj A.dual).symm⟩

instance instExactPairing (A : SphericalCover C) : ExactPairing A (dualObj A) where
  coevaluation' := coev A
  evaluation' := ev A
  coevaluation_evaluation' := hom_ext (ExactPairing.coevaluation_evaluation A.obj A.dual)
  evaluation_coevaluation' := hom_ext (ExactPairing.evaluation_coevaluation A.obj A.dual)

instance instExactPairingDual (A : SphericalCover C) : ExactPairing (dualObj A) A :=
  instExactPairing (dualObj A)

instance instRigidCategory : RigidCategory (SphericalCover C) where
  rightDual A := ⟨dualObj A⟩
  leftDual A := ⟨dualObj A⟩

/-- The underlying morphism of the mate of a morphism of the spherical cover is the mate of
the underlying morphism. -/
theorem rightAdjointMate_hom {A B : SphericalCover C} (f : A ⟶ B) :
    (fᘁ).hom = rightMate A.obj A.dual B.obj B.dual f.hom :=
  rfl

/-- The underlying morphism of the double mate of a morphism of the spherical cover is the
underlying morphism: the two mates of the latter agree. -/
theorem rightAdjointMate_rightAdjointMate_hom {A B : SphericalCover C} (f : A ⟶ B) :
    ((fᘁ)ᘁ).hom = f.hom :=
  (matesAgree_iff_twist (X := A.obj) (X' := A.dual) (Y := B.obj) (Y' := B.dual) f.hom).1 f.agree

/-- The comparison of the dual of a tensor product with the tensor product of the duals has
the identity as underlying morphism. -/
theorem rightDualTensorIso_hom_hom (A B : SphericalCover C) :
    (rightDualTensorIso A B).hom.hom = 𝟙 (B.dual ⊗ A.dual) := by
  change rightMate (A.obj ⊗ B.obj) (B.dual ⊗ A.dual) (A.obj ⊗ B.obj) (B.dual ⊗ A.dual)
    (𝟙 (A.obj ⊗ B.obj)) = 𝟙 (B.dual ⊗ A.dual)
  exact CenterInduction.rightMate_id _ _

/-- The canonical comparison of double duals of a tensor product has the identity as
underlying morphism. -/
theorem doubleDualTensorHom_hom (A B : SphericalCover C) :
    (doubleDualTensorHom A B).hom = 𝟙 (A.obj ⊗ B.obj) := by
  have h1 : (rightDualTensorIso A B).inv.hom = 𝟙 (B.dual ⊗ A.dual) := by
    have h := congrArg Hom.hom (rightDualTensorIso A B).hom_inv_id
    rw [comp_hom, rightDualTensorIso_hom_hom] at h
    exact (Category.id_comp _).symm.trans h
  have h2 : (rightAdjointMate (rightDualTensorIso A B).inv).hom = 𝟙 (A.obj ⊗ B.obj) := by
    rw [rightAdjointMate_hom]
    have h3 := CenterInduction.rightMate_id (B.dual ⊗ A.dual) (A.obj ⊗ B.obj)
    rw [← h1] at h3
    exact h3
  unfold doubleDualTensorHom
  rw [comp_hom, h2]
  exact (Category.id_comp _).trans (rightDualTensorIso_hom_hom (dualObj B) (dualObj A))

instance instPivotalCategory : PivotalCategoryB (SphericalCover C) where
  pivotalIso A := Iso.refl A
  pivotalIso_naturality {A B} f := hom_ext (by
    change f.hom ≫ 𝟙 B.obj = 𝟙 A.obj ≫ ((fᘁ)ᘁ).hom
    exact (Category.comp_id f.hom).trans
      ((rightAdjointMate_rightAdjointMate_hom f).symm.trans (Category.id_comp _).symm))
  pivotalIso_tensor A B := hom_ext (by
    change 𝟙 (A.obj ⊗ B.obj) ≫ (doubleDualTensorHom A B).hom = 𝟙 A.obj ⊗ₘ 𝟙 B.obj
    exact (Category.id_comp _).trans
      ((doubleDualTensorHom_hom A B).trans (id_tensorHom_id A.obj B.obj).symm))

/-- The underlying morphism of the left trace of an endomorphism of the spherical cover is the
left trace of the underlying morphism. -/
theorem leftTrace_hom {A : SphericalCover C} (f : A ⟶ A) :
    (PivotalCategoryB.leftTrace f).hom = leftTrace A.obj A.dual f.hom := by
  change η_ A.dual A.obj ≫ A.dual ◁ (𝟙 A.obj ≫ f.hom) ≫ ε_ A.obj A.dual = _
  rw [Category.id_comp]
  rfl

/-- The underlying morphism of the right trace of an endomorphism of the spherical cover is
the right trace of the underlying morphism. -/
theorem rightTrace_hom {A : SphericalCover C} (f : A ⟶ A) :
    (PivotalCategoryB.rightTrace f).hom = rightTrace A.obj A.dual f.hom := by
  change η_ A.obj A.dual ≫ (f.hom ≫ 𝟙 A.obj) ▷ A.dual ≫ ε_ A.dual A.obj = _
  rw [Category.comp_id]
  rfl

instance instIsSpherical : IsSpherical (SphericalCover C) where
  leftTrace_eq_rightTrace {A} f := hom_ext (by
    rw [leftTrace_hom, rightTrace_hom, A.balanced])

end SphericalCover

end TensorCat
