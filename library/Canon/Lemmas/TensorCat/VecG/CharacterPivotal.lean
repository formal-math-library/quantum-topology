/-
Pivotal structures of graded vector spaces twisted by a character of the group.
-/
import Canon.Lemmas.TensorCat.VecG.Pivotal

/-!
# The pivotal structures of `Vec_G^ω` twisted by a character

Let `χ : G →* kˣ` be a character of the group `G`.  Multiplying the basis vectors of degree `g`
by `χ g` is a monoidal automorphism of the identity functor of `TensorCat.VecG k ω`, and its
composite with the canonical pivotal structure is again a pivotal structure,
`TensorCat.VecG.characterPivotal χ`.  For this structure the right trace of an endomorphism
`f` is `∑ i, χ (deg i) * f i i` and its left trace is `∑ i, (χ (deg i))⁻¹ * f i i`; the
one-dimensional object `δ_g` has right dimension `χ g` and left dimension `(χ g)⁻¹`.  So the
twisted structure is spherical exactly when `χ` takes its values among the square roots of `1`.

It is a definition and not an instance: the canonical structure is the instance.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The automorphism of an object of `Vec_G^ω` given by a character `χ` of `G`: the basis
vector `i` is multiplied by the value of `χ` at the degree of `i`. -/
def characterAut (χ : G →* kˣ) (X : VecG k ω) : X ≅ X :=
  monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X) fun i => χ (X.deg i)

/-- The matrix of the automorphism of a character is diagonal, with the values of the
character at the degrees on the diagonal. -/
theorem mat_characterAut_hom (χ : G →* kˣ) (X : VecG k ω) (i j : X.ι) :
    mat (characterAut χ X).hom i j = if i = j then (χ (X.deg i) : k) else 0 :=
  rfl

/-- The matrix of the inverse of the automorphism of a character is diagonal, with the inverses
of the values of the character at the degrees on the diagonal. -/
theorem mat_characterAut_inv (χ : G →* kˣ) (X : VecG k ω) (i j : X.ι) :
    mat (characterAut χ X).inv i j = if i = j then (((χ (X.deg i))⁻¹ : kˣ) : k) else 0 :=
  rfl

/-- The automorphisms of a character commute with every morphism: a morphism has no entry
between basis vectors of different degrees. -/
theorem characterAut_hom_naturality (χ : G →* kˣ) {X Y : VecG k ω} (f : X ⟶ Y) :
    f ≫ (characterAut χ Y).hom = (characterAut χ X).hom ≫ f := by
  refine hom_ext fun i j => ?_
  rw [characterAut, characterAut, monoIso_hom, monoIso_hom, mat_comp_mono, mat_mono_comp,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply, mul_comm]
  by_cases h : X.deg i = Y.deg j
  · rw [h]
  · rw [mat_eq_zero f h, mul_zero, mul_zero]

/-- The automorphism of a character on a tensor product is the tensor product of the
automorphisms: a character is multiplicative. -/
theorem characterAut_hom_tensor (χ : G →* kˣ) (X Y : VecG k ω) :
    (characterAut χ (X ⊗ Y)).hom = (characterAut χ X).hom ⊗ₘ (characterAut χ Y).hom := by
  rw [characterAut, characterAut, characterAut, monoIso_hom, monoIso_hom, monoIso_hom,
    tensorHom_mono]
  refine mono_congr (fun _ => rfl) fun p => ?_
  change ((χ (X.deg p.1 * Y.deg p.2) : kˣ) : k) = (χ (X.deg p.1) : k) * (χ (Y.deg p.2) : k)
  rw [map_mul, Units.val_mul]

/-- The pivotal structure of `Vec_G^ω` twisted by a character `χ` of `G`: the pivotal
isomorphism of `X` is the canonical one preceded by the automorphism that multiplies the basis
vectors of degree `g` by `χ g`. -/
@[reducible] def characterPivotal (χ : G →* kˣ) : PivotalCategoryB (VecG k ω) where
  pivotalIso X := characterAut χ X ≪≫ PivotalCategoryB.pivotalIso X
  pivotalIso_naturality f := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, characterAut_hom_naturality,
      Category.assoc, PivotalCategoryB.pivotalIso_naturality, Category.assoc]
  pivotalIso_tensor X Y := by
    rw [Iso.trans_hom, Category.assoc, PivotalCategoryB.pivotalIso_tensor,
      characterAut_hom_tensor, tensorHom_comp_tensorHom]
    rfl

/-- The right trace of the twisted pivotal structure is the canonical right trace after the
automorphism of the character. -/
theorem characterPivotal_rightTrace_eq (χ : G →* kˣ) {X : VecG k ω} (f : X ⟶ X) :
    @PivotalCategoryB.rightTrace _ _ _ _ (characterPivotal χ) _ f =
      PivotalCategoryB.rightTrace (f ≫ (characterAut χ X).hom) := by
  change η_ _ _ ≫ (f ≫ (characterAut χ X).hom ≫ (PivotalCategoryB.pivotalIso X).hom) ▷ _ ≫
    ε_ _ _ = η_ _ _ ≫ ((f ≫ (characterAut χ X).hom) ≫ (PivotalCategoryB.pivotalIso X).hom) ▷ _ ≫
    ε_ _ _
  rw [Category.assoc]

/-- The left trace of the twisted pivotal structure is the canonical left trace after the
inverse of the automorphism of the character. -/
theorem characterPivotal_leftTrace_eq (χ : G →* kˣ) {X : VecG k ω} (f : X ⟶ X) :
    @PivotalCategoryB.leftTrace _ _ _ _ (characterPivotal χ) _ f =
      PivotalCategoryB.leftTrace ((characterAut χ X).inv ≫ f) := by
  change η_ _ _ ≫ _ ◁ (((PivotalCategoryB.pivotalIso X).inv ≫ (characterAut χ X).inv) ≫ f) ≫
    ε_ _ _ = η_ _ _ ≫ _ ◁ ((PivotalCategoryB.pivotalIso X).inv ≫ (characterAut χ X).inv ≫ f) ≫
    ε_ _ _
  rw [Category.assoc]

/-- For the pivotal structure twisted by `χ`, the right trace of an endomorphism `f` is the sum
of its diagonal entries weighted by the values of `χ` at the degrees. -/
theorem characterPivotal_rightTrace (χ : G →* kˣ) {X : VecG k ω} (f : X ⟶ X) :
    @PivotalCategoryB.rightTrace _ _ _ _ (characterPivotal χ) _ f =
      (∑ i, (χ (X.deg i) : k) * mat f i i) • 𝟙 (𝟙_ (VecG k ω)) := by
  rw [characterPivotal_rightTrace_eq, rightTrace_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, characterAut, monoIso_hom, mat_comp_mono, Equiv.refl_symm,
    Equiv.refl_apply, mul_comm]

/-- For the pivotal structure twisted by `χ`, the left trace of an endomorphism `f` is the sum
of its diagonal entries weighted by the inverses of the values of `χ` at the degrees. -/
theorem characterPivotal_leftTrace (χ : G →* kˣ) {X : VecG k ω} (f : X ⟶ X) :
    @PivotalCategoryB.leftTrace _ _ _ _ (characterPivotal χ) _ f =
      (∑ i, (((χ (X.deg i))⁻¹ : kˣ) : k) * mat f i i) • 𝟙 (𝟙_ (VecG k ω)) := by
  rw [characterPivotal_leftTrace_eq, leftTrace_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, characterAut, monoIso_inv, mat_mono_comp]
  rfl

/-- For the pivotal structure twisted by `χ`, the one-dimensional object `δ_g` has right
dimension `χ g`. -/
theorem characterPivotal_rightTrace_id_single (χ : G →* kˣ) (g : G) :
    @PivotalCategoryB.rightTrace _ _ _ _ (characterPivotal χ) _ (𝟙 (single k ω g)) =
      (χ g : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  rw [characterPivotal_rightTrace]
  congr 1
  refine (Fintype.sum_unique _).trans ?_
  rw [mat_id, Matrix.one_apply_eq, mul_one]

/-- For the pivotal structure twisted by `χ`, the one-dimensional object `δ_g` has left
dimension `(χ g)⁻¹`. -/
theorem characterPivotal_leftTrace_id_single (χ : G →* kˣ) (g : G) :
    @PivotalCategoryB.leftTrace _ _ _ _ (characterPivotal χ) _ (𝟙 (single k ω g)) =
      (((χ g)⁻¹ : kˣ) : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  rw [characterPivotal_leftTrace]
  congr 1
  refine (Fintype.sum_unique _).trans ?_
  rw [mat_id, Matrix.one_apply_eq, mul_one]

/-- The pivotal structure twisted by a character with values among the square roots of `1` is
spherical. -/
theorem isSpherical_characterPivotal_of_sq_eq_one (χ : G →* kˣ) (h : ∀ g, χ g * χ g = 1) :
    @IsSpherical (VecG k ω) _ _ _ (characterPivotal χ) := by
  refine @IsSpherical.mk _ _ _ _ (characterPivotal χ) fun {X} f => ?_
  rw [characterPivotal_leftTrace, characterPivotal_rightTrace]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inv_eq_of_mul_eq_one_right (h (X.deg i))]

end VecG

end TensorCat
