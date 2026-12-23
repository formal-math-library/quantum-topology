/-
The grading of a modular category by the characters of its group of invertible objects.
-/
import Canon.Lemmas.FurtherTheory.SpinRefinable.BraidingCharacter
import Canon.Lemmas.FurtherTheory.SpinRefinable.Subgroup
import Canon.TensorCat.SpinRefinable

/-!
# The grading by the characters of the invertible objects

Let `C` be a braided fusion category over an algebraically closed field, for example a modular
category over `ℂ`, and `G` its group of invertible objects.  The double braidings with the objects
of `G` split `C` into full subcategories, one for each character of `G`.

## Main definitions and results

* `TensorCat.characterPart χ`: the objects of degree `χ`.
* `TensorCat.isCharacterObject_grading`: they make `C` a category graded by the characters of `G`,
  and the simple objects of degree `χ` are those with the character `χ`.
-/

open CategoryTheory Limits MonoidalCategory BraidedCategory FurtherTheory

namespace TensorCat

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The objects `X` of degree `χ`: the double braiding of `X` with the objects in `g` is the number
`χ (g)`, for every `g` in the group of invertible objects. -/
def characterPart (χ : InvertibleClasses C →* kˣ) : ObjectProperty C := fun X =>
  ∀ (g : InvertibleClasses C) (Z : C), toSkeleton Z = (g : Skeleton C) →
    (β_ Z X).hom ≫ (β_ X Z).hom = (χ g : k) • 𝟙 (Z ⊗ X)

/-- A simple object has degree `χ` exactly when its class has the character `χ`. -/
theorem isCharacterObject_iff_characterPart (χ : InvertibleClasses C →* kˣ) (X : C) [Simple X] :
    IsCharacterObject k χ (.mk X) ↔ characterPart χ X := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  refine ⟨fun h g Z hZ => doubleBraiding_of_iso (Iso.refl Z) e
    ((braidingCoefficient_eq_iff _ hZ _).1 (h g)), fun h g => ?_⟩
  have hg := toSkeleton_fromSkeleton_obj (g : Skeleton C)
  exact (braidingCoefficient_eq_iff _ hg _).2
    (doubleBraiding_of_iso (Iso.refl _) e.symm (h g _ hg))

/-- There are no morphisms between objects of different degrees. -/
theorem eq_zero_of_characterPart {χ ψ : InvertibleClasses C →* kˣ} (h : χ ≠ ψ) {X Y : C}
    (hX : characterPart χ X) (hY : characterPart ψ Y) (f : X ⟶ Y) : f = 0 := by
  obtain ⟨g, hg⟩ := not_forall.1 fun h' => h (MonoidHom.ext h')
  have hZ := toSkeleton_fromSkeleton_obj (g : Skeleton C)
  set Z := (fromSkeleton C).obj (g : Skeleton C)
  have h1 := doubleBraiding_naturality_right Z f
  rw [← Category.assoc (β_ Z X).hom, hX g Z hZ, hY g Z hZ, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, ← sub_eq_zero, ← sub_smul] at h1
  have h2 : Z ◁ f = 0 := (smul_eq_zero.1 h1).resolve_left fun h =>
    hg (Units.ext (sub_eq_zero.1 h).symm)
  obtain ⟨Z', ⟨e⟩, ⟨e'⟩⟩ := (exists_exactPairing_isIso_iff Z).1 (isInvertible_fromSkeleton g)
  have := isEquivalence_tensorLeft_of_tensorIso e e'
  exact (tensorLeft Z).zero_of_map_zero f h2

variable [IsFusion k C]

/-- The dual of an object of degree `χ` has degree `χ⁻¹`. -/
theorem characterPart_dual {χ : InvertibleClasses C →* kˣ} {X X' : C} [ExactPairing X X']
    (h : characterPart χ X) : characterPart χ⁻¹ X' := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  intro g Z hZ
  have h1 : Z ◁ ε_ X X' = (χ g : k) • ((α_ Z X' X).inv ≫
      ((β_ Z X').hom ≫ (β_ X' Z).hom) ▷ X ≫ (α_ Z X' X).hom ≫ Z ◁ ε_ X X') := by
    have h2 := doubleBraiding_naturality_right Z (ε_ X X')
    rw [braiding_tensor_right_hom, braiding_tensor_left_hom] at h2
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h2
    rw [← whiskerLeft_comp_assoc, h g Z hZ] at h2
    simpa [MonoidalLinear.whiskerLeft_smul] using h2
  have h3 : ((β_ Z X').hom ≫ (β_ X' Z).hom) ▷ X ≫ (α_ Z X' X).hom ≫ Z ◁ ε_ X X' =
      ((χ g)⁻¹ : k) • ((α_ Z X' X).hom ≫ Z ◁ ε_ X X') := by
    conv_rhs => rw [h1]
    simp [smul_smul]
  refine (tensorRightHomEquiv (Z ⊗ X') X X' Z).symm.injective ?_
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  rw [reassoc_of% h3]
  simp

/-- **The characters of the invertible objects grade the category.**  Every object is a direct sum
of objects that have a degree, and there are no morphisms between objects of different degrees.  The
degree of a tensor product is the product of the degrees, the unit object has degree `1`, and the
dual of an object of degree `χ` has degree `χ⁻¹`.  The simple objects of degree `χ` are those whose
class has the character `χ`. -/
theorem isCharacterObject_grading [IsAlgClosed k] :
    (∀ (χ : InvertibleClasses C →* kˣ) (X : C) [Simple X],
      IsCharacterObject k χ (.mk X) ↔ characterPart χ X) ∧
    (∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S), Nonempty b.IsBilimit ∧
      Nonempty (X ≅ b.pt) ∧ ∀ i, ∃ χ : InvertibleClasses C →* kˣ, characterPart χ (S i)) ∧
    (∀ χ ψ : InvertibleClasses C →* kˣ, χ ≠ ψ → ∀ X Y : C, characterPart χ X →
      characterPart ψ Y → ∀ f : X ⟶ Y, f = 0) ∧
    (∀ (χ ψ : InvertibleClasses C →* kˣ) (X Y : C), characterPart χ X → characterPart ψ Y →
      characterPart (χ * ψ) (X ⊗ Y)) ∧
    characterPart (1 : InvertibleClasses C →* kˣ) (𝟙_ C) ∧
    ∀ (χ : InvertibleClasses C →* kˣ) (X X' : C) [ExactPairing X X'], characterPart χ X →
      characterPart χ⁻¹ X' := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  refine ⟨fun χ X _ => isCharacterObject_iff_characterPart χ X, fun X => ?_,
    fun χ ψ h X Y hX hY => eq_zero_of_characterPart h hX hY, fun χ ψ X Y hX hY g Z hZ => ?_,
    fun g Z hZ => ?_, fun χ X X' _ => characterPart_dual⟩
  · obtain ⟨n, S, b, hS, hb, hX⟩ := IsSemisimple.isSemisimpleObject X
    refine ⟨n, S, b, hb, hX, fun i => ⟨braidingCharacter k (.mk (S i)),
      (isCharacterObject_iff_characterPart _ _).1 fun g => ?_⟩⟩
    have hg := toSkeleton_fromSkeleton_obj (g : Skeleton C)
    exact (braidingCoefficient_eq_iff _ hg _).2 (braidingCharacter_spec k _ hg)
  · rw [doubleBraiding_tensor_right_of_smul (hX g Z hZ) (hY g Z hZ)]
    simp
  · simp

end TensorCat
