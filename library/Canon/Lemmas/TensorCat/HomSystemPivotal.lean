import Canon.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.HomSystem
import Canon.Lemmas.TensorCat.VecTrace

/-!
# Pivotal structures on the category of a system of morphism spaces

The category `H.Cat` of a system of morphism spaces indexed by a group is right rigid, and the
double dual of the object `a` is the object `-(-a) = a`. A family of units `χ a` of `S` with
`χ (a + b) = χ a * χ b`, lying in `hom a a` with their inverses and commuting with the
morphisms, is a pivotal structure (`TensorCat.HomSystem.pivotalOfUnits`): the left trace of
`f : a ⟶ a` has value `(χ a)⁻¹ * f` and the right trace has value `χ a * f`. The family
`χ = 1` is the standard pivotal structure, an instance; with it both traces of `f` have the
value of `f`, and the category is spherical.
-/

namespace TensorCat

namespace HomSystem

open CategoryTheory MonoidalCategory

universe u₁ u₂ u₃

variable {k : Type u₁} [CommRing k] {S : Type u₂} [CommRing S] [Algebra k S]
  {A : Type u₃} [AddGroup A] {H : HomSystem k S A}

theorem tensor_evaluation_val (X Y : H.Cat) :
    (ε_ (X ⊗ Y) ((Yᘁ : H.Cat) ⊗ (Xᘁ : H.Cat))).1 = 1 := by
  rw [tensor_evaluation_eq]
  simp

@[simp] theorem rightDualTensorIso_inv_val (X Y : H.Cat) :
    (rightDualTensorIso X Y).inv.1 = 1 := by
  rw [rightDualTensorIso_inv_eq]
  simp [tensor_evaluation_val]

@[simp] theorem rightDualTensorIso_hom_val (X Y : H.Cat) :
    (rightDualTensorIso X Y).hom.1 = 1 := by
  have h := congrArg Subtype.val (rightDualTensorIso X Y).hom_inv_id
  rw [comp_val, rightDualTensorIso_inv_val, mul_one] at h
  exact h

@[simp] theorem doubleDualTensorHom_val (X Y : H.Cat) : (doubleDualTensorHom X Y).1 = 1 := by
  simp [doubleDualTensorHom]

/-- The isomorphism from an object to its double dual whose value is a unit `u` of `S` lying
in the endomorphisms of the object together with its inverse. -/
def doubleDualIso (X : H.Cat) (u : Sˣ) (hu : (u : S) ∈ H.hom X.as X.as)
    (hu' : ((u⁻¹ : Sˣ) : S) ∈ H.hom X.as X.as) : X ≅ ((Xᘁ : H.Cat)ᘁ : H.Cat) where
  hom := ⟨u, by
    change (u : S) ∈ H.hom X.as (- -X.as)
    rwa [neg_neg]⟩
  inv := ⟨(u⁻¹ : Sˣ), by
    change ((u⁻¹ : Sˣ) : S) ∈ H.hom (- -X.as) X.as
    rwa [neg_neg]⟩
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

/-- The pivotal structure given by a multiplicative family of units `χ a` of `S`: the pivotal
isomorphism of the object `a` has value `χ a`. -/
@[reducible] def pivotalOfUnits (χ : A → Sˣ) (hmul : ∀ a b, χ (a + b) = χ a * χ b)
    (hmem : ∀ a, (χ a : S) ∈ H.hom a a) (hinv : ∀ a, (((χ a)⁻¹ : Sˣ) : S) ∈ H.hom a a)
    (hnat : ∀ {a b : A} {x : S}, x ∈ H.hom a b → x * χ b = χ a * x) : PivotalCategoryB H.Cat where
  pivotalIso X := doubleDualIso X (χ X.as) (hmem X.as) (hinv X.as)
  pivotalIso_naturality f := hom_ext (by
    change f.1 * (χ _ : S) = (χ _ : S) * ((fᘁ)ᘁ).1
    rw [rightAdjointMate_val, rightAdjointMate_val]
    exact hnat f.2)
  pivotalIso_tensor X Y := hom_ext (by
    change (χ (X.as + Y.as) : S) * (doubleDualTensorHom X Y).1 = (χ X.as : S) * (χ Y.as : S)
    rw [doubleDualTensorHom_val, mul_one, hmul, Units.val_mul])

section Units

variable (χ : A → Sˣ) (hmul : ∀ a b, χ (a + b) = χ a * χ b)
  (hmem : ∀ a, (χ a : S) ∈ H.hom a a) (hinv : ∀ a, (((χ a)⁻¹ : Sˣ) : S) ∈ H.hom a a)
  (hnat : ∀ {a b : A} {x : S}, x ∈ H.hom a b → x * χ b = χ a * x)

/-- The left trace for the pivotal structure of a family of units: `(χ a)⁻¹ * f`. -/
theorem leftTrace_pivotalOfUnits_val {X : H.Cat} (f : X ⟶ X) :
    (@PivotalCategoryB.leftTrace _ _ _ _ (pivotalOfUnits χ hmul hmem hinv hnat) X f).1 =
      (((χ X.as)⁻¹ : Sˣ) : S) * f.1 := by
  change (η_ (Xᘁ : H.Cat) ((Xᘁ : H.Cat)ᘁ : H.Cat)).1 *
    ((((χ X.as)⁻¹ : Sˣ) : S) * f.1 * (ε_ X (Xᘁ : H.Cat)).1) = _
  simp

/-- The right trace for the pivotal structure of a family of units: `χ a * f`. -/
theorem rightTrace_pivotalOfUnits_val {X : H.Cat} (f : X ⟶ X) :
    (@PivotalCategoryB.rightTrace _ _ _ _ (pivotalOfUnits χ hmul hmem hinv hnat) X f).1 =
      (χ X.as : S) * f.1 := by
  change (η_ X (Xᘁ : H.Cat)).1 *
    (f.1 * (χ X.as : S) * (ε_ (Xᘁ : H.Cat) ((Xᘁ : H.Cat)ᘁ : H.Cat)).1) = _
  simp [mul_comm]

end Units

/-- The standard pivotal structure: the pivotal isomorphisms have value `1`. -/
instance pivotalCategory : PivotalCategoryB H.Cat :=
  pivotalOfUnits (fun _ => 1) (fun _ _ => (mul_one 1).symm) (fun a => H.one_mem a)
    (fun a => by simpa using H.one_mem a) (fun {_ _ x} _ => by simp)

@[simp] theorem pivotalIso_hom_val (X : H.Cat) : (PivotalCategoryB.pivotalIso X).hom.1 = 1 := rfl

@[simp] theorem pivotalIso_inv_val (X : H.Cat) : (PivotalCategoryB.pivotalIso X).inv.1 = 1 := by
  change (((1 : Sˣ)⁻¹ : Sˣ) : S) = 1
  simp

/-- For the standard pivotal structure the left trace of `f` has the value of `f`. -/
@[simp] theorem leftTrace_val {X : H.Cat} (f : X ⟶ X) : (PivotalCategoryB.leftTrace f).1 = f.1 := by
  simp [PivotalCategoryB.leftTrace]

/-- For the standard pivotal structure the right trace of `f` has the value of `f`. -/
@[simp] theorem rightTrace_val {X : H.Cat} (f : X ⟶ X) :
    (PivotalCategoryB.rightTrace f).1 = f.1 := by
  simp [PivotalCategoryB.rightTrace]

/-- With its standard pivotal structure the category of a system of morphism spaces is
spherical. -/
instance isSpherical : IsSpherical H.Cat where
  leftTrace_eq_rightTrace f := hom_ext (by simp)

end HomSystem

end TensorCat
