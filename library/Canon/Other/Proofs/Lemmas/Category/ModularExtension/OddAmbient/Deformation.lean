import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Coefficients
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Product
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# The deformed structure on the extension by the odd objects

The extension keeps the abelian category of the objects of an odd ambient made of objects coming
from `B` and odd ones. Its associator, braiding, twist and pairings are those of the ambient
category, scaled on odd parts by the coefficients.

## Main definitions

* `Canon.OddAmbient.Coefficients.Extension`: the category of the extension.
* `Canon.OddAmbient.Coefficients.assocHom`, `Canon.OddAmbient.Coefficients.assocInv`: its
  associator.
* `Canon.OddAmbient.Coefficients.braidHom`, `Canon.OddAmbient.Coefficients.braidInv`: its braiding.
* `Canon.OddAmbient.Coefficients.twistHom`, `Canon.OddAmbient.Coefficients.twistInv`: its twist.
* `Canon.OddAmbient.Coefficients.coev`, `Canon.OddAmbient.Coefficients.eval`: its pairings.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

/-- The endomorphism multiplying the odd part of an object by a scalar. -/
def oddScale (z : ℂ) (X : A.carrier) : X ⟶ X :=
  𝟙 X + (z - 1) • A.oddProj X

/-- The endomorphism multiplying the product of the odd parts of two objects by a scalar. -/
def oddScale₂ (z : ℂ) (X Y : A.carrier) : X ⊗ Y ⟶ X ⊗ Y :=
  𝟙 _ + (z - 1) • (A.oddProj X ⊗ₘ A.oddProj Y)

/-- The endomorphism multiplying the product of the odd parts of three objects by a scalar. -/
def oddScale₃ (z : ℂ) (X Y W : A.carrier) : (X ⊗ Y) ⊗ W ⟶ (X ⊗ Y) ⊗ W :=
  𝟙 _ + (z - 1) • ((A.oddProj X ⊗ₘ A.oddProj Y) ⊗ₘ A.oddProj W)

@[reassoc]
theorem oddScale_naturality (z : ℂ) {X Y : A.carrier} (f : X ⟶ Y) :
    A.oddScale z X ≫ f = f ≫ A.oddScale z Y := by
  simp [oddScale, A.oddProj_naturality]

@[reassoc]
theorem oddScale₂_naturality (z : ℂ) {X X' Y Y' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') :
    A.oddScale₂ z X Y ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ A.oddScale₂ z X' Y' := by
  simp only [oddScale₂, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    A.oddProj_naturality]

@[reassoc]
theorem oddScale₃_naturality (z : ℂ) {X X' Y Y' W W' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : W ⟶ W') :
    A.oddScale₃ z X Y W ≫ ((f ⊗ₘ g) ⊗ₘ h) = ((f ⊗ₘ g) ⊗ₘ h) ≫ A.oddScale₃ z X' Y' W' := by
  simp only [oddScale₃, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    A.oddProj_naturality]

theorem oddScale_of_prop (z : ℂ) {X : A.carrier} (hX : A.even.prop X) :
    A.oddScale z X = 𝟙 X := by
  simp [oddScale, A.oddProj_of_prop hX]

theorem oddScale_of_isOdd (z : ℂ) {X : A.carrier} (hX : A.IsOdd X) :
    A.oddScale z X = z • 𝟙 X := by
  simp [oddScale, A.oddProj_of_isOdd hX, sub_smul]

theorem oddScale₂_of_isOdd (z : ℂ) {X Y : A.carrier} (hX : A.IsOdd X) (hY : A.IsOdd Y) :
    A.oddScale₂ z X Y = z • 𝟙 _ := by
  simp [oddScale₂, A.oddProj_of_isOdd hX, A.oddProj_of_isOdd hY, sub_smul]

theorem oddScale₂_of_even_left (z : ℂ) {X : A.carrier} (hX : A.even.prop X) (Y : A.carrier) :
    A.oddScale₂ z X Y = 𝟙 _ := by
  simp [oddScale₂, A.oddProj_of_prop hX]

theorem oddScale₂_of_even_right (z : ℂ) (X : A.carrier) {Y : A.carrier} (hY : A.even.prop Y) :
    A.oddScale₂ z X Y = 𝟙 _ := by
  simp [oddScale₂, A.oddProj_of_prop hY]

theorem oddScale₃_of_isOdd (z : ℂ) {X Y W : A.carrier} (hX : A.IsOdd X) (hY : A.IsOdd Y)
    (hW : A.IsOdd W) : A.oddScale₃ z X Y W = z • 𝟙 _ := by
  simp [oddScale₃, A.oddProj_of_isOdd hX, A.oddProj_of_isOdd hY, A.oddProj_of_isOdd hW, sub_smul]

theorem oddScale₃_of_even (z : ℂ) {X Y W : A.carrier}
    (h : A.even.prop X ∨ A.even.prop Y ∨ A.even.prop W) : A.oddScale₃ z X Y W = 𝟙 _ := by
  rcases h with h | h | h <;> simp [oddScale₃, A.oddProj_of_prop h]

theorem dagger_oddScale₂ (z : ℂ) (X Y : A.carrier) :
    A.unitary.dagger (A.oddScale₂ z X Y) = A.oddScale₂ (conj z) X Y := by
  simp [oddScale₂, A.unitary.dagger_add, A.unitary.dagger_smul, A.unitary.dagger_tensorHom,
    A.dagger_oddProj, A.unitary.toMonoidalUnitaryStructure.dagger_id']

theorem dagger_oddScale₃ (z : ℂ) (X Y W : A.carrier) :
    A.unitary.dagger (A.oddScale₃ z X Y W) = A.oddScale₃ (conj z) X Y W := by
  simp only [oddScale₃, A.unitary.dagger_add, A.unitary.dagger_smul, A.unitary.dagger_tensorHom,
    A.dagger_oddProj, A.unitary.toMonoidalUnitaryStructure.dagger_id', map_sub, map_one]

namespace Coefficients

variable {A} (K : A.Coefficients)

/-- The category of the extension. -/
@[nolint unusedArguments]
def Extension (_K : A.Coefficients) : Type u :=
  A.inExtension.FullSubcategory

instance : Category.{v} K.Extension :=
  inferInstanceAs (Category A.inExtension.FullSubcategory)

instance : Abelian K.Extension :=
  inferInstanceAs (Abelian A.inExtension.FullSubcategory)

instance : Linear ℂ K.Extension :=
  inferInstanceAs (Linear ℂ A.inExtension.FullSubcategory)

/-- An object of the extension from one of the ambient category. -/
abbrev ofObj (X : A.carrier) (hX : A.inExtension X) : K.Extension :=
  ⟨X, hX⟩

/-- A morphism of the extension from one of the ambient category. -/
abbrev homMk {X Y : K.Extension} (f : X.obj ⟶ Y.obj) : X ⟶ Y :=
  ObjectProperty.homMk f

theorem hom_ext {X Y : K.Extension} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  ObjectProperty.hom_ext _ h

/-- The scalar of the associator on three odd objects. -/
def assocScalar : ℂ :=
  ((Real.sqrt K.ratio)⁻¹ : ℝ)

theorem assocScalar_mul_self : K.assocScalar * K.assocScalar * K.ratio = 1 := by
  have h : Real.sqrt K.ratio * Real.sqrt K.ratio = K.ratio :=
    Real.mul_self_sqrt K.ratio_pos.le
  have h0 : (Real.sqrt K.ratio : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 K.ratio_pos)
  rw [assocScalar, Complex.ofReal_inv]
  field_simp
  exact_mod_cast h.symm.trans (by ring)

theorem conj_assocScalar : conj K.assocScalar = K.assocScalar :=
  Complex.conj_ofReal _

theorem assocScalar_ne_zero : K.assocScalar ≠ 0 :=
  Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 K.ratio_pos))

theorem phase_mul_conj : K.phase * conj K.phase = 1 := by
  rw [Complex.mul_conj', K.norm_phase]
  norm_num

/-- The associator of the extension. -/
def assocHom (X Y W : A.carrier) :
    A.prodObj (A.prodObj X Y) W ⟶ A.prodObj X (A.prodObj Y W) :=
  A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W ≫ A.oddScale₃ K.assocScalar X Y W ≫
    (α_ X Y W).hom ≫ X ◁ A.prodπ Y W ≫ A.prodπ X (A.prodObj Y W)

/-- The inverse of the associator of the extension. -/
def assocInv (X Y W : A.carrier) :
    A.prodObj X (A.prodObj Y W) ⟶ A.prodObj (A.prodObj X Y) W :=
  A.prodι X (A.prodObj Y W) ≫ X ◁ A.prodι Y W ≫ (α_ X Y W).inv ≫
    A.oddScale₃ K.assocScalar X Y W ≫ A.prodπ X Y ▷ W ≫ A.prodπ (A.prodObj X Y) W

/-- The left unitor of the extension. -/
def leftUnitorHom (_K : A.Coefficients) (X : A.carrier) :
    A.prodObj (𝟙_ A.carrier) X ⟶ X :=
  A.prodι (𝟙_ A.carrier) X ≫ (λ_ X).hom

/-- The right unitor of the extension. -/
def rightUnitorHom (_K : A.Coefficients) (X : A.carrier) :
    A.prodObj X (𝟙_ A.carrier) ⟶ X :=
  A.prodι X (𝟙_ A.carrier) ≫ (ρ_ X).hom

/-- The braiding of the extension. -/
def braidHom (X Y : A.carrier) : A.prodObj X Y ⟶ A.prodObj Y X :=
  A.prodι X Y ≫ A.oddScale₂ K.phase X Y ≫ (β_ X Y).hom ≫ A.prodπ Y X

/-- The inverse of the braiding of the extension. -/
def braidInv (X Y : A.carrier) : A.prodObj Y X ⟶ A.prodObj X Y :=
  A.prodι Y X ≫ (β_ X Y).inv ≫ A.oddScale₂ (conj K.phase) X Y ≫ A.prodπ X Y

/-- The twist of the extension. -/
def twistHom (X : A.carrier) : X ⟶ X :=
  (RibbonCategory.twist X).hom ≫ A.oddScale (conj K.phase) X

/-- The inverse of the twist of the extension. -/
def twistInv (X : A.carrier) : X ⟶ X :=
  A.oddScale K.phase X ≫ (RibbonCategory.twist X).inv

/-- The coevaluation of the extension. -/
def coev (_K : A.Coefficients) (X : A.carrier) :
    𝟙_ A.carrier ⟶ A.prodObj X (Xᘁ : A.carrier) :=
  η_ X (Xᘁ : A.carrier) ≫ A.prodπ X (Xᘁ : A.carrier)

/-- The evaluation of the extension. -/
def eval (X : A.carrier) : A.prodObj (Xᘁ : A.carrier) X ⟶ 𝟙_ A.carrier :=
  A.prodι (Xᘁ : A.carrier) X ≫ A.oddScale K.assocScalar⁻¹ (Xᘁ : A.carrier) ▷ X ≫
    ε_ X (Xᘁ : A.carrier)

end Coefficients

end OddAmbient

end Canon

end
