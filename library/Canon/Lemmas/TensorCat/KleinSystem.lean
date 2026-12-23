import Canon.Lemmas.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.ZMod.Basic

/-!
# Systems of objects indexed by the Klein four-group

Let `C` be a braided monoidal `k`-linear category and let `E`, `M` be objects with
isomorphisms `E ⊗ E ≅ 𝟙` and `M ⊗ M ≅ 𝟙` whose self-braidings are scalars `qE`, `qM` of
square one and whose double braiding is a scalar `b`.  This file builds from these data a
family of objects `x g`, indexed by the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`,
with isomorphisms `x g ⊗ x h ≅ x (g * h)` that are strictly associative and unital, and
computes the braiding in terms of these isomorphisms
(`TensorCat.exists_kleinSystem`).

The family is `x (p, q) = E ^ p ⊗ M ^ q`, where the powers `TensorCat.kleinPow` of an object
indexed by `ZMod 2` are the unit object and the object itself.

* The powers of `E` multiply by the unitors and the given isomorphism `E ⊗ E ≅ 𝟙`
  (`TensorCat.kleinMul`).  The only associativity constraint that is not an instance of
  coherence is the one on `E ⊗ E ⊗ E`, and it holds because the self-braiding of `E` is a
  scalar of square one (`TensorCat.klein_key`).
* The multiplication of the family interchanges the two middle factors by Mathlib's tensor
  strength `tensorμ` and multiplies the powers of `E` and of `M`
  (`TensorCat.kleinObjMul`).  Associativity and unitality of a tensor product of two
  multiplications are `TensorCat.klein_assoc_prod`, `TensorCat.klein_left_unit_prod` and
  `TensorCat.klein_right_unit_prod`.
* The braiding of two tensor products differs from the tensor product of the braidings by
  the double braiding of the first and the last factor
  (`TensorCat.braiding_tensor_comp_tensorμ`), whence the scalar
  `qE ^ (p p') * qM ^ (q q') * b ^ (p q')` (`TensorCat.klein_braiding_prod`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem klein_zmod_two_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p
  decide

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of two morphisms given by equalities of objects is given by an equality
of objects. -/
theorem klein_eqToHom_tensorHom {X X' Y Y' : C} (h : X = X') (h' : Y = Y') :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (by rw [h, h']) := by
  subst h
  subst h'
  simp

/-- The powers of an object `E`, indexed by `ZMod 2`: the unit object and `E`. -/
def kleinPow (E : C) : ZMod 2 → C
  | 0 => 𝟙_ C
  | 1 => E

/-- The multiplication isomorphisms of the powers of an object `E` with `E ⊗ E ≅ 𝟙`: the
unitors and the given isomorphism. -/
def kleinMul (E : C) (eE : E ⊗ E ≅ 𝟙_ C) :
    (p q : ZMod 2) → (kleinPow E p ⊗ kleinPow E q ≅ kleinPow E (p + q))
  | 0, 0 => λ_ (𝟙_ C)
  | 0, 1 => λ_ E
  | 1, 0 => ρ_ E
  | 1, 1 => eE

/-- The left unit law of the multiplication isomorphisms of the powers of `E`. -/
theorem kleinMul_zero_left (E : C) (eE : E ⊗ E ≅ 𝟙_ C) (p : ZMod 2) :
    (kleinMul E eE 0 p).hom = (λ_ (kleinPow E p)).hom ≫ eqToHom (by rw [zero_add]) := by
  rcases klein_zmod_two_cases p with rfl | rfl
  · show (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    rw [Category.comp_id]
  · show (λ_ E).hom = (λ_ E).hom ≫ 𝟙 _
    rw [Category.comp_id]

/-- The right unit law of the multiplication isomorphisms of the powers of `E`. -/
theorem kleinMul_zero_right (E : C) (eE : E ⊗ E ≅ 𝟙_ C) (p : ZMod 2) :
    (kleinMul E eE p 0).hom = (ρ_ (kleinPow E p)).hom ≫ eqToHom (by rw [add_zero]) := by
  rcases klein_zmod_two_cases p with rfl | rfl
  · show (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom ≫ 𝟙 _
    rw [Category.comp_id, unitors_equal]
  · show (ρ_ E).hom = (ρ_ E).hom ≫ 𝟙 _
    rw [Category.comp_id]

/-- The objects of the system indexed by the Klein four-group: the tensor product of a power
of `E` and a power of `M`. -/
def kleinObj (E M : C) (g : Multiplicative (ZMod 2 × ZMod 2)) : C :=
  kleinPow E g.toAdd.1 ⊗ kleinPow M g.toAdd.2

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The tensor product of two associative multiplications, formed with the interchange of the
middle factors, is associative. -/
theorem klein_assoc_prod {X₁ X₂ X₃ X₁₂ X₂₃ X' X'' Y₁ Y₂ Y₃ Y₁₂ Y₂₃ Y' Y'' : C}
    (a₁₂ : X₁ ⊗ X₂ ⟶ X₁₂) (a₁₂₃ : X₁₂ ⊗ X₃ ⟶ X'') (a₂₃ : X₂ ⊗ X₃ ⟶ X₂₃)
    (a₁₂₃' : X₁ ⊗ X₂₃ ⟶ X') (s : X' ⟶ X'')
    (b₁₂ : Y₁ ⊗ Y₂ ⟶ Y₁₂) (b₁₂₃ : Y₁₂ ⊗ Y₃ ⟶ Y'') (b₂₃ : Y₂ ⊗ Y₃ ⟶ Y₂₃)
    (b₁₂₃' : Y₁ ⊗ Y₂₃ ⟶ Y') (t : Y' ⟶ Y'')
    (ha : a₁₂ ▷ X₃ ≫ a₁₂₃ = (α_ X₁ X₂ X₃).hom ≫ X₁ ◁ a₂₃ ≫ a₁₂₃' ≫ s)
    (hb : b₁₂ ▷ Y₃ ≫ b₁₂₃ = (α_ Y₁ Y₂ Y₃).hom ≫ Y₁ ◁ b₂₃ ≫ b₁₂₃' ≫ t) :
    (tensorμ X₁ Y₁ X₂ Y₂ ≫ (a₁₂ ⊗ₘ b₁₂)) ▷ (X₃ ⊗ Y₃) ≫ tensorμ X₁₂ Y₁₂ X₃ Y₃ ≫
        (a₁₂₃ ⊗ₘ b₁₂₃) =
      (α_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) (X₃ ⊗ Y₃)).hom ≫
        (X₁ ⊗ Y₁) ◁ (tensorμ X₂ Y₂ X₃ Y₃ ≫ (a₂₃ ⊗ₘ b₂₃)) ≫
          tensorμ X₁ Y₁ X₂₃ Y₂₃ ≫ (a₁₂₃' ⊗ₘ b₁₂₃') ≫ (s ⊗ₘ t) := by
  have h1 : (a₁₂ ⊗ₘ b₁₂) ▷ (X₃ ⊗ Y₃) ≫ tensorμ X₁₂ Y₁₂ X₃ Y₃ ≫ (a₁₂₃ ⊗ₘ b₁₂₃) =
      tensorμ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) X₃ Y₃ ≫ ((α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom) ≫
        ((X₁ ◁ a₂₃) ⊗ₘ (Y₁ ◁ b₂₃)) ≫ (a₁₂₃' ⊗ₘ b₁₂₃') ≫ (s ⊗ₘ t) := by
    rw [← Category.assoc, tensorμ_natural_left, Category.assoc, tensorHom_comp_tensorHom, ha, hb]
    simp only [tensorHom_comp_tensorHom]
  have h2 := tensor_associativity X₁ Y₁ X₂ Y₂ X₃ Y₃
  have h3 : (X₁ ⊗ Y₁) ◁ (a₂₃ ⊗ₘ b₂₃) ≫ tensorμ X₁ Y₁ X₂₃ Y₂₃ =
      tensorμ X₁ Y₁ (X₂ ⊗ X₃) (Y₂ ⊗ Y₃) ≫ ((X₁ ◁ a₂₃) ⊗ₘ (Y₁ ◁ b₂₃)) :=
    tensorμ_natural_right X₁ Y₁ a₂₃ b₂₃
  rw [comp_whiskerRight, Category.assoc, h1, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% h3, reassoc_of% h2]

/-- The tensor product of two left unit laws, formed with the interchange of the middle
factors, is a left unit law. -/
theorem klein_left_unit_prod {X X' Y Y' : C} (u : 𝟙_ C ⊗ X ⟶ X') (v : 𝟙_ C ⊗ Y ⟶ Y')
    (s : X ⟶ X') (t : Y ⟶ Y') (hu : u = (λ_ X).hom ≫ s) (hv : v = (λ_ Y).hom ≫ t) :
    (λ_ (𝟙_ C)).inv ▷ (X ⊗ Y) ≫ tensorμ (𝟙_ C) (𝟙_ C) X Y ≫ (u ⊗ₘ v) =
      (λ_ (X ⊗ Y)).hom ≫ (s ⊗ₘ t) := by
  rw [hu, hv, ← tensorHom_comp_tensorHom, tensor_left_unitality X Y]
  simp only [Category.assoc]

/-- The tensor product of two right unit laws, formed with the interchange of the middle
factors, is a right unit law. -/
theorem klein_right_unit_prod {X X' Y Y' : C} (u : X ⊗ 𝟙_ C ⟶ X') (v : Y ⊗ 𝟙_ C ⟶ Y')
    (s : X ⟶ X') (t : Y ⟶ Y') (hu : u = (ρ_ X).hom ≫ s) (hv : v = (ρ_ Y).hom ≫ t) :
    (X ⊗ Y) ◁ (λ_ (𝟙_ C)).inv ≫ tensorμ X Y (𝟙_ C) (𝟙_ C) ≫ (u ⊗ₘ v) =
      (ρ_ (X ⊗ Y)).hom ≫ (s ⊗ₘ t) := by
  rw [hu, hv, ← tensorHom_comp_tensorHom, tensor_right_unitality X Y]
  simp only [Category.assoc]

/-- The interchange of the two middle factors of a fourfold tensor product, as an
isomorphism: Mathlib's tensor strength `tensorμ` with its inverse `tensorδ`. -/
def kleinInterchangeIso (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂ ≅ (X₁ ⊗ Y₁) ⊗ X₂ ⊗ Y₂ where
  hom := tensorμ X₁ X₂ Y₁ Y₂
  inv := tensorδ X₁ X₂ Y₁ Y₂
  hom_inv_id := tensorμ_tensorδ X₁ X₂ Y₁ Y₂
  inv_hom_id := tensorδ_tensorμ X₁ X₂ Y₁ Y₂

/-- The multiplication isomorphisms of the system indexed by the Klein four-group: interchange
the middle factors, then multiply the powers of `E` and the powers of `M`. -/
def kleinObjMul (E M : C) (eE : E ⊗ E ≅ 𝟙_ C) (eM : M ⊗ M ≅ 𝟙_ C)
    (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    kleinObj E M g ⊗ kleinObj E M h ≅ kleinObj E M (g * h) :=
  kleinInterchangeIso _ _ _ _ ≪≫
    (kleinMul E eE g.toAdd.1 h.toAdd.1 ⊗ᵢ kleinMul M eM g.toAdd.2 h.toAdd.2)

end Braided

section BraidedLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The braiding law of the multiplication isomorphisms of the powers of an object `E` whose
self-braiding is the scalar `qE`: the scalar is `qE` on the pair `(1, 1)` and `1` otherwise. -/
theorem kleinMul_braiding (E : C) (eE : E ⊗ E ≅ 𝟙_ C) (qE : k)
    (hE : (β_ E E).hom = qE • 𝟙 (E ⊗ E)) (p p' : ZMod 2) :
    (β_ (kleinPow E p) (kleinPow E p')).hom ≫ (kleinMul E eE p' p).hom =
      (if p = 1 ∧ p' = 1 then qE else 1) •
        ((kleinMul E eE p p').hom ≫ eqToHom (by rw [add_comm])) := by
  rcases klein_zmod_two_cases p with rfl | rfl <;> rcases klein_zmod_two_cases p' with rfl | rfl
  · show (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom =
      (if (0 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 then qE else 1) • ((λ_ (𝟙_ C)).hom ≫ 𝟙 _)
    rw [if_neg (by decide), one_smul, Category.comp_id, braiding_leftUnitor, unitors_equal]
  · show (β_ (𝟙_ C) E).hom ≫ (ρ_ E).hom =
      (if (0 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then qE else 1) • ((λ_ E).hom ≫ 𝟙 _)
    rw [if_neg (by decide), one_smul, Category.comp_id, braiding_rightUnitor]
  · show (β_ E (𝟙_ C)).hom ≫ (λ_ E).hom =
      (if (1 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 then qE else 1) • ((ρ_ E).hom ≫ 𝟙 _)
    rw [if_neg (by decide), one_smul, Category.comp_id, braiding_leftUnitor]
  · show (β_ E E).hom ≫ eE.hom =
      (if (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then qE else 1) • (eE.hom ≫ 𝟙 _)
    rw [if_pos ⟨rfl, rfl⟩, hE, Linear.smul_comp, Category.id_comp, Category.comp_id]

/-- The double braiding of a power of `E` with a power of `M` is a scalar, when the double
braiding of `E` with `M` is the scalar `b`: it is `b` on the pair `(1, 1)` and `1`
otherwise. -/
theorem klein_double_braiding (E M : C) (b : k)
    (hEM : (β_ E M).hom ≫ (β_ M E).hom = b • 𝟙 (E ⊗ M)) (p q : ZMod 2) :
    (β_ (kleinPow E p) (kleinPow M q)).hom ≫ (β_ (kleinPow M q) (kleinPow E p)).hom =
      (if p = 1 ∧ q = 1 then b else 1) • 𝟙 (kleinPow E p ⊗ kleinPow M q) := by
  rcases klein_zmod_two_cases p with rfl | rfl <;> rcases klein_zmod_two_cases q with rfl | rfl
  · show (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (β_ (𝟙_ C) (𝟙_ C)).hom =
      (if (0 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 then b else 1) • 𝟙 (𝟙_ C ⊗ 𝟙_ C)
    rw [if_neg (by decide), one_smul, braiding_tensorUnit_left, unitors_equal]
    simp
  · show (β_ (𝟙_ C) M).hom ≫ (β_ M (𝟙_ C)).hom =
      (if (0 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then b else 1) • 𝟙 (𝟙_ C ⊗ M)
    rw [if_neg (by decide), one_smul, braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp
  · show (β_ E (𝟙_ C)).hom ≫ (β_ (𝟙_ C) E).hom =
      (if (1 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 then b else 1) • 𝟙 (E ⊗ 𝟙_ C)
    rw [if_neg (by decide), one_smul, braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp
  · show (β_ E M).hom ≫ (β_ M E).hom =
      (if (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then b else 1) • 𝟙 (E ⊗ M)
    rw [if_pos ⟨rfl, rfl⟩, hEM]

end BraidedLinear

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The tensor product of two braiding laws with scalars `cE` and `cM`, formed with the
interchange of the middle factors, is a braiding law with scalar `cE * cM * cb`, where `cb` is
the scalar of the double braiding of the first factor of the first product with the second
factor of the second. -/
theorem klein_braiding_prod {X X' Y Y' Z Z' W W' : C} (a : X ⊗ X' ⟶ Z) (a' : X' ⊗ X ⟶ Z')
    (s : Z ⟶ Z') (b : Y ⊗ Y' ⟶ W) (b' : Y' ⊗ Y ⟶ W') (t : W ⟶ W') (cE cM cb : k)
    (ha : (β_ X X').hom ≫ a' = cE • (a ≫ s)) (hb : (β_ Y Y').hom ≫ b' = cM • (b ≫ t))
    (hd : (β_ X Y').hom ≫ (β_ Y' X).hom = cb • 𝟙 (X ⊗ Y')) :
    (β_ (X ⊗ Y) (X' ⊗ Y')).hom ≫ tensorμ X' Y' X Y ≫ (a' ⊗ₘ b') =
      (cE * cM * cb) • (tensorμ X Y X' Y' ≫ (a ⊗ₘ b) ≫ (s ⊗ₘ t)) := by
  have hD : (𝟙 _ ⊗≫ X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ⊗≫ 𝟙 _ :
      (X' ⊗ X) ⊗ (Y' ⊗ Y) ⟶ (X' ⊗ X) ⊗ (Y' ⊗ Y)) = cb • 𝟙 _ := by
    rw [hd, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
    simp [monoidalComp, Linear.smul_comp, Linear.comp_smul]
  rw [← Category.assoc, braiding_tensor_comp_tensorμ, hD]
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    tensorHom_comp_tensorHom, ha, hb]
  rw [tensorHom_def (cE • (a ≫ s)) (cM • (b ≫ t))]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul, ← tensorHom_def, ← tensorHom_comp_tensorHom]
  congr 1
  rw [mul_comm cM cE, mul_comm cb]

/-- The key relation: for an object `E` with `E ⊗ E ≅ 𝟙` whose self-braiding is a scalar of
square one, the two ways of contracting `E ⊗ E ⊗ E` to `E` agree. -/
theorem klein_key (E : C) (eE : E ⊗ E ≅ 𝟙_ C) (qE : k) (hqE : qE * qE = 1)
    (hE : (β_ E E).hom = qE • 𝟙 (E ⊗ E)) :
    eE.hom ▷ E ≫ (λ_ E).hom = (α_ E E E).hom ≫ E ◁ eE.hom ≫ (ρ_ E).hom := by
  have hβ : (β_ (E ⊗ E) E).hom = (α_ E E E).hom := by
    rw [BraidedCategory.braiding_tensor_left_hom, hE]
    simp [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, smul_smul, hqE]
  have hnat := BraidedCategory.braiding_naturality_left eE.hom E
  rw [hβ, braiding_tensorUnit_left] at hnat
  calc eE.hom ▷ E ≫ (λ_ E).hom
      = (eE.hom ▷ E ≫ (λ_ E).hom ≫ (ρ_ E).inv) ≫ (ρ_ E).hom := by simp
    _ = (α_ E E E).hom ≫ E ◁ eE.hom ≫ (ρ_ E).hom := by rw [hnat, Category.assoc]

/-- Associativity of the multiplication isomorphisms of the powers of an object `E` with
`E ⊗ E ≅ 𝟙` whose self-braiding is a scalar of square one. -/
theorem kleinMul_assoc (E : C) (eE : E ⊗ E ≅ 𝟙_ C) (qE : k) (hqE : qE * qE = 1)
    (hE : (β_ E E).hom = qE • 𝟙 (E ⊗ E)) (p q r : ZMod 2) :
    (kleinMul E eE p q).hom ▷ kleinPow E r ≫ (kleinMul E eE (p + q) r).hom =
      (α_ (kleinPow E p) (kleinPow E q) (kleinPow E r)).hom ≫
        kleinPow E p ◁ (kleinMul E eE q r).hom ≫ (kleinMul E eE p (q + r)).hom ≫
          eqToHom (by rw [add_assoc]) := by
  rcases klein_zmod_two_cases p with rfl | rfl <;> rcases klein_zmod_two_cases q with rfl | rfl <;>
    rcases klein_zmod_two_cases r with rfl | rfl
  · show (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    monoidal
  · show (λ_ (𝟙_ C)).hom ▷ E ≫ (λ_ E).hom =
      (α_ (𝟙_ C) (𝟙_ C) E).hom ≫ 𝟙_ C ◁ (λ_ E).hom ≫ (λ_ E).hom ≫ 𝟙 _
    monoidal
  · show (λ_ E).hom ▷ 𝟙_ C ≫ (ρ_ E).hom =
      (α_ (𝟙_ C) E (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ E).hom ≫ (λ_ E).hom ≫ 𝟙 _
    monoidal
  · show (λ_ E).hom ▷ E ≫ eE.hom =
      (α_ (𝟙_ C) E E).hom ≫ 𝟙_ C ◁ eE.hom ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    monoidal
  · show (ρ_ E).hom ▷ 𝟙_ C ≫ (ρ_ E).hom =
      (α_ E (𝟙_ C) (𝟙_ C)).hom ≫ E ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ E).hom ≫ 𝟙 _
    monoidal
  · show (ρ_ E).hom ▷ E ≫ eE.hom =
      (α_ E (𝟙_ C) E).hom ≫ E ◁ (λ_ E).hom ≫ eE.hom ≫ 𝟙 _
    monoidal
  · show eE.hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
      (α_ E E (𝟙_ C)).hom ≫ E ◁ (ρ_ E).hom ≫ eE.hom ≫ 𝟙 _
    monoidal
  · show eE.hom ▷ E ≫ (λ_ E).hom = (α_ E E E).hom ≫ E ◁ eE.hom ≫ (ρ_ E).hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact klein_key E eE qE hqE hE

end Linear

/-- A strictly associative, unital system of objects and isomorphisms indexed by the Klein
four-group, built from two objects `E`, `M` with `E ⊗ E ≅ 𝟙`, `M ⊗ M ≅ 𝟙` whose self-braidings
are scalars of square one and whose double braiding is a scalar `b`: the braiding of the
system is `qE^(p p') qM^(q q') b^(p q')` on the pair `(p, q)`, `(p', q')`. -/
theorem exists_kleinSystem {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] (E M : C) (eE : E ⊗ E ≅ 𝟙_ C) (eM : M ⊗ M ≅ 𝟙_ C) (qE qM b : k)
    (hqE : qE * qE = 1) (hqM : qM * qM = 1)
    (hE : (β_ E E).hom = qE • 𝟙 (E ⊗ E)) (hM : (β_ M M).hom = qM • 𝟙 (M ⊗ M))
    (hEM : (β_ E M).hom ≫ (β_ M E).hom = b • 𝟙 (E ⊗ M)) :
    ∃ (x : Multiplicative (ZMod 2 × ZMod 2) → C) (e : 𝟙_ C ≅ x 1)
      (m : ∀ g h, x g ⊗ x h ≅ x (g * h)),
      Nonempty (x (Multiplicative.ofAdd (1, 0)) ≅ E) ∧
      Nonempty (x (Multiplicative.ofAdd (0, 1)) ≅ M) ∧
      Nonempty (x (Multiplicative.ofAdd (1, 1)) ≅ E ⊗ M) ∧
      (∀ g h l, (m g h).hom ▷ x l ≫ (m (g * h) l).hom =
        (α_ (x g) (x h) (x l)).hom ≫ x g ◁ (m h l).hom ≫ (m g (h * l)).hom ≫
          eqToHom (by rw [mul_assoc])) ∧
      (∀ g, e.hom ▷ x g ≫ (m 1 g).hom = (λ_ (x g)).hom ≫ eqToHom (by rw [one_mul])) ∧
      (∀ g, x g ◁ e.hom ≫ (m g 1).hom = (ρ_ (x g)).hom ≫ eqToHom (by rw [mul_one])) ∧
      ∀ g h, (β_ (x g) (x h)).hom ≫ (m h g).hom =
        ((if g.toAdd.1 = 1 ∧ h.toAdd.1 = 1 then qE else 1) *
          (if g.toAdd.2 = 1 ∧ h.toAdd.2 = 1 then qM else 1) *
          (if g.toAdd.1 = 1 ∧ h.toAdd.2 = 1 then b else 1)) •
          ((m g h).hom ≫ eqToHom (by rw [mul_comm])) := by
  refine ⟨kleinObj E M, (λ_ (𝟙_ C)).symm, kleinObjMul E M eE eM, ⟨ρ_ E⟩, ⟨λ_ M⟩, ⟨Iso.refl _⟩,
    ?_, ?_, ?_, ?_⟩
  · intro g h l
    have key := klein_assoc_prod (kleinMul E eE g.toAdd.1 h.toAdd.1).hom
      (kleinMul E eE (g.toAdd.1 + h.toAdd.1) l.toAdd.1).hom
      (kleinMul E eE h.toAdd.1 l.toAdd.1).hom
      (kleinMul E eE g.toAdd.1 (h.toAdd.1 + l.toAdd.1)).hom (eqToHom (by rw [add_assoc]))
      (kleinMul M eM g.toAdd.2 h.toAdd.2).hom
      (kleinMul M eM (g.toAdd.2 + h.toAdd.2) l.toAdd.2).hom
      (kleinMul M eM h.toAdd.2 l.toAdd.2).hom
      (kleinMul M eM g.toAdd.2 (h.toAdd.2 + l.toAdd.2)).hom (eqToHom (by rw [add_assoc]))
      (kleinMul_assoc E eE qE hqE hE _ _ _) (kleinMul_assoc M eM qM hqM hM _ _ _)
    rw [klein_eqToHom_tensorHom] at key
    dsimp only [kleinObjMul, kleinObj, kleinInterchangeIso, Iso.trans_hom]
    simp only [Category.assoc]
    exact key
  · intro g
    have key := klein_left_unit_prod (kleinMul E eE 0 g.toAdd.1).hom
      (kleinMul M eM 0 g.toAdd.2).hom (eqToHom (by rw [zero_add])) (eqToHom (by rw [zero_add]))
      (kleinMul_zero_left E eE _) (kleinMul_zero_left M eM _)
    rw [klein_eqToHom_tensorHom] at key
    exact key
  · intro g
    have key := klein_right_unit_prod (kleinMul E eE g.toAdd.1 0).hom
      (kleinMul M eM g.toAdd.2 0).hom (eqToHom (by rw [add_zero])) (eqToHom (by rw [add_zero]))
      (kleinMul_zero_right E eE _) (kleinMul_zero_right M eM _)
    rw [klein_eqToHom_tensorHom] at key
    exact key
  · intro g h
    have key := klein_braiding_prod (kleinMul E eE g.toAdd.1 h.toAdd.1).hom
      (kleinMul E eE h.toAdd.1 g.toAdd.1).hom (eqToHom (by rw [add_comm]))
      (kleinMul M eM g.toAdd.2 h.toAdd.2).hom
      (kleinMul M eM h.toAdd.2 g.toAdd.2).hom (eqToHom (by rw [add_comm])) _ _ _
      (kleinMul_braiding E eE qE hE _ _) (kleinMul_braiding M eM qM hM _ _)
      (klein_double_braiding E M b hEM g.toAdd.1 h.toAdd.2)
    rw [klein_eqToHom_tensorHom] at key
    dsimp only [kleinObjMul, kleinObj, kleinInterchangeIso, Iso.trans_hom]
    simp only [Category.assoc]
    exact key

end TensorCat
