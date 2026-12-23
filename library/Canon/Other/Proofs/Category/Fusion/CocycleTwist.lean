import Canon.Other.Proofs.Category.Fusion.DegreeDecomposition
import Canon.Other.Proofs.Category.ThreeCocycle
import Canon.Other.Proofs.Lemmas.Category.Grading.DecompositionUnit
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Twisting a graded monoidal category by a three-cocycle

For a monoidal category with a degree decomposition by a finite group `G`, a normalised
three-cocycle `ω` of `G` gives a second monoidal category with the same tensor product, the twist,
whose associativity constraint is multiplied by `ω (a, b, c)` on the parts of degrees `a`, `b`,
`c`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset

namespace Canon

universe w v u g

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {G : Type g} [Group G] [Fintype G] [DecidableEq G]

namespace DegreeDecomposition

theorem smul_tensorHom (r : k) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  simp [tensorHom_def]

theorem tensorHom_smul (r : k) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  simp [tensorHom_def]

variable (P : DegreeDecomposition C G)

omit [MonoidalPreadditive C] in
theorem comp_proj_comp (a : G) {X Y : C} (f : X ⟶ Y) (h : f ≫ P.proj a Y = f) (b : G) :
    f ≫ P.proj b Y = if a = b then f else 0 := by
  conv_lhs => rw [← h, Category.assoc, P.proj_comp]
  split_ifs with hab
  · exact h
  · exact Limits.comp_zero

theorem tensorHom_proj (a b : G) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : f ≫ P.proj a X' = f) (hg : g ≫ P.proj b Y' = g) :
    (f ⊗ₘ g) ≫ P.proj (a * b) (X' ⊗ Y') = f ⊗ₘ g := by
  rw [P.proj_tensor, Preadditive.comp_sum]
  rw [sum_eq_single a, Preadditive.comp_sum, sum_eq_single b]
  · rw [if_pos rfl, tensorHom_comp_tensorHom, hf, hg]
  · intro b' _ hb'
    split_ifs
    · rw [tensorHom_comp_tensorHom, P.comp_proj_comp b g hg, if_neg (Ne.symm hb'),
        MonoidalPreadditive.tensor_zero]
    · exact Limits.comp_zero
  · simp
  · intro a' _ ha'
    rw [Preadditive.comp_sum]
    refine sum_eq_zero fun b' _ => ?_
    split_ifs
    · rw [tensorHom_comp_tensorHom, P.comp_proj_comp a f hf, if_neg (Ne.symm ha'),
        MonoidalPreadditive.zero_tensor]
    · exact Limits.comp_zero
  · simp

/-- A morphism out of a triple product is determined by its restrictions to the homogeneous
parts. -/
theorem hom_ext₃ {X Y Z W : C} {f f' : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ a b c, ((P.proj a X ⊗ₘ P.proj b Y) ⊗ₘ P.proj c Z) ≫ f =
      ((P.proj a X ⊗ₘ P.proj b Y) ⊗ₘ P.proj c Z) ≫ f') : f = f' := by
  have e : ∑ a, ∑ b, ∑ c, ((P.proj a X ⊗ₘ P.proj b Y) ⊗ₘ P.proj c Z) = 𝟙 ((X ⊗ Y) ⊗ Z) := by
    simp only [← tensor_sum, ← sum_tensor, P.sum_proj, id_tensorHom_id]
  rw [← Category.id_comp f, ← Category.id_comp f', ← e]
  simp only [Preadditive.sum_comp, h]

/-- A morphism out of a fourfold product is determined by its restrictions to the homogeneous
parts. -/
theorem hom_ext₄ {X Y Z V W : C} {f f' : ((X ⊗ Y) ⊗ Z) ⊗ V ⟶ W}
    (h : ∀ a b c d, (((P.proj a X ⊗ₘ P.proj b Y) ⊗ₘ P.proj c Z) ⊗ₘ P.proj d V) ≫ f =
      (((P.proj a X ⊗ₘ P.proj b Y) ⊗ₘ P.proj c Z) ⊗ₘ P.proj d V) ≫ f') : f = f' := by
  have e : ∑ a, ∑ b, ∑ c, ∑ d, (((P.proj a X ⊗ₘ P.proj b Y) ⊗ₘ P.proj c Z) ⊗ₘ P.proj d V) =
      𝟙 (((X ⊗ Y) ⊗ Z) ⊗ V) := by
    simp only [← tensor_sum, ← sum_tensor, P.sum_proj, id_tensorHom_id]
  rw [← Category.id_comp f, ← Category.id_comp f', ← e]
  simp only [Preadditive.sum_comp, h]

variable (ω : ThreeCocycle G kˣ)

/-- Multiplication by `ω (a, b, c)` on the part of `(X ⊗ Y) ⊗ Z` of degrees `a`, `b`, `c`. -/
def twistScalar (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z :=
  ∑ a, ∑ b, ∑ c, (ω a b c : k) • ((P.proj a X ⊗ₘ P.proj b Y) ⊗ₘ P.proj c Z)

omit [MonoidalLinear k C] in
theorem comp_twistScalar {X X' Y Y' Z Z' : C} (a b c : G) (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') (hf : f ≫ P.proj a X' = f) (hg : g ≫ P.proj b Y' = g)
    (hh : h ≫ P.proj c Z' = h) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ P.twistScalar ω X' Y' Z' = (ω a b c : k) • ((f ⊗ₘ g) ⊗ₘ h) := by
  simp only [twistScalar, Preadditive.comp_sum, Linear.comp_smul, tensorHom_comp_tensorHom]
  rw [sum_eq_single a, sum_eq_single b, sum_eq_single c, hf, hg, hh]
  · intro c' _ hc
    simp [P.comp_proj_comp c h hh, Ne.symm hc]
  · simp
  · intro b' _ hb
    simp [P.comp_proj_comp b g hg, Ne.symm hb]
  · simp
  · intro a' _ ha
    simp [P.comp_proj_comp a f hf, Ne.symm ha]
  · simp

omit [MonoidalPreadditive C] in
theorem proj_comp_self (a : G) (X : C) : P.proj a X ≫ P.proj a X = P.proj a X := by
  rw [P.proj_comp, if_pos rfl]

omit [MonoidalLinear k C] in
theorem twistScalar_mul (ω' : ThreeCocycle G kˣ) (X Y Z : C) :
    P.twistScalar ω X Y Z ≫ P.twistScalar ω' X Y Z = P.twistScalar (ω * ω') X Y Z :=
  P.hom_ext₃ fun a b c => by
    rw [← Category.assoc, P.comp_twistScalar ω a b c _ _ _ (P.proj_comp_self a X)
      (P.proj_comp_self b Y) (P.proj_comp_self c Z), Linear.smul_comp,
      P.comp_twistScalar ω' a b c _ _ _ (P.proj_comp_self a X) (P.proj_comp_self b Y)
      (P.proj_comp_self c Z), P.comp_twistScalar (ω * ω') a b c _ _ _ (P.proj_comp_self a X)
      (P.proj_comp_self b Y) (P.proj_comp_self c Z), smul_smul]
    simp

omit [MonoidalLinear k C] in
theorem twistScalar_one (X Y Z : C) :
    P.twistScalar (1 : ThreeCocycle G kˣ) X Y Z = 𝟙 ((X ⊗ Y) ⊗ Z) :=
  P.hom_ext₃ fun a b c => by
    rw [P.comp_twistScalar 1 a b c _ _ _ (P.proj_comp_self a X) (P.proj_comp_self b Y)
      (P.proj_comp_self c Z)]
    simp

/-- The twisted associativity constraint: `ω` on the homogeneous parts, then the constraint of
the category.

-/
def twistAssociator (X Y Z : C) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) where
  hom := P.twistScalar ω X Y Z ≫ (α_ X Y Z).hom
  inv := (α_ X Y Z).inv ≫ P.twistScalar ω⁻¹ X Y Z
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, P.twistScalar_mul, mul_inv_cancel,
      P.twistScalar_one]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (P.twistScalar ω⁻¹ X Y Z), P.twistScalar_mul,
      inv_mul_cancel, P.twistScalar_one, Category.id_comp, Iso.inv_hom_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem twistScalar_natural {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ P.twistScalar ω X' Y' Z' = P.twistScalar ω X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  simp only [twistScalar, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
    Linear.smul_comp, tensorHom_comp_tensorHom, P.naturality]

omit [MonoidalLinear k C] in
theorem twistAssociator_natural {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (P.twistAssociator ω X' Y' Z').hom =
      (P.twistAssociator ω X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  simp only [twistAssociator]
  rw [← Category.assoc, P.twistScalar_natural, Category.assoc, Category.assoc,
    MonoidalCategory.associator_naturality]

end DegreeDecomposition

/-- The type carrying the twist of a monoidal category by a three-cocycle: the objects of the
category, whose morphisms it keeps. -/
def CocycleTwist (_P : DegreeDecomposition C G) (ω : ThreeCocycle G kˣ)
    (_hω : ω.IsNormalized) : Type u :=
  C

namespace CocycleTwist

instance instCategory {P : DegreeDecomposition C G} {ω : ThreeCocycle G kˣ}
    {hω : ω.IsNormalized} : Category.{v} (CocycleTwist P ω hω) :=
  inferInstanceAs (Category.{v} C)

variable {P : DegreeDecomposition C G} {ω : ThreeCocycle G kˣ} {hω : ω.IsNormalized}

instance : Preadditive (CocycleTwist P ω hω) := inferInstanceAs (Preadditive C)

instance : Linear k (CocycleTwist P ω hω) := inferInstanceAs (Linear k C)

instance [∀ X Y : C, Module.Finite k (X ⟶ Y)] (X Y : CocycleTwist P ω hω) :
    Module.Finite k (X ⟶ Y) :=
  inferInstanceAs (Module.Finite k ((show C from X) ⟶ (show C from Y)))

/-- The tensor product of `C`, with the twisted associativity constraint and the unit constraints
of `C`, on the objects and morphisms of `C`. The cocycle is normalised, so that the unit
constraints of `C` need no change. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (CocycleTwist P ω hω) :=
  { (inferInstance : MonoidalCategoryStruct C) with associator := P.twistAssociator ω }

theorem twist_pentagon (W X Y Z : C) :
    (P.twistAssociator ω W X Y).hom ▷ Z ≫ (P.twistAssociator ω W (X ⊗ Y) Z).hom ≫
        W ◁ (P.twistAssociator ω X Y Z).hom =
      (P.twistAssociator ω (W ⊗ X) Y Z).hom ≫ (P.twistAssociator ω W X (Y ⊗ Z)).hom :=
  P.hom_ext₄ fun a b c d => by
    have ha := P.proj_comp_self a W
    have hb := P.proj_comp_self b X
    have hc := P.proj_comp_self c Y
    have hd := P.proj_comp_self d Z
    have hab := P.tensorHom_proj a b _ _ ha hb
    have hbc := P.tensorHom_proj b c _ _ hb hc
    have hcd := P.tensorHom_proj c d _ _ hc hd
    simp only [DegreeDecomposition.twistAssociator, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← tensorHom_id (P.twistScalar ω W X Y), ← tensorHom_id (α_ W X Y).hom,
      tensorHom_comp_tensorHom_assoc, P.comp_twistScalar ω a b c _ _ _ ha hb hc, Category.comp_id,
      DegreeDecomposition.smul_tensorHom, Linear.smul_comp, tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.associator_naturality, Category.comp_id,
      ← Category.id_comp (P.proj d Z), ← tensorHom_comp_tensorHom_assoc, Category.id_comp,
      ← Category.assoc ((_ ⊗ₘ _) ⊗ₘ _) (P.twistScalar ω W (X ⊗ Y) Z),
      P.comp_twistScalar ω a (b * c) d _ _ _ ha hbc hd]
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul]
    rw [MonoidalCategory.associator_naturality_assoc, ← id_tensorHom,
      ← id_tensorHom W (α_ X Y Z).hom, tensorHom_comp_tensorHom_assoc,
      P.comp_twistScalar ω b c d _ _ _ hb hc hd, Category.comp_id,
        DegreeDecomposition.tensorHom_smul]
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul]
    rw [tensorHom_comp_tensorHom, MonoidalCategory.associator_naturality, Category.comp_id]
    rw [← Category.assoc (((_ ⊗ₘ _) ⊗ₘ _) ⊗ₘ _) (P.twistScalar ω (W ⊗ X) Y Z),
      P.comp_twistScalar ω (a * b) c d _ _ _ hab hc hd, Linear.smul_comp,
      MonoidalCategory.associator_naturality_assoc,
      ← Category.assoc ((_ ⊗ₘ _) ⊗ₘ _) (P.twistScalar ω W X (Y ⊗ Z)),
      P.comp_twistScalar ω a b (c * d) _ _ _ ha hb hcd, Linear.smul_comp, Linear.comp_smul,
      MonoidalCategory.associator_naturality, smul_smul]
    congr 1
    · exact_mod_cast (ω.isThreeCocycle a b c d).symm
    · rw [tensorHom_id, ← Category.id_comp (P.proj a W), ← tensorHom_comp_tensorHom,
        Category.id_comp, id_tensorHom, MonoidalCategory.pentagon_assoc]

omit [MonoidalLinear k C] in
theorem twist_triangle (hω : ω.IsNormalized) (X Y : C) :
    (P.twistAssociator ω X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  have e : P.twistScalar ω X (𝟙_ C) Y = 𝟙 ((X ⊗ 𝟙_ C) ⊗ Y) := P.hom_ext₃ fun a b c => by
    rw [Category.comp_id]
    by_cases hb : b = 1
    · subst hb
      rw [P.comp_twistScalar ω a 1 c _ _ _ (P.proj_comp_self a X) (P.proj_comp_self 1 _)
        (P.proj_comp_self c Y), hω, Units.val_one, one_smul]
    · have h0 : P.proj b (𝟙_ C) = 0 := by
        rw [← Category.comp_id (P.proj b (𝟙_ C)), ← P.proj_one_unit, P.proj_comp, if_neg hb]
      simp [h0]
  simp only [DegreeDecomposition.twistAssociator, e, Category.id_comp, MonoidalCategory.triangle]

/-- The twist is a monoidal category. -/
instance instMonoidalCategory : MonoidalCategory (CocycleTwist P ω hω) :=
  { (inferInstance : MonoidalCategory C) with
    toMonoidalCategoryStruct := inferInstance
    associator_naturality := P.twistAssociator_natural ω
    pentagon := twist_pentagon (C := C) (P := P)
    triangle := twist_triangle (C := C) (P := P) hω }

instance : MonoidalPreadditive (CocycleTwist P ω hω) where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero (C := C)
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight (C := C)
  whiskerLeft_add := MonoidalPreadditive.whiskerLeft_add (C := C)
  add_whiskerRight := MonoidalPreadditive.add_whiskerRight (C := C)

instance : MonoidalLinear k (CocycleTwist P ω hω) where
  whiskerLeft_smul := MonoidalLinear.whiskerLeft_smul (C := C)
  smul_whiskerRight := MonoidalLinear.smul_whiskerRight (C := C)

/-- The twist of an abelian category is abelian. -/
instance {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    {P : DegreeDecomposition C G} {ω : ThreeCocycle G kˣ} {hω : ω.IsNormalized} :
    Abelian (CocycleTwist P ω hω) :=
  inferInstanceAs (Abelian C)

end CocycleTwist

/-- The twist of a graded monoidal category by a normalised three-cocycle `ω`, as a monoidal
structure on the same category: the tensor product, unit and unit constraints are unchanged and
the associativity constraint is multiplied by `ω (a, b, c)` on the parts of degrees `a`, `b`, `c`.


-/
@[instance_reducible]
def DegreeDecomposition.twistedMonoidalCategory (P : DegreeDecomposition C G)
    (ω : ThreeCocycle G kˣ) (hω : ω.IsNormalized) : MonoidalCategory C :=
  inferInstanceAs (MonoidalCategory (CocycleTwist P ω hω))

end Canon
