/-
Categories of words, and families of arrows between the words of given lengths.
-/
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Families of arrows between words

In a monoidal category of words a word has a length and is cut in one way at every place.  The
families of arrows between the words of two lengths are composed and put side by side arrow by
arrow; they form a monoidal category, whose objects are numbers.  An unoriented tangle is the family
of all oriented tangles that it becomes when its strands get directions.

## Main definitions

* `CategoryTheory.IsIdentity`: identities between equal objects.
* `CategoryTheory.WordCategory`: categories of words.
* `CategoryTheory.WordCategory.Ends`: the category of families of arrows.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

section Identity

variable {C : Type u} [Category.{v} C]

/-- An identity between equal objects. -/
class IsIdentity {X Y : C} (f : X ⟶ Y) : Prop where
  exists_eq (f) : ∃ h : X = Y, f = eqToHom h

instance {X Y : C} (h : X = Y) : IsIdentity (eqToHom h) := ⟨h, rfl⟩

instance (X : C) : IsIdentity (𝟙 X) := ⟨rfl, rfl⟩

instance {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIdentity f] [IsIdentity g] :
    IsIdentity (f ≫ g) := by
  obtain ⟨h, e⟩ := IsIdentity.exists_eq f
  obtain ⟨h', e'⟩ := IsIdentity.exists_eq g
  exact ⟨h.trans h', by rw [e, e', eqToHom_trans]⟩

instance {X Y : C} (e : X ≅ Y) [IsIdentity e.hom] : IsIdentity e.inv := by
  obtain ⟨h, e'⟩ := IsIdentity.exists_eq e.hom
  exact ⟨h.symm, by rw [← cancel_epi e.hom, Iso.hom_inv_id, e', eqToHom_trans, eqToHom_refl]⟩

theorem mk_identity_comp {X Y Z : C} (f : X ⟶ Y) [IsIdentity f] (g : Y ⟶ Z) :
    Arrow.mk (f ≫ g) = Arrow.mk g := by
  obtain ⟨rfl, e⟩ := IsIdentity.exists_eq f
  rw [e, eqToHom_refl, Category.id_comp]

theorem mk_comp_identity {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIdentity g] :
    Arrow.mk (f ≫ g) = Arrow.mk f := by
  obtain ⟨rfl, e⟩ := IsIdentity.exists_eq g
  rw [e, eqToHom_refl, Category.comp_id]

theorem IsIdentity.eq {X Y : C} (f g : X ⟶ Y) [IsIdentity f] [IsIdentity g] : f = g :=
  (exists_eq f).2.trans (exists_eq g).2.symm

variable [MonoidalCategory C]

instance {X Y : C} (f : X ⟶ Y) (Z : C) [IsIdentity f] : IsIdentity (f ▷ Z) := by
  obtain ⟨rfl, e⟩ := IsIdentity.exists_eq f
  exact ⟨rfl, by rw [e, eqToHom_refl, id_whiskerRight, eqToHom_refl]⟩

instance {X Y : C} (Z : C) (f : X ⟶ Y) [IsIdentity f] : IsIdentity (Z ◁ f) := by
  obtain ⟨rfl, e⟩ := IsIdentity.exists_eq f
  exact ⟨rfl, by rw [e, eqToHom_refl, MonoidalCategory.whiskerLeft_id, eqToHom_refl]⟩

instance {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') [IsIdentity f] [IsIdentity g] :
    IsIdentity (f ⊗ₘ g) := by
  rw [tensorHom_def]
  infer_instance

end Identity

/-- A monoidal category whose objects are words: a word has a length and can be cut at every place
in one way, and the associators and the unitors are identities. -/
class WordCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The length of a word. -/
  length : C → ℕ
  length_unit : length (𝟙_ C) = 0
  length_tensor (X Y : C) : length (X ⊗ Y) = length X + length Y
  eq_unit {X : C} : length X = 0 → X = 𝟙_ C
  exists_tensor {X : C} {m n : ℕ} : length X = m + n →
    ∃ Y Z : C, length Y = m ∧ length Z = n ∧ Y ⊗ Z = X
  tensor_injective {X Y X' Y' : C} : length X = length X' → X ⊗ Y = X' ⊗ Y' → X = X' ∧ Y = Y'
  isIdentity_associator (X Y Z : C) : IsIdentity (α_ X Y Z).hom
  isIdentity_leftUnitor (X : C) : IsIdentity (λ_ X).hom
  isIdentity_rightUnitor (X : C) : IsIdentity (ρ_ X).hom

namespace WordCategory

section Identities

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [WordCategory C]

instance (X Y Z : C) : IsIdentity (α_ X Y Z).hom := isIdentity_associator X Y Z

instance (X : C) : IsIdentity (λ_ X).hom := isIdentity_leftUnitor X

instance (X : C) : IsIdentity (ρ_ X).hom := isIdentity_rightUnitor X

end Identities

variable {C : Type u} [Category.{v} C]

/-- The composites of the arrows of two families. -/
def stack (A B : Set (Arrow C)) : Set (Arrow C) :=
  {c | ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), Arrow.mk f ∈ A ∧ Arrow.mk g ∈ B ∧
    Arrow.mk (f ≫ g) = c}

theorem mem_stack {A B : Set (Arrow C)} {c : Arrow C} : c ∈ stack A B ↔
    ∃ f ∈ A, ∃ g ∈ B, ∃ h : f.right = g.left, Arrow.mk (f.hom ≫ eqToHom h ≫ g.hom) = c := by
  constructor
  · rintro ⟨X, Y, Z, f, g, hf, hg, rfl⟩
    exact ⟨_, hf, _, hg, rfl, by simp⟩
  · rintro ⟨f, hf, g, hg, h, rfl⟩
    exact ⟨_, _, _, f.hom, eqToHom h ≫ g.hom, hf, by rwa [mk_identity_comp], rfl⟩

theorem stack_assoc (A B D : Set (Arrow C)) : stack (stack A B) D = stack A (stack B D) := by
  ext c
  constructor
  · rintro ⟨X, Y, Z, p, h, ⟨X', Y', Z', f, g, hf, hg, e⟩, hh, rfl⟩
    cases e
    exact ⟨_, _, _, f, g ≫ h, hf, ⟨_, _, _, g, h, hg, hh, rfl⟩, by rw [Category.assoc]⟩
  · rintro ⟨X, Y, Z, f, p, hf, ⟨X', Y', Z', g, h, hg, hh, e⟩, rfl⟩
    cases e
    exact ⟨_, _, _, f ≫ g, h, ⟨_, _, _, f, g, hf, hg, rfl⟩, hh, by rw [Category.assoc]⟩

variable [MonoidalCategory C]

/-- The arrows of two families side by side. -/
def beside (A B : Set (Arrow C)) : Set (Arrow C) :=
  {c | ∃ (X Y X' Y' : C) (f : X ⟶ Y) (g : X' ⟶ Y'), Arrow.mk f ∈ A ∧ Arrow.mk g ∈ B ∧
    Arrow.mk (f ⊗ₘ g) = c}

variable [WordCategory C]

theorem mk_tensor_assoc {X Y X' Y' X'' Y'' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (h : X'' ⟶ Y'') :
    Arrow.mk ((f ⊗ₘ g) ⊗ₘ h) = Arrow.mk (f ⊗ₘ (g ⊗ₘ h)) := by
  rw [← mk_comp_identity _ (α_ Y Y' Y'').hom, associator_naturality, mk_identity_comp]

theorem mk_id_tensor {X Y : C} (f : X ⟶ Y) : Arrow.mk (𝟙 (𝟙_ C) ⊗ₘ f) = Arrow.mk f := by
  rw [id_tensorHom, ← mk_comp_identity _ (λ_ Y).hom, leftUnitor_naturality, mk_identity_comp]

theorem mk_tensor_id {X Y : C} (f : X ⟶ Y) : Arrow.mk (f ⊗ₘ 𝟙 (𝟙_ C)) = Arrow.mk f := by
  rw [tensorHom_id, ← mk_comp_identity _ (ρ_ Y).hom, rightUnitor_naturality, mk_identity_comp]

theorem beside_assoc (A B D : Set (Arrow C)) :
    beside (beside A B) D = beside A (beside B D) := by
  ext c
  constructor
  · rintro ⟨X, Y, X', Y', p, h, ⟨_, _, _, _, f, g, hf, hg, e⟩, hh, rfl⟩
    cases e
    exact ⟨_, _, _, _, f, g ⊗ₘ h, hf, ⟨_, _, _, _, g, h, hg, hh, rfl⟩, (mk_tensor_assoc f g h).symm⟩
  · rintro ⟨X, Y, X', Y', f, p, hf, ⟨_, _, _, _, g, h, hg, hh, e⟩, rfl⟩
    cases e
    exact ⟨_, _, _, _, f ⊗ₘ g, h, ⟨_, _, _, _, f, g, hf, hg, rfl⟩, hh, mk_tensor_assoc f g h⟩

theorem stack_beside {A A' B B' : Set (Arrow C)} {n : ℕ} (hA : ∀ a ∈ A, length a.right = n)
    (hB : ∀ b ∈ B, length b.left = n) :
    stack (beside A A') (beside B B') = beside (stack A B) (stack A' B') := by
  ext c
  constructor
  · rintro ⟨X, Y, Z, p, q, ⟨_, V, _, V', f, f', hf, hf', e₁⟩,
      ⟨U, _, U', _, g, g', hg, hg', e₂⟩, rfl⟩
    cases e₁
    obtain ⟨h₁, h₂⟩ := tensor_injective ((hB _ hg).trans (hA _ hf).symm) (congrArg Comma.left e₂)
    change U = V at h₁
    change U' = V' at h₂
    subst h₁ h₂
    cases e₂
    exact ⟨_, _, _, _, f ≫ g, f' ≫ g', ⟨_, _, _, f, g, hf, hg, rfl⟩,
      ⟨_, _, _, f', g', hf', hg', rfl⟩, by rw [tensorHom_comp_tensorHom]⟩
  · rintro ⟨_, _, _, _, p, p', ⟨_, _, _, f, g, hf, hg, e₁⟩, ⟨_, _, _, f', g', hf', hg', e₂⟩, rfl⟩
    cases e₁
    cases e₂
    exact ⟨_, _, _, f ⊗ₘ f', g ⊗ₘ g', ⟨_, _, _, _, f, f', hf, hf', rfl⟩,
      ⟨_, _, _, _, g, g', hg, hg', rfl⟩, by rw [tensorHom_comp_tensorHom]⟩

variable (C) in
/-- The identities of the words of a length. -/
def ids (n : ℕ) : Set (Arrow C) :=
  {c | ∃ X : C, length X = n ∧ Arrow.mk (𝟙 X) = c}

theorem ids_stack {A : Set (Arrow C)} {n : ℕ} (hA : ∀ a ∈ A, length a.left = n) :
    stack (ids C n) A = A := by
  ext c
  constructor
  · rintro ⟨X, Y, Z, p, f, ⟨_, -, e⟩, hf, rfl⟩
    cases e
    rwa [Category.id_comp]
  · intro hc
    exact ⟨_, _, _, 𝟙 _, c.hom, ⟨_, hA c hc, rfl⟩, hc, by rw [Category.id_comp]; rfl⟩

theorem stack_ids {A : Set (Arrow C)} {n : ℕ} (hA : ∀ a ∈ A, length a.right = n) :
    stack A (ids C n) = A := by
  ext c
  constructor
  · rintro ⟨X, Y, Z, f, p, hf, ⟨_, -, e⟩, rfl⟩
    cases e
    rwa [Category.comp_id]
  · intro hc
    exact ⟨_, _, _, c.hom, 𝟙 _, hc, ⟨_, hA c hc, rfl⟩, by rw [Category.comp_id]; rfl⟩

theorem beside_ids (m n : ℕ) : beside (ids C m) (ids C n) = ids C (m + n) := by
  ext c
  constructor
  · rintro ⟨_, _, _, _, f, g, ⟨X, hX, e₁⟩, ⟨Y, hY, e₂⟩, rfl⟩
    cases e₁
    cases e₂
    exact ⟨_, (length_tensor _ _).trans (congrArg₂ (· + ·) hX hY), by rw [id_tensorHom_id]⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨Y, Z, hY, hZ, rfl⟩ := exists_tensor hX
    exact ⟨_, _, _, _, 𝟙 Y, 𝟙 Z, ⟨Y, hY, rfl⟩, ⟨Z, hZ, rfl⟩, by rw [id_tensorHom_id]⟩

theorem ids_zero_beside (A : Set (Arrow C)) : beside (ids C 0) A = A := by
  ext c
  constructor
  · rintro ⟨_, _, _, _, p, f, ⟨X, hX, e⟩, hf, rfl⟩
    cases e
    obtain rfl := eq_unit hX
    rwa [mk_id_tensor]
  · intro hc
    exact ⟨_, _, _, _, 𝟙 (𝟙_ C), c.hom, ⟨_, length_unit, rfl⟩, hc, mk_id_tensor _⟩

theorem beside_ids_zero (A : Set (Arrow C)) : beside A (ids C 0) = A := by
  ext c
  constructor
  · rintro ⟨_, _, _, _, f, p, hf, ⟨X, hX, e⟩, rfl⟩
    cases e
    obtain rfl := eq_unit hX
    rwa [mk_tensor_id]
  · intro hc
    exact ⟨_, _, _, _, c.hom, 𝟙 (𝟙_ C), hc, ⟨_, length_unit, rfl⟩, mk_tensor_id _⟩

theorem mem_beside_ids {A : Set (Arrow C)} {n : ℕ} {c : Arrow C} : c ∈ beside A (ids C n) ↔
    ∃ f ∈ A, ∃ Z, length Z = n ∧ Arrow.mk (f.hom ▷ Z) = c := by
  constructor
  · rintro ⟨_, _, _, _, f, g, hf, ⟨Z, hZ, e⟩, rfl⟩
    cases e
    exact ⟨_, hf, _, hZ, by rw [tensorHom_id]; rfl⟩
  · rintro ⟨f, hf, Z, hZ, rfl⟩
    exact ⟨_, _, _, _, f.hom, 𝟙 Z, hf, ⟨Z, hZ, rfl⟩, by rw [tensorHom_id]⟩

theorem mem_ids_beside {A : Set (Arrow C)} {n : ℕ} {c : Arrow C} : c ∈ beside (ids C n) A ↔
    ∃ Z, length Z = n ∧ ∃ f ∈ A, Arrow.mk (Z ◁ f.hom) = c := by
  constructor
  · rintro ⟨_, _, _, _, g, f, ⟨Z, hZ, e⟩, hf, rfl⟩
    cases e
    exact ⟨_, hZ, _, hf, by rw [id_tensorHom]; rfl⟩
  · rintro ⟨Z, hZ, f, hf, rfl⟩
    exact ⟨_, _, _, _, 𝟙 Z, f.hom, ⟨Z, hZ, rfl⟩, hf, by rw [id_tensorHom]⟩

/-- The numbers of ends of unoriented tangles. -/
structure Ends (C : Type u) where
  /-- The number of ends. -/
  number : ℕ

/-- The families of arrows between the words of two lengths. -/
@[ext]
structure Family (m n : Ends C) where
  /-- The arrows. -/
  arrows : Set (Arrow C)
  length_left : ∀ a ∈ arrows, length a.left = m.number
  length_right : ∀ a ∈ arrows, length a.right = n.number

namespace Ends

instance category : Category (Ends C) where
  Hom := Family
  id n := ⟨ids C n.number, by rintro _ ⟨X, hX, rfl⟩; exact hX, by rintro _ ⟨X, hX, rfl⟩; exact hX⟩
  comp A B := ⟨stack A.arrows B.arrows,
    by rintro _ ⟨X, Y, Z, f, g, hf, hg, rfl⟩; exact A.length_left (Arrow.mk f) hf,
    by rintro _ ⟨X, Y, Z, f, g, hf, hg, rfl⟩; exact B.length_right (Arrow.mk g) hg⟩
  id_comp A := Family.ext (ids_stack A.length_left)
  comp_id A := Family.ext (stack_ids A.length_right)
  assoc A B D := Family.ext (stack_assoc _ _ _)

/-- The arrows of a family. -/
abbrev val {m n : Ends C} (f : m ⟶ n) : Set (Arrow C) := Family.arrows f

theorem hom_ext {m n : Ends C} {f g : m ⟶ n} (h : val f = val g) : f = g :=
  Family.ext h

theorem val_comp {m n k : Ends C} (f : m ⟶ n) (g : n ⟶ k) : val (f ≫ g) = stack (val f) (val g) :=
  rfl

theorem val_id (n : Ends C) : val (𝟙 n) = ids C n.number :=
  rfl

theorem val_identity_comp {m n k : Ends C} (f : m ⟶ n) [IsIdentity f] (g : n ⟶ k) :
    val (f ≫ g) = val g := by
  obtain ⟨rfl, e⟩ := IsIdentity.exists_eq f
  rw [e, eqToHom_refl, Category.id_comp]

theorem val_comp_identity {m n k : Ends C} (f : m ⟶ n) (g : n ⟶ k) [IsIdentity g] :
    val (f ≫ g) = val f := by
  obtain ⟨rfl, e⟩ := IsIdentity.exists_eq g
  rw [e, eqToHom_refl, Category.comp_id]

theorem val_identity {m n : Ends C} (f : m ⟶ n) [IsIdentity f] : val f = ids C m.number := by
  rw [← Category.comp_id f, val_identity_comp, val_id]
  obtain ⟨rfl, -⟩ := IsIdentity.exists_eq f
  rfl

/-- Families side by side. -/
def tensorFamily {m n m' n' : Ends C} (f : m ⟶ n) (g : m' ⟶ n') :
    (⟨m.number + m'.number⟩ : Ends C) ⟶ ⟨n.number + n'.number⟩ where
  arrows := beside (val f) (val g)
  length_left := by
    rintro _ ⟨_, _, _, _, f', g', hf, hg, rfl⟩
    exact (length_tensor _ _).trans (congrArg₂ (· + ·) (f.length_left _ hf) (g.length_left _ hg))
  length_right := by
    rintro _ ⟨_, _, _, _, f', g', hf, hg, rfl⟩
    exact (length_tensor _ _).trans (congrArg₂ (· + ·) (f.length_right _ hf) (g.length_right _ hg))

instance monoidalStruct : MonoidalCategoryStruct (Ends C) where
  tensorObj m n := ⟨m.number + n.number⟩
  tensorHom f g := tensorFamily f g
  whiskerLeft m _ _ f := tensorFamily (𝟙 m) f
  whiskerRight f n := tensorFamily f (𝟙 n)
  tensorUnit := ⟨0⟩
  associator _ _ _ := eqToIso (congrArg mk (Nat.add_assoc _ _ _))
  leftUnitor _ := eqToIso (congrArg mk (Nat.zero_add _))
  rightUnitor _ := eqToIso (congrArg mk (Nat.add_zero _))

theorem val_tensor {m n m' n' : Ends C} (f : m ⟶ n) (g : m' ⟶ n') :
    val (f ⊗ₘ g) = beside (val f) (val g) :=
  rfl

theorem val_whiskerLeft (k : Ends C) {m n : Ends C} (f : m ⟶ n) :
    val (k ◁ f) = beside (ids C k.number) (val f) :=
  rfl

theorem val_whiskerRight {m n : Ends C} (f : m ⟶ n) (k : Ends C) :
    val (f ▷ k) = beside (val f) (ids C k.number) :=
  rfl

instance (m n k : Ends C) : IsIdentity (α_ m n k).hom := ⟨congrArg mk (Nat.add_assoc _ _ _), rfl⟩

instance (n : Ends C) : IsIdentity (λ_ n).hom := ⟨congrArg mk (Nat.zero_add _), rfl⟩

instance (n : Ends C) : IsIdentity (ρ_ n).hom := ⟨congrArg mk (Nat.add_zero _), rfl⟩

theorem id_tensor_id (m n : Ends C) : (𝟙 m ⊗ₘ 𝟙 n) = 𝟙 (m ⊗ n) :=
  hom_ext (beside_ids _ _)

theorem isIdentity_tensor {m n m' n' : Ends C} (f : m ⟶ n) (g : m' ⟶ n') [IsIdentity f]
    [IsIdentity g] : IsIdentity (f ⊗ₘ g) := by
  obtain ⟨rfl, e⟩ := IsIdentity.exists_eq f
  obtain ⟨rfl, e'⟩ := IsIdentity.exists_eq g
  exact ⟨rfl, by rw [e, e', eqToHom_refl, eqToHom_refl, id_tensor_id, eqToHom_refl]⟩

attribute [local instance] isIdentity_tensor

instance monoidalCategory : MonoidalCategory (Ends C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := id_tensor_id)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      hom_ext (stack_beside (Family.length_right f₁) (Family.length_left g₁)))
    (associator_naturality := fun f₁ f₂ f₃ => hom_ext (by
      rw [val_comp_identity, val_identity_comp]
      exact beside_assoc _ _ _))
    (leftUnitor_naturality := fun f => hom_ext (by
      rw [val_comp_identity, val_identity_comp]
      exact ids_zero_beside _))
    (rightUnitor_naturality := fun f => hom_ext (by
      rw [val_comp_identity, val_identity_comp]
      exact beside_ids_zero _))
    (pentagon := fun _ _ _ _ => IsIdentity.eq _ _)
    (triangle := fun _ _ => IsIdentity.eq _ _)

end Ends

end WordCategory

end CategoryTheory
