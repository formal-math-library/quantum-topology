/-
The braiding and the twist of the category of families of arrows between words.
-/
import Canon.TensorCat.Ribbon
import Canon.Lemmas.StatementNotions.RelativeCobordism.WordFamilies

/-!
# The braiding of families of arrows between words

The category of families of arrows between the words of a braided category is braided: the crossings
of two bundles are the braidings of all pairs of words of the two lengths.  In the same way a twist
of the category of words gives a twist of the category of families.

## Main definitions

* `CategoryTheory.WordCategory.Ends.braidedCategory`: the braiding.
* `CategoryTheory.WordCategory.Ends.twist`: the twist.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.WordCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [WordCategory C]

section Braided

variable [BraidedCategory C]

variable (C) in
/-- The crossings of the words of two lengths. -/
def crossings (m n : ℕ) : Set (Arrow C) :=
  {c | ∃ X Y : C, length X = m ∧ length Y = n ∧ Arrow.mk (β_ X Y).hom = c}

variable (C) in
/-- The inverse crossings of the words of two lengths. -/
def crossingsInv (m n : ℕ) : Set (Arrow C) :=
  {c | ∃ X Y : C, length X = m ∧ length Y = n ∧ Arrow.mk (β_ X Y).inv = c}

theorem stack_crossings (m n : ℕ) :
    stack (crossings C m n) (crossingsInv C m n) = ids C (m + n) := by
  ext c
  constructor
  · rintro ⟨_, _, _, f, g, ⟨X, Y, hX, hY, e₁⟩, ⟨U, V, hU, hV, e₂⟩, rfl⟩
    cases e₁
    obtain ⟨h₁, h₂⟩ := tensor_injective (hV.trans hY.symm) (congrArg Comma.left e₂)
    subst h₁ h₂
    cases e₂
    exact ⟨_, (length_tensor _ _).trans (congrArg₂ (· + ·) hX hY), by rw [Iso.hom_inv_id]⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨Y, Z, hY, hZ, rfl⟩ := exists_tensor hX
    exact ⟨_, _, _, (β_ Y Z).hom, (β_ Y Z).inv, ⟨Y, Z, hY, hZ, rfl⟩, ⟨Y, Z, hY, hZ, rfl⟩,
      by rw [Iso.hom_inv_id]⟩

theorem stack_crossingsInv (m n : ℕ) :
    stack (crossingsInv C m n) (crossings C m n) = ids C (n + m) := by
  ext c
  constructor
  · rintro ⟨_, _, _, f, g, ⟨X, Y, hX, hY, e₁⟩, ⟨U, V, hU, hV, e₂⟩, rfl⟩
    cases e₁
    obtain ⟨h₁, h₂⟩ := tensor_injective (hU.trans hX.symm) (congrArg Comma.left e₂)
    subst h₁ h₂
    cases e₂
    exact ⟨_, (length_tensor _ _).trans (congrArg₂ (· + ·) hY hX), by rw [Iso.inv_hom_id]⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨Y, Z, hY, hZ, rfl⟩ := exists_tensor hX
    exact ⟨_, _, _, (β_ Z Y).inv, (β_ Z Y).hom, ⟨Z, Y, hZ, hY, rfl⟩, ⟨Z, Y, hZ, hY, rfl⟩,
      by rw [Iso.inv_hom_id]⟩

theorem stack_beside_crossings {A B : Set (Arrow C)} {m n m' n' : ℕ}
    (hA : ∀ a ∈ A, length a.left = m ∧ length a.right = n)
    (hB : ∀ b ∈ B, length b.left = m' ∧ length b.right = n') :
    stack (beside A B) (crossings C n n') = stack (crossings C m m') (beside B A) := by
  ext c
  constructor
  · rintro ⟨_, _, _, p, q, ⟨_, _, _, _, f, g, hf, hg, e₁⟩, ⟨U, V, hU, hV, e₂⟩, rfl⟩
    cases e₁
    obtain ⟨h₁, h₂⟩ := tensor_injective (hU.trans (hA _ hf).2.symm) (congrArg Comma.left e₂)
    dsimp only [Arrow.mk_right] at h₁ h₂
    subst h₁ h₂
    cases e₂
    exact ⟨_, _, _, (β_ _ _).hom, g ⊗ₘ f, ⟨_, _, (hA _ hf).1, (hB _ hg).1, rfl⟩,
      ⟨_, _, _, _, g, f, hg, hf, rfl⟩, by rw [BraidedCategory.braiding_naturality]⟩
  · rintro ⟨_, _, _, p, q, ⟨U, V, hU, hV, e₁⟩, ⟨_, _, _, _, g, f, hg, hf, e₂⟩, rfl⟩
    cases e₁
    obtain ⟨h₁, h₂⟩ := tensor_injective ((hB _ hg).1.trans hV.symm) (congrArg Comma.left e₂)
    dsimp only [Arrow.mk_left] at h₁ h₂
    subst h₁ h₂
    cases e₂
    exact ⟨_, _, _, f ⊗ₘ g, (β_ _ _).hom, ⟨_, _, _, _, f, g, hf, hg, rfl⟩,
      ⟨_, _, (hA _ hf).2, (hB _ hg).2, rfl⟩, by rw [BraidedCategory.braiding_naturality]⟩

theorem crossings_add_right (m n k : ℕ) : crossings C m (n + k) =
    stack (beside (crossings C m n) (ids C k)) (beside (ids C n) (crossings C m k)) := by
  have key : ∀ X Y Z : C, Arrow.mk (β_ X (Y ⊗ Z)).hom =
      Arrow.mk ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) := fun X Y Z => by
    rw [BraidedCategory.braiding_tensor_right_hom, mk_identity_comp, ← Category.assoc,
      ← Category.assoc, mk_comp_identity, Category.assoc]
  ext c
  simp only [mem_stack, mem_beside_ids, mem_ids_beside]
  constructor
  · rintro ⟨X, W, hX, hW, rfl⟩
    obtain ⟨Y, Z, hY, hZ, rfl⟩ := exists_tensor hW
    obtain ⟨h, e⟩ := IsIdentity.exists_eq (α_ Y X Z).hom
    refine ⟨_, ⟨_, ⟨X, Y, hX, hY, rfl⟩, Z, hZ, rfl⟩, _, ⟨Y, hY, _, ⟨X, Z, hX, hZ, rfl⟩, rfl⟩, h, ?_⟩
    rw [key, e]
    rfl
  · rintro ⟨_, ⟨_, ⟨X, Y, hX, hY, rfl⟩, Z, hZ, rfl⟩, _, ⟨Y', hY', _, ⟨X', Z', hX', hZ', rfl⟩, rfl⟩,
      h, rfl⟩
    obtain ⟨h', e⟩ := IsIdentity.exists_eq (α_ Y X Z).hom
    obtain ⟨h₁, h₂⟩ := tensor_injective (hY.trans hY'.symm) (h'.symm.trans h)
    subst h₁
    obtain ⟨h₃, h₄⟩ := tensor_injective (hX.trans hX'.symm) h₂
    subst h₃ h₄
    refine ⟨X, Y ⊗ Z, hX, (length_tensor _ _).trans (congrArg₂ (· + ·) hY hZ), ?_⟩
    rw [key, e]
    rfl

theorem crossings_add_left (m n k : ℕ) : crossings C (m + n) k =
    stack (beside (ids C m) (crossings C n k)) (beside (crossings C m k) (ids C n)) := by
  have key : ∀ X Y Z : C, Arrow.mk (β_ (X ⊗ Y) Z).hom =
      Arrow.mk (X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y) := fun X Y Z => by
    rw [BraidedCategory.braiding_tensor_left_hom, mk_identity_comp, ← Category.assoc,
      ← Category.assoc, mk_comp_identity, Category.assoc]
  ext c
  simp only [mem_stack, mem_beside_ids, mem_ids_beside]
  constructor
  · rintro ⟨W, Z, hW, hZ, rfl⟩
    obtain ⟨X, Y, hX, hY, rfl⟩ := exists_tensor hW
    obtain ⟨h, e⟩ := IsIdentity.exists_eq (α_ X Z Y).inv
    refine ⟨_, ⟨X, hX, _, ⟨Y, Z, hY, hZ, rfl⟩, rfl⟩, _, ⟨_, ⟨X, Z, hX, hZ, rfl⟩, Y, hY, rfl⟩, h, ?_⟩
    rw [key, e]
    rfl
  · rintro ⟨_, ⟨X, hX, _, ⟨Y, Z, hY, hZ, rfl⟩, rfl⟩, _, ⟨_, ⟨X', Z', hX', hZ', rfl⟩, Y', hY', rfl⟩,
      h, rfl⟩
    obtain ⟨h', e⟩ := IsIdentity.exists_eq (α_ X Z Y).inv
    obtain ⟨h'', -⟩ := IsIdentity.exists_eq (α_ X' Z' Y').hom
    obtain ⟨h₁, h₂⟩ := tensor_injective (hX.trans hX'.symm) (h.trans h'')
    subst h₁
    obtain ⟨h₃, h₄⟩ := tensor_injective (hZ.trans hZ'.symm) h₂
    subst h₃ h₄
    refine ⟨X ⊗ Y, Z, (length_tensor _ _).trans (congrArg₂ (· + ·) hX hY), hZ, ?_⟩
    rw [key, e]
    rfl

namespace Ends

/-- The crossings of two bundles. -/
def crossing (m n : Ends C) : m ⊗ n ≅ n ⊗ m where
  hom := ⟨crossings C m.number n.number,
    by rintro _ ⟨X, Y, hX, hY, rfl⟩; exact (length_tensor _ _).trans (congrArg₂ (· + ·) hX hY),
    by rintro _ ⟨X, Y, hX, hY, rfl⟩; exact (length_tensor _ _).trans (congrArg₂ (· + ·) hY hX)⟩
  inv := ⟨crossingsInv C m.number n.number,
    by rintro _ ⟨X, Y, hX, hY, rfl⟩; exact (length_tensor _ _).trans (congrArg₂ (· + ·) hY hX),
    by rintro _ ⟨X, Y, hX, hY, rfl⟩; exact (length_tensor _ _).trans (congrArg₂ (· + ·) hX hY)⟩
  hom_inv_id := hom_ext (stack_crossings _ _)
  inv_hom_id := hom_ext (stack_crossingsInv _ _)

theorem crossing_naturality {m n m' n' : Ends C} (f : m ⟶ n) (g : m' ⟶ n') :
    (f ⊗ₘ g) ≫ (crossing n n').hom = (crossing m m').hom ≫ (g ⊗ₘ f) :=
  hom_ext (stack_beside_crossings (fun _ h => ⟨f.length_left _ h, f.length_right _ h⟩)
    fun _ h => ⟨g.length_left _ h, g.length_right _ h⟩)

instance braidedCategory : BraidedCategory (Ends C) where
  braiding := crossing
  braiding_naturality_right m _ _ f := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact crossing_naturality (𝟙 m) f
  braiding_naturality_left f m := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact crossing_naturality f (𝟙 m)
  hexagon_forward m n k := hom_ext (by
    rw [val_identity_comp, val_comp_identity, val_comp, val_identity_comp]
    exact crossings_add_right _ _ _)
  hexagon_reverse m n k := hom_ext (by
    rw [val_identity_comp, val_comp_identity, val_comp, val_identity_comp]
    exact crossings_add_left _ _ _)

end Ends

end Braided

section Twist

variable (θ : 𝟭 C ≅ 𝟭 C)

namespace Ends

/-- The twists of the words of one length. -/
def twistAt (n : Ends C) : n ≅ n where
  hom := ⟨{c | ∃ X : C, length X = n.number ∧ Arrow.mk (θ.hom.app X) = c},
    by rintro _ ⟨X, hX, rfl⟩; exact hX, by rintro _ ⟨X, hX, rfl⟩; exact hX⟩
  inv := ⟨{c | ∃ X : C, length X = n.number ∧ Arrow.mk (θ.inv.app X) = c},
    by rintro _ ⟨X, hX, rfl⟩; exact hX, by rintro _ ⟨X, hX, rfl⟩; exact hX⟩
  hom_inv_id := hom_ext (by
    ext c
    constructor
    · rintro ⟨_, _, _, f, g, ⟨X, hX, e₁⟩, ⟨Y, hY, e₂⟩, rfl⟩
      cases e₁
      cases e₂
      exact ⟨_, hX, by rw [Iso.hom_inv_id_app]; rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨_, _, _, θ.hom.app X, θ.inv.app X, ⟨X, hX, rfl⟩, ⟨X, hX, rfl⟩,
        by rw [Iso.hom_inv_id_app]; rfl⟩)
  inv_hom_id := hom_ext (by
    ext c
    constructor
    · rintro ⟨_, _, _, f, g, ⟨X, hX, e₁⟩, ⟨Y, hY, e₂⟩, rfl⟩
      cases e₁
      cases e₂
      exact ⟨_, hX, by rw [Iso.inv_hom_id_app]; rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨_, _, _, θ.inv.app X, θ.hom.app X, ⟨X, hX, rfl⟩, ⟨X, hX, rfl⟩,
        by rw [Iso.inv_hom_id_app]; rfl⟩)

/-- The twist of families of arrows. -/
def twist : 𝟭 (Ends C) ≅ 𝟭 (Ends C) :=
  NatIso.ofComponents (twistAt θ) fun {m n} f => hom_ext (by
    ext c
    constructor
    · rintro ⟨_, _, _, f', g, hf, ⟨X, hX, e⟩, rfl⟩
      cases e
      exact ⟨_, _, _, θ.hom.app _, f', ⟨_, f.length_left _ hf, rfl⟩, hf,
        (congrArg Arrow.mk (θ.hom.naturality f')).symm⟩
    · rintro ⟨_, _, _, g, f', ⟨X, hX, e⟩, hf, rfl⟩
      cases e
      exact ⟨_, _, _, f', θ.hom.app _, hf, ⟨_, f.length_right _ hf, rfl⟩,
        congrArg Arrow.mk (θ.hom.naturality f')⟩)

variable {θ} [BraidedCategory C]

theorem isTwist_twist (hθ : TensorCat.IsTwist θ) : TensorCat.IsTwist (twist θ) := by
  intro m n
  refine hom_ext ?_
  ext c
  constructor
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨X, Y, hX, hY, rfl⟩ := exists_tensor hW
    exact ⟨_, _, _, (β_ X Y).hom, (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y),
      ⟨X, Y, hX, hY, rfl⟩, ⟨_, _, _, (β_ Y X).hom, θ.hom.app X ⊗ₘ θ.hom.app Y, ⟨Y, X, hY, hX, rfl⟩,
        ⟨_, _, _, _, θ.hom.app X, θ.hom.app Y, ⟨X, hX, rfl⟩, ⟨Y, hY, rfl⟩, rfl⟩, rfl⟩,
      congrArg Arrow.mk (hθ X Y).symm⟩
  · rintro ⟨_, _, _, f, g, ⟨X, Y, hX, hY, e₁⟩, ⟨_, _, _, f', g', ⟨Y', X', hY', hX', e₁'⟩,
      ⟨_, _, _, _, p, q, ⟨X'', hX'', e₂⟩, ⟨Y'', hY'', e₂'⟩, e₃⟩, e₄⟩, rfl⟩
    cases e₂
    cases e₂'
    cases e₁'
    obtain ⟨h₁, h₂⟩ := tensor_injective (hX''.trans hX'.symm) (congrArg Comma.left e₃)
    dsimp only [Functor.id_obj] at h₁ h₂
    subst h₁ h₂
    cases e₃
    cases e₁
    obtain ⟨h₃, h₄⟩ := tensor_injective (hY'.trans hY.symm) (congrArg Comma.left e₄)
    subst h₃ h₄
    cases e₄
    exact ⟨_, (length_tensor _ _).trans (congrArg₂ (· + ·) hX hY), congrArg Arrow.mk (hθ _ _)⟩

end Ends

end Twist

end CategoryTheory.WordCategory
