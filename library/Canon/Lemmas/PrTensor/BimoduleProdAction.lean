/-
The one-sided action of `A × Bᴹᵒᵖ` attached to a bimodule action: its associativity
isomorphism and its laws, on components.
-/
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# A bimodule action is an action of `A × Bᴹᵒᵖ`: the laws on components

Let `A` act on `M` from the left and `B` from the right, with a middle associativity
isomorphism `(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)` (`CategoryTheory.MonoidalCategory.BimoduleAction`).
Then the product of `A` with `B` with the reversed tensor product acts on `M` from the left,
the pair of `a` and `b` sending `m` to `(a ⊙ₗ m) ⊙ᵣ b`. This file proves the laws of that
action for objects `a : A`, `b : B` and morphisms of `A`, `B`, `M` taken one by one, so that
a test can assemble them into Mathlib's `MonoidalLeftAction (A × Bᴹᵒᵖ) M`.

* `PrTensorLemmas.prodMopAssoc`: the associativity isomorphism
  `((a ⊗ a') ⊙ₗ m) ⊙ᵣ (b' ⊗ b) ≅ (a ⊙ₗ ((a' ⊙ₗ m) ⊙ᵣ b')) ⊙ᵣ b`, composed of the two
  associativity isomorphisms of the actions and the middle associativity isomorphism.
* `PrTensorLemmas.prodMopAssoc_naturality`: it is natural in the five variables; this uses
  the three naturalities of the middle associativity isomorphism
  (`PrTensorLemmas.middleAssoc_naturality`).
* `PrTensorLemmas.prodMop_pentagon`: its pentagon, which uses both pentagons of the bimodule
  action.
* `PrTensorLemmas.prodMop_leftUnitor`, `PrTensorLemmas.prodMop_rightUnitor`: its unit
  triangles, which use the two triangles of the bimodule action.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
  BimoduleAction

variable {A B M : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category M] [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleAction A B M]

/-- The associativity isomorphism of the action of `A × Bᴹᵒᵖ` given by a bimodule action:
`((a ⊗ a') ⊙ₗ m) ⊙ᵣ (b' ⊗ b) ≅ (a ⊙ₗ ((a' ⊙ₗ m) ⊙ᵣ b')) ⊙ᵣ b`. -/
def prodMopAssoc (a a' : A) (b b' : B) (m : M) :
    ((a ⊗ a') ⊙ₗ m) ⊙ᵣ (b' ⊗ b) ≅ (a ⊙ₗ ((a' ⊙ₗ m) ⊙ᵣ b')) ⊙ᵣ b :=
  αᵣ ((a ⊗ a') ⊙ₗ m) b' b ≪≫ (MonoidalRightAction.actionRight M b).mapIso
    ((MonoidalRightAction.actionRight M b').mapIso (αₗ a a' m) ≪≫ middleAssoc a (a' ⊙ₗ m) b')

/-- The forward map of `prodMopAssoc` is the associator of the right action, followed by the right
action of `b` on the composite of the associator of the left action, acted on by `b'`, with the
middle associator. -/
theorem prodMopAssoc_hom (a a' : A) (b b' : B) (m : M) :
    (prodMopAssoc a a' b b' m).hom = (αᵣ ((a ⊗ a') ⊙ₗ m) b' b).hom ≫
      ((αₗ a a' m).hom ⊵ᵣ b' ≫ (middleAssoc a (a' ⊙ₗ m) b').hom) ⊵ᵣ b :=
  rfl

omit [MonoidalLeftAction A M] [BimoduleAction A B M] in
/-- The inverse of the associator of the right action is natural in the object acted on. -/
theorem actionHomLeft_actionAssocIso_inv {x y : M} (f : x ⟶ y) (b b' : B) :
    (f ⊵ᵣ b) ⊵ᵣ b' ≫ (αᵣ y b b').inv = (αᵣ x b b').inv ≫ f ⊵ᵣ (b ⊗ b') := by
  rw [MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc]

omit [MonoidalLeftAction A M] [BimoduleAction A B M] in
/-- The associator of the right action is natural in the object acted on. -/
theorem actionHomLeft_actionAssocIso_hom {x y : M} (f : x ⟶ y) (b b' : B) :
    f ⊵ᵣ (b ⊗ b') ≫ (αᵣ y b b').hom = (αᵣ x b b').hom ≫ (f ⊵ᵣ b) ⊵ᵣ b' := by
  rw [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The middle associativity isomorphism of a bimodule action is natural in the three
variables at once. -/
theorem middleAssoc_naturality {a a' : A} {m m' : M} {b b' : B} (f : a ⟶ a') (g : m ⟶ m')
    (h : b ⟶ b') :
    ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (middleAssoc a' m' b').hom =
      (middleAssoc a m b).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)) := by
  have h₁ := BimoduleAction.middleAssoc_naturality_left (B := B) f m b
  have h₂ := BimoduleAction.middleAssoc_naturality_mid (A := A) (B := B) a' g b
  have h₃ := BimoduleAction.middleAssoc_naturality_right (A := A) a' m' h
  rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, h₃,
    reassoc_of% h₂, reassoc_of% h₁, MonoidalLeftAction.actionHom_def,
    MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHomRight_comp]

/-- The associativity isomorphism of the action of `A × Bᴹᵒᵖ` is natural in its five
variables at once. -/
theorem prodMopAssoc_naturality {a₁ a₂ a₁' a₂' : A} {b₁ b₂ b₁' b₂' : B} {m₁ m₂ : M}
    (f : a₁ ⟶ a₂) (f' : a₁' ⟶ a₂') (u : b₁ ⟶ b₂) (u' : b₁' ⟶ b₂') (h : m₁ ⟶ m₂) :
    (((f ⊗ₘ f') ⊙ₗₘ h) ⊙ᵣₘ (u' ⊗ₘ u)) ≫ (prodMopAssoc a₂ a₂' b₂ b₂' m₂).hom =
      (prodMopAssoc a₁ a₁' b₁ b₁' m₁).hom ≫ ((f ⊙ₗₘ ((f' ⊙ₗₘ h) ⊙ᵣₘ u')) ⊙ᵣₘ u) := by
  have hL : ∀ {b b' : B} (v : b ⟶ b') {x y z : M} (p : x ⟶ y) (q : y ⟶ z),
      (p ⊙ᵣₘ v) ≫ (q ⊵ᵣ b') = (p ≫ q) ⊙ᵣₘ v := by
    intros
    rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_comp,
      Category.comp_id]
  have hR : ∀ {b b' : B} (v : b ⟶ b') {x y z : M} (p : x ⟶ y) (q : y ⟶ z),
      (p ⊵ᵣ b) ≫ (q ⊙ᵣₘ v) = (p ≫ q) ⊙ᵣₘ v := by
    intros
    rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_comp,
      Category.id_comp]
  rw [prodMopAssoc_hom, prodMopAssoc_hom,
    MonoidalRightAction.actionAssocIso_hom_naturality_assoc, Category.assoc, hL, hR]
  congr 2
  rw [← Category.assoc, hL, MonoidalLeftAction.actionAssocIso_hom_naturality, ← hR,
    Category.assoc, Category.assoc, middleAssoc_naturality]

omit [BimoduleAction A B M] in
/-- The action of `A × Bᴹᵒᵖ` on a pair of morphisms is the action of the first followed by
the action of the second. -/
theorem prodMop_actionHom_def {a a' : A} {b b' : B} {m m' : M} (f : a ⟶ a') (u : b ⟶ b')
    (g : m ⟶ m') :
    (f ⊙ₗₘ g) ⊙ᵣₘ u = ((f ⊵ₗ m) ⊙ᵣₘ u) ≫ (a' ⊴ₗ g) ⊵ᵣ b' := by
  rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_comp,
    Category.comp_id, ← MonoidalLeftAction.actionHom_def]

omit [BimoduleAction A B M] in
/-- The unit isomorphism of the action of `A × Bᴹᵒᵖ` is natural. -/
theorem prodMop_unit_naturality {m m' : M} (f : m ⟶ m') :
    ((ρᵣ (𝟙_ A ⊙ₗ m)).hom ≫ (λₗ m).hom) ≫ f =
      (𝟙_ A ⊴ₗ f) ⊵ᵣ 𝟙_ B ≫ (ρᵣ (𝟙_ A ⊙ₗ m')).hom ≫ (λₗ m').hom := by
  rw [Category.assoc, MonoidalLeftAction.actionUnitIso_hom_naturality,
    MonoidalRightAction.actionUnitIso_hom_naturality_assoc]

/-- The action of `A × Bᴹᵒᵖ` on a morphism of the second factor of a tensor product. -/
theorem prodMop_whiskerLeft (a : A) (b : B) {a₁ a₂ : A} {b₁ b₂ : B} (f : a₁ ⟶ a₂)
    (u : b₁ ⟶ b₂) (m : M) :
    ((a ◁ f) ⊵ₗ m) ⊙ᵣₘ (u ▷ b) = (prodMopAssoc a a₁ b b₁ m).hom ≫
      (a ⊴ₗ ((f ⊵ₗ m) ⊙ᵣₘ u)) ⊵ᵣ b ≫ (prodMopAssoc a a₂ b b₂ m).inv := by
  have h := prodMopAssoc_naturality (𝟙 a) f (𝟙 b) u (𝟙 m)
  rw [← Iso.eq_comp_inv, Category.assoc, id_tensorHom, tensorHom_id,
    MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
    MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h
  exact h

/-- The action of `A × Bᴹᵒᵖ` on a morphism of the first factor of a tensor product. -/
theorem prodMop_whiskerRight {a₁ a₂ : A} {b₁ b₂ : B} (a' : A) (b' : B) (f : a₁ ⟶ a₂)
    (u : b₁ ⟶ b₂) (m : M) :
    ((f ▷ a') ⊵ₗ m) ⊙ᵣₘ (b' ◁ u) = (prodMopAssoc a₁ a' b₁ b' m).hom ≫
      ((f ⊵ₗ ((a' ⊙ₗ m) ⊙ᵣ b')) ⊙ᵣₘ u) ≫ (prodMopAssoc a₂ a' b₂ b' m).inv := by
  have h := prodMopAssoc_naturality f (𝟙 a') u (𝟙 b') (𝟙 m)
  rw [← Iso.eq_comp_inv, Category.assoc, tensorHom_id, id_tensorHom,
    MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.actionHom_id] at h
  exact h

/-- The inner part of the pentagon of the action of `A × Bᴹᵒᵖ`: the pentagon of the left
action and both pentagons of the bimodule action. -/
theorem prodMop_pentagon_inner (a a' a'' : A) (b' b'' : B) (m : M) :
    ((αₗ (a ⊗ a') a'' m).hom ⊵ᵣ b'') ⊵ᵣ b' ≫ (middleAssoc (a ⊗ a') (a'' ⊙ₗ m) b'').hom ⊵ᵣ b' ≫
        (αₗ a a' ((a'' ⊙ₗ m) ⊙ᵣ b'')).hom ⊵ᵣ b' ≫
        (middleAssoc a (a' ⊙ₗ ((a'' ⊙ₗ m) ⊙ᵣ b'')) b').hom =
      (αᵣ (((a ⊗ a') ⊗ a'') ⊙ₗ m) b'' b').inv ≫ ((α_ a a' a'').hom ⊵ₗ m) ⊵ᵣ (b'' ⊗ b') ≫
        (αₗ a (a' ⊗ a'') m).hom ⊵ᵣ (b'' ⊗ b') ≫ (middleAssoc a ((a' ⊗ a'') ⊙ₗ m) (b'' ⊗ b')).hom ≫
        a ⊴ₗ (αᵣ ((a' ⊗ a'') ⊙ₗ m) b'' b').hom ≫ a ⊴ₗ ((αₗ a' a'' m).hom ⊵ᵣ b'') ⊵ᵣ b' ≫
          a ⊴ₗ (middleAssoc a' (a'' ⊙ₗ m) b'').hom ⊵ᵣ b' := by
  have e1 := congrArg (· ⊵ᵣ b') (BimoduleAction.pentagon_left (B := B) a a' (a'' ⊙ₗ m) b'')
  have e2 := BimoduleAction.middleAssoc_naturality_mid (A := A) (B := B) a
    (middleAssoc a' (a'' ⊙ₗ m) b'').hom b'
  have e3 := congrArg (fun f => (f ⊵ᵣ b'') ⊵ᵣ b')
    (MonoidalLeftAction.associator_actionHom a a' a'' m)
  have e4 := ((Iso.inv_comp_eq _).2
    (BimoduleAction.pentagon_right (A := A) (B := B) a (a' ⊙ₗ a'' ⊙ₗ m) b'' b')).symm
  have e5 := BimoduleAction.middleAssoc_naturality_mid (A := A) (B := B) a (αₗ a' a'' m).hom
    (b'' ⊗ b')
  simp only [MonoidalRightAction.comp_actionHomLeft] at e1 e3
  slice_lhs 2 3 => rw [e1]
  slice_lhs 4 5 => rw [e2]
  slice_lhs 1 2 => rw [← e3]
  slice_lhs 4 5 => rw [e4]
  slice_lhs 3 4 => rw [actionHomLeft_actionAssocIso_inv]
  slice_lhs 2 3 => rw [actionHomLeft_actionAssocIso_inv]
  slice_lhs 1 2 => rw [actionHomLeft_actionAssocIso_inv]
  slice_lhs 4 5 => rw [e5]
  slice_lhs 5 6 => rw [← MonoidalLeftAction.actionHomRight_comp,
    actionHomLeft_actionAssocIso_hom, MonoidalLeftAction.actionHomRight_comp]
  simp only [Category.assoc]

/-- The pentagon of the action of `A × Bᴹᵒᵖ`. -/
theorem prodMop_pentagon (a a' a'' : A) (b b' b'' : B) (m : M) :
    (((α_ a a' a'').hom ⊵ₗ m) ⊙ᵣₘ (α_ b'' b' b).inv) ≫
      (prodMopAssoc a (a' ⊗ a'') b (b'' ⊗ b') m).hom ≫
      (a ⊴ₗ (prodMopAssoc a' a'' b' b'' m).hom) ⊵ᵣ b =
    (prodMopAssoc (a ⊗ a') a'' (b' ⊗ b) b'' m).hom ≫
      (prodMopAssoc a a' b b' ((a'' ⊙ₗ m) ⊙ᵣ b'')).hom := by
  have key := congrArg (· ⊵ᵣ b) (prodMop_pentagon_inner a a' a'' b' b'' m)
  have pre : (((a ⊗ a') ⊗ a'') ⊙ₗ m) ⊴ᵣ (α_ b'' b' b).inv ≫
      (αᵣ (((a ⊗ a') ⊗ a'') ⊙ₗ m) (b'' ⊗ b') b).hom =
      (αᵣ (((a ⊗ a') ⊗ a'') ⊙ₗ m) b'' (b' ⊗ b)).hom ≫
        (αᵣ ((((a ⊗ a') ⊗ a'') ⊙ₗ m) ⊙ᵣ b'') b' b).hom ≫
        (αᵣ (((a ⊗ a') ⊗ a'') ⊙ₗ m) b'' b').inv ⊵ᵣ b := by
    have h := MonoidalRightAction.actionHom_associator b'' b' b (((a ⊗ a') ⊗ a'') ⊙ₗ m)
    rw [← cancel_epi ((((a ⊗ a') ⊗ a'') ⊙ₗ m) ⊴ᵣ (α_ b'' b' b).hom),
      MonoidalRightAction.actionHomRight_hom_inv_assoc, reassoc_of% h,
      MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
  simp only [prodMopAssoc_hom, MonoidalRightAction.actionHom_def,
    MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc] at key ⊢
  slice_rhs 3 4 => rw [actionHomLeft_actionAssocIso_hom]
  slice_rhs 2 3 => rw [actionHomLeft_actionAssocIso_hom]
  slice_rhs 3 6 => rw [key]
  slice_rhs 1 3 => rw [← pre]
  slice_lhs 1 2 => rw [← MonoidalRightAction.action_exchange]
  slice_lhs 2 3 => rw [actionHomLeft_actionAssocIso_hom]
  simp only [Category.assoc]

/-- The left unit triangle of the action of `A × Bᴹᵒᵖ`. -/
theorem prodMop_leftUnitor (a : A) (b : B) (m : M) :
    ((λ_ a).hom ⊵ₗ m) ⊙ᵣₘ (ρ_ b).hom =
      (prodMopAssoc (𝟙_ A) a (𝟙_ B) b m).hom ≫ (ρᵣ (𝟙_ A ⊙ₗ ((a ⊙ₗ m) ⊙ᵣ b))).hom ≫
        (λₗ ((a ⊙ₗ m) ⊙ᵣ b)).hom := by
  rw [MonoidalRightAction.actionHom_def', MonoidalRightAction.actionHom_rightUnitor,
    MonoidalLeftAction.leftUnitor_actionHom, prodMopAssoc_hom, Category.assoc, Category.assoc]
  congr 1
  rw [← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Category.assoc,
    BimoduleAction.triangle_left, MonoidalRightAction.comp_actionHomLeft]

/-- The right unit triangle of the action of `A × Bᴹᵒᵖ`. -/
theorem prodMop_rightUnitor (a : A) (b : B) (m : M) :
    ((ρ_ a).hom ⊵ₗ m) ⊙ᵣₘ (λ_ b).hom =
      (prodMopAssoc a (𝟙_ A) b (𝟙_ B) m).hom ≫
        (a ⊴ₗ ((ρᵣ (𝟙_ A ⊙ₗ m)).hom ≫ (λₗ m).hom)) ⊵ᵣ b := by
  rw [MonoidalRightAction.actionHom_def', MonoidalRightAction.actionHom_leftUnitor,
    MonoidalLeftAction.rightUnitor_actionHom, prodMopAssoc_hom, Category.assoc, Category.assoc]
  congr 1
  rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft]
  congr 1
  rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    reassoc_of% (BimoduleAction.triangle_right (A := A) (B := B) a (𝟙_ A ⊙ₗ m)),
    ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc]

end PrTensorLemmas
