/-
The right partial trace of the braid group action on a tensor power: closing all the strands of
a braid but the first.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.ModifiedTrace.RibbonSystem
import Canon.Lemmas.TensorCat.DualKink

/-!
# Closing all the strands of a braid but the first

Let `θ` be a twist of a braided monoidal category with duals and `X` an object. A braid on
`n + 1` strands acts on `X^{⊗(n+1)} = X ⊗ X^{⊗n}` (`BraidRep.rep`), and the right partial trace
of this action over `X^{⊗n}` (`ModifiedTrace.rightPartialTrace`) closes all the strands but the
first.

* The calculus of the right partial trace, without linearity: it is natural in the strand that
  stays open, cyclic in the strand that is closed, a partial trace over a tensor product is an
  iterated partial trace, and a strand on the left is a bystander.
* Values: on one strand the identity; on two strands the generator gives `θ_X`, its inverse the
  inverse of `θ_X`; on three strands `σ₀ σ₁` gives `θ_X ∘ θ_X` and `σ₀ σ₁⁻¹` the identity.
* The partial closure is invariant under conjugation by the generators that do not touch the
  first strand, and its trace is the trace of the action of the braid.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace BraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

open Braid.BraidGroup

/-! ### The action of some braids on two and on three strands -/

/-- The action of the trivial braid on two strands, written with the identity of `X ⊗ X`. -/
theorem rep_two_one_hom (X : C) :
    (rep X 2 (1 : Braid.BraidGroup 2)).hom =
      (α_ X X (𝟙_ C)).inv ≫ 𝟙 (X ⊗ X) ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom := by
  rw [map_one, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  rfl

/-- The action of the inverse of the generator of the braid group on two strands is the inverse
braiding of the two tensor factors, conjugated by the associator. -/
theorem rep_two_σ_inv_hom (X : C) :
    (rep X 2 (σ (n := 2) (0 : Fin 1))⁻¹).hom =
      (α_ X X (𝟙_ C)).inv ≫ (β_ X X).inv ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom := by
  rw [map_inv, rep_σ X 1 0]
  exact Category.assoc _ _ _

/-- The action of the cube of the generator of the braid group on two strands is the braiding
of the two tensor factors three times, conjugated by the associator. -/
theorem rep_two_σ_pow_three_hom (X : C) :
    (rep X 2 ((σ (n := 2) (0 : Fin 1)) ^ 3)).hom =
      (α_ X X (𝟙_ C)).inv ≫ ((β_ X X).hom ≫ (β_ X X).hom ≫ (β_ X X).hom) ▷ 𝟙_ C ≫
        (α_ X X (𝟙_ C)).hom := by
  have h : (rep X 2 ((σ (n := 2) (0 : Fin 1)) ^ 3)).hom =
      (rep X 2 (σ (n := 2) (0 : Fin 1))).hom ≫
        (rep X 2 (σ (n := 2) (0 : Fin 1))).hom ≫
          (rep X 2 (σ (n := 2) (0 : Fin 1))).hom := by
    rw [pow_three', map_mul, map_mul]
    rfl
  rw [h, rep_σ_zero_hom X 0]
  simp

/-- The action of `σ₀ σ₁` on three strands: the braiding of the last two tensor factors, then the
braiding of the first two. -/
theorem rep_three_σ_mul_σ_hom (X : C) :
    (rep X 3 (σ (n := 3) (0 : Fin 2) * σ (n := 3) (1 : Fin 2))).hom =
      X ◁ (rep X 2 (σ (n := 2) (0 : Fin 1))).hom ≫
        (α_ X X (tensorPow X 1)).inv ≫ (β_ X X).hom ▷ tensorPow X 1 ≫
          (α_ X X (tensorPow X 1)).hom := by
  have h : (rep X 3 (σ (n := 3) (0 : Fin 2) * σ (n := 3) (1 : Fin 2))).hom =
      (rep X 3 (σ (n := 3) ((0 : Fin 1).succ : Fin 2))).hom ≫
        (rep X 3 (σ (n := 3) (0 : Fin 2))).hom := by
    rw [map_mul]
    rfl
  exact h.trans (congrArg₂ (fun a b => a ≫ b) (rep_σ_succ_hom X 1 0)
    (rep_σ_zero_hom X 1))

/-- The action of `σ₀ σ₁⁻¹` on three strands: the inverse braiding of the last two tensor
factors, then the braiding of the first two. -/
theorem rep_three_σ_mul_σ_inv_hom (X : C) :
    (rep X 3 (σ (n := 3) (0 : Fin 2) * (σ (n := 3) (1 : Fin 2))⁻¹)).hom =
      X ◁ (rep X 2 (σ (n := 2) (0 : Fin 1))⁻¹).hom ≫
        (α_ X X (tensorPow X 1)).inv ≫ (β_ X X).hom ▷ tensorPow X 1 ≫
          (α_ X X (tensorPow X 1)).hom := by
  have h : (rep X 3 (σ (n := 3) (0 : Fin 2) * (σ (n := 3) (1 : Fin 2))⁻¹)).hom =
      (rep X 3 (σ (n := 3) ((0 : Fin 1).succ : Fin 2))).inv ≫
        (rep X 3 (σ (n := 3) (0 : Fin 2))).hom := by
    rw [map_mul, map_inv]
    rfl
  have h' : (rep X 3 (σ (n := 3) ((0 : Fin 1).succ : Fin 2))).inv =
      X ◁ (rep X 2 (σ (n := 2) (0 : Fin 1))⁻¹).hom := by
    rw [rep_σ X 2 (0 : Fin 1).succ, map_inv, rep_σ X 1 0]
    rfl
  exact h.trans (congrArg₂ (fun a b => a ≫ b) h' (rep_σ_zero_hom X 1))

end BraidRep

namespace ModifiedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-! ### The calculus of the right partial trace -/

/-- The right partial trace commutes with precomposition on the strand that stays open. -/
theorem rightPartialTrace_whiskerRight_comp (θ : 𝟭 C ≅ 𝟭 C) {U V V' : C} (W : C) (g : U ⟶ V)
    (h : V ⊗ W ⟶ V' ⊗ W) :
    rightPartialTrace θ W (g ▷ W ≫ h) = g ≫ rightPartialTrace θ W h :=
  @Pivotal.rightPartialTrace_comp_left C _ _ W Wᘁ _ (TensorCat.twistedPairing θ W) U V V' g h

/-- The right partial trace commutes with postcomposition on the strand that stays open. -/
theorem rightPartialTrace_comp_whiskerRight (θ : 𝟭 C ≅ 𝟭 C) {U V V' : C} (W : C)
    (h : V ⊗ W ⟶ V' ⊗ W) (g : V' ⟶ U) :
    rightPartialTrace θ W (h ≫ g ▷ W) = rightPartialTrace θ W h ≫ g :=
  @Pivotal.rightPartialTrace_comp_right C _ _ W Wᘁ _ (TensorCat.twistedPairing θ W) U V V' h g

/-- The right partial trace is cyclic in the strand that is closed: a morphism of that strand
may be moved from the bottom to the top. -/
theorem rightPartialTrace_whiskerLeft_comp (θ : 𝟭 C ≅ 𝟭 C) {V V' W W' : C} (p : W' ⟶ W)
    (h : V ⊗ W ⟶ V' ⊗ W') :
    rightPartialTrace θ W' (V ◁ p ≫ h) = rightPartialTrace θ W (h ≫ V' ◁ p) :=
  @Pivotal.rightPartialTrace_cyclic C _ _ W' W'ᘁ W Wᘁ _ (TensorCat.twistedPairing θ W') _
    (TensorCat.twistedPairing θ W) V V' p (TensorCat.matesAgree_twistedPairing θ p) h

/-- For a twist, the right partial trace over a tensor product is the iterated partial trace:
first over the last factor. -/
theorem rightPartialTrace_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {V V' : C} (Z W : C)
    (h : V ⊗ (Z ⊗ W) ⟶ V' ⊗ (Z ⊗ W)) :
    rightPartialTrace θ (Z ⊗ W) h =
      rightPartialTrace θ Z
        (rightPartialTrace θ W ((α_ V Z W).hom ≫ h ≫ (α_ V' Z W).inv)) := by
  let _ := fun X : C => TensorCat.twistedPairing θ X
  change Pivotal.rightPartialTrace (Z ⊗ W) (Z ⊗ W)ᘁ h =
    Pivotal.rightPartialTrace Z Zᘁ (Pivotal.rightPartialTrace W Wᘁ _)
  rw [Pivotal.rightPartialTrace_eq_of_matesAgree (Z ⊗ W) (Z ⊗ W)ᘁ (Wᘁ ⊗ Zᘁ)
    (TensorCat.matesAgree_twistedPairing_tensor hθ Z W), Pivotal.rightPartialTrace_tensor]

/-- The right partial trace of a morphism beside a bystander `Z` on its left. -/
theorem rightPartialTrace_associator_conj (θ : 𝟭 C ≅ 𝟭 C) {V V' : C} (Z W : C)
    (a : V ⊗ W ⟶ V' ⊗ W) :
    rightPartialTrace θ W ((α_ Z V W).hom ≫ Z ◁ a ≫ (α_ Z V' W).inv) =
      Z ◁ rightPartialTrace θ W a :=
  @Pivotal.rightPartialTrace_whiskerLeft C _ _ W Wᘁ _ (TensorCat.twistedPairing θ W) V V' Z a

/-- For a twist, the right partial trace over the unit object of an endomorphism beside the unit
object is that endomorphism. -/
theorem rightPartialTrace_whiskerRight_unit {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {V : C}
    (a : V ⟶ V) : rightPartialTrace θ (𝟙_ C) (a ▷ 𝟙_ C) = a := by
  rw [MonoidalCategory.whiskerRight_id]
  exact rightPartialTrace_unit hθ a

/-- The right partial trace of an identity: the strand that is closed becomes a loop, the
coevaluation followed by the evaluation on the other side, beside the strand that stays open. -/
theorem rightPartialTrace_id_eq_loop (θ : 𝟭 C ≅ 𝟭 C) (V W : C) :
    rightPartialTrace θ W (𝟙 (V ⊗ W)) =
      (ρ_ V).inv ≫ V ◁ (η_ W Wᘁ ≫ twistedEvaluation θ W) ≫ (ρ_ V).hom := by
  dsimp only [rightPartialTrace]
  monoidal

/-- For a ribbon structure, the right partial trace of the inverse braiding of `X` with itself
is the inverse of the twist of `X`. -/
theorem rightPartialTrace_braiding_inv {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (X : C) :
    rightPartialTrace θ X (β_ X X).inv = θ.inv.app X :=
  hθ.rightPartialTrace_braiding_inv_self X

/-- The right partial trace is carried along an isomorphism of the strand that is closed. -/
theorem rightPartialTrace_iso_conj (θ : 𝟭 C ≅ 𝟭 C) {V V' W W' : C} (e : W ≅ W')
    (h : V ⊗ W' ⟶ V' ⊗ W') :
    rightPartialTrace θ W (V ◁ e.hom ≫ h ≫ V' ◁ e.inv) = rightPartialTrace θ W' h := by
  rw [rightPartialTrace_whiskerLeft_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The right partial trace does not change under conjugation by an automorphism of the strand
that is closed. -/
theorem rightPartialTrace_conj (θ : 𝟭 C ≅ 𝟭 C) {V W : C} (g : W ≅ W) (h : V ⊗ W ⟶ V ⊗ W) :
    rightPartialTrace θ W (V ◁ g.inv ≫ h ≫ V ◁ g.hom) = rightPartialTrace θ W h :=
  rightPartialTrace_iso_conj θ g.symm h

/-- Closing the second strand of a morphism of `V ⊗ Z`, written on `V ⊗ (Z ⊗ 𝟙)`, is its right
partial trace over `Z`. -/
theorem rightPartialTrace_tensor_unit (θ : 𝟭 C ≅ 𝟭 C) {V V' : C} (Z : C)
    (b : V ⊗ Z ⟶ V' ⊗ Z) :
    rightPartialTrace θ (Z ⊗ 𝟙_ C)
        ((α_ V Z (𝟙_ C)).inv ≫ b ▷ 𝟙_ C ≫ (α_ V' Z (𝟙_ C)).hom) =
      rightPartialTrace θ Z b := by
  have h : (α_ V Z (𝟙_ C)).inv ≫ b ▷ 𝟙_ C ≫ (α_ V' Z (𝟙_ C)).hom =
      V ◁ (ρ_ Z).hom ≫ b ≫ V' ◁ (ρ_ Z).inv := by
    monoidal
  rw [h, rightPartialTrace_iso_conj]

/-- For a twist, closing the last two strands of a morphism of the second and the third strand
followed by a morphism of the first two strands: the third strand is closed first. -/
theorem rightPartialTrace_whiskerLeft_comp_whiskerRight {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsTwist θ) (X T : C) (s : X ⊗ T ⟶ X ⊗ T) (g : X ⊗ X ⟶ X ⊗ X) :
    rightPartialTrace θ (X ⊗ T)
        (X ◁ s ≫ (α_ X X T).inv ≫ g ▷ T ≫ (α_ X X T).hom) =
      rightPartialTrace θ X (X ◁ rightPartialTrace θ T s ≫ g) := by
  rw [rightPartialTrace_tensor hθ]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, rightPartialTrace_comp_whiskerRight, Category.assoc,
    rightPartialTrace_associator_conj]

/-- The right partial trace of a morphism of the strand that is closed followed by the braiding
of `X` with itself is the twist followed by that morphism, on the strand that stays open. -/
theorem rightPartialTrace_whiskerLeft_comp_braiding (θ : 𝟭 C ≅ 𝟭 C) (X : C) (f : X ⟶ X) :
    rightPartialTrace θ X (X ◁ f ≫ (β_ X X).hom) = θ.hom.app X ≫ f := by
  rw [BraidedCategory.braiding_naturality_right, rightPartialTrace_comp_whiskerRight,
    rightPartialTrace_braiding]

/-! ### Braids on one and on two strands -/

open Braid.BraidGroup

/-- A braid on one strand has nothing to close: the partial closure is the identity. -/
theorem rightPartialTrace_rep_one {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (X : C)
    (b : Braid.BraidGroup 1) :
    rightPartialTrace θ (BraidRep.tensorPow X 0) (BraidRep.rep X 1 b).hom = 𝟙 X := by
  have h : (BraidRep.rep X 1 b).hom = 𝟙 X ▷ 𝟙_ C := by
    rw [BraidRep.rep_eq_one_of_le_one X le_rfl b, id_whiskerRight]
    rfl
  exact (congrArg (rightPartialTrace θ (𝟙_ C)) h).trans
    (rightPartialTrace_whiskerRight_unit hθ (𝟙 X))

/-- On two strands, closing the second strand of the generator gives the twist: the curl. -/
theorem rightPartialTrace_rep_two_σ (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    rightPartialTrace θ (BraidRep.tensorPow X 1)
        (BraidRep.rep X 2 (σ (n := 2) (0 : Fin 1))).hom = θ.hom.app X :=
  (congrArg (rightPartialTrace θ (X ⊗ 𝟙_ C)) (BraidRep.rep_σ_zero_hom X 0)).trans
    ((rightPartialTrace_tensor_unit θ X _).trans (rightPartialTrace_braiding θ X))

/-- On two strands, closing the second strand of the inverse of the generator gives the inverse
of the twist. -/
theorem rightPartialTrace_rep_two_σ_inv {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (X : C) :
    rightPartialTrace θ (BraidRep.tensorPow X 1)
        (BraidRep.rep X 2 (σ (n := 2) (0 : Fin 1))⁻¹).hom = θ.inv.app X :=
  (congrArg (rightPartialTrace θ (X ⊗ 𝟙_ C)) (BraidRep.rep_two_σ_inv_hom X)).trans
    ((rightPartialTrace_tensor_unit θ X _).trans (rightPartialTrace_braiding_inv hθ X))

/-- On two strands, closing the second strand of the trivial braid is the right partial trace of
the identity of `X ⊗ X`: a loop beside the strand that stays open. -/
theorem rightPartialTrace_rep_two_one (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    rightPartialTrace θ (BraidRep.tensorPow X 1)
        (BraidRep.rep X 2 (1 : Braid.BraidGroup 2)).hom =
      rightPartialTrace θ X (𝟙 (X ⊗ X)) :=
  (congrArg (rightPartialTrace θ (X ⊗ 𝟙_ C)) (BraidRep.rep_two_one_hom X)).trans
    (rightPartialTrace_tensor_unit θ X _)

/-- For a twist, if the loop beside the strand that stays open could be removed, the dimension
of `X` would be idempotent: closing the open strand gives two loops on one side and one loop on
the other. -/
theorem ribbonDim_comp_self_of_rightPartialTrace_id {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ)
    (X : C) (h : rightPartialTrace θ X (𝟙 (X ⊗ X)) = 𝟙 X) :
    TensorCat.ribbonDim θ X ≫ TensorCat.ribbonDim θ X = TensorCat.ribbonDim θ X := by
  have h1 := TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ (𝟙 (X ⊗ X))
  rw [← rightPartialTrace_eq, h] at h1
  exact (TensorCat.ribbonDim_tensor hθ X X).symm.trans h1

/-! ### Braids on three strands -/

/-- On three strands, closing the last two strands of `σ₀ σ₁` gives two twists. -/
theorem rightPartialTrace_rep_three_σ_mul_σ {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (X : C) :
    rightPartialTrace θ (BraidRep.tensorPow X 2)
        (BraidRep.rep X 3 (σ (n := 3) (0 : Fin 2) * σ (n := 3) (1 : Fin 2))).hom =
      θ.hom.app X ≫ θ.hom.app X :=
  (congrArg (rightPartialTrace θ (X ⊗ BraidRep.tensorPow X 1))
    (BraidRep.rep_three_σ_mul_σ_hom X)).trans
    ((rightPartialTrace_whiskerLeft_comp_whiskerRight hθ X _ _ _).trans
      ((congrArg (fun f => rightPartialTrace θ X (X ◁ f ≫ (β_ X X).hom))
        (rightPartialTrace_rep_two_σ θ X)).trans
        (rightPartialTrace_whiskerLeft_comp_braiding θ X _)))

/-- On three strands, closing the last two strands of `σ₀ σ₁⁻¹` gives the identity. -/
theorem rightPartialTrace_rep_three_σ_mul_σ_inv {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (X : C) :
    rightPartialTrace θ (BraidRep.tensorPow X 2)
        (BraidRep.rep X 3 (σ (n := 3) (0 : Fin 2) * (σ (n := 3) (1 : Fin 2))⁻¹)).hom = 𝟙 X :=
  (congrArg (rightPartialTrace θ (X ⊗ BraidRep.tensorPow X 1))
    (BraidRep.rep_three_σ_mul_σ_inv_hom X)).trans
    ((rightPartialTrace_whiskerLeft_comp_whiskerRight hθ.1 X _ _ _).trans
      ((congrArg (fun f => rightPartialTrace θ X (X ◁ f ≫ (β_ X X).hom))
        (rightPartialTrace_rep_two_σ_inv hθ X)).trans
        ((rightPartialTrace_whiskerLeft_comp_braiding θ X _).trans (θ.hom_inv_id_app X))))

/-! ### Conjugation and the closure -/

/-- The partial closure of a braid does not change under conjugation by a generator that does
not touch the first strand. -/
theorem rightPartialTrace_rep_conj_σ_succ (θ : 𝟭 C ≅ 𝟭 C) (X : C) {n : ℕ} (j : Fin n)
    (b : Braid.BraidGroup (n + 2)) :
    rightPartialTrace θ (BraidRep.tensorPow X (n + 1))
        (BraidRep.rep X (n + 2) (σ (n := n + 2) (j.succ : Fin (n + 1)) * b *
          (σ (n := n + 2) (j.succ : Fin (n + 1)))⁻¹)).hom =
      rightPartialTrace θ (BraidRep.tensorPow X (n + 1)) (BraidRep.rep X (n + 2) b).hom := by
  have h : (BraidRep.rep X (n + 2) (σ (n := n + 2) (j.succ : Fin (n + 1)) * b *
        (σ (n := n + 2) (j.succ : Fin (n + 1)))⁻¹)).hom =
      X ◁ (BraidRep.gen X n j).inv ≫ (BraidRep.rep X (n + 2) b).hom ≫
        X ◁ (BraidRep.gen X n j).hom := by
    rw [map_mul, map_mul, map_inv, BraidRep.rep_σ X (n + 1) j.succ, BraidRep.gen_succ]
    rfl
  exact (congrArg (rightPartialTrace θ (BraidRep.tensorPow X (n + 1))) h).trans
    (rightPartialTrace_conj θ (BraidRep.gen X n j) _)

/-- For a twist, the trace of the partial closure of a braid is the trace of the action of the
braid: closing the strand that was left open gives the closure of the braid. -/
theorem ribbonTrace_rightPartialTrace_rep {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (X : C)
    {n : ℕ} (b : Braid.BraidGroup (n + 1)) :
    TensorCat.ribbonTrace θ
        (rightPartialTrace θ (BraidRep.tensorPow X n) (BraidRep.rep X (n + 1) b).hom) =
      TensorCat.ribbonTrace θ (BraidRep.rep X (n + 1) b).hom :=
  (TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ _).symm

end ModifiedTrace
