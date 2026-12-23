/-
The partial traces of a linear ribbon category form a partial-trace system.
-/
import Canon.Lemmas.ModifiedTrace.PartialTraceSystem
import Canon.Lemmas.ModifiedTrace.Ribbon

/-!
# The partial-trace system of a ribbon category

Let `C` be a `k`-linear braided monoidal category with right duals and a ribbon structure `θ`
(`TensorCat.IsRibbon`).  The partial traces `ModifiedTrace.rightPartialTrace θ` and
`ModifiedTrace.leftPartialTrace θ` are `k`-linear, and they satisfy the formal laws collected
in `ModifiedTrace.PartialTraceSystem`:

* naturality in the untraced factor, and compatibility with whiskering;
* the right partial trace over `Z ⊗ W` is the iterated partial trace, and the partial trace
  over the unit object is the identity (`ModifiedTrace.rightPartialTrace_unit`);
* a morphism of the traced factor may be moved around the loop;
* the left and the right partial traces commute
  (`ModifiedTrace.leftPartialTrace_rightPartialTrace`).

The result is `ModifiedTrace.ribbonSystem`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace ModifiedTrace

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For two-sided duals, the left partial trace over `A` and the right partial trace over `W`
commute. -/
theorem leftPartialTrace_rightPartialTrace (A A' W W' : C) [ExactPairing A A']
    [ExactPairing A' A] [ExactPairing W W'] [ExactPairing W' W] {V V' : C}
    (m : A ⊗ (V ⊗ W) ⟶ A ⊗ (V' ⊗ W)) :
    Pivotal.leftPartialTrace A A'
        (Pivotal.rightPartialTrace W W' ((α_ A V W).hom ≫ m ≫ (α_ A V' W).inv)) =
      Pivotal.rightPartialTrace W W' (Pivotal.leftPartialTrace A A' m) := by
  dsimp only [Pivotal.leftPartialTrace, Pivotal.rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (η_ A' A ▷ (V ⊗ 𝟙_ C) ≫ (A' ⊗ A) ◁ (V ◁ η_ W W')) ⊗≫ A' ◁ m ▷ W' ⊗≫
          ((A' ⊗ A) ◁ (V' ◁ ε_ W' W) ≫ ε_ A A' ▷ (V' ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (V ◁ η_ W W') ≫ η_ A' A ▷ (V ⊗ W ⊗ W')) ⊗≫ A' ◁ m ▷ W' ⊗≫
          (ε_ A A' ▷ (V' ⊗ W ⊗ W') ≫ 𝟙_ C ◁ (V' ◁ ε_ W' W)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η_ A' A) (V ◁ η_ W W'),
        whisker_exchange (ε_ A A') (V' ◁ ε_ W' W)]
    _ = _ := by monoidal

end Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- For a twist `θ`, the right partial trace over the unit object undoes the right unitor. -/
theorem rightPartialTrace_unit {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {V : C} (a : V ⟶ V) :
    rightPartialTrace θ (𝟙_ C) ((ρ_ V).hom ≫ a ≫ (ρ_ V).inv) = a := by
  have ha : (ρ_ V).hom ≫ a ≫ (ρ_ V).inv = a ▷ 𝟙_ C ≫ 𝟙 _ := by
    rw [← rightUnitor_naturality_assoc]; simp
  have key : ∀ (U : C) [ExactPairing (𝟙_ C) U],
      (ρ_ V).inv ≫ V ◁ η_ (𝟙_ C) U ≫ (α_ V (𝟙_ C) U).inv ≫ 𝟙 (V ⊗ 𝟙_ C) ▷ U ≫
        (α_ V (𝟙_ C) U).hom ≫ V ◁ (θ.hom.app (𝟙_ C) ▷ U ≫ Pivotal.swapEvaluation (𝟙_ C) U) ≫
          (ρ_ V).hom = 𝟙 V := by
    intro U _
    have h := Pivotal.coevaluation_comp_swapEvaluation_unit U
    rw [twist_app_tensorUnit hθ]
    calc
      _ = (ρ_ V).inv ≫ V ◁ (η_ (𝟙_ C) U ≫ Pivotal.swapEvaluation (𝟙_ C) U) ≫ (ρ_ V).hom := by
        simp
      _ = _ := by
        rw [h]; simp
  have h1 : rightPartialTrace θ (𝟙_ C) (𝟙 (V ⊗ 𝟙_ C)) = 𝟙 V := @key _ _
  let _ := TensorCat.twistedPairing θ (𝟙_ C)
  rw [ha, rightPartialTrace_eq, Pivotal.rightPartialTrace_comp_left, ← rightPartialTrace_eq, h1,
    Category.comp_id]

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The right partial trace over `W` as a `k`-linear map `End (V ⊗ W) → End V`. -/
def rightPartialTraceLinearMap (θ : 𝟭 C ≅ 𝟭 C) (V W : C) :
    (V ⊗ W ⟶ V ⊗ W) →ₗ[k] (V ⟶ V) where
  toFun f := rightPartialTrace θ W f
  map_add' f g := by simp [rightPartialTrace]
  map_smul' c f := by simp [rightPartialTrace]

/-- The left partial trace over `A` as a `k`-linear map `End (A ⊗ V) → End V`. -/
def leftPartialTraceLinearMap (θ : 𝟭 C ≅ 𝟭 C) (A V : C) :
    (A ⊗ V ⟶ A ⊗ V) →ₗ[k] (V ⟶ V) where
  toFun f := leftPartialTrace θ A f
  map_add' f g := by simp [leftPartialTrace]
  map_smul' c f := by simp [leftPartialTrace]

/-- The partial traces of a `k`-linear ribbon category form a partial-trace system. -/
def ribbonSystem {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) : PartialTraceSystem k C where
  ptr := rightPartialTraceLinearMap θ
  ptr_natural W a f b := by
    let _ := fun X : C => TensorCat.twistedPairing θ X
    change Pivotal.rightPartialTrace W Wᘁ _ = _ ≫ Pivotal.rightPartialTrace W Wᘁ _ ≫ _
    rw [Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right]
  ptr_tensor V Z W h := by
    let _ := fun X : C => TensorCat.twistedPairing θ X
    change Pivotal.rightPartialTrace (Z ⊗ W) (Z ⊗ W)ᘁ _ =
      Pivotal.rightPartialTrace Z Zᘁ (Pivotal.rightPartialTrace W Wᘁ h)
    rw [Pivotal.rightPartialTrace_eq_of_matesAgree (Z ⊗ W) (Z ⊗ W)ᘁ (Wᘁ ⊗ Zᘁ)
      (TensorCat.matesAgree_twistedPairing_tensor hθ.1 Z W), Pivotal.rightPartialTrace_tensor]
    simp
  ptr_unit _ a := rightPartialTrace_unit hθ.1 a
  ptrL := leftPartialTraceLinearMap θ
  ptr_dinatural V W W' u h := by
    let _ := fun X : C => TensorCat.twistedPairing θ X
    exact Pivotal.rightPartialTrace_cyclic W' W'ᘁ W Wᘁ u
      (TensorCat.matesAgree_twistedPairing θ u) h
  ptr_whiskerLeft A V W m := by
    let _ := fun X : C => TensorCat.twistedPairing θ X
    exact Pivotal.rightPartialTrace_whiskerLeft W Wᘁ A m
  ptrL_natural A V V' a x b := by
    let _ := fun X : C => TensorCat.twistedPairing θ X
    change leftPartialTrace θ A _ = _ ≫ leftPartialTrace θ A _ ≫ _
    rw [leftPartialTrace_eq hθ, leftPartialTrace_eq hθ, Pivotal.leftPartialTrace_comp_left,
      Pivotal.leftPartialTrace_comp_right]
  ptrL_whiskerRight A V W s := by
    let _ := fun X : C => TensorCat.twistedPairing θ X
    change leftPartialTrace θ A _ = leftPartialTrace θ A _ ▷ W
    rw [leftPartialTrace_eq hθ, leftPartialTrace_eq hθ]
    exact Pivotal.leftPartialTrace_whiskerRight A Aᘁ s W
  ptrL_ptr A V W m := by
    let _ := fun X : C => TensorCat.twistedPairing θ X
    change leftPartialTrace θ A (rightPartialTrace θ W _) =
      rightPartialTrace θ W (leftPartialTrace θ A m)
    rw [leftPartialTrace_eq hθ, leftPartialTrace_eq hθ]
    exact leftPartialTrace_rightPartialTrace A Aᘁ W Wᘁ m

end ModifiedTrace
