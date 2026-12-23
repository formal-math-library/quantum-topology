/-
Closing a strand on the right and cutting it open again, for the two-sided duals that a
braiding and a twist give: the two partial traces of the result.
-/
import Canon.Lemmas.ModifiedTrace.TwistedDuality

/-!
# The partial traces of a cap followed by a cup

Let `θ` be an automorphism of the identity functor of a braided monoidal category with right
duals, and let `Xᘁ` be a two-sided dual of `X` through `TensorCat.twistedPairing θ X`, whose
evaluation `X ⊗ Xᘁ ⟶ 𝟙` closes `X` on the right. For an endomorphism `f` of `V`, let `u` be the
endomorphism of `V ⊗ Vᘁ` that is `f` followed by this evaluation and by the coevaluation of
`V`.

* `ModifiedTrace.twist_whiskerRight_comp_braiding_comp_evaluation`: for a twist, the evaluation
  of the twisted pairing of `Vᘁ`, transported back by the twist and the braiding, is the
  evaluation of `V`.
* `ModifiedTrace.rightPartialTrace_cap_cup_twistedPairing`: for a twist, the right partial
  trace of `u` over `Vᘁ` is `f`.
* `ModifiedTrace.leftPartialTrace_cap_cup_twistedPairing`: the left partial trace of `u` over
  `V` is the dual morphism `fᘁ`.

The file also shows that duality exchanges the two partial traces:

* `ModifiedTrace.rightMate_rightPartialTrace` and `ModifiedTrace.rightMate_leftPartialTrace`:
  in a monoidal category, the mate of a partial trace over a two-sided dual pair `(X, X')` is
  the partial trace on the other side, over `(X', X)`, of the mate for the tensor pairings.
* `ModifiedTrace.matesAgree_twistedPairing_rightDual`: for a twist, `Vᘁᘁ` and `V` are two-sided
  duals of `Vᘁ` with the same mates, so that partial traces over `Vᘁ` may be computed with
  either.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace ModifiedTrace

section Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The mate of a right partial trace is the left partial trace of the mate: for
`g : V ⊗ X ⟶ W ⊗ X`, the mate of the partial trace of `g` over `X` is the partial trace over
the dual `X'` of the mate `X' ⊗ W' ⟶ X' ⊗ V'` of `g` for the tensor pairings. -/
theorem rightMate_rightPartialTrace (V V' W W' X X' : C) [ExactPairing V V'] [ExactPairing W W']
    [ExactPairing X X'] [ExactPairing X' X] (g : V ⊗ X ⟶ W ⊗ X) :
    Pivotal.rightMate V V' W W' (Pivotal.rightPartialTrace X X' g) =
      Pivotal.leftPartialTrace X' X
        (Pivotal.rightMate (V ⊗ X) (X' ⊗ V') (W ⊗ X) (X' ⊗ W') g) := by
  symm
  let m : W' ⟶ X ⊗ X' ⊗ V' :=
    𝟙 _ ⊗≫ W' ◁ η_ V V' ⊗≫ W' ◁ V ◁ η_ X X' ▷ V' ⊗≫ W' ◁ g ▷ X' ▷ V' ⊗≫
      ε_ W W' ▷ X ▷ X' ▷ V' ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (η_ X X' ▷ W' ≫ (X ⊗ X') ◁ m) ⊗≫ X ◁ ε_ X X' ▷ X' ▷ V' ⊗≫
          ε_ X' X ▷ V' ⊗≫ 𝟙 _ := by
      dsimp only [Pivotal.leftPartialTrace, Pivotal.rightMate, m]
      rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ m ≫ η_ X X' ▷ (X ⊗ X' ⊗ V')) ⊗≫ X ◁ ε_ X X' ▷ X' ▷ V' ⊗≫
          ε_ X' X ▷ V' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = m ⊗≫ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ▷ X' ▷ V' ⊗≫ ε_ X' X ▷ V' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ η_ V V' ⊗≫ W' ◁ V ◁ η_ X X' ▷ V' ⊗≫ W' ◁ g ▷ X' ▷ V' ⊗≫
          (ε_ W W' ▷ ((X ⊗ X') ⊗ V') ≫ 𝟙_ C ◁ ε_ X' X ▷ V') ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      dsimp only [m]
      monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ η_ V V' ⊗≫ W' ◁ V ◁ η_ X X' ▷ V' ⊗≫ W' ◁ g ▷ X' ▷ V' ⊗≫
          ((W' ⊗ W) ◁ ε_ X' X ▷ V' ≫ ε_ W W' ▷ (𝟙_ C ⊗ V')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [Pivotal.rightMate, Pivotal.rightPartialTrace]
      monoidal

/-- The mate of a left partial trace is the right partial trace of the mate: for
`f : X ⊗ V ⟶ X ⊗ W`, the mate of the partial trace of `f` over `X` is the partial trace over
the dual `X'` of the mate `W' ⊗ X' ⟶ V' ⊗ X'` of `f` for the tensor pairings. -/
theorem rightMate_leftPartialTrace (V V' W W' X X' : C) [ExactPairing V V'] [ExactPairing W W']
    [ExactPairing X X'] [ExactPairing X' X] (f : X ⊗ V ⟶ X ⊗ W) :
    Pivotal.rightMate V V' W W' (Pivotal.leftPartialTrace X X' f) =
      Pivotal.rightPartialTrace X' X
        (Pivotal.rightMate (X ⊗ V) (V' ⊗ X') (X ⊗ W) (W' ⊗ X') f) := by
  symm
  let m : W' ⊗ X' ⊗ X ⟶ V' :=
    𝟙 _ ⊗≫ W' ◁ X' ◁ X ◁ η_ V V' ⊗≫ W' ◁ X' ◁ f ▷ V' ⊗≫ W' ◁ ε_ X X' ▷ W ▷ V' ⊗≫
      ε_ W W' ▷ V' ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ W' ◁ η_ X' X ⊗≫ W' ◁ X' ◁ η_ X X' ▷ X ⊗≫
          (m ▷ (X' ⊗ X) ≫ V' ◁ ε_ X X') ⊗≫ 𝟙 _ := by
      dsimp only [Pivotal.rightPartialTrace, Pivotal.rightMate, m]
      rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ η_ X' X ⊗≫ W' ◁ X' ◁ η_ X X' ▷ X ⊗≫
          ((W' ⊗ X' ⊗ X) ◁ ε_ X X' ≫ m ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ W' ◁ η_ X' X ⊗≫ W' ◁ X' ◁ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ⊗≫ m := by
      monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ (η_ X' X ▷ 𝟙_ C ≫ (X' ⊗ X) ◁ η_ V V') ⊗≫ W' ◁ X' ◁ f ▷ V' ⊗≫
          W' ◁ ε_ X X' ▷ W ▷ V' ⊗≫ ε_ W W' ▷ V' ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      dsimp only [m]
      monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ (𝟙_ C ◁ η_ V V' ≫ η_ X' X ▷ (V ⊗ V')) ⊗≫ W' ◁ X' ◁ f ▷ V' ⊗≫
          W' ◁ ε_ X X' ▷ W ▷ V' ⊗≫ ε_ W W' ▷ V' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [Pivotal.rightMate, Pivotal.leftPartialTrace]
      monoidal

end Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- For a twist `θ`, the evaluation `V ⊗ Vᘁ ⟶ 𝟙` of the twisted pairing, precomposed with the
twist of `Vᘁ` and the braiding of `Vᘁ` and `V`, is the evaluation `Vᘁ ⊗ V ⟶ 𝟙`. -/
theorem twist_whiskerRight_comp_braiding_comp_evaluation {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsTwist θ) (V : C) :
    θ.hom.app Vᘁ ▷ V ≫ (β_ Vᘁ V).hom ≫
      @ExactPairing.evaluation C _ _ Vᘁ V (TensorCat.twistedPairing θ V) = ε_ V Vᘁ := by
  have h1 : θ.hom.app Vᘁ ▷ V ≫ (β_ Vᘁ V).hom ≫ θ.hom.app V ▷ Vᘁ ≫ (β_ V Vᘁ).hom =
      θ.hom.app (Vᘁ ⊗ V) := by
    rw [hθ Vᘁ V, tensorHom_def]
    simp
  have h2 := θ.hom.naturality (ε_ V Vᘁ)
  simp only [Functor.id_obj, Functor.id_map] at h2
  change θ.hom.app Vᘁ ▷ V ≫ (β_ Vᘁ V).hom ≫ θ.hom.app V ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ = _
  calc
    _ = (θ.hom.app Vᘁ ▷ V ≫ (β_ Vᘁ V).hom ≫ θ.hom.app V ▷ Vᘁ ≫ (β_ V Vᘁ).hom) ≫ ε_ V Vᘁ := by
      simp only [Category.assoc]
    _ = _ := by
      rw [h1, ← h2, twist_app_tensorUnit hθ, Category.comp_id]

/-- For a twist `θ` and an endomorphism `f` of `V`, the right partial trace over `Vᘁ` of `f`
followed by the evaluation of the twisted pairing and by the coevaluation of `V` is `f`. -/
theorem rightPartialTrace_cap_cup_twistedPairing {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ)
    {V : C} (f : V ⟶ V) :
    @Pivotal.rightPartialTrace C _ _ Vᘁ Vᘁᘁ _ (TensorCat.twistedPairing θ Vᘁ) V V
      (f ▷ Vᘁ ≫ @ExactPairing.evaluation C _ _ Vᘁ V (TensorCat.twistedPairing θ V) ≫
        η_ V Vᘁ) = f := by
  let pV : ExactPairing Vᘁ V := TensorCat.twistedPairing θ V
  let pD : ExactPairing (Vᘁ)ᘁ Vᘁ := TensorCat.twistedPairing θ Vᘁ
  have hφ := Pivotal.rightMate_evaluation Vᘁ (Vᘁ)ᘁ Vᘁ V (𝟙 Vᘁ)
  have hψ := Pivotal.leftMate_evaluation Vᘁ V Vᘁ (Vᘁ)ᘁ (𝟙 Vᘁ)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hφ
  rw [id_whiskerRight, Category.id_comp] at hψ
  have key : Pivotal.rightMate Vᘁ (Vᘁ)ᘁ Vᘁ V (𝟙 Vᘁ) ≫ Pivotal.leftMate Vᘁ V Vᘁ (Vᘁ)ᘁ (𝟙 Vᘁ) =
      𝟙 V := by
    apply Pivotal.eq_of_whiskerLeft_comp_evaluation_eq (X := Vᘁ) (X' := V)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    change Vᘁ ◁ Pivotal.rightMate Vᘁ (Vᘁ)ᘁ Vᘁ V (𝟙 Vᘁ) ≫ θ.hom.app Vᘁ ▷ (Vᘁ)ᘁ ≫
      (β_ Vᘁ (Vᘁ)ᘁ).hom ≫ ε_ Vᘁ (Vᘁ)ᘁ = _
    rw [whisker_exchange_assoc]
    simp only [Functor.id_obj]
    rw [braiding_naturality_right_assoc, hφ]
    exact twist_whiskerRight_comp_braiding_comp_evaluation hθ V
  have hφψ : Pivotal.rightPartialTrace Vᘁ (Vᘁ)ᘁ (f ▷ Vᘁ ≫ ε_ Vᘁ V ≫ η_ V Vᘁ) =
      f ≫ Pivotal.rightMate Vᘁ (Vᘁ)ᘁ Vᘁ V (𝟙 Vᘁ) ≫ Pivotal.leftMate Vᘁ V Vᘁ (Vᘁ)ᘁ (𝟙 Vᘁ) := by
    dsimp only [Pivotal.rightPartialTrace, Pivotal.rightMate, Pivotal.leftMate]
    calc
      _ = 𝟙 _ ⊗≫ (V ◁ η_ Vᘁ (Vᘁ)ᘁ ≫ f ▷ (Vᘁ ⊗ (Vᘁ)ᘁ)) ⊗≫ ε_ Vᘁ V ▷ (Vᘁ)ᘁ ⊗≫
            η_ V Vᘁ ▷ (Vᘁ)ᘁ ⊗≫ V ◁ ε_ (Vᘁ)ᘁ Vᘁ ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [whisker_exchange]; monoidal
  rw [hφψ, key, Category.comp_id]

/-- For an endomorphism `f` of `V`, the left partial trace over `V` of `f` followed by the
evaluation of the twisted pairing and by the coevaluation of `V` is the dual morphism of `f`. -/
theorem leftPartialTrace_cap_cup_twistedPairing (θ : 𝟭 C ≅ 𝟭 C) {V : C} (f : V ⟶ V) :
    @Pivotal.leftPartialTrace C _ _ V Vᘁ _ (TensorCat.twistedPairing θ V) Vᘁ Vᘁ
      (f ▷ Vᘁ ≫ @ExactPairing.evaluation C _ _ Vᘁ V (TensorCat.twistedPairing θ V) ≫
        η_ V Vᘁ) = fᘁ := by
  let pV : ExactPairing Vᘁ V := TensorCat.twistedPairing θ V
  have hm : Pivotal.leftMate V Vᘁ V Vᘁ f = fᘁ :=
    (TensorCat.matesAgree_twistedPairing θ f).symm
  rw [← hm]
  dsimp only [Pivotal.leftPartialTrace, Pivotal.leftMate]
  calc
    _ = 𝟙 _ ⊗≫ η_ Vᘁ V ▷ Vᘁ ⊗≫ (Vᘁ ◁ f) ▷ Vᘁ ⊗≫ Vᘁ ◁ ε_ Vᘁ V ⊗≫
          (Vᘁ ◁ η_ V Vᘁ ⊗≫ ε_ V Vᘁ ▷ Vᘁ) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- For a twist `θ`, the double dual `Vᘁᘁ` and `V` are two-sided duals of `Vᘁ` that give the
same mates: the two mates of the identity of `Vᘁ` agree, where `Vᘁᘁ` and `V` are duals of `Vᘁ`
on the other side through the twisted pairings of `Vᘁ` and of `V`. -/
theorem matesAgree_twistedPairing_rightDual {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (V : C) :
    @Pivotal.MatesAgree C _ _ Vᘁ (Vᘁ)ᘁ Vᘁ V _ (TensorCat.twistedPairing θ Vᘁ)
      (TensorCat.twistedPairing θ V) _ (𝟙 Vᘁ) := by
  let pV : ExactPairing Vᘁ V := TensorCat.twistedPairing θ V
  let pD : ExactPairing (Vᘁ)ᘁ Vᘁ := TensorCat.twistedPairing θ Vᘁ
  have hφ := Pivotal.rightMate_evaluation Vᘁ (Vᘁ)ᘁ Vᘁ V (𝟙 Vᘁ)
  have hψ := Pivotal.leftMate_evaluation Vᘁ (Vᘁ)ᘁ Vᘁ V (𝟙 Vᘁ)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hφ
  rw [id_whiskerRight, Category.id_comp] at hψ
  apply Pivotal.eq_of_whiskerLeft_comp_evaluation_eq (X := Vᘁ) (X' := (Vᘁ)ᘁ)
  rw [hψ]
  change Vᘁ ◁ Pivotal.rightMate Vᘁ (Vᘁ)ᘁ Vᘁ V (𝟙 Vᘁ) ≫ θ.hom.app Vᘁ ▷ (Vᘁ)ᘁ ≫
    (β_ Vᘁ (Vᘁ)ᘁ).hom ≫ ε_ Vᘁ (Vᘁ)ᘁ = _
  rw [whisker_exchange_assoc]
  simp only [Functor.id_obj]
  rw [braiding_naturality_right_assoc, hφ]
  exact twist_whiskerRight_comp_braiding_comp_evaluation hθ V

end ModifiedTrace
