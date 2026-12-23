/-
The ambidextrous traces on an ideal of a ribbon category are its right traces.
-/
import Canon.Lemmas.ModifiedTrace.DualTrace
import Canon.Lemmas.ModifiedTrace.RibbonSystem

/-!
# Ambidextrous traces on an ideal

Let `I` be an ideal of a linear ribbon category and `t` a family of linear forms on the
endomorphisms of the objects of `I`.  The family is a right ambidextrous trace on `I` when, for
all objects `X`, `X'` of `I` and every endomorphism `g` of `X^* ⊗ X'`, its value on the
endomorphism of `X` whose dual is the right partial trace of `g` over `X'` is its value on the
left partial trace of `g` over `X^*`.  A right trace on `I` is a right ambidextrous trace; this
file proves the converse.

For an object `V`, let `u` be the endomorphism of `V^* ⊗ V` that closes the two factors by the
evaluation and opens them again by the coevaluation on the other side.  For morphisms
`b : B ⟶ V ⊗ Z` and `a : V ⊗ Z ⟶ B` the endomorphism `(id ⊗ a) ∘ (u ⊗ id_Z) ∘ (id ⊗ b)` of
`V^* ⊗ B` has the left partial trace `a ∘ b` over `V^*` and the right partial trace
`(tr_r^Z (b ∘ a))^*` over `B`, so that an ambidextrous trace satisfies
`t_V (tr_r^Z (b ∘ a)) = t_B (a ∘ b)`.  For `Z` the unit object this is the cyclicity of the
family, and for `a` the identity its compatibility with the right partial trace.

* `ModifiedTrace.capCup θ V Z`: the endomorphism `u ⊗ id_Z` of `V^* ⊗ (V ⊗ Z)`.
* `ModifiedTrace.leftPartialTrace_capCup`, `ModifiedTrace.rightPartialTrace_capCup`: the two
  partial traces.
* `ModifiedTrace.isRightTrace_of_ambidextrous`: a right ambidextrous trace on an ideal of a
  ribbon category is a right trace.
-/

universe w v u

namespace ModifiedTrace

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The endomorphism of `Vᘁ ⊗ (V ⊗ Z)` that closes the first two factors by the evaluation of
`V` and opens them again by the coevaluation on the other side. -/
def capCup (θ : 𝟭 C ≅ 𝟭 C) (V Z : C) : Vᘁ ⊗ (V ⊗ Z) ⟶ Vᘁ ⊗ (V ⊗ Z) :=
  (α_ Vᘁ V Z).inv ≫ (ε_ V Vᘁ ≫ twistedCoevaluation θ V) ▷ Z ≫ (α_ Vᘁ V Z).hom

/-- The left partial trace over `Vᘁ`, computed with the two-sided dual `V` of `Vᘁ`, of the
evaluation of `V` followed by the coevaluation of the twisted pairing is the identity. -/
theorem leftPartialTrace_cap_cup_rightDual (θ : 𝟭 C ≅ 𝟭 C) (V : C) :
    @Pivotal.leftPartialTrace C _ _ Vᘁ V (TensorCat.twistedPairing θ V) _ V V
      (ε_ V Vᘁ ≫ @ExactPairing.coevaluation C _ _ Vᘁ V (TensorCat.twistedPairing θ V)) =
        𝟙 V := by
  let pV : ExactPairing Vᘁ V := TensorCat.twistedPairing θ V
  dsimp only [Pivotal.leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (η_ V Vᘁ ▷ V ⊗≫ V ◁ ε_ V Vᘁ) ⊗≫ (V ◁ η_ Vᘁ V ⊗≫ ε_ Vᘁ V ▷ V) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

/-- The right partial trace over `V` of the evaluation of `V` followed by the coevaluation of
the twisted pairing and by an endomorphism `f` of `V` is the dual morphism of `f`. -/
theorem rightPartialTrace_cap_cup_whiskerLeft (θ : 𝟭 C ≅ 𝟭 C) {V : C} (f : V ⟶ V) :
    @Pivotal.rightPartialTrace C _ _ V Vᘁ _ (TensorCat.twistedPairing θ V) Vᘁ Vᘁ
      (ε_ V Vᘁ ≫ @ExactPairing.coevaluation C _ _ Vᘁ V (TensorCat.twistedPairing θ V) ≫
        Vᘁ ◁ f) = fᘁ := by
  let pV : ExactPairing Vᘁ V := TensorCat.twistedPairing θ V
  have hm : Pivotal.leftMate V Vᘁ V Vᘁ f = fᘁ :=
    (TensorCat.matesAgree_twistedPairing θ f).symm
  rw [← hm]
  dsimp only [Pivotal.rightPartialTrace, Pivotal.leftMate]
  calc
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V Vᘁ ⊗≫ ε_ V Vᘁ ▷ (Vᘁ : C)) ⊗≫ η_ Vᘁ V ▷ (Vᘁ : C) ⊗≫
          ((Vᘁ : C) ◁ f) ▷ (Vᘁ : C) ⊗≫ (Vᘁ : C) ◁ ε_ Vᘁ V ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- For a ribbon structure, the left partial trace over `Vᘁ` of `capCup θ V Z` between
`Vᘁ ◁ b` and `Vᘁ ◁ a` is the composite `b ≫ a`. -/
theorem leftPartialTrace_capCup {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {V Z B B' : C}
    (b : B ⟶ V ⊗ Z) (a : V ⊗ Z ⟶ B') :
    leftPartialTrace θ Vᘁ (Vᘁ ◁ b ≫ capCup θ V Z ≫ Vᘁ ◁ a) = b ≫ a := by
  let pV : ExactPairing Vᘁ V := TensorCat.twistedPairing θ V
  let pD : ExactPairing (Vᘁ)ᘁ Vᘁ := TensorCat.twistedPairing θ Vᘁ
  rw [leftPartialTrace_eq hθ,
    Pivotal.leftPartialTrace_eq_of_matesAgree Vᘁ (Vᘁ)ᘁ V
      (matesAgree_twistedPairing_rightDual hθ.1 V),
    Pivotal.leftPartialTrace_comp_left, Pivotal.leftPartialTrace_comp_right, capCup,
    twistedCoevaluation_eq_coevaluation hθ, Pivotal.leftPartialTrace_whiskerRight,
    leftPartialTrace_cap_cup_rightDual, id_whiskerRight, Category.id_comp]

/-- For a ribbon structure, the right partial trace over `B` of `capCup θ V Z` between
`Vᘁ ◁ b` and `Vᘁ ◁ a` is the dual morphism of the right partial trace of `a ≫ b` over `Z`. -/
theorem rightPartialTrace_capCup {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {V Z B : C}
    (b : B ⟶ V ⊗ Z) (a : V ⊗ Z ⟶ B) :
    rightPartialTrace θ B (Vᘁ ◁ b ≫ capCup θ V Z ≫ Vᘁ ◁ a) =
      (rightPartialTrace θ Z (a ≫ b))ᘁ := by
  let _ := fun X : C => TensorCat.twistedPairing θ X
  change Pivotal.rightPartialTrace B Bᘁ _ = (Pivotal.rightPartialTrace Z Zᘁ (a ≫ b))ᘁ
  rw [Pivotal.rightPartialTrace_cyclic B Bᘁ (V ⊗ Z) (V ⊗ Z)ᘁ b
      (TensorCat.matesAgree_twistedPairing θ b),
    Pivotal.rightPartialTrace_eq_of_matesAgree (V ⊗ Z) (V ⊗ Z)ᘁ (Zᘁ ⊗ Vᘁ)
      (TensorCat.matesAgree_twistedPairing_tensor hθ.1 V Z), Pivotal.rightPartialTrace_tensor]
  have h : (α_ Vᘁ V Z).hom ≫ ((capCup θ V Z ≫ Vᘁ ◁ a) ≫ Vᘁ ◁ b) ≫ (α_ Vᘁ V Z).inv =
      (ε_ V Vᘁ ≫ η_ Vᘁ V) ▷ Z ≫ (α_ Vᘁ V Z).hom ≫ Vᘁ ◁ (a ≫ b) ≫ (α_ Vᘁ V Z).inv := by
    rw [capCup, twistedCoevaluation_eq_coevaluation hθ]
    simp
  rw [h, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_whiskerLeft,
    Category.assoc]
  exact rightPartialTrace_cap_cup_whiskerLeft θ _

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C]

/-- A right ambidextrous trace on an ideal of a ribbon category is a right trace: let `t` be a
family of linear forms on the endomorphisms of the objects of an ideal `I` such that, for all
objects `X`, `X'` of `I` and every endomorphism `g` of `Xᘁ ⊗ X'`, the value of `t` on the
endomorphism of `X` whose dual is the right partial trace of `g` over `X'` is its value on the
left partial trace of `g` over `Xᘁ`.  Then `t` is cyclic and compatible with the right partial
traces. -/
theorem isRightTrace_of_ambidextrous {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} (hθ : TensorCat.IsRibbon θ)
    (hI : IsIdeal I)
    (h : ∀ (X X' : I.FullSubcategory) (g : X.objᘁ ⊗ X'.obj ⟶ X.objᘁ ⊗ X'.obj)
      (f : X.obj ⟶ X.obj), fᘁ = rightPartialTrace θ X'.obj g →
        t X f = t X' (leftPartialTrace θ X.objᘁ g)) :
    IsRightTrace θ I t := by
  have key : ∀ (V B : I.FullSubcategory) (Z : C) (b : B.obj ⟶ V.obj ⊗ Z)
      (a : V.obj ⊗ Z ⟶ B.obj), t V (rightPartialTrace θ Z (a ≫ b)) = t B (b ≫ a) := by
    intro V B Z b a
    rw [h V B (V.objᘁ ◁ b ≫ capCup θ V.obj Z ≫ V.objᘁ ◁ a) (rightPartialTrace θ Z (a ≫ b))
      (rightPartialTrace_capCup hθ b a).symm, leftPartialTrace_capCup hθ]
  refine ⟨hθ, hI, fun V W f g => ?_, fun V W hVW f => ?_⟩
  · have h1 := key V W (𝟙_ C) (g ≫ (ρ_ V.obj).inv) ((ρ_ V.obj).hom ≫ f)
    have e : ((ρ_ V.obj).hom ≫ f) ≫ g ≫ (ρ_ V.obj).inv =
        (ρ_ V.obj).hom ≫ (f ≫ g) ≫ (ρ_ V.obj).inv := by
      simp
    rw [e, rightPartialTrace_unit hθ.1 (f ≫ g)] at h1
    rw [h1]
    simp
  · have h1 := key V ⟨V.obj ⊗ W, hVW⟩ W f (𝟙 _)
    rw [Category.id_comp, Category.comp_id] at h1
    exact h1.symm

end ModifiedTrace
