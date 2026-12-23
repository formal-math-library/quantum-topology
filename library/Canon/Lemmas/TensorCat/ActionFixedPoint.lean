/-
An invertible object that fixes an object of a module category up to isomorphism.
-/
import Canon.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.CubeTwist

/-!
# Fixed points of invertible objects in module categories

Let a monoidal category `C` act on a category `M` and let `m` be an object of `M`. Morphisms
`a : A ⊙ₗ m ⟶ m` and `b : B ⊙ₗ m ⟶ m` combine to `TensorCat.actionComb a b`, a morphism
`(A ⊗ B) ⊙ₗ m ⟶ m`; this is associative and unital for the constraints of `C`.

* `TensorCat.cubeTwist_actionHomLeft_comp`: if `X ⊙ₗ m ≅ m` and `m` has only scalar
  endomorphisms, the twist of an object `X` with `(X ⊗ X) ⊗ X ≅ 𝟙` acts trivially on `m`. So an
  object whose twist is not the identity fixes no simple object: this is the obstruction to a
  module category of rank one over a subcategory with non-trivial associator.
* `TensorCat.isEquivalence_actionLeft`, `TensorCat.simple_actionObj`: an invertible object acts
  by an autoequivalence, so carries simple objects to simple objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

section Comb

variable {m : M}

/-- Morphisms `a : A ⊙ₗ m ⟶ m` and `b : B ⊙ₗ m ⟶ m` give a morphism `(A ⊗ B) ⊙ₗ m ⟶ m`:
first `b`, then `a`. -/
def actionComb {A B : C} (a : A ⊙ₗ m ⟶ m) (b : B ⊙ₗ m ⟶ m) : (A ⊗ B) ⊙ₗ m ⟶ m :=
  (αₗ A B m).hom ≫ A ⊴ₗ b ≫ a

/-- Combining isomorphisms gives an isomorphism. -/
theorem isIso_actionComb {A B : C} (a : A ⊙ₗ m ⟶ m) (b : B ⊙ₗ m ⟶ m) [IsIso a] [IsIso b] :
    IsIso (actionComb a b) := by
  unfold actionComb
  infer_instance

/-- Combining is associative. -/
theorem actionComb_assoc {A B D : C} (a : A ⊙ₗ m ⟶ m) (b : B ⊙ₗ m ⟶ m) (d : D ⊙ₗ m ⟶ m) :
    (α_ A B D).hom ⊵ₗ m ≫ actionComb a (actionComb b d) = actionComb (actionComb a b) d := by
  simp only [actionComb, actionHomRight_comp, Category.assoc, associator_actionHom_assoc,
    tensor_actionHomRight, Iso.inv_hom_id_assoc]

/-- Combining is natural in the first object. -/
theorem actionComb_whiskerRight {A A' : C} (f : A ⟶ A') (B : C) (a : A' ⊙ₗ m ⟶ m)
    (b : B ⊙ₗ m ⟶ m) :
    (f ▷ B) ⊵ₗ m ≫ actionComb a b = actionComb (f ⊵ₗ m ≫ a) b := by
  simp only [actionComb, whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
    action_exchange_assoc]

/-- Combining is natural in the second object. -/
theorem actionComb_whiskerLeft (A : C) {B B' : C} (f : B ⟶ B') (a : A ⊙ₗ m ⟶ m)
    (b : B' ⊙ₗ m ⟶ m) :
    (A ◁ f) ⊵ₗ m ≫ actionComb a b = actionComb a (f ⊵ₗ m ≫ b) := by
  simp only [actionComb, whiskerLeft_actionHomLeft, actionHomRight_comp, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- The unit constraint of the action is a left unit for combining. -/
theorem actionComb_unit_left {A : C} (a : A ⊙ₗ m ⟶ m) :
    actionComb (λₗ m).hom a = (λ_ A).hom ⊵ₗ m ≫ a := by
  simp only [actionComb, leftUnitor_actionHom, Category.assoc, ← actionUnitIso_hom_naturality]

/-- The unit constraint of the action is a right unit for combining. -/
theorem actionComb_unit_right {A : C} (a : A ⊙ₗ m ⟶ m) :
    actionComb a (λₗ m).hom = (ρ_ A).hom ⊵ₗ m ≫ a := by
  simp only [actionComb, rightUnitor_actionHom, Category.assoc]

end Comb

section Twist

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [Preadditive M] [Linear k M]
  [ActionLinear k C M] {m : M}

/-- If `φ : X ⊙ₗ m ≅ m`, every endomorphism of `m` is a scalar and `(X ⊗ X) ⊗ X ≅ 𝟙`, then
the twist of `X` acts trivially on `m`. -/
theorem cubeTwist_actionHomLeft_comp {X : C} (φ : X ⊙ₗ m ⟶ m) [IsIso φ]
    (hscal : ∀ e : m ⟶ m, ∃ c : k, e = c • 𝟙 m) (ψ : (X ⊗ X) ⊗ X ≅ 𝟙_ C) :
    cubeTwist X ψ ⊵ₗ m ≫ φ = φ := by
  have := isIso_actionComb φ φ
  have := isIso_actionComb (actionComb φ φ) φ
  set L := actionComb (actionComb φ φ) φ with hL
  obtain ⟨c, hc⟩ := hscal (inv L ≫ ψ.hom ⊵ₗ m ≫ (λₗ m).hom)
  have hψ : ψ.hom ⊵ₗ m ≫ (λₗ m).hom = c • L := by
    rw [IsIso.inv_comp_eq, Linear.comp_smul, Category.comp_id] at hc
    exact hc
  obtain ⟨d, hd⟩ := hscal ((λₗ m).inv ≫ ψ.inv ⊵ₗ m ≫ L)
  have hψ' : ψ.inv ⊵ₗ m ≫ L = d • (λₗ m).hom := by
    rw [Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id] at hd
    exact hd
  have hcd : (c * d) • (λₗ[C] m).hom = (λₗ[C] m).hom := by
    rw [mul_smul, ← hψ', ← Linear.comp_smul, ← hψ]
    simp
  have hR : ∀ (A B : C) (a : A ⊙ₗ m ⟶ m) (b : B ⊙ₗ m ⟶ m) (r : k),
      actionComb (r • a) b = r • actionComb a b := by
    intro A B a b r
    simp only [actionComb, Linear.comp_smul]
  have hL' : ∀ (A B : C) (a : A ⊙ₗ m ⟶ m) (b : B ⊙ₗ m ⟶ m) (r : k),
      actionComb a (r • b) = r • actionComb a b := by
    intro A B a b r
    simp only [actionComb, ActionLinear.actionHomRight_smul (k := k), Linear.smul_comp,
      Linear.comp_smul]
  have e1 : (ψ.hom ▷ X) ⊵ₗ m ≫ (λ_ X).hom ⊵ₗ m ≫ φ = c • actionComb L φ := by
    rw [← actionComb_unit_left, actionComb_whiskerRight, hψ, hR]
  have e2 : ((α_ X X X).inv ▷ X) ⊵ₗ m ≫ actionComb L φ =
      actionComb (actionComb φ (actionComb φ φ)) φ := by
    rw [actionComb_whiskerRight, hL, ← actionComb_assoc, inv_hom_actionHomLeft_assoc]
  have e3 : (α_ X (X ⊗ X) X).inv ⊵ₗ m ≫ actionComb (actionComb φ (actionComb φ φ)) φ =
      actionComb φ L := by
    rw [← actionComb_assoc, inv_hom_actionHomLeft_assoc]
  have e4 : (X ◁ ψ.inv) ⊵ₗ m ≫ actionComb φ L = d • actionComb φ (λₗ m).hom := by
    rw [actionComb_whiskerLeft, hψ', hL']
  simp only [cubeTwist, comp_actionHomLeft, Category.assoc, e1, Linear.comp_smul, e2, e3, e4]
  rw [← Linear.comp_smul, ← Linear.comp_smul, ← mul_smul, ← hL', hcd, actionComb_unit_right,
    inv_hom_actionHomLeft_assoc]

end Twist

section Invertible

variable (M)

/-- An invertible object acts by an equivalence. -/
theorem isEquivalence_actionLeft {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) (e' : Y ⊗ X ≅ 𝟙_ C) :
    (actionLeft M X).IsEquivalence :=
  Functor.IsEquivalence.mk' (actionLeft M Y)
    (NatIso.ofComponents
      (fun n => (λₗ n).symm ≪≫ ((curriedAction C M).mapIso e'.symm).app n ≪≫ αₗ Y X n)
      (fun {n n'} f => by
        change f ≫ (λₗ n').inv ≫ e'.inv ⊵ₗ n' ≫ (αₗ Y X n').hom =
          ((λₗ n).inv ≫ e'.inv ⊵ₗ n ≫ (αₗ Y X n).hom) ≫ Y ⊴ₗ X ⊴ₗ f
        rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, tensor_actionHomRight]
        simp))
    (NatIso.ofComponents
      (fun n => (αₗ X Y n).symm ≪≫ ((curriedAction C M).mapIso e).app n ≪≫ λₗ n)
      (fun {n n'} f => by
        change X ⊴ₗ Y ⊴ₗ f ≫ (αₗ X Y n').inv ≫ e.hom ⊵ₗ n' ≫ (λₗ n').hom =
          ((αₗ X Y n).inv ≫ e.hom ⊵ₗ n ≫ (λₗ n).hom) ≫ f
        rw [Category.assoc, Category.assoc, actionUnitIso_hom_naturality,
          ← action_exchange_assoc, tensor_actionHomRight]
        simp))

variable {M}

/-- An invertible object carries a simple object to a simple object. -/
theorem simple_actionObj [Preadditive M] {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) (e' : Y ⊗ X ≅ 𝟙_ C)
    (m : M) [Simple m] [(actionLeft M X).PreservesZeroMorphisms] : Simple (X ⊙ₗ m) := by
  suffices ∀ (F : M ⥤ M) [F.IsEquivalence] [F.PreservesZeroMorphisms], Simple (F.obj m) by
    have hF := isEquivalence_actionLeft M e e'
    exact this (actionLeft M X)
  intro F _ _
  refine ⟨fun {Z} g hg => ?_⟩
  let i := F.objObjPreimageIso Z
  obtain ⟨f, hf⟩ := F.map_surjective (i.hom ≫ g)
  have : Mono f := F.mono_of_mono_map (by rw [hf]; exact mono_comp _ _)
  constructor
  · intro h hg0
    have h1 : IsIso f := by
      have : IsIso (F.map f) := by rw [hf]; exact IsIso.comp_isIso
      exact isIso_of_reflects_iso f F
    have h2 : F.map f = 0 := by rw [hf, hg0, comp_zero]
    exact (Simple.mono_isIso_iff_nonzero f).1 h1 (F.map_injective (h2.trans (F.map_zero _ _).symm))
  · intro hg0
    have h1 : f ≠ 0 := by
      intro h0
      rw [h0, F.map_zero] at hf
      exact hg0 ((cancel_epi i.hom).1 (hf.symm.trans comp_zero.symm))
    have := (Simple.mono_isIso_iff_nonzero f).2 h1
    have h3 : IsIso (F.map f) := inferInstance
    rw [hf] at h3
    exact IsIso.of_isIso_comp_left i.hom g

end Invertible

end TensorCat
