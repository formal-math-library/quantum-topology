/-
Partial traces against double duals and the partial traces of a pivotal isomorphism.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.PartialTrace
import Canon.TensorCat.PartialTrace

/-!
# Two right partial traces

`TensorCat.ptrRight` closes the strand `W` of a morphism `P ⊗ W ⟶ Z ⊗ W''`, where `W'` is a dual of
`W` and `W''` a dual of `W'`.  The official notion `TensorCat.partialTracePlus` closes the strand
`Y` of an endomorphism of `X ⊗ Y`, with the help of an isomorphism `ψ` from the identity functor to
the double dual functor.  This file shows that the official trace is the first one after `ψ`, and
that the first one is, for `P = Z`, an official trace for every choice of the duals.  For `P ≠ Z`
the first notion is wider: the official one is about endomorphisms.

## Main results

* `SharedLemmas.partialTracePlus_eq_ptrRight`: the official partial trace by `TensorCat.ptrRight`.
* `SharedLemmas.exists_forall_ptrRight_eq_partialTracePlus`: `TensorCat.ptrRight` by the official
  partial trace.
-/

namespace SharedLemmas

open CategoryTheory MonoidalCategory ExactPairing TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An isomorphism between the left partners of two exact pairings has a mate, an isomorphism
between the right partners. -/
theorem exists_iso_areMates {X₁ Y₁ X₂ Y₂ : C} [h₁ : ExactPairing X₁ Y₁] [h₂ : ExactPairing X₂ Y₂]
    (f : X₁ ≅ X₂) : ∃ g : Y₂ ≅ Y₁, AreMates f.hom g.hom := by
  let : HasRightDual X₁ := ⟨Y₁⟩
  let : HasRightDual X₂ := ⟨Y₂⟩
  have h : ∀ {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y), e.invᘁ ≫ e.homᘁ = 𝟙 _ := by
    intro X Y _ _ e
    rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  exact ⟨⟨f.homᘁ, f.invᘁ, h f.symm, h f⟩, (rightAdjointMate_comp_evaluation f.hom).symm⟩

variable [RightRigidCategory C] (ψ : 𝟭 C ≅ doubleDualFunctor C)

/-- The official partial trace of `f` is the right partial trace of `f` followed by the component of
`ψ` at the strand that is closed. -/
theorem partialTracePlus_eq_ptrRight {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTracePlus ψ f = ptrRight Y (Yᘁ : C) ((Yᘁ : C)ᘁ : C) (f ≫ X ◁ ψ.hom.app Y) := by
  have h := associator_naturality_middle_assoc X (ψ.hom.app Y) (Yᘁ : C)
    (X ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (ρ_ X).hom)
  simp only [ptrRight, tensorRightHomEquiv, Equiv.coe_fn_mk, partialTracePlus, comp_whiskerRight,
    Category.assoc]
  exact congrArg (fun g => (ρ_ X).inv ≫ X ◁ η_ Y (Yᘁ : C) ≫ (α_ X Y (Yᘁ : C)).inv ≫
    f ▷ (Yᘁ : C) ≫ g) h.symm

/-- The right partial traces over a strand `W`, for any dual `W'` of `W` and any dual `W''` of `W'`,
are the official ones, after an isomorphism `W'' ≅ W`. -/
theorem exists_forall_ptrRight_eq_partialTracePlus (W W' W'' : C) [ExactPairing W W']
    [ExactPairing W' W''] :
    ∃ e : W'' ≅ W, ∀ (P : C) (g : P ⊗ W ⟶ P ⊗ W''),
      ptrRight W W' W'' g = partialTracePlus ψ (g ≫ P ◁ e.hom) := by
  obtain ⟨a, ha⟩ := exists_iso_areMates (Y₁ := W') (Y₂ := (Wᘁ : C)) (Iso.refl W)
  obtain ⟨b, hb⟩ := exists_iso_areMates (Y₁ := ((Wᘁ : C)ᘁ : C)) (Y₂ := W'') a
  let c : W ≅ ((Wᘁ : C)ᘁ : C) := ψ.app W
  refine ⟨b ≪≫ c.symm, fun P g => ?_⟩
  have h := ptrRight_mate ha hb g
  have hc : P ◁ (b ≪≫ c.symm).hom ≫ P ◁ c.hom = P ◁ b.hom := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.trans_hom, Category.assoc, Iso.symm_hom,
      c.inv_hom_id, Category.comp_id]
  rw [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← hc, ← Category.assoc] at h
  exact h.trans (partialTracePlus_eq_ptrRight ψ _).symm

end SharedLemmas
