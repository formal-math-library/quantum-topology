import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Parity
import Canon.Published3.TensorCat.RibbonTorsor

/-!
# The change of a ribbon structure by an automorphism of the identity functor

Some proofs multiply the twist of a ribbon category by a monoidal automorphism of the identity
functor that commutes with duals, `Canon.RibbonCategory.mulTwist`.  The official
`Published3.ribbonStructureMul` multiplies by the monoidal automorphisms of the identity functor
with square `1`.  These are the same automorphisms, and the new ribbon structures agree.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal automorphism of the identity functor is the identity on the unit object. -/
theorem app_tensorUnit_eq_id {p : 𝟭 C ≅ 𝟭 C}
    (hp : ∀ X Y : C, p.hom.app (X ⊗ Y) = p.hom.app X ⊗ₘ p.hom.app Y) :
    p.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have h := p.hom.naturality (λ_ (𝟙_ C)).hom
  change (λ_ (𝟙_ C)).hom ≫ p.hom.app (𝟙_ C) = p.hom.app (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom at h
  rw [hp] at h
  exact ((cancel_epi (p.hom.app (𝟙_ C))).1 ((Category.comp_id _).trans
    ((cancel_epi (λ_ (𝟙_ C)).hom).1 (h.trans (tensorHom_comp_leftUnitor_unit _ _))))).symm

variable [RightRigidCategory C]

/-- An endomorphism whose mate, together with it, preserves the evaluation has square `1`. -/
theorem comp_self_eq_id {X : C} {f : X ⟶ X}
    (h : (fᘁ ⊗ₘ f) ≫ ε_ X (Xᘁ : C) = ε_ X (Xᘁ : C)) : f ≫ f = 𝟙 X := by
  rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_assoc] at h
  have h1 := congrArg (tensorLeftHomEquiv X X (Xᘁ : C) (𝟙_ C))
    (h.trans (by simp : ε_ X (Xᘁ : C) = (Xᘁ : C) ◁ 𝟙 X ≫ ε_ X (Xᘁ : C)))
  exact (cancel_mono (ρ_ X).inv).1
    ((tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := (Xᘁ : C)) (f ≫ f)).symm.trans
      (h1.trans (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := (Xᘁ : C)) (𝟙 X))))

/-- A monoidal automorphism of the identity functor commutes with duals if and only if its square
is the identity. -/
theorem forall_app_rightDual_iff {p : 𝟭 C ≅ 𝟭 C}
    (hp : ∀ X Y : C, p.hom.app (X ⊗ Y) = p.hom.app X ⊗ₘ p.hom.app Y) :
    (∀ X : C, p.hom.app (Xᘁ : C) = (p.hom.app X)ᘁ) ↔ p ≪≫ p = Iso.refl (𝟭 C) := by
  refine ⟨fun hd => ?_, fun h X => (rightAdjointMate_app hp h X).symm⟩
  ext X
  have h := p.hom.naturality (ε_ X (Xᘁ : C))
  change ε_ X (Xᘁ : C) ≫ p.hom.app (𝟙_ C) = p.hom.app ((Xᘁ : C) ⊗ X) ≫ ε_ X (Xᘁ : C) at h
  rw [hp, hd, app_tensorUnit_eq_id hp] at h
  exact comp_self_eq_id (f := p.hom.app X) (h.symm.trans (Category.comp_id _))

variable [BraidedCategory C]

/-- **Changes of ribbon structures.** Let `p` be a monoidal automorphism of the identity functor
that commutes with duals, that is, with square `1`.  The ribbon category with the twist of `R`
multiplied by `p` has the twist of the official ribbon structure. -/
theorem twist_mulTwist (R : Canon.RibbonCategory C) (p : ∀ X : C, X ≅ X)
    (hn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (p Y).hom = (p X).hom ≫ f)
    (hp : ∀ X Y : C, (p (X ⊗ Y)).hom = (p X).hom ⊗ₘ (p Y).hom)
    (hd : ∀ X : C, (p Xᘁ).hom = (p X).homᘁ) (X : C) :
    (R.mulTwist p hn hp hd).twist X =
      (ribbonStructureMul ⟨otherTwist C, isRibbon_otherTwist C⟩ (NatIso.ofComponents p hn) hp
        ((forall_app_rightDual_iff hp).1 hd)).twistAut X :=
  rfl

end Published3.Links
