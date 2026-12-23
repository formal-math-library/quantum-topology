import Canon.Other.Proofs.Category.MiddleBalance
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.RightExchange
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Triples acting from two sides on pairs

Triples in `(X × Xᴹᵒᵖ) × X` act on pairs of `X`: `((a, d), b)` sends `(c, e)` to
`((d ⊗ c) ⊗ a, e ⊗ b)` from the right and to `(a ⊗ c, (b ⊗ e) ⊗ d)` from the left. The three
factors give a crossing frame, and the pair of units is crossed from both sides.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe v u

variable (X : Type u) [Category.{v} X] [MonoidalCategory X]

/-- The triples acting from two sides. -/
abbrev TwoSidedTriple : Type u := (X × Xᴹᵒᵖ) × X

variable {X}

/-- Triples act on pairs from the right. -/
@[instance_reducible, simps]
def tripleRightAction : MonoidalRightAction (TwoSidedTriple X) (X × X) where
  actionObj m q := ((q.1.2.unmop ⊗ m.1) ⊗ q.1.1, m.2 ⊗ q.2)
  actionHom g f := ((f.1.2.unmop ⊗ₘ g.1) ⊗ₘ f.1.1) ×ₘ (g.2 ⊗ₘ f.2)
  actionHomLeft g q := (q.1.2.unmop ◁ g.1) ▷ q.1.1 ×ₘ g.2 ▷ q.2
  actionHomRight m _ _ f := ((f.1.2.unmop ▷ m.1) ⊗ₘ f.1.1) ×ₘ m.2 ◁ f.2
  actionAssocIso m q q' :=
    Iso.prod
      (whiskerRightIso (α_ q'.1.2.unmop q.1.2.unmop m.1) (q.1.1 ⊗ q'.1.1) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _) q'.1.1)
      (α_ m.2 q.2 q'.2).symm
  actionUnitIso m := Iso.prod (ρ_ _ ≪≫ λ_ m.1) (ρ_ m.2)
  actionHom_def := by
    intros
    refine Prod.ext ?_ ?_ <;>
      simp [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]
  actionAssocIso_hom_naturality := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  whiskerRight_actionHomLeft := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  actionHomRight_whiskerRight := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  actionHom_associator := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  actionHom_leftUnitor := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  actionHom_rightUnitor := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal

/-- The right action on pairs commutes with multiplying the second entry from the left. -/
@[instance_reducible, simps]
def sndSelfLeftAction : MonoidalLeftAction X (X × X) where
  actionObj x m := (m.1, x ⊗ m.2)
  actionHom f g := g.1 ×ₘ (f ⊗ₘ g.2)
  actionHomLeft f m := 𝟙 m.1 ×ₘ f ▷ m.2
  actionHomRight x _ _ g := g.1 ×ₘ x ◁ g.2
  actionAssocIso x x' m := Iso.prod (Iso.refl m.1) (α_ x x' m.2)
  actionUnitIso m := Iso.prod (Iso.refl m.1) (λ_ m.2)
  actionHom_def := by
    intros
    refine Prod.ext ?_ ?_ <;>
      simp [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]

/-- Triples act on pairs from the left. -/
@[instance_reducible, simps]
def tripleLeftAction : MonoidalLeftAction (TwoSidedTriple X) (X × X) where
  actionObj q n := (q.1.1 ⊗ n.1, (q.2 ⊗ n.2) ⊗ q.1.2.unmop)
  actionHom f h := (f.1.1 ⊗ₘ h.1) ×ₘ ((f.2 ⊗ₘ h.2) ⊗ₘ f.1.2.unmop)
  actionHomLeft f n := f.1.1 ▷ n.1 ×ₘ ((f.2 ▷ n.2) ⊗ₘ f.1.2.unmop)
  actionHomRight q _ _ h := q.1.1 ◁ h.1 ×ₘ (q.2 ◁ h.2) ▷ q.1.2.unmop
  actionAssocIso q q' n :=
    Iso.prod (α_ q.1.1 q'.1.1 n.1)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso
        (whiskerRightIso (α_ q.2 q'.2 n.2) q'.1.2.unmop ≪≫ α_ _ _ _) q.1.2.unmop)
  actionUnitIso n := Iso.prod (λ_ n.1) (ρ_ _ ≪≫ λ_ n.2)
  actionHom_def := by
    intros
    refine Prod.ext ?_ ?_ <;>
      simp [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]
  actionAssocIso_hom_naturality := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  associator_actionHom := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  leftUnitor_actionHom := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  rightUnitor_actionHom := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  whiskerLeft_actionHomLeft := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  whiskerRight_actionHomLeft := by
    intros
    refine Prod.ext ?_ ?_ <;> dsimp [Iso.prod, whiskerRightIso] <;>
      (try simp only [tensorHom_def]) <;> monoidal

/-- Multiplying the first entry from the right. -/
@[instance_reducible, simps]
def fstSelfRightAction : MonoidalRightAction X (X × X) where
  actionObj n y := (n.1 ⊗ y, n.2)
  actionHom h f := (h.1 ⊗ₘ f) ×ₘ h.2
  actionHomLeft h y := h.1 ▷ y ×ₘ h.2
  actionHomRight n _ _ f := n.1 ◁ f ×ₘ 𝟙 n.2
  actionAssocIso n y y' := Iso.prod (α_ n.1 y y').symm (Iso.refl n.2)
  actionUnitIso n := Iso.prod (ρ_ n.1) (Iso.refl n.2)
  actionHom_def := by
    intros
    refine Prod.ext ?_ ?_ <;>
      simp [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]

attribute [local instance] tripleRightAction sndSelfLeftAction tripleLeftAction fstSelfRightAction

/-- Multiplying the second entry from the left commutes with the right action of triples. -/
def tripleRightMiddle (x : X) (m : X × X) (q : TwoSidedTriple X) :
    (x ⊙ₗ m) ⊙ᵣ q ≅ x ⊙ₗ (m ⊙ᵣ q) :=
  Iso.prod (Iso.refl _) (α_ x m.2 q.2)

/-- Multiplying the first entry from the right commutes with the left action of triples. -/
def tripleLeftMiddle (q : TwoSidedTriple X) (n : X × X) (y : X) :
    (q ⊙ₗ n) ⊙ᵣ y ≅ q ⊙ₗ (n ⊙ᵣ y) :=
  Iso.prod (α_ q.1.1 n.1 y) (Iso.refl _)

variable (X)

/-- The third, the first and the middle factor of the triples. -/
@[simps]
def twoSidedFrame : CrossingFrame X (TwoSidedTriple X) where
  fst := inclRight (X × Xᴹᵒᵖ) X
  snd := inclLeft X Xᴹᵒᵖ ⋙ inclLeft (X × Xᴹᵒᵖ) X
  mid := mopFunctor X ⋙ inclRight X Xᴹᵒᵖ ⋙ inclLeft (X × Xᴹᵒᵖ) X
  midMul _ _ := Iso.prod (Iso.prod (λ_ (𝟙_ X)) (Iso.refl _)) (λ_ (𝟙_ X))
  fstSnd x y := Iso.prod (Iso.prod (λ_ y ≪≫ (ρ_ y).symm) (Iso.refl _)) (ρ_ x ≪≫ (λ_ x).symm)
  fstMid x y := Iso.prod (Iso.prod (Iso.refl _) (Iso.mop (ρ_ y ≪≫ (λ_ y).symm)))
    (ρ_ x ≪≫ (λ_ x).symm)
  sndMid y x := Iso.prod (Iso.prod (ρ_ y ≪≫ (λ_ y).symm) (Iso.mop (ρ_ x ≪≫ (λ_ x).symm)))
    (Iso.refl _)

theorem tripleRightAction_assoc (m : X × X) (q q' : TwoSidedTriple X) : αᵣ m q q' =
    Iso.prod
      (whiskerRightIso (α_ q'.1.2.unmop q.1.2.unmop m.1) (q.1.1 ⊗ q'.1.1) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _) q'.1.1)
      (α_ m.2 q.2 q'.2).symm :=
  rfl

theorem tripleLeftAction_assoc (q q' : TwoSidedTriple X) (n : X × X) : αₗ q q' n =
    Iso.prod (α_ q.1.1 q'.1.1 n.1)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso
        (whiskerRightIso (α_ q.2 q'.2 n.2) q'.1.2.unmop ≪≫ α_ _ _ _) q.1.2.unmop) :=
  rfl

theorem sndSelfLeftAction_assoc (x x' : X) (m : X × X) :
    αₗ x x' m = Iso.prod (Iso.refl m.1) (α_ x x' m.2) :=
  rfl

theorem fstSelfRightAction_assoc (n : X × X) (y y' : X) :
    αᵣ n y y' = Iso.prod (α_ n.1 y y').symm (Iso.refl n.2) :=
  rfl

theorem twoSidedFrame_fst_δ (x y : X) : δ (twoSidedFrame X).fst x y =
    (((λ_ (𝟙_ X)).inv ×ₘ (λ_ (𝟙_ Xᴹᵒᵖ)).inv) ×ₘ 𝟙 (x ⊗ y)) := by
  change δ (inclRight (X × Xᴹᵒᵖ) X) x y = _
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> rfl

theorem twoSidedFrame_snd_δ (x y : X) : δ (twoSidedFrame X).snd x y =
    ((𝟙 (x ⊗ y) ×ₘ (λ_ (𝟙_ Xᴹᵒᵖ)).inv) ×ₘ (λ_ (𝟙_ X)).inv) := by
  have e : δ (inclLeft X Xᴹᵒᵖ) x y = (𝟙 (x ⊗ y) ×ₘ (λ_ (𝟙_ Xᴹᵒᵖ)).inv) := by
    refine Prod.ext (by simp) ?_
    simp
    rfl
  have e' : ∀ p q : X × Xᴹᵒᵖ,
      δ (inclLeft (X × Xᴹᵒᵖ) X) p q = (𝟙 (p ⊗ q) ×ₘ (λ_ (𝟙_ X)).inv) := by
    intro p q
    refine Prod.ext (by simp) ?_
    simp
    rfl
  change ((inclLeft (X × Xᴹᵒᵖ) X).map (δ (inclLeft X Xᴹᵒᵖ) x y) ≫
    δ (inclLeft (X × Xᴹᵒᵖ) X) _ _) = _
  rw [e, e']
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact Category.comp_id _
  · exact Category.comp_id _
  · exact Category.id_comp _

/-- The pair of units, crossed from the right. -/
def unitPairLeft : (twoSidedFrame X).Left tripleRightMiddle (𝟙_ X, 𝟙_ X) where
  move x := Iso.prod ((ρ_ _).symm ≪≫ whiskerRightIso (λ_ (𝟙_ X)).symm _) (ρ_ x ≪≫ (λ_ x).symm)
  move_natural g := by
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  move_tensor x y := by
    simp only [twoSidedFrame_fst_δ, tripleRightAction_assoc, sndSelfLeftAction_assoc]
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  agree x := Iso.prod (whiskerRightIso (λ_ (𝟙_ X)) x ≪≫ λ_ x ≪≫ (ρ_ x).symm ≪≫
    (ρ_ _).symm) (Iso.refl _)
  agree_natural g := by
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  agree_tensor x y := by
    simp only [twoSidedFrame_snd_δ, tripleRightAction_assoc]
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  move_agree x y := by
    simp only [tripleRightAction_assoc]
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal

/-- The pair of units, crossed from the left. -/
def unitPairRight : (twoSidedFrame X).Right tripleLeftMiddle (𝟙_ X, 𝟙_ X) where
  move x := Iso.prod (ρ_ x ≪≫ (λ_ x).symm) (ρ_ _ ≪≫ λ_ (𝟙_ X))
  move_natural g := by
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  move_tensor x y := by
    simp only [twoSidedFrame_snd_δ, tripleLeftAction_assoc, fstSelfRightAction_assoc]
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  agree x := Iso.prod (Iso.refl _) (ρ_ _ ≪≫ ρ_ x ≪≫ (λ_ x).symm ≪≫
    whiskerRightIso (λ_ (𝟙_ X)).symm x)
  agree_natural g := by
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  agree_tensor x y := by
    simp only [twoSidedFrame_fst_δ, tripleLeftAction_assoc]
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal
  move_agree x y := by
    simp only [tripleLeftAction_assoc]
    refine Prod.ext ?_ ?_ <;>
      dsimp [Iso.prod, whiskerRightIso, whiskerLeftIso, tripleRightMiddle,
          tripleLeftMiddle, constUnit,
        constUnit.monoidal,
        twoSidedFrame, inclLeft, inclRight, mopFunctor] <;>
      (try simp only [tensorHom_def]) <;> monoidal

end Canon
