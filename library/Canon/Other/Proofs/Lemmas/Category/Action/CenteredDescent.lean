import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Canon.Other.Proofs.Lemmas.Category.Action.BimoduleDescent

/-!
# Centred structures descended along monoidal functors

Let transformations between admissible functors out of `P` and out of `Q` be determined on the
values of `b : X ⥤ P` and `b' : Y ⥤ Q`. Then natural isomorphisms between the actions of central
objects form a centred structure as soon as they respect the half-braidings on values and are
multiplicative.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v v₁ v₂ v₃ v₄ v₅ u u₁ u₂ u₃ u₄ u₅

variable {k : Type w} [CommRing k]
  {X : Type u₁} [Category.{v₁} X] {Y : Type u₃} [Category.{v₃} Y]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [Linear k P]
  {Q : Type u₄} [Category.{v₄} Q] [MonoidalCategory Q] [Preadditive Q] [Linear k Q]
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalLeftAction P Z]
  [MonoidalRightAction Q Z] [BimoduleCategory k P Q Z]
  {A : Type u₅} [Category.{v₅} A] [MonoidalCategory A]
  {F : A ⥤ DrinfeldCenter P} [F.Monoidal] {G : A ⥤ DrinfeldCenter Q} [G.Monoidal]
  {b : X ⥤ P} {b' : Y ⥤ Q}
  {V : ∀ ⦃x y : X⦄, (b.obj x ⟶ b.obj y) → Prop} {S : ObjectProperty (P ⥤ Z)}
  {V' : ∀ ⦃x y : Y⦄, (b'.obj x ⟶ b'.obj y) → Prop} {S' : ObjectProperty (Q ⥤ Z)}
  {T : ObjectProperty (Z ⥤ Z)}
  (hP : DescendsAlong b V S T) (hQ : DescendsAlong b' V' S' T)
  (hSP : ∀ z : Z, S (MonoidalLeftAction.actionRight P z))
  (hSQ : ∀ z : Z, S' (MonoidalRightAction.actionLeft Q z))
  (hTP : ∀ p : P, T (MonoidalLeftAction.actionLeft Z p))
  (hTQ : ∀ q : Q, T (MonoidalRightAction.actionRight Z q))

section Values

variable {f : P} {g : Q} (β : HalfBraiding f) (β' : HalfBraiding g)
  (e : ∀ z : Z, f ⊙ₗ z ≅ z ⊙ᵣ g)
  (he : ∀ {z z' : Z} (φ : z ⟶ z'), f ⊴ₗ φ ≫ (e z').hom = (e z).hom ≫ φ ⊵ᵣ g)

include hP hSP hTP hTQ he in
/-- Compatibility with a half-braiding in `P` is decided on values. -/
theorem centering_leftAction_of_values
    (h : ∀ (x : X) (z : Z), (e (b.obj x ⊙ₗ z)).hom =
      (αₗ f (b.obj x) z).inv ≫ (β.β (b.obj x)).hom ⊵ₗ z ≫
        (αₗ (b.obj x) f z).hom ≫ b.obj x ⊴ₗ (e z).hom ≫
          (BimoduleCategory.middle k (b.obj x) z g).inv)
    (p : P) (z : Z) :
    (e (p ⊙ₗ z)).hom =
      (αₗ f p z).inv ≫ (β.β p).hom ⊵ₗ z ≫ (αₗ p f z).hom ≫
        p ⊴ₗ (e z).hom ≫ (BimoduleCategory.middle k p z g).inv :=
  hP.app_eq (hP.comp (hSP z) (hTP f)) (hP.comp (hSP z) (hTQ g))
    (fun p ↦ (e (p ⊙ₗ z)).hom)
    (fun p ↦ (αₗ f p z).inv ≫ (β.β p).hom ⊵ₗ z ≫ (αₗ p f z).hom ≫
      p ⊴ₗ (e z).hom ≫ (BimoduleCategory.middle k p z g).inv)
    (fun u ↦ he (u ⊵ₗ z))
    (fun {p q} u ↦ by
      suffices H : f ⊴ₗ (u ⊵ₗ z) ≫ (αₗ f q z).inv ≫ (β.β q).hom ⊵ₗ z ≫ (αₗ q f z).hom ≫
            q ⊴ₗ (e z).hom ≫ (BimoduleCategory.middle k q z g).inv =
          ((αₗ f p z).inv ≫ (β.β p).hom ⊵ₗ z ≫ (αₗ p f z).hom ≫
            p ⊴ₗ (e z).hom ≫ (BimoduleCategory.middle k p z g).inv) ≫ (u ⊵ₗ z) ⊵ᵣ g from H
      have hβ := congrArg (· ⊵ₗ z) (β.naturality u)
      simp only [MonoidalLeftAction.comp_actionHomLeft,
        MonoidalLeftAction.whiskerLeft_actionHomLeft,
        MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc] at hβ
      have hm : (BimoduleCategory.middle k p z g).inv ≫ (u ⊵ₗ z) ⊵ᵣ g =
          u ⊵ₗ (z ⊙ᵣ g) ≫ (BimoduleCategory.middle k q z g).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
          BimoduleCategory.middle_naturality_left]
      simp only [Category.assoc, hm]
      rw [MonoidalLeftAction.action_exchange_assoc, ← cancel_epi (αₗ f p z).hom]
      simp [reassoc_of% hβ])
    (fun x ↦ h x z) p

include hQ hSQ hTP hTQ he in
/-- Compatibility with a half-braiding in `Q` is decided on values. -/
theorem centering_rightAction_of_values
    (h : ∀ (z : Z) (y : Y), (e (z ⊙ᵣ b'.obj y)).hom =
      (BimoduleCategory.middle k f z (b'.obj y)).inv ≫ (e z).hom ⊵ᵣ b'.obj y ≫
        (αᵣ z g (b'.obj y)).inv ≫ z ⊴ᵣ (β'.β (b'.obj y)).hom ≫ (αᵣ z (b'.obj y) g).hom)
    (z : Z) (q : Q) :
    (e (z ⊙ᵣ q)).hom =
      (BimoduleCategory.middle k f z q).inv ≫ (e z).hom ⊵ᵣ q ≫
        (αᵣ z g q).inv ≫ z ⊴ᵣ (β'.β q).hom ≫ (αᵣ z q g).hom :=
  hQ.app_eq (hQ.comp (hSQ z) (hTP f)) (hQ.comp (hSQ z) (hTQ g))
    (fun q ↦ (e (z ⊙ᵣ q)).hom)
    (fun q ↦ (BimoduleCategory.middle k f z q).inv ≫ (e z).hom ⊵ᵣ q ≫
      (αᵣ z g q).inv ≫ z ⊴ᵣ (β'.β q).hom ≫ (αᵣ z q g).hom)
    (fun u ↦ he (z ⊴ᵣ u))
    (fun {p q} u ↦ by
      suffices H : f ⊴ₗ (z ⊴ᵣ u) ≫ (BimoduleCategory.middle k f z q).inv ≫ (e z).hom ⊵ᵣ q ≫
            (αᵣ z g q).inv ≫ z ⊴ᵣ (β'.β q).hom ≫ (αᵣ z q g).hom =
          ((BimoduleCategory.middle k f z p).inv ≫ (e z).hom ⊵ᵣ p ≫ (αᵣ z g p).inv ≫
            z ⊴ᵣ (β'.β p).hom ≫ (αᵣ z p g).hom) ≫ (z ⊴ᵣ u) ⊵ᵣ g from H
      have hβ := congrArg (z ⊴ᵣ ·) (β'.naturality u)
      simp only [MonoidalRightAction.actionHomRight_comp] at hβ
      have hm : f ⊴ₗ (z ⊴ᵣ u) ≫ (BimoduleCategory.middle k f z q).inv =
          (BimoduleCategory.middle k f z p).inv ≫ (f ⊙ₗ z) ⊴ᵣ u := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
          BimoduleCategory.middle_naturality_right]
      rw [reassoc_of% hm, MonoidalRightAction.action_exchange_assoc]
      simp only [Category.assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      rw [← cancel_epi (αᵣ z g p).hom]
      simp only [MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc] at hβ
      rw [reassoc_of% hβ]
      simp)
    (fun y ↦ h z y) q

end Values

variable (e : ∀ (a : A) (z : Z), (F.obj a).1 ⊙ₗ z ≅ z ⊙ᵣ (G.obj a).1)
  (he : ∀ (a : A) {z z' : Z} (g : z ⟶ z'),
    (F.obj a).1 ⊴ₗ g ≫ (e a z').hom = (e a z).hom ≫ g ⊵ᵣ (G.obj a).1)

/-- Natural isomorphisms between the actions of central objects that respect half-braidings on
values and are multiplicative form a centred structure. -/
def centeredStructureOfValues
    (he' : ∀ {a a' : A} (f : a ⟶ a') (z : Z),
      (F.map f).f ⊵ₗ z ≫ (e a' z).hom = (e a z).hom ≫ z ⊴ᵣ (G.map f).f)
    (hl : ∀ (a : A) (x : X) (z : Z), (e a (b.obj x ⊙ₗ z)).hom =
      (αₗ (F.obj a).1 (b.obj x) z).inv ≫ ((F.obj a).2.β (b.obj x)).hom ⊵ₗ z ≫
        (αₗ (b.obj x) (F.obj a).1 z).hom ≫ b.obj x ⊴ₗ (e a z).hom ≫
          (BimoduleCategory.middle k (b.obj x) z (G.obj a).1).inv)
    (hr : ∀ (a : A) (z : Z) (y : Y), (e a (z ⊙ᵣ b'.obj y)).hom =
      (BimoduleCategory.middle k (F.obj a).1 z (b'.obj y)).inv ≫ (e a z).hom ⊵ᵣ b'.obj y ≫
        (αᵣ z (G.obj a).1 (b'.obj y)).inv ≫ z ⊴ᵣ ((G.obj a).2.β (b'.obj y)).hom ≫
          (αᵣ z (b'.obj y) (G.obj a).1).hom)
    (ht : ∀ (a a' : A) (z : Z), (e (a ⊗ a') z).hom =
      (δ F a a').f ⊵ₗ z ≫ (αₗ (F.obj a).1 (F.obj a').1 z).hom ≫
        (F.obj a).1 ⊴ₗ (e a' z).hom ≫
          (BimoduleCategory.middle k (F.obj a).1 z (G.obj a').1).inv ≫
            (e a z).hom ⊵ᵣ (G.obj a').1 ≫
              (αᵣ z (G.obj a).1 (G.obj a').1).inv ≫ z ⊴ᵣ (μ G a a').f) :
    CenteredStructure k F G Z where
  iso := e
  naturality_left := he'
  naturality_right := he
  iso_left_action a p z :=
    centering_leftAction_of_values hP hSP hTP hTQ (F.obj a).2 (e a) (he a) (hl a) p z
  iso_right_action a z q :=
    centering_rightAction_of_values hQ hSQ hTP hTQ (G.obj a).2 (e a) (he a) (hr a) z q
  iso_tensor := ht

end Canon
