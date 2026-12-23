/-
Products over blocks of single strands.
-/
import Canon.Lemmas.StringNet.BlockMap

/-!
# Blocks of single strands

A product of morphisms over blocks of one strand each is an identification of the products of the
strands when each morphism is one.

## Main results

* `StringNet.blockMap_eq_eqToHom`: the product is an identification.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type*} {L' : Type*}

/-- A product over blocks of single strands of identifications is an identification. -/
theorem blockMap_eq_eqToHom {A : L → C} {B : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) :
    ∀ (l : List L'), (∀ x ∈ l, ∃ (y : L) (hs : s x = [y]) (e : A y = B x),
        g x = eqToHom (congrArg (listObj A) hs) ≫ (ρ_ (A y)).hom ≫ eqToHom e) →
      ∀ e : listObj A (l.flatMap s) = listObj B l, blockMap s g l = eqToHom e
  | [], _, _ => rfl
  | x :: l, h, e => by
    obtain ⟨y, hs, hy, hg⟩ := h x List.mem_cons_self
    have key : ∀ (S : List L) (P Q : C) (hS : S = [y]) (hP : A y = P)
        (r : listObj A (l.flatMap s) ⟶ Q) (hQ : listObj A (l.flatMap s) = Q),
        r = eqToHom hQ → ∀ e : listObj A (S ++ l.flatMap s) = P ⊗ Q,
        (appIso A S (l.flatMap s)).hom ≫
            ((eqToHom (congrArg (listObj A) hS) ≫ (ρ_ (A y)).hom ≫ eqToHom hP) ⊗ₘ r) =
          eqToHom e := by
      intro S P Q hS hP r hQ hr e
      subst hS hP hQ hr
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, appIso_cons_hom,
        appIso_nil_hom, tensorHom_id, Category.assoc]
      exact (by monoidal : A y ◁ (λ_ (listObj A (l.flatMap s))).inv ≫
        (α_ (A y) (𝟙_ C) (listObj A (l.flatMap s))).inv ≫
          (ρ_ (A y)).hom ▷ listObj A (l.flatMap s) = 𝟙 _)
    have hl : ∀ z ∈ l, ∃ (y : L) (hs : s z = [y]) (e : A y = B z),
        g z = eqToHom (congrArg (listObj A) hs) ≫ (ρ_ (A y)).hom ≫ eqToHom e :=
      fun z hz => h z (List.mem_cons_of_mem x hz)
    have hobj : listObj A (l.flatMap s) = listObj B l := by
      clear key e h hg
      induction l with
      | nil => rfl
      | cons z l ih =>
        obtain ⟨y', hs', hy', -⟩ := hl z List.mem_cons_self
        rw [List.flatMap_cons, hs', List.singleton_append]
        exact congrArg₂ (fun P Q : C => P ⊗ Q) hy'
          (ih fun w hw => hl w (List.mem_cons_of_mem z hw))
    rw [blockMap_cons, hg]
    exact key _ _ _ hs hy _ hobj (blockMap_eq_eqToHom s g l hl hobj) e

end StringNet
