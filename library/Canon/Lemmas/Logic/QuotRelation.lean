/-
Bijections between quotients from relations.
-/
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Choose

/-!
# Bijections between quotients from relations

## Main results

* `Quot.exists_equiv_of_relation`
-/

/-- A relation between two types whose fibres are the classes of `r` and of `s` is the graph of a
bijection between the quotients by `r` and by `s`. -/
theorem Quot.exists_equiv_of_relation {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {ρ : α → β → Prop} (hα : ∀ a, ∃ b, ρ a b) (hβ : ∀ b, ∃ a, ρ a b)
    (hr : ∀ {a a' b}, ρ a b → (ρ a' b ↔ r a a')) (hs : ∀ {a b b'}, ρ a b → (ρ a b' ↔ s b b')) :
    ∃ e : Quot r ≃ Quot s, ∀ a b, e (Quot.mk r a) = Quot.mk s b ↔ ρ a b := by
  choose f hf using hα
  choose g hg using hβ
  have hsb : ∀ {a b b'}, Quot.mk s b = Quot.mk s b' → ρ a b → ρ a b' := fun {a b b'} h hab => by
    have key : Quot.lift (ρ a) (fun b b' h => propext ⟨fun h' => (hs h').2 h, fun h' =>
      (hr (hg b)).2 ((hr ((hs (hg b)).2 h)).1 h')⟩) (Quot.mk s b') := h ▸ hab
    exact key
  let e : Quot r ≃ Quot s :=
    { toFun := Quot.lift (fun a => Quot.mk s (f a)) fun a a' h =>
        Quot.sound ((hs ((hr (hf a)).2 h)).1 (hf a'))
      invFun := Quot.lift (fun b => Quot.mk r (g b)) fun b b' h =>
        Quot.sound ((hr ((hs (hg b)).2 h)).1 (hg b'))
      left_inv := Quot.ind fun a => Quot.sound ((hr (hg (f a))).1 (hf a))
      right_inv := Quot.ind fun b => Quot.sound ((hs (hf (g b))).1 (hg b)) }
  exact ⟨e, fun a b => ⟨fun h => hsb h (hf a), fun h => Quot.sound ((hs (hf a)).1 h)⟩⟩
