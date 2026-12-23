/-
Taking a long existence statement apart in one step.
-/
import Mathlib.Init

/-!
# Elimination of several quantifiers and conjunctions at once

`obtain ⟨a, b, h₁, h₂, h₃⟩ := h` takes `∃ a b, P a b ∧ Q a b ∧ R a b` apart one symbol at a time, and
each of these steps writes down again all that is left. Where a fact is long, the proof grows with
the number of facts before it. The rules here write each fact twice, however many there are:
`refine h.elim₂₃ fun a b h₁ h₂ h₃ => ?_`.

## Main results

* `Exists.elimₘₙ`: a statement with `m` variables and `n` facts.
* `And.elimₙ`: a conjunction of `n` facts.
-/

theorem And.elim₃ {P Q R G : Prop}
    (h : P ∧ Q ∧ R)
    (f : P → Q → R → G) : G :=
  let ⟨h₁, h₂, h₃⟩ := h
  f h₁ h₂ h₃

theorem And.elim₄ {P Q R S G : Prop}
    (h : P ∧ Q ∧ R ∧ S)
    (f : P → Q → R → S → G) : G :=
  let ⟨h₁, h₂, h₃, h₄⟩ := h
  f h₁ h₂ h₃ h₄

theorem And.elim₅ {P Q R S T G : Prop}
    (h : P ∧ Q ∧ R ∧ S ∧ T)
    (f : P → Q → R → S → T → G) : G :=
  let ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  f h₁ h₂ h₃ h₄ h₅

theorem And.elim₆ {P Q R S T U G : Prop}
    (h : P ∧ Q ∧ R ∧ S ∧ T ∧ U)
    (f : P → Q → R → S → T → U → G) : G :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  f h₁ h₂ h₃ h₄ h₅ h₆

theorem Exists.elim₁₂ {α : Type} {P Q : α → Prop} {G : Prop}
    (h : ∃ a, P a ∧ Q a)
    (f : ∀ a, P a → Q a → G) : G :=
  let ⟨a, h₁, h₂⟩ := h
  f a h₁ h₂

theorem Exists.elim₁₃ {α : Type} {P Q R : α → Prop} {G : Prop}
    (h : ∃ a, P a ∧ Q a ∧ R a)
    (f : ∀ a, P a → Q a → R a → G) : G :=
  let ⟨a, h₁, h₂, h₃⟩ := h
  f a h₁ h₂ h₃

theorem Exists.elim₁₄ {α : Type} {P Q R S : α → Prop} {G : Prop}
    (h : ∃ a, P a ∧ Q a ∧ R a ∧ S a)
    (f : ∀ a, P a → Q a → R a → S a → G) : G :=
  let ⟨a, h₁, h₂, h₃, h₄⟩ := h
  f a h₁ h₂ h₃ h₄

theorem Exists.elim₁₅ {α : Type} {P Q R S T : α → Prop} {G : Prop}
    (h : ∃ a, P a ∧ Q a ∧ R a ∧ S a ∧ T a)
    (f : ∀ a, P a → Q a → R a → S a → T a → G) : G :=
  let ⟨a, h₁, h₂, h₃, h₄, h₅⟩ := h
  f a h₁ h₂ h₃ h₄ h₅

theorem Exists.elim₁₆ {α : Type} {P Q R S T U : α → Prop} {G : Prop}
    (h : ∃ a, P a ∧ Q a ∧ R a ∧ S a ∧ T a ∧ U a)
    (f : ∀ a, P a → Q a → R a → S a → T a → U a → G) : G :=
  let ⟨a, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  f a h₁ h₂ h₃ h₄ h₅ h₆

theorem Exists.elim₂₁ {α β : Type} {P : α → β → Prop} {G : Prop}
    (h : ∃ a b, P a b)
    (f : ∀ a b, P a b → G) : G :=
  let ⟨a, b, h₁⟩ := h
  f a b h₁

theorem Exists.elim₂₂ {α β : Type} {P Q : α → β → Prop} {G : Prop}
    (h : ∃ a b, P a b ∧ Q a b)
    (f : ∀ a b, P a b → Q a b → G) : G :=
  let ⟨a, b, h₁, h₂⟩ := h
  f a b h₁ h₂

theorem Exists.elim₂₃ {α β : Type} {P Q R : α → β → Prop} {G : Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b)
    (f : ∀ a b, P a b → Q a b → R a b → G) : G :=
  let ⟨a, b, h₁, h₂, h₃⟩ := h
  f a b h₁ h₂ h₃

theorem Exists.elim₂₄ {α β : Type} {P Q R S : α → β → Prop} {G : Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b ∧ S a b)
    (f : ∀ a b, P a b → Q a b → R a b → S a b → G) : G :=
  let ⟨a, b, h₁, h₂, h₃, h₄⟩ := h
  f a b h₁ h₂ h₃ h₄

theorem Exists.elim₂₅ {α β : Type} {P Q R S T : α → β → Prop} {G : Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b ∧ S a b ∧ T a b)
    (f : ∀ a b, P a b → Q a b → R a b → S a b → T a b → G) : G :=
  let ⟨a, b, h₁, h₂, h₃, h₄, h₅⟩ := h
  f a b h₁ h₂ h₃ h₄ h₅

theorem Exists.elim₂₆ {α β : Type} {P Q R S T U : α → β → Prop} {G : Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b ∧ S a b ∧ T a b ∧ U a b)
    (f : ∀ a b, P a b → Q a b → R a b → S a b → T a b → U a b → G) : G :=
  let ⟨a, b, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  f a b h₁ h₂ h₃ h₄ h₅ h₆

theorem Exists.elim₃₁ {α β γ : Type} {P : α → β → γ → Prop} {G : Prop}
    (h : ∃ a b c, P a b c)
    (f : ∀ a b c, P a b c → G) : G :=
  let ⟨a, b, c, h₁⟩ := h
  f a b c h₁

theorem Exists.elim₃₂ {α β γ : Type} {P Q : α → β → γ → Prop} {G : Prop}
    (h : ∃ a b c, P a b c ∧ Q a b c)
    (f : ∀ a b c, P a b c → Q a b c → G) : G :=
  let ⟨a, b, c, h₁, h₂⟩ := h
  f a b c h₁ h₂

theorem Exists.elim₃₃ {α β γ : Type} {P Q R : α → β → γ → Prop} {G : Prop}
    (h : ∃ a b c, P a b c ∧ Q a b c ∧ R a b c)
    (f : ∀ a b c, P a b c → Q a b c → R a b c → G) : G :=
  let ⟨a, b, c, h₁, h₂, h₃⟩ := h
  f a b c h₁ h₂ h₃

theorem Exists.elim₃₄ {α β γ : Type} {P Q R S : α → β → γ → Prop} {G : Prop}
    (h : ∃ a b c, P a b c ∧ Q a b c ∧ R a b c ∧ S a b c)
    (f : ∀ a b c, P a b c → Q a b c → R a b c → S a b c → G) : G :=
  let ⟨a, b, c, h₁, h₂, h₃, h₄⟩ := h
  f a b c h₁ h₂ h₃ h₄

theorem Exists.elim₃₅ {α β γ : Type} {P Q R S T : α → β → γ → Prop} {G : Prop}
    (h : ∃ a b c, P a b c ∧ Q a b c ∧ R a b c ∧ S a b c ∧ T a b c)
    (f : ∀ a b c, P a b c → Q a b c → R a b c → S a b c → T a b c → G) : G :=
  let ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := h
  f a b c h₁ h₂ h₃ h₄ h₅

theorem Exists.elim₃₆ {α β γ : Type} {P Q R S T U : α → β → γ → Prop} {G : Prop}
    (h : ∃ a b c, P a b c ∧ Q a b c ∧ R a b c ∧ S a b c ∧ T a b c ∧ U a b c)
    (f : ∀ a b c, P a b c → Q a b c → R a b c → S a b c → T a b c → U a b c → G) : G :=
  let ⟨a, b, c, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  f a b c h₁ h₂ h₃ h₄ h₅ h₆
