import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples

/-!
# The strata of a step with two labels

A map from a step with two labels to tuples with separate labels takes the two labels to be disjoint
or brings them together first.

## Main result

* `SatakeTheory.exists_separate_or_merge`
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {X Y : FactorisationOperad.{w}}

/-- Maps from one colour are known from their position and labels. -/
theorem hom_ext_of_single {c : FactorisationColour.{w}} {f g : single c ⟶ X}
    (hi : f.index (0 : Fin 1) = g.index (0 : Fin 1))
    (hl : ∀ b h h' i, f.label (0 : Fin 1) b h i = g.label (0 : Fin 1) b h' i) : f = g := by
  have h₀ : ∀ a : Fin 1, a = 0 := fun a => Subsingleton.elim _ _
  refine hom_ext_of_before (funext fun a => ?_) (fun a b h h' i => ?_) fun b j a a' h => ?_
  · rw [h₀ a]
    exact hi
  · obtain rfl := h₀ a
    exact hl b h h' i
  · exact (f.before_irrefl b j a ((h₀ a').trans (h₀ a).symm ▸ h)).elim

/-- A map from two elements with two values is injective. -/
theorem injective_of_ne {α : Type*} {f : Fin 2 → α} {i i' : Fin 2} (h : f i ≠ f i') :
    Function.Injective f := by
  intro k k' hk
  by_contra hne
  fin_cases i <;> fin_cases i' <;> fin_cases k <;> fin_cases k' <;> simp_all

/-- **A step with two labels has two strata**: a map to separate labels factors through disjoint
labels or through one label. -/
theorem exists_separate_or_merge (hX : IsSeparate X)
    (f : single (FactorisationColour.whole 1 true) ⟶ X) :
    (∃ g, separateLabels 1 ≫ g = f) ∨ ∃ g, mergeLabels 1 ≫ g = f := by
  have hcl : ∀ {b j j'}, (X.colour b).cluster j j' ↔ j = j' := fun {b j j'} => by
    rw [hX b]
    rfl
  have h₀ : ∀ a : Fin 1, a = 0 := fun a => Subsingleton.elim _ _
  by_cases hf : ∀ b h, Function.Injective (f.label (0 : Fin 1) b h)
  · refine Or.inl ⟨⟨f.index, f.label, fun a b h i i' hi => ?_, f.isHecke_eq_false,
      f.exists_eq_label, f.before, f.before_congr, f.meets_of_before,
      f.acyclic, f.before_trans, f.before_total⟩, ?_⟩
    · obtain rfl := h₀ a
      exact hf b h (hcl.1 hi)
    · exact hom_ext_of_single rfl fun b h h' i =>
        Hom.comp_label (separateLabels 1) _ (a := (0 : Fin 1)) (b := (0 : Fin 1)) rfl h' i
  · push Not at hf
    obtain ⟨b, h, hf⟩ := hf
    have hl : ∀ b h (i i' : Fin 2), f.label (0 : Fin 1) b h i = f.label (0 : Fin 1) b h i' := by
      intro b' h' i i'
      obtain rfl := Option.some_injective _ (h.symm.trans h')
      by_contra hne
      exact hf (injective_of_ne hne)
    refine Or.inr ⟨⟨f.index, fun a b h i => f.label a b h (0 : Fin 2), fun _ _ _ _ _ _ => trivial,
      f.isHecke_eq_false, fun b hk j => ?_, fun _ _ _ _ => False, fun _ _ _ _ => rfl,
      fun _ _ _ _ h => h.elim, fun a h => (Relation.TransGen.head'_iff.1 h).elim
        fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h, fun _ _ _ _ _ h => h.elim,
      fun _ _ a a' _ _ hne => absurd ((h₀ a).trans (h₀ a').symm) hne⟩, ?_⟩
    · obtain ⟨a, h, i, hk', rfl⟩ := f.exists_eq_label b hk j
      obtain rfl := h₀ a
      exact ⟨(0 : Fin 1), h, (0 : Fin 1), rfl, hl b h _ _⟩
    · exact hom_ext_of_single rfl fun b h h' i =>
        (Hom.comp_label (mergeLabels 1) _ (a := (0 : Fin 1)) (b := (0 : Fin 1)) rfl h' i).trans
          (hl b h' _ _)

end SatakeTheory
