import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Certificates for numbers of classes

The classes under two maps are counted by a labelling that both maps keep, one representative for
each label and a rank that some step lowers everywhere else. All the conditions are quick to
decide, so counts on small codes need no iteration.
-/

namespace Canon

variable {α : Type*} [Fintype α] [DecidableEq α] {f g : α → α}

theorem numClassesUnder_eq_of_label (hf : f.Injective) (hg : g.Injective) (k : ℕ)
    (label : α → Fin k) (rep : Fin k → α) (rank : α → ℕ)
    (hlf : ∀ x, label (f x) = label x) (hlg : ∀ x, label (g x) = label x)
    (hrep : ∀ j, label (rep j) = j)
    (hrank : ∀ x, x = rep (label x) ∨ rank (f x) < rank x ∨ rank (g x) < rank x) :
    numClassesUnder f g = k := by
  rw [numClassesUnder_eq_card_quotient hf hg]
  have inv : ∀ a b, generatedSetoid f g a b → label a = label b := by
    intro a b h
    induction h with
    | rel a b r => rcases r with rfl | rfl <;> simp [hlf, hlg]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have reach : ∀ n, ∀ x, rank x = n → generatedSetoid f g x (rep (label x)) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro x hx
    rcases hrank x with h | h | h
    · exact h ▸ .refl _
    · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (hlf x ▸ ih _ (hx ▸ h) (f x) rfl)
    · exact .trans _ _ _ (.rel _ _ (Or.inr rfl)) (hlg x ▸ ih _ (hx ▸ h) (g x) rfl)
  let e : Quotient (generatedSetoid f g) ≃ Fin k :=
    { toFun := Quotient.lift label inv
      invFun := fun j => Quotient.mk _ (rep j)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with | _ x => ?_
        exact Quotient.sound (.symm _ _ (reach _ x rfl))
      right_inv := hrep }
  simpa using Nat.card_congr e

end Canon
