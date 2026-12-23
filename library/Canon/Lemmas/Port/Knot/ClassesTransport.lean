import Canon.Lemmas.Port.Notions.Knot.Diagram.Basic

/-!
# Classes under two maps are carried along by bijections

A bijection that intertwines two pairs of maps carries classes to classes, so the numbers of
classes agree.
-/

open Finset

namespace Port

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem closureUnder_map (φ : α ≃ β) {f g : α → α} {f' g' : β → β}
    (hf : ∀ x, φ (f x) = f' (φ x)) (hg : ∀ x, φ (g x) = g' (φ x)) (x : α) :
    (closureUnder f g x).image φ = closureUnder f' g' (φ x) := by
  have step : ∀ S : Finset α, (S ∪ S.image f ∪ S.image g).image φ =
      S.image φ ∪ (S.image φ).image f' ∪ (S.image φ).image g' := by
    intro S
    simp only [image_union, image_image]
    congr 1
    · exact congrArg _ (image_congr fun y _ => hf y)
    · exact image_congr fun y _ => hg y
  have key : ∀ k : ℕ, ((fun S : Finset α => S ∪ S.image f ∪ S.image g)^[k] {x}).image φ =
      (fun S : Finset β => S ∪ S.image f' ∪ S.image g')^[k] {φ x} := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]
  unfold closureUnder
  rw [key, Fintype.card_congr φ]

theorem numClassesUnder_congr (φ : α ≃ β) {f g : α → α} {f' g' : β → β}
    (hf : ∀ x, φ (f x) = f' (φ x)) (hg : ∀ x, φ (g x) = g' (φ x)) :
    numClassesUnder f g = numClassesUnder f' g' := by
  unfold numClassesUnder
  rw [← card_image_of_injective _ (Finset.image_injective φ.injective), image_image]
  congr 1
  ext S
  simp only [mem_image, mem_univ, true_and, Function.comp_apply, closureUnder_map φ hf hg]
  exact ⟨fun ⟨x, h⟩ => ⟨φ x, h⟩, fun ⟨y, h⟩ => ⟨φ.symm y, by simpa using h⟩⟩

end Port
