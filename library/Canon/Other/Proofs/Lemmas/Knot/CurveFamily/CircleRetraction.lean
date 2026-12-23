import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Retracting the circles of two maps onto fewer points

If points are mapped to and fro between two sets with two maps each, compatibly with the
classes that the maps generate and so that both composites stay in the class of the point, then
the classes correspond.
-/

namespace Canon

variable {α β : Type*} {f g : α → α} {f' g' : β → β}

/-- A map of points with an inverse up to classes identifies the classes. -/
theorem generatedSetoid_iff_of_retraction (ι : β → α) (π : α → β)
    (hf : ∀ x, generatedSetoid f' g' (π x) (π (f x)))
    (hg : ∀ x, generatedSetoid f' g' (π x) (π (g x)))
    (hf' : ∀ y, generatedSetoid f g (ι y) (ι (f' y)))
    (hg' : ∀ y, generatedSetoid f g (ι y) (ι (g' y)))
    (hπι : ∀ y, generatedSetoid f' g' (π (ι y)) y) (x y : β) :
    generatedSetoid f g (ι x) (ι y) ↔ generatedSetoid f' g' x y := by
  refine ⟨fun h => ?_, generatedSetoid_map ι hf' hg'⟩
  exact .trans _ _ _ (.symm _ _ (hπι x)) (.trans _ _ _ (generatedSetoid_map π hf hg h) (hπι y))

/-- A map of points with an inverse up to classes keeps the number of classes. -/
theorem numClassesUnder_eq_of_retraction [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hfi : f.Injective) (hgi : g.Injective) (hfi' : f'.Injective) (hgi' : g'.Injective)
    (ι : β → α) (π : α → β)
    (hf : ∀ x, generatedSetoid f' g' (π x) (π (f x)))
    (hg : ∀ x, generatedSetoid f' g' (π x) (π (g x)))
    (hf' : ∀ y, generatedSetoid f g (ι y) (ι (f' y)))
    (hg' : ∀ y, generatedSetoid f g (ι y) (ι (g' y)))
    (hπι : ∀ y, generatedSetoid f' g' (π (ι y)) y)
    (hιπ : ∀ x, generatedSetoid f g (ι (π x)) x) :
    numClassesUnder f g = numClassesUnder f' g' := by
  rw [numClassesUnder_eq_card_quotient hfi hgi, numClassesUnder_eq_card_quotient hfi' hgi']
  exact Nat.card_congr
    { toFun := Quotient.map' π fun _ _ h => generatedSetoid_map π hf hg h
      invFun := Quotient.map' ι fun _ _ h => generatedSetoid_map ι hf' hg' h
      left_inv := fun q => Quotient.inductionOn' q fun x => Quotient.sound (hιπ x)
      right_inv := fun q => Quotient.inductionOn' q fun y => Quotient.sound (hπι y) }

end Canon
