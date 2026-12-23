import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction

/-!
# Classes of a disjoint union of two sets with two maps each

Two points of a disjoint union are joined by the steps of the sides exactly when they lie on one
side and are joined there. A bijection that intertwines two pairs of maps carries classes to
classes.
-/

namespace Canon

variable {α β : Type*} {f g : α → α} {f' g' : β → β}

/-- On a disjoint union two points are joined by the steps of the sides exactly when they lie on
one side and are joined there. -/
theorem generatedSetoid_sumMap_iff {x y : α ⊕ β} :
    generatedSetoid (Sum.map f f') (Sum.map g g') x y ↔
      Sum.LiftRel (generatedSetoid f g) (generatedSetoid f' g') x y := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl <;> rcases x with a | a
      exacts [.inl (.rel _ _ (.inl rfl)), .inr (.rel _ _ (.inl rfl)),
        .inl (.rel _ _ (.inr rfl)), .inr (.rel _ _ (.inr rfl))]
    | refl x =>
      rcases x with a | a
      exacts [.inl (.refl _), .inr (.refl _)]
    | symm x y _ ih =>
      rcases ih with ⟨h⟩ | ⟨h⟩
      exacts [.inl (.symm _ _ h), .inr (.symm _ _ h)]
    | trans x y z _ _ ih ih' =>
      rcases ih with ⟨h⟩ | ⟨h⟩ <;> rcases ih' with ⟨h'⟩ | ⟨h'⟩
      exacts [.inl (.trans _ _ _ h h'), .inr (.trans _ _ _ h h')]
  · rintro (⟨h⟩ | ⟨h⟩)
    exacts [generatedSetoid_map Sum.inl (fun x => .rel _ _ (.inl rfl))
      (fun x => .rel _ _ (.inr rfl)) h, generatedSetoid_map Sum.inr
      (fun x => .rel _ _ (.inl rfl)) (fun x => .rel _ _ (.inr rfl)) h]

/-- A bijection that intertwines two pairs of maps carries classes to classes. -/
theorem generatedSetoid_map_iff {γ : Type*} (φ : α ≃ γ) {f' g' : γ → γ}
    (hf : ∀ x, φ (f x) = f' (φ x)) (hg : ∀ x, φ (g x) = g' (φ x)) {x y : α} :
    generatedSetoid f' g' (φ x) (φ y) ↔ generatedSetoid f g x y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · suffices ∀ a b, generatedSetoid f' g' a b → generatedSetoid f g (φ.symm a) (φ.symm b) by
      simpa using this _ _ h
    intro a b h
    induction h with
    | rel a b h =>
      refine .rel _ _ (h.imp (fun h => ?_) fun h => ?_) <;> apply φ.injective <;> simp [hf, hg, h]
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  · induction h with
    | rel a b h =>
      exact .rel _ _ (h.imp (fun h => (hf a).symm.trans (congrArg φ h))
        fun h => (hg a).symm.trans (congrArg φ h))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The classes of a disjoint union are those of its sides. -/
def quotientSumMapEquiv : Quotient (generatedSetoid (Sum.map f f') (Sum.map g g')) ≃
    Quotient (generatedSetoid f g) ⊕ Quotient (generatedSetoid f' g') where
  toFun := Quotient.lift (Sum.map (Quotient.mk _) (Quotient.mk _)) fun x y h => by
    rcases generatedSetoid_sumMap_iff.1 h with @⟨_, _, h'⟩ | @⟨_, _, h'⟩
    exacts [congrArg Sum.inl (Quotient.sound h'), congrArg Sum.inr (Quotient.sound h')]
  invFun := Sum.elim
    (Quotient.map' Sum.inl fun _ _ h => generatedSetoid_sumMap_iff.2 (.inl h))
    (Quotient.map' Sum.inr fun _ _ h => generatedSetoid_sumMap_iff.2 (.inr h))
  left_inv q := Quotient.inductionOn q fun x => by cases x <;> rfl
  right_inv q := by
    rcases q with q | q <;> induction q using Quotient.inductionOn <;> rfl

end Canon
