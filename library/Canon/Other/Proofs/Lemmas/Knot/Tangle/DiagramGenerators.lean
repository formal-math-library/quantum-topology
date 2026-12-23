import Canon.Other.Proofs.Knot.Tangle.DiagramRibbon
import Canon.Other.Proofs.Lemmas.Category.Rigidity.PairingComparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality

/-!
# Generators of the category of sliced diagrams

Every morphism is a composite of whiskered elementary tangles. The crossings are braidings, and
the extrema are the pairings of the upward strand in the two orientations.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

namespace SlicedTangle.DiagramCategory

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The morphism of an elementary tangle. -/
def generatorHom (g : Generator κ Coupon) :
    (⟨g.src⟩ : DiagramCategory κ Coupon) ⟶ ⟨g.tgt⟩ :=
  homMk (ofGenerator g)

/-- A property that holds of identities and of whiskered elementary tangles and passes to
composites holds of every morphism. -/
theorem hom_induction {P : ∀ {X Y : DiagramCategory κ Coupon}, (X ⟶ Y) → Prop}
    (id : ∀ X, P (𝟙 X))
    (comp : ∀ {X Y Z : DiagramCategory κ Coupon} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (slice : ∀ (l r : List (TangleEnd κ)) (g : Generator κ Coupon),
      P ((⟨l⟩ : DiagramCategory κ Coupon) ◁
        (generatorHom g ▷ (⟨r⟩ : DiagramCategory κ Coupon))))
    {X Y : DiagramCategory κ Coupon} (f : X ⟶ Y) : P f := by
  induction f using hom_ind with | h d => ?_
  obtain ⟨s⟩ := X
  obtain ⟨t⟩ := Y
  obtain ⟨w, hw⟩ := d
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := hw
    exact id _
  | cons x w ih =>
    obtain rfl : x.src = s := hw.1
    replace hw := hw.2
    have e : (homMk ⟨x :: w, rfl, hw⟩ : (⟨x.src⟩ : DiagramCategory κ Coupon) ⟶ ⟨t⟩) =
        (⟨x.left⟩ : DiagramCategory κ Coupon) ◁
          (generatorHom x.gen ▷ (⟨x.right⟩ : DiagramCategory κ Coupon)) ≫
            homMk (X := ⟨x.tgt⟩) (Y := ⟨t⟩) ⟨w, hw⟩ := by
      refine homMk_eq_of_slices ?_
      simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator,
        Slice.whisker]
    rw [e]
    exact comp _ _ (slice _ _ _) (ih _ hw)

theorem generatorHom_cup_up (c : κ) :
    generatorHom (.cup (c, true)) =
      η_ (⟨[(c, true)]⟩ : DiagramCategory κ Coupon) (⟨[(c, true)]⟩ : DiagramCategory κ Coupon)ᘁ :=
  rfl

/-- The maximum of the other orientation is a curl, a crossing and a maximum. -/
theorem generatorHom_cap_up (c : κ) :
    generatorHom (.cap (c, true)) =
      RibbonCategory.leftEvaluation (⟨[(c, true)]⟩ : DiagramCategory κ Coupon) := by
  set X : DiagramCategory κ Coupon := ⟨[(c, true)]⟩
  let q := BraidedCategory.exactPairing_swap X Xᘁ
  have h := snake_whiskerRight_comp_evaluation q
    (generatorHom (Coupon := Coupon) (.cap (c, true)))
  refine h.symm.trans ?_
  refine congrArg (· ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ?_
  refine congrArg (· ▷ Xᘁ) ?_
  change _ = twistHom X
  exact homMk_eq_of_slices rfl

/-- The minimum of the other orientation is a minimum, a crossing and a curl. -/
theorem generatorHom_cup_down (c : κ) :
    generatorHom (.cup (c, false)) =
      RibbonCategory.leftCoevaluation (⟨[(c, true)]⟩ : DiagramCategory κ Coupon) := by
  rw [← RibbonCategory.leftExactPairing_coevaluation]
  refine coevaluation_eq_of_evaluation_eq
    (pairing (⟨[(c, false)]⟩ : DiagramCategory κ Coupon)) _ ?_
  exact (show _ = generatorHom (.cap (c, true)) from rfl).trans (generatorHom_cap_up c)

end SlicedTangle.DiagramCategory

end Canon
