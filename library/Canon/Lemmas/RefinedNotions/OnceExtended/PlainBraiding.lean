import Canon.Lemmas.FurtherNotions.CircleModels.LineComparisons

/-!
# The two lines without the signs of their braiding

The braided categories of the even and the odd line have the same tensor product, whatever the signs
of their braidings. So on each of them there is a braiding with which it is the value of the
constant theory at the bounding circle (`RefinedNotions.OnceExtended.exists_comparisons_lines`).
-/

open CategoryTheory MonoidalCategory HigherCat HigherFusion AdditionalLemmas AdditionalLemmas.Discs
  FurtherNotions.CircleModels

noncomputable section

namespace RefinedNotions.OnceExtended

variable (b : ZMod 2 →+ ZMod 2 →+ ZMod 2)

/-- The braiding without signs. -/
abbrev plainBraiding : BraidedCategory (Labelled b) where
  braiding X Y := Labelled.isoMk 0 (add_comm X.deg Y.deg)
  braiding_naturality_right _ _ _ _ := Labelled.hom_ext (by simp)
  braiding_naturality_left _ _ := Labelled.hom_ext (by simp)
  hexagon_forward _ _ _ := Labelled.hom_ext (by simp)
  hexagon_reverse _ _ _ := Labelled.hom_ext (by simp)

/-- With the braiding without signs, the category of the two lines is the value of the constant
theory. -/
theorem exists_comparisons_lines :
    ∃ _ : BraidedCategory (Labelled b), Nonempty (Comparisons lineTheory (Labelled b)) := by
  let := plainBraiding b
  refine ⟨plainBraiding b, ⟨.ofValue nonempty_unique_gradedLines isInjectivelyFibrant_gradedLines
    isSymmetricMonoidal_gradedLines nonempty_lineStates.some (lineValue b)
    { product := fun h => lineProduct b h
      natural := fun h => lineProduct_natural b h
      isotopy := fun _ _ _ _ _ => rfl
      raise := fun _ _ _ _ _ => rfl
      assoc := fun h₁₂ h₂₃ h h' _ _ _ _ => Labelled.hom_ext <| by
        simp [lineProduct]
        rfl
      braiding := fun _ _ _ _ => Labelled.hom_ext <| by
        simp
        rfl
      disc := fun _ h => ⟨lineUnit b _ h⟩ }⟩⟩

end RefinedNotions.OnceExtended

end
