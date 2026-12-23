/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.BraidRelations
import Canon.Lemmas.OblomkovRozansky.BraidToSheaf
import Canon.Lemmas.OblomkovRozansky.ImageGenerators
import Canon.Lemmas.OblomkovRozansky.ImageStabilisation
import Canon.Lemmas.OblomkovRozansky.PairTransfers
import Canon.Lemmas.OblomkovRozansky.RegularPairsAdjacent

/-!
# The relations between negative crossings

Products of two negative crossings resolve the forms on their images, those of adjacent crossings
are isomorphic to stabilisations of these, and the latter times the third crossing resolve the
forms on the image of one side of the cubic relation.

## Main results

* `OblomkovRozansky.nonempty_iso_far`.
* `OblomkovRozansky.nonempty_iso_cubic`.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization
open MatrixFactorization.BorelSpace (intertwinesUpTo_locusOperator_zero)

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ} {i j : Fin (n - 1)}
  {P Q : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The equation of a crossing presents the fibre product with a crossing of other strands, and
this is cut out by equations linear along the line. -/
theorem exists_lineGenerators_crossingLocus (hij : i ≠ j) :
    IsRelativePresentation (configurationSpace n 3) (fibreLocus (crossingLocus i) j)
      (equationLocus (crossingLocus i) j) (fun _ : Fin 1 => fibreEquation j) ∧
    ∃ (g : Option (Root n 2) → (configurationSpace n 3).Point → ℂ)
      (α β : Option (Root n 2) → (configurationSpace n 2).leftInvariants),
      (∀ G ∈ (configurationSpace n 3).leftInvariants,
        (∀ z ∈ equationLocus (crossingLocus i) j, G z = 0) →
        ∃ co : Option (Root n 2) → (configurationSpace n 3).leftInvariants,
          ∀ z ∈ fibreAmbient j, G z = ∑ k, (co k).1 z * g k z) ∧
      (∀ k, ∀ z ∈ equationLocus (crossingLocus i) j, g k z = 0) ∧
      (∀ k w x, g k (chartPoint j 0 w x) = (α k).1 w + x * (β k).1 w) ∧
      ∀ k w y, chartPoint j 1 w y ∈ equationLocus (crossingLocus i) j →
        (β k).1 w + y * (α k).1 w = 0 := by
  have hX₁ : ∀ w ∈ crossingLocus i, ∀ k l : Fin n, l < k →
      (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0 :=
    fun _ hw _ _ h => conj_eq_zero_of_mem_crossingLocus hw h
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_crossingRow (i := i)
  have hPe := isRelativePresentation_fibreEquation mem_crossingLocus_of_eq hX₁
    (isRegularPair_crossingLocus hij)
  exact ⟨hPe, exists_lineGenerators hl.isRelativePresentation (crossingRow_eq_of_eq i)
    mem_crossingLocus_of_eq hX₁ hPe exists_lineEquation_crossingRow⟩

/-- The equations of the image of two ascending crossings do not depend on the `Y`'s. -/
theorem ascendingPairRow_eq_of_eq (a : Root n 2) ⦃w w' : (configurationSpace n 2).Point⦄
    (hX : w.X = w'.X) (hg : w.g = w'.g) :
    ascendingPairRow i j a w = ascendingPairRow i j a w' := by
  simp [ascendingPairRow, crossingRow, unitRow, framedX, transition, transitionInv, hX, hg]

/-- The equations of the image of two descending crossings do not depend on the `Y`'s. -/
theorem descendingPairRow_eq_of_eq (h : i.val + 1 = j.val) (a : Root n 2)
    ⦃w w' : (configurationSpace n 2).Point⦄ (hX : w.X = w'.X) (hg : w.g = w'.g) :
    descendingPairRow h a w = descendingPairRow h a w' := by
  simp [descendingPairRow, unitRow, framedX, transition, transitionInv, hX, hg]

/-- **Negative crossings of disjoint pairs of strands commute.** -/
theorem nonempty_iso_far (hij : i.val + 2 ≤ j.val) (hP : IsNegativeCrossing i P)
    (hQ : IsNegativeCrossing j Q) :
    Nonempty ((homotopyClass n).obj (convolutionObj P Q) ≅
      (homotopyClass n).obj (convolutionObj Q P)) := by
  have hne : i ≠ j := fun e => by omega
  obtain ⟨hPe, g, α, β, hgen, hzero, hlin, hlin₁⟩ := exists_lineGenerators_crossingLocus hne
  obtain ⟨hPe', g', α', β', hgen', hzero', hlin', hlin₁'⟩ :=
    exists_lineGenerators_crossingLocus hne.symm
  obtain ⟨C, eC, hC⟩ := exists_isResolvedBy_crossings hP hQ hPe
    (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)
    fun ρ hρ => exists_isAcyclicMap_farPair hgen hzero hlin hlin₁ hρ (Or.inl hij)
  obtain ⟨C', eC', hC'⟩ := exists_isResolvedBy_crossings hQ hP hPe'
    (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)
    fun ρ hρ => exists_isAcyclicMap_farPair hgen' hzero' hlin' hlin₁' hρ (Or.inr hij)
  exact nonempty_iso_far_of_resolutions (Or.inl hij) eC eC' hC hC'

/-- Two adjacent crossings, the lower one first, are a stabilisation of the forms on their
image. -/
theorem exists_ascending_stabilisation (h : i.val + 1 = j.val) (hP : IsNegativeCrossing i P)
    (hQ : IsNegativeCrossing j Q) :
    ∃ S : MixedFactorization (configurationSpace n 2) (potential n),
      IsKoszulStabilisation (ascendingPairRow i j) (fun a s => ascendingPairCharacter i j a s)
        (fun s => adjacentBottomCharacter i s) (lowerCount n + 2) S ∧
      Nonempty ((homotopyClass n).obj (convolutionObj P Q) ≅ (homotopyClass n).obj S) := by
  have hne : i ≠ j := fun e => by omega
  obtain ⟨hPe, g, α, β, hgen, hzero, hlin, hlin₁⟩ := exists_lineGenerators_crossingLocus hne
  obtain ⟨D, eD, hD⟩ := exists_isResolvedBy_crossings hP hQ hPe
    (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)
    fun ρ hρ => exists_isAcyclicMap_ascendingPair hgen hzero hlin hlin₁ hρ h
  obtain ⟨S, hS⟩ := exists_isKoszulStabilisation_ascendingPairRow h
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_ascendingPairRow h
  exact ⟨S, hS, nonempty_iso_stabilisation
    (row := fun a => ⟨ascendingPairRow i j a, ascendingPairRow_mem i j a⟩) eD hD hS
    (ascendingPairCharacter_scalingElement i j) (fun a => (ascendingPairCharacter_mem i j a).1)
    (adjacentBottomCharacter_mem i).1 hl (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)⟩

/-- Two adjacent crossings, the lower one first, are a stabilisation of their image, and times
the first one they resolve the forms on the image of the three. -/
theorem exists_ascending_steps (h : i.val + 1 = j.val) (hP : IsNegativeCrossing i P)
    (hQ : IsNegativeCrossing j Q) :
    ∃ S : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty ((homotopyClass n).obj (convolutionObj P Q) ≅ (homotopyClass n).obj S) ∧
      ∃ C, Nonempty (C ≅ convolutionObj S P) ∧
        C.IsResolvedBy
          ((configurationSpace n 2).locusAction (pathLocus i.val [j.val, i.val])
            (bottomScalar (tripleBottomCharacter i) (lowerCount n + 3)))
          ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val, i.val]) 0) := by
  obtain ⟨S, hS, eS⟩ := exists_ascending_stabilisation h hP hQ
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_ascendingPairRow h
  refine ⟨S, eS, ?_⟩
  have hX₁ : ∀ w ∈ pathLocus (n := n) i.val [j.val], ∀ k l : Fin n, l < k →
      (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0 :=
    fun _ hw => conj_upper_of_mem_pathLocus hw
  have hPe' := isRelativePresentation_fibreEquation mem_pathLocus_of_eq hX₁
    (isRegularPair_ascending h)
  obtain ⟨g', α', β', hgen', hzero', hlin', hlin₁'⟩ := exists_lineGenerators
    hl.isRelativePresentation ascendingPairRow_eq_of_eq mem_pathLocus_of_eq hX₁ hPe'
    exists_lineEquation_ascendingPairRow
  exact exists_isResolvedBy_step
    (row := fun a => ⟨ascendingPairRow i j a, ascendingPairRow_mem i j a⟩) hS
    (ascendingPairCharacter_scalingElement i j) (fun a => (ascendingPairCharacter_mem i j a).1)
    (adjacentBottomCharacter_mem i).1 hl ascendingPairRow_eq_of_eq hP mem_pathLocus_of_eq
    (fun _ hw => framedX_upper_of_mem_pathLocus hw) hX₁ hPe'
    (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)
    fun ρ hρ => exists_isAcyclicMap_ascendingTriple hgen' hzero' hlin' hlin₁' hρ rfl rfl rfl h

/-- Two adjacent crossings, the higher one first, are a stabilisation of the forms on their
image. -/
theorem exists_descending_stabilisation (h : i.val + 1 = j.val) (hP : IsNegativeCrossing i P)
    (hQ : IsNegativeCrossing j Q) :
    ∃ S : MixedFactorization (configurationSpace n 2) (potential n),
      IsKoszulStabilisation (descendingPairRow h) (fun a s => descendingPairCharacter h a s)
        (fun s => adjacentBottomCharacter i s) (lowerCount n + 2) S ∧
      Nonempty ((homotopyClass n).obj (convolutionObj Q P) ≅ (homotopyClass n).obj S) := by
  have hne : j ≠ i := fun e => by omega
  obtain ⟨hPe, g, α, β, hgen, hzero, hlin, hlin₁⟩ := exists_lineGenerators_crossingLocus hne
  obtain ⟨D, eD, hD⟩ := exists_isResolvedBy_crossings hQ hP hPe
    (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)
    fun ρ hρ => exists_isAcyclicMap_descendingPair hgen hzero hlin hlin₁ hρ h
  obtain ⟨S, hS⟩ := exists_isKoszulStabilisation_descendingPairRow h
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_descendingPairRow h
  exact ⟨S, hS, nonempty_iso_stabilisation
    (row := fun a => ⟨descendingPairRow h a, descendingPairRow_mem h a⟩) eD hD hS
    (descendingPairCharacter_scalingElement h) (fun a => (descendingPairCharacter_mem h a).1)
    (adjacentBottomCharacter_mem i).1 hl (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)⟩

/-- Two adjacent crossings, the higher one first, are a stabilisation of their image, and times
the first one they resolve the forms on the image of the other side of the cubic relation. -/
theorem exists_descending_steps (h : i.val + 1 = j.val) (hP : IsNegativeCrossing i P)
    (hQ : IsNegativeCrossing j Q) :
    ∃ S : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty ((homotopyClass n).obj (convolutionObj Q P) ≅ (homotopyClass n).obj S) ∧
      ∃ C, Nonempty (C ≅ convolutionObj S Q) ∧
        C.IsResolvedBy
          ((configurationSpace n 2).locusAction (pathLocus i.val [j.val, i.val])
            (bottomScalar (tripleBottomCharacter i) (lowerCount n + 3)))
          ((configurationSpace n 2).locusOperator (pathLocus i.val [j.val, i.val]) 0) := by
  obtain ⟨S, hS, eS⟩ := exists_descending_stabilisation h hP hQ
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_descendingPairRow h
  refine ⟨S, eS, ?_⟩
  have hX₁ : ∀ w ∈ pathLocus (n := n) j.val [i.val], ∀ k l : Fin n, l < k →
      (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0 :=
    fun _ hw => conj_upper_of_mem_pathLocus hw
  have hPe' := isRelativePresentation_fibreEquation mem_pathLocus_of_eq hX₁
    (isRegularPair_descending h)
  obtain ⟨g', α', β', hgen', hzero', hlin', hlin₁'⟩ := exists_lineGenerators
    hl.isRelativePresentation (descendingPairRow_eq_of_eq h) mem_pathLocus_of_eq hX₁ hPe'
    (exists_lineEquation_descendingPairRow h)
  exact exists_isResolvedBy_step
    (row := fun a => ⟨descendingPairRow h a, descendingPairRow_mem h a⟩) hS
    (descendingPairCharacter_scalingElement h) (fun a => (descendingPairCharacter_mem h a).1)
    (adjacentBottomCharacter_mem i).1 hl (descendingPairRow_eq_of_eq h) hQ mem_pathLocus_of_eq
    (fun _ hw => framedX_upper_of_mem_pathLocus hw) hX₁ hPe'
    (fun _ hw => potential_eq_zero_of_mem_pathLocus hw)
    fun ρ hρ => exists_isAcyclicMap_descendingTriple hgen' hzero' hlin' hlin₁' hρ rfl rfl h

/-- **The cubic relation between adjacent negative crossings.** -/
theorem nonempty_iso_cubic (h : i.val + 1 = j.val) (hP : IsNegativeCrossing i P)
    (hQ : IsNegativeCrossing j Q) :
    Nonempty ((homotopyClass n).obj (convolutionObj (convolutionObj P Q) P) ≅
      (homotopyClass n).obj (convolutionObj (convolutionObj Q P) Q)) := by
  obtain ⟨S, eS, C, eC, hC⟩ := exists_ascending_steps h hP hQ
  obtain ⟨S', eS', C', eC', hC'⟩ := exists_descending_steps h hP hQ
  exact nonempty_iso_cubic_of_steps eS eS' eC eC' hC hC'

end OblomkovRozansky
