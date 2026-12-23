import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.Jacobi.CodeDiagram.FourTerm
import Canon.Lemmas.Jacobi.CloseStrands

/-!
# Chord diagrams on several circles as Jacobi diagrams on these circles

The four-term relation holds in the spaces of Jacobi diagrams on circles, so a class of chord
diagrams on `n` circles has a class among the Jacobi diagrams on `n` circles; for the diagram of
chords of a diagram on strands it is the class of the closure.

## Main definitions

* `SkeinStructure.LoopExpansion.circleClass k n`: the map of the classes.

## Main statements

* `SkeinStructure.LoopExpansion.circleClass_of_mk`: its value on a Gauss code.
* `SkeinStructure.LoopExpansion.circleClass_ofWords_map_legs`: its value on the words read along
  a diagram of chords.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi ChordDiagram

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The class on `n` circles of the diagram of a word family, zero unless it is a Gauss code. -/
def wordsClass (w : Fin n → List ℕ) : TangleSpace k (fun _ : Fin n => SiteKind.circle) :=
  if h : IsCode w then TangleSpace.of k _ (codeTangle w h) else 0

/-- Rotating the words and renaming the letters keeps the class. -/
theorem lift_wordsClass_mk {w : Fin n → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).lift (wordsClass k) = TangleSpace.of k _ (codeTangle w hw) := by
  have rot : ∀ (u : Fin n → List ℕ) (r : Fin n → ℕ) (hu : IsCode u),
      wordsClass k (fun c => (u c).rotate (r c)) = wordsClass k u := fun u r hu => by
    have hv : IsCode fun c => ((u c).rotate (r c)).map id := by simpa using hu.rotate r
    simp only [wordsClass, dif_pos hu, dif_pos (hu.rotate r),
      ← of_codeTangle_rotate_map k hu r id hv]
    simp only [List.map_id]
  rw [OnCircles.lift_mk _ (fun u r hu => rot u r hu) (fun u g hu hg => ?_) hw, wordsClass,
    dif_pos hw]
  have hv : IsCode fun c => ((u c).rotate 0).map g := by simpa using hu.map g hg
  simp only [wordsClass, dif_pos hu, dif_pos (hu.map g hg),
    ← of_codeTangle_rotate_map k hu (fun _ => 0) g hv]
  simp only [List.rotate_zero]

variable (n) in
/-- Chord diagrams on `n` circles modulo the four-term relations, among the Jacobi diagrams on
these circles. -/
def circleClass : ChordDiagram.Space k n →ₗ[k] TangleSpace k (fun _ : Fin n => SiteKind.circle) :=
  (fourTerm k n).liftQ (Finsupp.linearCombination k fun D : OnCircles n => D.lift (wordsClass k))
    (Submodule.span_le.2 <| by
      rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
        Finsupp.linearCombination_single, one_smul, lift_wordsClass_mk,
        of_codeTangle_fourTerm k w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne])

/-- The class of a Gauss code is the class of its diagram. -/
theorem circleClass_of_mk {w : Fin n → List ℕ} (hw : IsCode w) :
    circleClass k n (ChordDiagram.Space.of k (OnCircles.mk w hw)) =
      TangleSpace.of k _ (codeTangle w hw) := by
  refine (Finsupp.linearCombination_single k 1 (OnCircles.mk w hw)).trans ?_
  rw [one_smul, lift_wordsClass_mk]

/-- The class of the words read along a diagram of chords, for a naming that gives two legs the
same letter exactly when they are joined, is the class of that diagram on circles. -/
theorem circleClass_ofWords_map_legs (D : TangleDiagram (Fin n)) [IsEmpty D.V] (c : D.L → ℕ)
    (hc : ∀ l l', l ≠ l' → (c l = c l' ↔ D.graph.pair (Sum.inr l) = Sum.inr l'))
    (hv : IsCode fun i => (D.legs i).map c) :
    circleClass k n (ChordDiagram.Space.ofWords k fun i => (D.legs i).map c) =
      TangleSpace.of k _ D := by
  have hex : ∀ l, ∃ l', D.graph.pair (Sum.inr l) = Sum.inr l' := fun l => by
    rcases h : D.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
    · exact isEmptyElim v
    · exact ⟨l', rfl⟩
  choose τ hτ using hex
  have hinv : Function.Involutive τ := fun l => Sum.inr_injective (α := D.V × Fin 3) <| by
    rw [← hτ (τ l), ← hτ l, D.graph.pair_pair]
  have hne : ∀ l, τ l ≠ l := fun l h => D.graph.pair_ne (Sum.inr l) (by rw [hτ l, h])
  rw [ChordDiagram.Space.ofWords_of_isCode k hv, circleClass_of_mk]
  refine TangleSpace.of_iso (k := k) ((TangleDiagram.Iso.of_pair (D := D)
    (E := pairingFamily τ hinv hne D.legs D.legs_nodup D.legs_disjoint D.legs_cover)
    (Equiv.equivEmpty D.V |>.trans (Equiv.equivEmpty (Fin 0)).symm) (Equiv.refl D.L) ?_ ?_).trans
    (pairingFamily_iso_codeTangle hinv hne D.legs D.legs_nodup D.legs_disjoint D.legs_cover c
      (fun l => ((hc l (τ l) (hne l).symm).mpr (hτ l)).symm) hv fun _ : Fin n => SiteKind.circle))
  · rintro (⟨v, -⟩ | l)
    · exact isEmptyElim v
    · rw [hτ l]
      rfl
  · exact fun s => SiteKind.SameLegs.of_eq _ (List.map_id _).symm

end SkeinStructure.LoopExpansion

end
