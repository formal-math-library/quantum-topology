/-
Diagrams of framed links in space from diagrams of their cables.
-/
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.RefinedNotions.Satellite.CodeOrientation
import Canon.Lemmas.RefinedNotions.Satellite.SpaceDiagram

/-!
# Diagrams of the cables of a framed link in space

A diagram of framed strands draws the mirror image of a framed link in space if the codes of its
cables are diagrams of the mirror images of the cables in space, with the right writhes.  The
directions need not be compared, as the writhe and the number of all crossings give the numbers of
the positive and of the negative ones.

## Main results

* `RefinedNotions.drawsMirror_of_iso`: the criterion.
-/

open FoamCat FoamCat.KirbyColour Diagram
open scoped Manifold

namespace RefinedNotions

/-- The crossings of a code are positive or negative, and the difference of their numbers is the
writhe. -/
theorem card_sign_add_card_sign (P : PD) (o : P.Orientation) :
    (Finset.univ.filter fun c => P.sign o c = 1).card +
      (Finset.univ.filter fun c => P.sign o c = -1).card = P.numCrossings ∧
    ((Finset.univ.filter fun c => P.sign o c = 1).card : ℤ) -
      (Finset.univ.filter fun c => P.sign o c = -1).card = P.writhe o := by
  have h : ∀ c, P.sign o c = -1 ↔ ¬ P.sign o c = 1 := fun c => by
    rcases P.sign_eq_one_or o c with h | h <;> simp [h]
  constructor
  · simp only [h]
    exact (Finset.card_filter_add_card_filter_not _).trans (Finset.card_fin _)
  · rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases P.sign_eq_one_or o c with h | h <;> simp [h]

variable {r : ℕ} {T : FramedTangle r [] []}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} {Θ : Knot.Tube K}

/-- **Diagrams of the cables** of a framed link that have the codes of the cables of `T` make `T` a
diagram of the framed link. -/
theorem drawsMirror_of_iso
    (h : ∀ m, ∃ (P : PD) (o : P.Orientation), P.Iso (cableCode T m) ∧
      P.IsDiagramOfSphere o (alternatingCable Θ m).toSphere.sphereMirror ∧
      P.writhe o = -Lasagna.GlTwo.framingNumber (framedCable Θ m))
    (h' : ∀ m, (crossingCount 1 (cabledDiagram T.layers m) : ℤ) -
        crossingCount (-1) (cabledDiagram T.layers m) =
      -Lasagna.GlTwo.framingNumber (framedCable Θ m)) : DrawsMirror T Θ := by
  intro m
  obtain ⟨P, o, hi, ⟨L, hL, D, hP, hD⟩, hw⟩ := h m
  obtain ⟨o₀, h₁, h₂⟩ := exists_orientation_wordCode (cabledDiagram T.layers m)
    (isPath_cabledDiagram m T.isPath) (fits_of_isPath (isPath_cabledDiagram m T.isPath)).1
    (fits_of_isPath (isPath_cabledDiagram m T.isPath)).2
  change (Finset.univ.filter fun c => (cableCode T m).sign o₀ c = 1).card = _ at h₁
  change (Finset.univ.filter fun c => (cableCode T m).sign o₀ c = -1).card = _ at h₂
  have hN := (card_sign_add_card_sign (cableCode T m) o₀).1
  obtain ⟨e₀, -, -⟩ := (PD.iso_iff _ _).1 hi
  obtain ⟨e, s, hs⟩ := (PD.iso_iff _ _).1 (hi.trans (iso_wordCode _ _ _))
  obtain ⟨hN', hw'⟩ := card_sign_add_card_sign P o
  have hcard : P.numCrossings = (cableCode T m).numCrossings := by
    simpa using Fintype.card_congr e₀
  have hm := h' m
  refine ⟨hs.mapOrientation o, fun ε hε => (hs.card_filter_sign o ε).trans ?_,
    ⟨L, hL, D, hs.presents hP, hD⟩, hm⟩
  rcases hε with rfl | rfl <;> omega

end RefinedNotions
