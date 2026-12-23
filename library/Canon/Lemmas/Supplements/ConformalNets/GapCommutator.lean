/-
The word of a gap shift in the diffeomorphisms of its interval.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.GapShift
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.IdentityCells

/-!
# The commutator of a gap shift

The two diffeomorphisms of a gap shift, extended by the identity to the line, have the shift as
their commutator. So their pair is a word over the diffeomorphism between the two collapses.

## Main definitions

* `Supplements.ConformalNets.gapPair`: the pair of diffeomorphisms.

## Main results

* `Supplements.ConformalNets.commutator_gapPair`: its commutator is the shift.
* `Supplements.ConformalNets.prod_gapPair`: the word lies between the collapses.
-/

open ConformalNet FieldTheoryResults.ConformalNets
open scoped commutatorElement

noncomputable section

namespace Supplements.ConformalNets

section Extension

variable {J : Interval} (f : supportedDiffeos J)

/-- On its interval an extended diffeomorphism is the given one. -/
theorem diffeoPerm_coe (x : J.carrier) : diffeoPerm f x = f.1 x := by
  classical exact Equiv.Perm.ofSubtype_apply_coe _ x

/-- Off its interval it is the identity. -/
theorem diffeoPerm_of_notMem {x : ℝ} (hx : x ∉ J.carrier) : diffeoPerm f x = x := by
  classical exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

end Extension

variable (G : GapShift)

/-- The two diffeomorphisms of a gap shift. -/
def gapPair : supportedDiffeos G.gap × supportedDiffeos G.gap :=
  (⟨G.first, G.range_first, G.fixed_first⟩, ⟨G.second, G.range_second, G.fixed_second⟩)

/-- **The commutator of the two diffeomorphisms is the shift.** -/
theorem commutator_gapPair (x : ℝ) :
    ⁅diffeoPerm (gapPair G).1, diffeoPerm (gapPair G).2⁆ x = G.shift x := by
  let P := diffeoPerm (gapPair G).1
  let Q := diffeoPerm (gapPair G).2
  let C : Equiv.Perm ℝ := ⁅P, Q⁆
  have h : ∀ y, C (Q (P y)) = P (Q y) := fun y => by simp [C, commutatorElement_def]
  by_cases hx : x ∈ G.gap.carrier
  · let y := G.firstInv (G.secondInv ⟨x, hx⟩)
    have hP : P y = G.secondInv ⟨x, hx⟩ := (diffeoPerm_coe _ y).trans
      (congrArg (fun f => (f.toFun (G.secondInv ⟨x, hx⟩) : ℝ)) G.first_comp)
    have hQ : Q (P y) = x := (congrArg Q hP).trans ((diffeoPerm_coe _ _).trans
      (congrArg (fun f => (f.toFun ⟨x, hx⟩ : ℝ)) G.second_comp))
    exact (congrArg C hQ.symm).trans ((h y).trans ((congrArg P (diffeoPerm_coe _ y)).trans
      ((diffeoPerm_coe _ _).trans (G.commutator_eq ⟨x, hx⟩))))
  · have hP : P x = x := diffeoPerm_of_notMem _ hx
    have hQ : Q x = x := diffeoPerm_of_notMem _ hx
    have e := h x
    rw [hP, hQ, hP] at e
    refine e.trans (G.shift_fixed x ?_).symm
    have hδ := G.margin_pos
    by_contra! hc
    exact hx ⟨by linarith [G.gap_lo], by linarith [G.gap_hi]⟩

/-- **The word of the pair carries the right collapse to the left one.** -/
theorem prod_gapPair (t : ℝ) :
    ([gapPair G].map fun p => ⁅diffeoPerm p.1, diffeoPerm p.2⁆).prod (-G.left (-t) - 1 / 3) =
      G.left (t - 2 / 3) + 1 / 3 := by
  rw [← G.shift_collapse, List.map_singleton, List.prod_singleton, commutator_gapPair]
  exact congrArg (fun r => G.shift (r t - 1 / 3)) G.reflection_left

end Supplements.ConformalNets

end
