/-
Upright plane tangles draw the empty word.
-/
import Canon.Lemmas.PlaneTangle.Turns

/-!
# Upright plane tangles draw the empty word

## Main results

* `PlaneTangle.draws_nil`: upright tangles draw the empty word.
-/

open Set Filter Topology ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy

noncomputable section

namespace PlaneTangle

variable {a w : List Bool} {S : Set ℂ} {n : ℂ → ℂ} {s : Set ℝ} {z : ℂ}

/-- **Upright plane tangles draw the empty word.** -/
theorem draws_nil {M : FramedCurves 0 a a} (h : M.framing.IsUpright univ) : Draws M [] := by
  have h1 : HasEnds (pic M) (fun z => dir (nor M z)) univ a := hasEnds_of_isStandard
    (NormalFraming.isStandard h (mem_univ 0) M.hasSigns_bottom fun x hx => M.frameAt_eq hx)
  obtain ⟨l, -, -, hl⟩ := id h1
  have hA : {x | ∃ p ∈ l, x = p.1}.Finite := (l.finite_toSet.image Prod.fst).subset
    fun x ⟨p, hp, hx⟩ => ⟨p, hp, hx.symm⟩
  have hM : ∀ z, z ∈ pic M ↔ z.re ∈ {x | ∃ p ∈ l, x = p.1} := fun z => (hl z trivial).1
  have hS : IsDrawing (nofun : Empty → Colour) nofun 0 1 (1 / 2) {x | ∃ p ∈ l, x = p.1} []
      {x | ∃ p ∈ l, x = p.1} (pic M) := by
    refine ⟨(isMovie_still M).isClosed.preimage (continuous_id.prodMk (continuous_const (y := 0))),
      fun z hz => (isMovie_still M).abs_re_lt (z, 0) hz, fun z _ => hM z, fun z _ => hM z, [], .nil,
      .nil, fun z hz => .inr ?_⟩
    exact isRegularAt_of_graphs hA (f := fun a _ => a) (fun _ _ => contDiff_const)
      (.of_forall fun q => (hM q).trans exists_eq_right'.symm) ((hM z).1 hz) rfl fun _ _ h => h
  refine ⟨rfl, ⟨_, _, _, _, hS⟩, fun q hq _ => ?_⟩
  rw [Nat.le_zero.1 (ncard_turns_le hS q.im)]
  refine (getElem?_of_hasEnds h1 trivial hq).trans ?_
  rw [dir, Complex.smul_re, smul_eq_mul, Option.some_inj, decide_eq_decide]
  exact mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 (nor_ne_zero hq)))

end PlaneTangle
