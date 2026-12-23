/-
The two sheets beside a component of inward gaps.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Gaps.Complex

/-!
# The sheets beside a component of inward gaps

Between the two sheets at a gap the one below becomes the one above when the gap is seen from the
other end of its edge, across a strip or from the glued region. For a component of Euler
characteristic at least one, at most one in the lakes, with a gap without strip, the sheets can be
told apart throughout: the sheet double cover is trivial.

* `Pattern.exists_sheet`: a choice of the sheet below or above at every gap, kept by the steps.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {x₀ : Place P.count}

/-- **The sheets are told apart**: a mark on the gaps that changes with every step, a value `true`
choosing the sheet below the gap and `false` the one above. -/
theorem exists_sheet (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)
    (hA : IsArcSystem P.arc) (hchi : 1 ≤ gapEuler hs hx₀)
    (hlake : lakeSegmentCount hs hx₀ ≤ lakeStripCount hs hx₀ + 1)
    (hfix : ∃ x : P.InwardGaps s x₀, ¬ P.IsStrip x.1) :
    ∃ σ : P.InwardGaps s x₀ → Bool, (∀ x, σ (gapFlip hs hx₀ x) = !σ x) ∧
      (∀ x, P.IsStrip x.1 → σ (gapMate hs hx₀ x) = !σ x) ∧
      ∀ x, C.kind x.1.1 = .glued → σ (gapGlue hs hx₀ x) = !σ x := by
  set a := gapFlip hs hx₀
  set b := gapMate hs hx₀
  set c := gapGlue hs hx₀
  classical
  -- mates at strips, the glued gap elsewhere
  let f : P.InwardGaps s x₀ → P.InwardGaps s x₀ := fun x => if b x = x then c x else b x
  have hbb : ∀ x, b (b x) = x := fun x => b.symm_apply_apply x
  have hf : Function.Involutive f := fun x => by
    by_cases h : b x = x
    · have h' : b (c x) = c x := (gapMate_gapGlue hs hx₀ x).trans (congrArg c h)
      simp only [f, if_pos h, if_pos h']
      exact c.symm_apply_apply x
    · have h' : b (b x) ≠ b x := fun e => h (b.injective e)
      simp only [f, if_neg h, if_neg h', hbb]
  obtain ⟨ε, hεa, hεb⟩ := exists_alternating (a := a) (b := hf.toPerm f)
    (fun x => a.symm_apply_apply x) (gapFlip_ne hs hx₀) fun x => hf x
  have hεm : ∀ x, P.IsStrip x.1 → ε (b x) = !ε x := fun x hst => by
    have h : b x ≠ x := fun e => (gapMate_eq_self_iff hs hx₀ hA x).1 e hst
    have e : hf.toPerm f x = b x := if_neg h
    rw [← e]
    exact hεb x (e ▸ h)
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_agreeing hs hx₀ hA hchi hlake hfix (fun _ => 1)
    (fun x => ((ε x).toNat : ℤ)) (fun x => by
      rw [hεa x]
      cases ε x <;> rfl) (fun _ => rfl)
    (fun x hk => by
      by_cases hst : P.IsStrip x.1
      · have hne : ∀ y, P.IsStrip y.1 → ((ε y).toNat : ℤ) + (ε (b y)).toNat = 1 := fun y hy => by
          rw [hεm y hy]
          cases ε y <;> rfl
        have := hne x hst
        have := hne (c x) (by rw [coe_gapGlue hs hx₀ hk]; exact hst.glueGap hk)
        rw [gapMate_gapGlue hs hx₀ x] at this
        linarith
      · have e : hf.toPerm f x = c x := if_pos (gapMate_of_not hs hx₀ hst)
        have hc : ε (c x) = !ε x := by
          rw [← e]
          exact hεb x (e ▸ fun h => (gapGlue_eq_self_iff hs hx₀ x).1 h hk)
        rw [show b x = x from gapMate_of_not hs hx₀ hst, hc]
        cases ε x <;> rfl)
  have key : ∀ x y, Y x + Y y = 1 → decide (Odd (Y y)) = !decide (Odd (Y x)) := fun x y h => by
    rw [← decide_not, decide_eq_decide, Int.odd_iff, Int.odd_iff]
    omega
  refine ⟨fun x => decide (Odd (Y x)), fun x => key _ _ (h₁ x), fun x hst => key _ _ ?_,
    fun x hk => key _ _ (h₃ x hk)⟩
  rw [h₂ x, hεm x hst]
  cases ε x <;> rfl

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
