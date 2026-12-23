/-
The index of framed functions on the cup and the cap.
-/
import Canon.Lemmas.Bordism.Higher.Cap
import Canon.Lemmas.Published5.ClosedEnd

/-!
# The index of framed functions on the cup and the cap

The cup is a bordism from the empty manifold and the cap one to the empty manifold.  So every framed
function on the cup has a minimum and every framed function on the cap has a maximum.  This depends
only on the heights of their points.

## Main results

* `Published5.BordFramedFunction.nonneg_of_cup`: the cup has only `c`-typical functions with
  `c ≥ 0`.
* `Published5.BordFramedFunction.le_of_cap`: the cap has only `c`-typical functions with `c ≥ m`.
-/

open Set

namespace Published5.BordFramedFunction

open HigherBord HigherTangle

variable {r m : ℕ} {s : ExtSimplex 0} {c : ℤ}

/-- Every framed function on a bordism whose points have the same heights as those of the cup has a
minimum. -/
theorem nonneg_of_cup {σ : PBordSimplex r m (0 + 1) (fun _ => 1) 0}
    (hI : σ.I = PBordSimplex.cup.I) (hM : Prod.snd '' σ.M = Prod.snd '' PBordSimplex.cup.M)
    {F : BordFramedFunction σ s} (hF : F.IsTypical c) : 0 ≤ c := by
  have h1 : ∀ b : fibre σ.M s, 1 / 2 ≤ height b.1 := fun b => by
    obtain ⟨x, hx, hb⟩ := hM.subset (mem_image_of_mem Prod.snd b.2)
    have h2 : x.2.1 0 = height b.1 := congrFun (congrArg Prod.fst hb) 0
    have h3 : x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 := hx.1
    nlinarith [sq_nonneg (x.1 0)]
  obtain ⟨⟨v, _, _⟩, hx, hx'⟩ := hM.superset (mem_image_of_mem Prod.snd
    (⟨by norm_num, by norm_num⟩ : ((fun _ => 0, fun _ => 1 / 2, s) : Total 1 1 0) ∈ cupSet))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
  refine nonneg_of_isTypical hF (t₀ := 1 / 8) (t₁ := 3 / 4) ?_ ?_
    (b := ⟨euclid r (0 + 1) (v, fun _ => 1 / 2), hx⟩) ⟨?_, ?_⟩ (fun b hb => ?_) ?_
  · rw [hI]
    exact (by norm_num : (0 : ℝ) < 1 / 8)
  · rw [hI]
    exact (by norm_num : (3 / 4 : ℝ) < 1)
  · exact (by norm_num : (1 / 8 : ℝ) < 1 / 2)
  · exact (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  · linarith [h1 b]
  · rw [upperEnd, hI]
    rfl

/-- Every framed function on a bordism whose points have the same heights as those of the cap has a
maximum. -/
theorem le_of_cap {σ : PBordSimplex r m (0 + 1) (fun _ => 3) 0} (hI : σ.I = fun _ => capIntervals)
    (hM : Prod.snd '' σ.M = Prod.snd '' {x : Total 1 1 0 | (x.1, x.2.1) ∈ capSet})
    {F : BordFramedFunction σ s} (hF : F.IsTypical c) : (m : ℤ) ≤ c := by
  have h1 : ∀ b : fibre σ.M s, height b.1 ≤ 3 / 2 := fun b => by
    obtain ⟨x, hx, hb⟩ := hM.subset (mem_image_of_mem Prod.snd b.2)
    have h2 : x.2.1 0 = height b.1 := congrFun (congrArg Prod.fst hb) 0
    have h3 : x.2.1 0 = 3 / 2 - x.1 0 ^ 2 := hx.1
    nlinarith [sq_nonneg (x.1 0)]
  obtain ⟨⟨v, _, _⟩, hx, hx'⟩ := hM.superset (mem_image_of_mem Prod.snd
    (⟨by norm_num, by norm_num⟩ :
      ((fun _ => 0, fun _ => 3 / 2, s) : Total 1 1 0) ∈ {x : Total 1 1 0 | (x.1, x.2.1) ∈ capSet}))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
  refine le_of_isTypical hF (t₀ := 1) (t₁ := 5 / 2) ?_ ?_
    (b := ⟨euclid r (0 + 1) (v, fun _ => 3 / 2), hx⟩) ⟨?_, ?_⟩ (fun b hb => ?_) ?_
  · rw [hI]
    exact zero_lt_one
  · rw [hI]
    exact (by norm_num : (5 / 2 : ℝ) < 7)
  · exact (by norm_num : (1 : ℝ) < 3 / 2)
  · exact (by norm_num : (3 / 2 : ℝ) < 5 / 2)
  · linarith [h1 b]
  · rw [lowerEnd, hI]
    rfl

end Published5.BordFramedFunction
