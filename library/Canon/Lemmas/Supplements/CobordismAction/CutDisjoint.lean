import Canon.Lemmas.Supplements.CobordismAction.CutModel

/-!
# The strands and beads of the cut region are disjoint

A bead of the cut region is the point over the centre of its gap.  A strand lies over the line
through the centres of gaps, and the position and the image under the collapse determine the point
of this line.

## Main results

* `Supplements.disjoint_cutBead`, `Supplements.disjoint_cutStrand`: different beads and
  different strands are disjoint.
-/

open Function Set CobordismSingularities

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ}

/-- The multiples of four are the centres of the gaps. -/
theorem gapOffset_four_mul (n : ℕ) : gapOffset (4 * (n : ℝ)) = 0 := by
  rw [gapOffset, mul_div_cancel_left₀ _ four_ne_zero, round_natCast, Int.cast_natCast, sub_self]

/-- The centres of different gaps are different. -/
theorem eq_of_four_mul_eq {n m : ℕ} (h : 4 * (n : ℝ) = 4 * (m : ℝ)) : n = m :=
  Nat.cast_injective (mul_left_cancel₀ four_ne_zero h)

/-- Different beads are different points. -/
theorem disjoint_cutBead :
    Pairwise (onFun Disjoint fun e : GapBead len => constantRelation l (cutBead e)) := by
  intro e e' hne
  refine Set.disjoint_left.2 fun p hp hp' => hne ?_
  have h : beadPoint e = beadPoint e' :=
    (congrArg Prod.snd (mem_singleton_iff.1 hp)).symm.trans
      (congrArg Prod.snd (mem_singleton_iff.1 hp'))
  exact Prod.ext (Prod.ext (Fin.ext (eq_of_four_mul_eq (congrFun h 0)))
    (Fin.ext (eq_of_four_mul_eq (congrFun h 1)))) (Fin.ext (eq_of_four_mul_eq (congrFun h 2)))

/-- The position of a point on the line through the centres of gaps is given by its first and its
last coordinate. -/
theorem cutPosition_of_gapOffset {q : Fin 3 → ℝ} (h₀ : gapOffset (q 0) = 0)
    (h₁ : gapOffset (q 1) = 0) :
    cutPosition q = ![cutPosition q 0, -2, 1, 0, 0, 0, cutPosition q 6] := by
  have h := (cutPosition_add_across h₀ h₁ (a := -2) (by norm_num) (p := ![0, 0]) (by
    rw [lowerRise, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num)).1
  have e : (Real.exp (-2) / 100) • ![(![0, 0] : Fin 2 → ℝ) 0, (![0, 0] : Fin 2 → ℝ) 1, 0] = 0 := by
    ext i
    fin_cases i <;> simp
  rwa [e, add_zero] at h

/-- Different strands are disjoint. -/
theorem disjoint_cutStrand :
    Pairwise (onFun Disjoint fun v : GapStrand len => constantRelation l (cutStrand v)) := by
  intro v w hne
  refine Set.disjoint_left.2 fun p hp hp' => hne ?_
  obtain ⟨t, ht, h⟩ := hp
  obtain ⟨t', ht', h'⟩ := hp'
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (h.trans h'.symm)
  have hc : cutPosition (strandPoint v t) = cutPosition (strandPoint w t') := by
    rw [cutPosition_of_gapOffset (gapOffset_four_mul _) (gapOffset_four_mul _),
      cutPosition_of_gapOffset (q := strandPoint w t') (gapOffset_four_mul _)
        (gapOffset_four_mul _), show cutPosition (strandPoint v t) 0 = _ from congrFun h₁ 0,
      show cutPosition (strandPoint v t) 6 = _ from congrFun h₁ 6]
    rfl
  have hq : strandPoint v t = strandPoint w t' := by
    rw [← cutReturn_cutPosition zero_le_one le_rfl (strandPoint v t),
      ← cutReturn_cutPosition zero_le_one le_rfl (strandPoint w t'), hc]
    exact congrArg (fun x => cutReturn (_, x)) h₂
  refine Prod.ext (Prod.ext (Fin.ext (eq_of_four_mul_eq (congrFun hq 0)))
    (Fin.ext (eq_of_four_mul_eq (congrFun hq 1)))) (Fin.ext ?_)
  have h₃ : 4 * ((v.2 : ℕ) : ℝ) - 2 + t = 4 * ((w.2 : ℕ) : ℝ) - 2 + t' := congrFun hq 2
  have h₄ : ((v.2 : ℕ) : ℝ) < (w.2 : ℕ) + 1 := by linarith [ht.1, ht'.2]
  have h₅ : ((w.2 : ℕ) : ℝ) < (v.2 : ℕ) + 1 := by linarith [ht.2, ht'.1]
  have h₄ : (v.2 : ℕ) < (w.2 : ℕ) + 1 := by exact_mod_cast h₄
  have h₅ : (w.2 : ℕ) < (v.2 : ℕ) + 1 := by exact_mod_cast h₅
  omega

end Supplements
