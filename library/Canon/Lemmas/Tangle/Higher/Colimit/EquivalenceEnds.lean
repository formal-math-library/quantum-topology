import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceSimplex

/-!
# The ends of the move of a family of tangles

At the beginning the moved family is the family.  At the end it has the standard intervals, its
points are the centres and the shifted squashed coordinates, and its frames are the detours of
the moved frames.

## Main results

* `HigherTangle.Bridge.movedTang_zero`, `HigherTangle.Bridge.movedIntervals_one`,
  `HigherTangle.Bridge.movedHead_one`, `HigherTangle.Bridge.simplexFrame_one`.
-/

open ProjectionPath

namespace HigherTangle.Bridge

open HigherBord

variable {M k l q : ℕ} {K : Fin (M + k) → ℕ}

/-- At the beginning the points have not moved. -/
theorem movedPoint_zero (σ : TangSimplex 0 M k K l) (x : Total 0 (M + k) l) :
    movedPoint q σ (fun _ => 0) x = x := by
  have e : movedHead q σ (fun _ => 0) (headTotal x) = (headTotal x).1 := funext fun i => by
    rw [movedHead, (moveTime_frameTime_of_zero _ fun _ => rfl).1, mixFin, mix_zero, extendZero_val]
  rw [movedPoint, e]
  exact joinTotal_headTotal x

/-- **At the beginning the moved family is the family.** -/
theorem movedTang_zero {σ : TangSimplex 0 M k K l} (h : IsThin σ q) (hkq : k ≤ q) (hqM : q ≤ M)
    (hK : ∀ i : Fin M, q ≤ (i : ℕ) → K (Fin.castAdd k i) = 1) :
    movedTang h (fun _ => 0) hkq hqM hK = σ := by
  have hI : (movedTang h (fun _ => 0) hkq hqM hK).I = σ.I := by
    funext i
    rw [movedTang_I]
    induction i using Fin.addCases with
    | left i => rw [movedIntervals_castAdd, IntSimplex.conv_eq_left fun _ => mul_zero 2]
    | right j => rw [movedIntervals_natAdd]
  have hM : (movedTang h (fun _ => 0) hkq hqM hK).M = σ.M := by
    rw [movedTang_M]
    ext y
    simp [movedPoint_zero]
  refine ext_complPath (PBordSimplex.ext hI hM) fun y hy τ => ?_
  rw [complPath_movedTang h (fun _ => 0) hkq hqM hK ⟨y.1, hy⟩ y (movedPoint_zero σ y.1).symm,
    simplexFrame, (moveTime_frameTime_of_zero _ fun _ => rfl).1,
    (moveTime_frameTime_of_zero _ fun _ => rfl).2, movedFrame_zero]
  exact σ.proj_planeFrame _ τ

/-- At the end the moved intervals are standard in the first directions. -/
theorem movedIntervals_one (σ : TangSimplex 0 M k K l) (i : Fin M) :
    movedIntervals σ (fun _ => 1) (Fin.castAdd k i) = standardIntervals _ l := by
  rw [movedIntervals_castAdd]
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    <;>
  · have h1 : Real.smoothTransition (ExtSimplex.affine (fun _ => (2 : ℝ)) s) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      simp only [ExtSimplex.affine, ← Finset.sum_mul, ExtSimplex.sum_eq_one]
      norm_num
    simp [IntSimplex.conv, h1]

/-- At the end the first coordinates of the points are the centres before `q` and the shifted
squashed coordinates from `q` on. -/
theorem movedHead_one (σ : TangSimplex 0 M k K l) (x : Total 0 (M + k) l) (i : Fin M) :
    movedHead q σ (fun _ => 1) (headTotal x) i =
      if (i : ℕ) < q then centre σ x i
      else squash (squash (extendZero M (headTotal x).1 ((i : ℕ) - q))) := by
  rw [movedHead, joinTotal_headTotal, (moveTime_frameTime_of_one _ fun _ => rfl).1, mixFin,
    mix_one]
  rfl

/-- At the end the frames are the detours of the moved frames. -/
theorem simplexFrame_one (σ : TangSimplex 0 M k K l) (hkq : k ≤ q) (hqM : q ≤ M) (x : σ.M)
    (τ : unitInterval) :
    simplexFrame hkq hqM σ (fun _ => 1) x τ =
      detour (auxIncl hkq hqM) ((shiftLin M k q 1 (moveFactor x.1)).comp (σ.planeFrame x 0))
        (tailIncl M k).toContinuousLinearMap τ := by
  rw [simplexFrame, (moveTime_frameTime_of_one _ fun _ => rfl).1,
    (moveTime_frameTime_of_one _ fun _ => rfl).2, movedFrame_one]

end HigherTangle.Bridge
