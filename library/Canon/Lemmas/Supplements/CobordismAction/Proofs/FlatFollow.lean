import Canon.Lemmas.Supplements.CobordismAction.FlatCones
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutRegionModel

/-!
# Framings of flat bordisms that follow their pictures

Before the strands and beads are cut out of a bordism its framing is moved until it follows the
picture.  For the flat disc with a strand the framing follows the picture already.

## Main results

* `Supplements.FlatTuple.follow_toTuple`: when the framing of a flat bordism does not move.
* `Supplements.follow_flatDisc`: the framing of the flat disc with a strand does not move.
-/

open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {len k : Fin 3 → ℕ} {m l r : ℕ}

/-- A straight path of diagonal matrices from one that lacks the direction of the strand is made
constant by adding this direction. -/
theorem upright_matrixLine_diagonal {a : Fin 3 → ℝ} {c : unitInterval} (h₀ : a 0 = 1) (h₁ : a 1 = 1)
    (h₂ : a 2 + c = 1) : upright c (matrixLine (Matrix.diagonal a)) = 1 := by
  have hv : strandVector (matrixLine (Matrix.diagonal a) 0) = ![0, 0, 1] := by
    rw [matrixLine_zero]
    funext i
    fin_cases i <;> simp [strandVector, crossProduct, h₀, h₁]
  refine ContinuousMap.ext fun t => ?_
  have ht (i : Fin 3) : matrixLine (Matrix.diagonal a) t i =
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, (1 - (t : ℝ)) * a 2 + t]] i := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [matrixLine, h₀, h₁]
  change raise (c * (1 - t)) (strandVector (matrixLine (Matrix.diagonal a) 0))
    (matrixLine (Matrix.diagonal a) t) = 1
  rw [hv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [raise, Matrix.det_fin_three, Matrix.updateRow_apply, ht]
  linear_combination (1 - (t : ℝ)) * h₂

/-- A path that is upright does not change when the framing follows it. -/
theorem reframe_eq_self {c t₀ : unitInterval} {h : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (e : upright c h = 1) : reframe c t₀ h = h := by
  have : (upright c h).comp ⟨fun t => max t t₀, by fun_prop⟩ = 1 := by
    rw [e]
    rfl
  rw [reframe, this, Ring.inverse_one, mul_one]

/-- The framing of a flat bordism does not move when its picture to a standard cell is a translation
in the first two directions, and in the last one a translation or constant. -/
theorem FlatTuple.follow_toTuple (T : FlatTuple (Cell.standard len) m k l r)
    (h : ∀ q ∈ timeDomain T.I T.time (⋃ β, T.part β), q ∈ T.tube →
      coordinateSlope T.coord (q.1, q.2.1) 0 = 1 ∧ coordinateSlope T.coord (q.1, q.2.1) 1 = 1 ∧
        coordinateSlope T.coord (q.1, q.2.1) 2 +
          (cutModel len).motion.factor (coordinateTarget T.op T.coord q) = 1) :
    (cutModel len).follow T.toTuple = T.toTuple := by
  refine PictureTuple.turned_eq_self _ (fun β => (cutModel len).motion.isFrameChange _
    (T.toTuple.2 β)) (fun β z hz => ?_) fun β z hz => ?_
  · obtain ⟨q, ⟨hq, hU⟩, rfl⟩ := hz
    obtain ⟨h₀, h₁, h₂⟩ := h q ⟨Set.mem_iUnion_of_mem β hq.1, hq.2⟩ hU
    exact DFunLike.congr_fun (upright_matrixLine_diagonal h₀ h₁ h₂) _
  · obtain ⟨q, ⟨hq, hU⟩, rfl⟩ := hz
    obtain ⟨h₀, h₁, h₂⟩ := h q ⟨Set.mem_iUnion_of_mem β hq.1, hq.2⟩ hU
    exact reframe_eq_self (upright_matrixLine_diagonal h₀ h₁ h₂)

/-- **The framing of the flat disc with a strand follows its picture.** -/
theorem follow_flatDisc (v : GapStrand len) :
    (cutModel len).follow (flatDisc v).toTuple = (flatDisc v).toTuple := by
  refine (flatDisc v).follow_toTuple fun q hq hU => ?_
  have h := coordinateSlope_gapCoord (a := v.1.1) (b := v.1.2) (χ := fun _ => 4 * (v.2 : ℝ) - 2)
    contDiff_const (q.1, q.2.1)
  refine ⟨congrFun h 0, congrFun h 1, ?_⟩
  have hs : (Cell.standard len).InSlab 2 (coordinateTarget (flatDisc v).op (flatDisc v).coord q) :=
    ⟨v.2, by
      change 4 * ((v.2 : ℕ) : ℝ) - 3 ≤ 4 * (v.2 : ℝ) - 2
      linarith, by
      change 4 * (v.2 : ℝ) - 2 ≤ 4 * ((v.2 : ℕ) : ℝ) - 1
      linarith⟩
  have hf := (exists_cutFrameMotion len).choose_spec.2.2 _ hs
  exact (congrArg₂ (fun (a : ℝ) (c : unitInterval) => a + c)
    ((congrFun h 2).trans (deriv_const _ _)) hf).trans (zero_add 1)

end Supplements
