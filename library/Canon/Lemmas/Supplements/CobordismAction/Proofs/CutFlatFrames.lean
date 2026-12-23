import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutFlat

/-!
# The frames of flat bordisms with their strands and beads cut out

Before the strands and beads of a bordism are cut out, its framing is moved until it follows the
picture.  When the picture of a flat bordism changes the last coordinate alone, the new frames
are the old ones with the last vector multiplied by a positive function.

## Main results

* `Supplements.FlatTuple.exists_mem_cutGraph_iff`: the points and vectors of the strata.
-/

open Bundle CobordismSingularities HigherBord HigherFusion
open CobordismSingularities.Collar (push)
open scoped Matrix

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ} {m l r : ℕ} {k : Fin 3 → ℕ}

/-- The matrices that follow a straight path which changes the last coordinate alone. -/
theorem upright_matrixLine (c t : unitInterval) {a : Fin 3 → ℝ} (h₀ : a 0 = 1) (h₁ : a 1 = 1) :
    upright c (matrixLine (Matrix.diagonal a)) t =
      Matrix.diagonal ![1, 1, (1 - (t : ℝ)) * (a 2 + c) + t] := by
  have h : ∀ s : unitInterval, matrixLine (Matrix.diagonal a) s =
      Matrix.diagonal ![1, 1, (1 - (s : ℝ)) * a 2 + s] := fun s => by
    change (1 - (s : ℝ)) • Matrix.diagonal a + (s : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁]
  have hv : strandVector (matrixLine (Matrix.diagonal a) 0) = ![0, 0, 1] := by
    rw [h]
    ext i
    fin_cases i <;> simp [strandVector, crossProduct]
  change raise ((c : ℝ) * (1 - (t : ℝ))) (strandVector (matrixLine (Matrix.diagonal a) 0))
    (matrixLine (Matrix.diagonal a) t) = _
  rw [hv, h, raise]
  have hdet : ((Matrix.diagonal ![1, 1, (1 - (t : ℝ)) * a 2 + t]).updateRow 2 ![0, 0, 1]).det =
      1 := by
    simp [Matrix.det_fin_three, Matrix.updateRow_apply]
  have hrow : Matrix.diagonal ![1, 1, (1 - (t : ℝ)) * a 2 + t] 2 =
      ![0, 0, (1 - (t : ℝ)) * a 2 + t] := by
    ext j
    fin_cases j <;> simp
  rw [hdet, hrow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply]
  ring

/-- The images of a point do not depend on the paths of a picture. -/
theorem isImageOutside_image_withPath {P : Set (PicturePoint l)}
    {N : PicturePoint l → C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)} {C : Set (Fin 3 → ℝ)}
    {x : TotalInf 3 l} {p : Fin 3 → ℝ} :
    IsImageOutside (withPath N '' P) C x p ↔ IsImageOutside P C x p := by
  refine or_congr ⟨?_, fun ⟨B, hB⟩ => ⟨_, _, hB, rfl⟩⟩ (and_congr_left fun _ => ⟨fun h u hu =>
    h _ ⟨_, hu, rfl⟩, ?_⟩)
  · rintro ⟨_, z, hz, h⟩
    obtain rfl : z.1 = x := congrArg Prod.fst h
    obtain rfl : z.2.1 = p := congrArg (fun y : PicturePoint l => y.2.1) h
    exact ⟨z.2.2, hz⟩
  · rintro h _ ⟨z, hz, hzx⟩
    obtain rfl : z.1 = x := congrArg Prod.fst hzx
    exact h z.2 hz

/-- **The strata that are cut out of a flat bordism with a straight picture** which changes the last
coordinate alone.  The framing that follows the picture multiplies the last coordinate of a vector
by a positive function, which is one next to the beads. -/
theorem FlatTuple.exists_mem_cutGraph_iff (T : FlatTuple (Cell.standard len) m k l r)
    (hT : ∀ q ∈ T.tube, coordinateSlope T.coord (q.1, q.2.1) 0 = 1 ∧
      coordinateSlope T.coord (q.1, q.2.1) 1 = 1) :
    ∃ μ : SpacePoint l → ℝ, (∀ β, ∀ q ∈ timeDomain T.I T.time (T.part β), 0 < μ q) ∧
      (∀ q, coordinateSlope T.coord (q.1, q.2.1) 2 = 1 →
        gapOffset (coordinateMap T.coord (q.1, q.2.1) 2) ^ 2 ≤ 9 / 16 → μ q = 1) ∧
      ∀ (j : Fin 4) (β : Fin m) (z : (gapDatum len).toShape.Graph j l),
        z ∈ (cutModel len).cutGraph T.toTuple j β ↔
          ∃ q ∈ timeDomain T.I T.time (T.part β), ∃ v : Fin 3 → ℝ, ∃ y ∈ cutGraphs len l j,
            (q ∈ T.tube ∧ coordinateMap T.coord (q.1, q.2.1) = y.1.1.2.1 ∨
              q ∉ T.tube ∧ y.1.1.2.1 ∉ cutCore) ∧
            y.1.2.2 = ![v 0, v 1, μ q * v 2] ∧
            z.1 = ((push (cutModel len).place (extendZero r (T.place (q.1, q.2.1))) + y.1.1.1,
                flatTime T.time q),
              (push (cutModel len).place
                  (extendZero r (fderiv ℝ T.place (q.1, q.2.1) (v, 0))) + y.1.2.1,
                fderiv ℝ T.time (q.1, q.2.1) (v, 0))) ∧
            z.2 = y.2 := by
  classical
  let F := (cutModel len).motion
  let μ : SpacePoint l → ℝ := fun q => if q ∈ T.tube then
    (1 - (F.time (coordinateTarget T.op T.coord q) : ℝ)) *
      (coordinateSlope T.coord (q.1, q.2.1) 2 + F.factor (coordinateTarget T.op T.coord q)) +
        F.time (coordinateTarget T.op T.coord q) else 1
  have hz : ∀ β, ∀ q ∈ timeDomain T.I T.time (T.part β), q ∈ T.tube →
      straightPoint T.time T.place T.coord q ∈ T.toTuple.1.2.2 β := fun β q hq hU =>
    ⟨q, ⟨hq, hU⟩, rfl⟩
  have hframe : ∀ q ∈ T.tube, F.frame T.op (ContinuousMap.const _ 1)
      (straightPoint T.time T.place T.coord q) = Matrix.diagonal ![1, 1, μ q] := fun q hU => by
    rw [FrameMotion.frame, FrameMotion.timeAt_one]
    refine (upright_matrixLine _ _ (hT q hU).1 (hT q hU).2).trans ?_
    simp only [μ, if_pos hU]
    rfl
  refine ⟨μ, fun β q hq => ?_, fun q h₁ h₂ => ?_, fun j β z => ?_⟩
  · by_cases hU : q ∈ T.tube
    · have h : 0 < (F.frame T.op (ContinuousMap.const _ 1)
          (straightPoint T.time T.place T.coord q)).det :=
        (F.isTubePath (T.toTuple.2 β) (hz β q hq hU)).det_upright_pos _
      rw [hframe q hU, Matrix.det_diagonal, Fin.prod_univ_three] at h
      simpa using h
    · simp only [μ, if_neg hU]
      exact one_pos
  · by_cases hU : q ∈ T.tube
    · have h : F.factor (coordinateTarget T.op T.coord q) = 0 :=
        (exists_cutFrameMotion len).choose_spec.2.1 _ h₂
      simp only [μ, if_pos hU, h₁, h]
      simp
    · simp only [μ, if_neg hU]
  have hvalue : ∀ β, ∀ q ∈ timeDomain T.I T.time (T.part β), ∀ v : Fin 3 → ℝ,
      frameValue (turnFrame (frameOver (F.frame T.op (ContinuousMap.const _ 1))
        (T.toTuple.1.2.2 β)) (flatPoint T.time T.place q v)) = ![v 0, v 1, μ q * v 2] :=
    fun β q hq v => by
      change frameOver _ _ (flatPlace T.time T.place q) *ᵥ v = _
      by_cases hU : q ∈ T.tube
      · rw [show flatPlace T.time T.place q = (straightPoint T.time T.place T.coord q).1 from rfl,
          frameOver_eq (T.toTuple.2 β) (hz β q hq hU), hframe q hU]
        ext i
        fin_cases i <;> simp [Matrix.mulVec_diagonal]
      · rw [frameOver_eq_one fun z hz' hzx => ?_]
        · simp only [μ, if_neg hU]
          ext i
          fin_cases i <;> simp
        · obtain ⟨q', hq', rfl⟩ := hz'
          exact hU (injOn_flatPlace (T.isPositionMap_part β) hq'.1 hq hzx ▸ hq'.2)
  have hout : ∀ β, ∀ q ∈ timeDomain T.I T.time (T.part β), ∀ p : Fin 3 → ℝ,
      IsImageOutside (((cutModel len).follow T.toTuple).1.2.2 β) cutCore
        (flatPlace T.time T.place q) p ↔
      q ∈ T.tube ∧ coordinateMap T.coord (q.1, q.2.1) = p ∨ q ∉ T.tube ∧ p ∉ cutCore :=
    fun β q hq p => by
      rw [← T.isImageOutside_iff hq]
      exact isImageOutside_image_withPath
  constructor
  · rintro ⟨zM, ⟨w, hw, rfl⟩, zU, hU, h₁, h₂, h₃, h₄, h₅, h₆⟩
    change w ∈ (T.bordism β).graphInf at hw
    rw [bordism, StrSimplex.graphInf_flat] at hw
    obtain ⟨q, hq, v, rfl⟩ := hw
    exact ⟨q, hq, v, zU, mem_cutGraphs_of_mem hU zU.1.1.2.2, (hout β q hq _).1 h₁,
      h₃.trans (hvalue β q hq v), Prod.ext h₄ h₅, h₆⟩
  · rintro ⟨q, hq, v, y, hy, h₁, h₂, h₃, h₄⟩
    refine ⟨_, ⟨flatPoint T.time T.place q v, ?_, rfl⟩,
      (((y.1.1.1, (y.1.1.2.1, q.2)), y.1.2), y.2), mem_cutGraphs_of_mem hy _, ?_, rfl,
      h₂.trans (hvalue β q hq v).symm, congrArg Prod.fst h₃, congrArg Prod.snd h₃, h₄⟩
    · change _ ∈ (T.bordism β).graphInf
      rw [bordism, StrSimplex.graphInf_flat]
      exact ⟨q, hq, _, rfl⟩
    · exact (hout β q hq _).2 h₁

end Supplements
