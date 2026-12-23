import Canon.Lemmas.Supplements.CobordismAction.Proofs.FilledFrames
import Canon.Lemmas.Supplements.CobordismAction.Proofs.FilledModel
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MotionChains
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MotionEnds
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ScaledPaths
import Canon.Lemmas.Supplements.CobordismAction.RiseMotion
import Canon.Lemmas.Supplements.CobordismAction.StraightPictures

/-!
# Cutting out the strands and beads of a picture and filling them again

A framed bordism with a picture to a standard cell is cut open along the strands and beads of the
picture, and these are filled again.  A chain of motions leads from the given bordism to the result:
the framing follows the picture, the points are placed behind the positions of the cell, they take
the positions round the strands and beads, these collapse, the framing becomes that of the cut
region, the picture shrinks to the neighbourhood of the strands and its paths become straight.

## Main results

* `Supplements.straightStage_one`: the end of the motion.
* `Supplements.isEquivFor_cut_fillStrands`: cutting out the strands and beads and filling them
  again is an equivalence for every target.
-/

open CategoryTheory CobordismLow.Local CobordismProgram.Retract CobordismSingularities
  CobordismSingularities.Collar HigherBord HigherCat HigherFusion
open scoped Matrix

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ} {m l : ℕ} {k : Fin 3 → ℕ}

variable (len) in
/-- The motion in which the framings follow the pictures. -/
def followMotion : PictureMotion (Cell.standard len) := (cutModel len).motion.toPictureMotion

/-- The pictures that the framings follow can move with the strand region. -/
theorem isAdapted_followMotion {D : RegionMotion (Cell.standard len) 7} (hC : D.core = cutCore)
    (hB : D.beads = {q | gapOffset (q 2) ^ 2 ≤ 9 / 16}) (q : PictureTuple (Cell.standard len) m k l)
    (β : Fin m) : D.IsAdapted (((followMotion len).move (OrderHom.const _ 1) q).1.2.2 β) := by
  obtain ⟨ht, hf, -⟩ := (exists_cutFrameMotion len).choose_spec
  rw [followMotion, FrameMotion.toPictureMotion_one]
  exact D.isAdapted_reframe (fun y hy => ht y (hC ▸ hy))
    (fun y hy => hf y (by rw [hB] at hy; exact hy)) q β

variable (len) in
/-- The motion in which the points take their positions round the strands and beads. -/
def riseStage : PictureMotion (Cell.standard len) :=
  (followMotion len).carry (riseMotion len) (cutModel len).place_injective
    (cutModel len).dim_le_place (isAdapted_followMotion rfl rfl)

variable (len) in
/-- The motion in which the strands and beads collapse. -/
def collapseStage : PictureMotion (Cell.standard len) :=
  (followMotion len).carry (collapseMotion len) (cutModel len).place_injective
    (cutModel len).dim_le_place (isAdapted_followMotion rfl rfl)

variable (len) in
/-- The motion to the frames of the cut region. -/
def frameStage : PictureMotion (Cell.standard len) :=
  (regionFrames len).toPictureMotion.after (collapseStage len)

variable (len) in
/-- The motion in which the pictures shrink to the core lines. -/
def scaleStage : PictureMotion (Cell.standard len) :=
  (scalingMotion len (S := 100) (by norm_num)).after (frameStage len)

/-- The paths of the shrunken pictures can be straightened. -/
theorem isStraightenable_scaleStage (q : PictureTuple (Cell.standard len) m k l) (β : Fin m) :
    ∀ z ∈ ((scaleStage len).move (OrderHom.const _ 1) q).1.2.2 β, IsStraightenable z.2.2 :=
  isStraightenable_scalingMotion _ _ (isAdapted_followMotion rfl rfl) q β

variable (len) in
/-- The motion in which the paths of the pictures become straight. -/
def straightStage : PictureMotion (Cell.standard len) :=
  (scaleStage len).straighten isStraightenable_scaleStage

/-- The rise begins with the bordisms in their new places. -/
theorem riseStage_zero (q : PictureTuple (Cell.standard len) m k l) :
    (riseStage len).move (OrderHom.const _ 0) q =
      ((spreadMotion (Cell.standard len) (cutModel len).place_injective
        fun p => show p < 8 * p + 10 by omega).after (followMotion len)).move
          (OrderHom.const _ 1) q :=
  PictureMotion.carry_zero_eq_spread (hD := isAdapted_followMotion rfl rfl) _
    (fun _ => zero_smul _ _) (fun _ => rfl) q

/-- The collapse begins at the end of the rise. -/
theorem collapseStage_zero (q : PictureTuple (Cell.standard len) m k l) :
    (collapseStage len).move (OrderHom.const _ 0) q =
      (riseStage len).move (OrderHom.const _ 1) q :=
  PictureMotion.carry_zero_eq_carry_one (D := riseMotion len) (D' := collapseMotion len)
    (hD := isAdapted_followMotion rfl rfl) (hD' := isAdapted_followMotion rfl rfl) rfl
    (funext fun _ => (one_smul ℝ _).symm)
    (funext fun q => show (collapseMotion len).map 0 q = q by
      simp [collapseMotion, regionCollapse]) q

/-- Unit matrices change no framings. -/
theorem frameOver_one (P : Set (PicturePoint l)) : frameOver (fun _ => 1) P = 1 :=
  funext fun x => by
    rw [frameOver, frameAt]
    split_ifs <;> rfl

/-- The framings at the end of the motion. -/
theorem straightStage_one_graph (q : PictureTuple (Cell.standard len) m k l) (β : Fin m) :
    ((straightStage len).move (OrderHom.const _ 1) q).1.2.1.1.2 β =
      baseChange (cutModel len).place cutCore (filledRegion l)
        (((cutModel len).follow q).1.2.1.1.2 β) (((cutModel len).follow q).1.2.2 β) := by
  have e : (followMotion len).move (OrderHom.const _ 1) q = (cutModel len).follow q :=
    FrameMotion.toPictureMotion_one _ q
  have h₁ : ((straightStage len).move (OrderHom.const _ 1) q).1.2.1.1.2 β =
      ((scaleStage len).move (OrderHom.const _ 1) q).1.2.1.1.2 β := by
    change turnFrame (frameOver (fun _ => 1) _) '' _ = _
    rw [frameOver_one, funext turnFrame_one, Set.image_id']
  have h₂ : ((scaleStage len).move (OrderHom.const _ 1) q).1.2.1.1.2 β =
      ((frameStage len).move (OrderHom.const _ 1) q).1.2.1.1.2 β :=
    congrArg (fun p : FramedTuple m k l => p.1.2 β) (scalingMotion_bordism _ _ _)
  rw [h₁, h₂, ← e]
  refine image_turnFrame_moved (cutModel len).place_injective (cutModel len).dim_le_place
    (fun s => motionTime_one s) (((collapseStage len).move (OrderHom.const _ 1) q).2 β) fun z => ?_
  rw [CellFrames.frameAt, unitTime_one]
  exact regionFrames_one _

/-- The points and values of the pictures at the end of the motion. -/
theorem exists_mem_straightStage_one_iff (q : PictureTuple (Cell.standard len) m k l) (β : Fin m)
    (x : TotalInf 3 l) (y : Fin 3 → ℝ) :
    (∃ A, (x, (y, A)) ∈ ((straightStage len).move (OrderHom.const _ 1) q).1.2.2 β) ↔
      ∃ z ∈ ((cutModel len).follow q).1.2.2 β, ∃ p, regionCollapse 1 p = z.2.1 ∧
        (∀ i : Fin 2, |4 * 100 * gapOffset (p i.castSucc)| < 1) ∧
        x = (push (cutModel len).place z.1.1 + extendZero 7 (cutPosition p), z.1.2) ∧
        y = enlargedPoint 100 p := by
  have e : (followMotion len).move (OrderHom.const _ 1) q = (cutModel len).follow q :=
    FrameMotion.toPictureMotion_one _ q
  have hτ : ∀ s : ExtSimplex l, ambientTime (OrderHom.const (Fin (l + 1)) (1 : Fin 2)) s.1 = 1 :=
    fun s => motionTime_one s
  rw [← e]
  constructor
  · rintro ⟨A, _, h₀, h⟩
    obtain ⟨w, ⟨v, ⟨z, hz, p, h₁, h₂, h₃⟩, rfl⟩, hw, rfl⟩ := (mem_scalingMotion_one _ _).1 h₀
    rw [hτ] at h₁ h₂
    rw [hτ] at h₃
    have h₄ : v.2.1 = p := congrArg Prod.fst h₃
    have h₅ : v.1 = x := congrArg Prod.fst h
    have h₆ : enlargedPoint 100 v.2.1 = y := congrArg (fun z : PicturePoint l => z.2.1) h
    have h₇ : ∀ i : Fin 2, |4 * 100 * gapOffset (v.2.1 i.castSucc)| < 1 := hw
    rw [h₄] at h₆ h₇
    exact ⟨z, hz, p, h₁, h₇, h₅.symm.trans h₂, h₆.symm⟩
  · rintro ⟨z, hz, p, h₁, h₂, rfl, rfl⟩
    have h : ((push (cutModel len).place z.1.1 + extendZero 7 (cutPosition p), z.1.2), p,
        carriedPath ((collapseMotion len).jacobian 1 p) z.2.2) ∈
          ((collapseStage len).move (OrderHom.const _ 1) q).1.2.2 β :=
      ⟨z, hz, p, (congrArg (regionCollapse · p) (hτ _)).trans h₁, rfl, by rw [hτ]⟩
    exact ⟨_, _, (mem_scalingMotion_one _ _).2 ⟨_, ⟨_, h, rfl⟩, h₂, rfl⟩, rfl⟩

/-- The image of a point under the scaling is the one in the filled region. -/
theorem enlargedPoint_eq_filledPlace (q : Fin 3 → ℝ) : enlargedPoint 100 q = filledPlace q := by
  ext i
  fin_cases i <;> norm_num [enlargedPoint, filledPlace, beadHeight, gapVector]

/-- **The end of the motion**: the strands and beads are cut out and filled again. -/
theorem straightStage_one (q : PictureTuple (Cell.standard len) m k l) :
    (straightStage len).move (OrderHom.const _ 1) q =
      fillPictureTuple ((cutModel len).cutTuple q) := by
  have h : ∀ β, (fillPictureTuple ((cutModel len).cutTuple q)).1.2.2 β = _ :=
    fun β => fillPicture_cutTuple q β
  refine PictureTuple.ext_of_isStraight
    (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _))
    (Subtype.ext (Prod.ext rfl (funext fun β =>
      (straightStage_one_graph q β).trans (fillMember_cutTuple q β).symm)))
    (fun β x y => ?_) (fun β z hz => PictureMotion.straighten_one_apply _ _ hz) fun β z hz t => ?_
  · rw [exists_mem_straightStage_one_iff, h, show (4 * 100 : ℝ) = 400 by norm_num]
    constructor
    · rintro ⟨z, hz, p, h₁, h₂, rfl, rfl⟩
      exact ⟨_, z, hz, ((extendZero 7 (cutPosition p), (regionCollapse 1 p, z.1.2.2)), _),
        ⟨p, h₂ 0, h₂ 1, rfl, rfl, rfl⟩, h₁, rfl, rfl,
        Prod.ext (enlargedPoint_eq_filledPlace p) rfl⟩
    · rintro ⟨A, z, hz, w, ⟨p, h₀, h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈⟩
      refine ⟨z, hz, p, h₃.symm.trans h₅, Fin.forall_fin_two.2 ⟨h₀, h₁⟩, h₂ ▸ h₇, ?_⟩
      exact (congrArg Prod.fst (h₈.trans h₄)).trans (enlargedPoint_eq_filledPlace p).symm
  · rw [h] at hz
    obtain ⟨_, -, w, ⟨p, -, -, -, -, h₄⟩, -, -, -, h₈⟩ := hz
    rw [h₈, h₄]
    ext i j
    by_cases hij : i = j <;> simp [scalePath, hij]

/-- **Cutting out the strands and beads and filling them again** is an equivalence for every
target. -/
theorem isEquivFor_cut_fillStrands {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsTarget C) :
    IsEquivFor C (Functor.uncurry.map ((cutModel len).cut ≫ fillStrands len)) := by
  have h : (straightStage len).atVertex 1 = (cutModel len).cut ≫ fillStrands len :=
    PictureMotion.atVertex_eq fun N K L q => straightStage_one q
  rw [← h]
  refine PictureMotion.isEquivFor_of_eq hC (N := scaleStage len)
    (fun q => PictureMotion.straighten_zero _ _ q) ?_
  refine PictureMotion.isEquivFor_of_eq hC (N := frameStage len)
    (fun q => scalingMotion_zero _ _) ?_
  refine PictureMotion.isEquivFor_of_eq hC (N := collapseStage len)
    (fun q => CellFrames.toPictureMotion_zero _ _) ?_
  refine PictureMotion.isEquivFor_of_eq hC (N := riseStage len) collapseStage_zero ?_
  refine PictureMotion.isEquivFor_of_eq hC riseStage_zero ?_
  refine PictureMotion.isEquivFor_of_eq hC (N := followMotion len)
    (fun q => spreadMotion_zero (cutModel len).place_injective
      (fun p => show p < 8 * p + 10 by omega) _) ?_
  exact PictureMotion.isEquivFor_of_zero hC _ fun q => FrameMotion.toPictureMotion_zero _ q

end Supplements
