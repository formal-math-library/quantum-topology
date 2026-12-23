import Canon.Lemmas.Supplements.CobordismAction.FrameChanges
import Canon.Lemmas.Supplements.CobordismAction.FrameHomotopy
import Canon.Lemmas.Supplements.CobordismAction.PictureMotion

/-!
# Moving the framing of a bordism along a picture

A picture on a framed bordism joins its derivative, written in the framing, to the identity.  Along
these paths the framing can be moved, the picture following it, until on a given closed part of the
cell that avoids the intervals of the first two directions the first two coordinates of the picture
are those of the framing.  On a closed part that also avoids the intervals of the last direction the
framing becomes the derivative of the picture.  The motion depends continuously on a time and is
natural in the family, the intervals and the number of bordisms, so that bordisms with pictures may
be replaced by ones whose pictures are adapted to the framing.

## Main definitions

* `Supplements.FrameMotion`: the data of such a motion, which exist for given closed parts by
  `Supplements.FrameMotion.exists_frameMotion`.
* `Supplements.PictureTuple.reframe`: the bordisms with pictures at a time of the motion.
-/

open scoped Matrix Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l l' m m' : ℕ} {k k' : Fin 3 → ℕ}

/-- How far the framing of a bordism follows a picture to the cell `J`: the factor with which the
direction of the strands enters the new frames, and the time down to which the paths of the picture
are followed. -/
structure FrameMotion (J : Cell) where
  factor : C(SpacePoint J.dim, unitInterval)
  time : C(SpacePoint J.dim, unitInterval)
  factor_ne_zero : ∀ y, J.InSlab 2 y → factor y ≠ 0
  exists_isOpen : ∃ O, IsOpen O ∧ (∀ y ∈ boxFamily J.I, J.InSlab 0 y ∨ J.InSlab 1 y → y ∈ O) ∧
    ∀ y ∈ O, time y = 1

namespace FrameMotion

variable {J : Cell} (F : FrameMotion J) (θ : Fin (l + 1) →o Fin (J.dim + 1))
  (τ : C(ExtSimplex l, unitInterval))

/-- The time down to which the path over a point of a picture is followed, when the motion has come
to the time `τ`. -/
def timeAt (z : PicturePoint l) : unitInterval :=
  max (F.time (z.target θ)) (unitInterval.symm (τ z.1.2.2))

/-- The matrix that follows the framing at a point of a picture. -/
def frame (z : PicturePoint l) : Matrix (Fin 3) (Fin 3) ℝ :=
  upright (F.factor (z.target θ)) z.2.2 (F.timeAt θ τ z)

/-- The path of a picture in the new framing. -/
def path (z : PicturePoint l) : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  reframe (F.factor (z.target θ)) (F.timeAt θ τ z) z.2.2

/-- The time depends continuously on the point of the picture. -/
theorem continuous_timeAt : Continuous (F.timeAt θ τ) :=
  (F.time.continuous.comp (continuous_target θ)).max (unitInterval.continuous_symm.comp
    (τ.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))

/-- At the time zero no path is followed. -/
theorem timeAt_zero (z : PicturePoint l) : F.timeAt θ (ContinuousMap.const _ 0) z = 1 := by
  simp [timeAt, max_eq_right unitInterval.le_one']

/-- At the time one the paths are followed down to the time given by the motion. -/
theorem timeAt_one (z : PicturePoint l) :
    F.timeAt θ (ContinuousMap.const _ 1) z = F.time (z.target θ) := by
  simp [timeAt]

variable {θ} {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)}
  {P : Set (PicturePoint l)}

/-- The paths of a picture satisfy the conditions on the paths over the points of a tube. -/
theorem isTubePath (hP : IsPicture J θ I G P) {z : PicturePoint l} (hz : z ∈ P) :
    IsTubePath (F.factor (z.target θ)) z.2.2 := by
  have h : ∀ t, 0 < t → 0 < (z.2.2 t).det := hP.det_pos z hz
  exact ⟨strandVector_ne_zero (hP.submersion z hz), h, fun hc =>
    (det_nonneg_of_pos h 0).lt_of_ne fun h₀ => F.factor_ne_zero _ (hP.singular z hz h₀.symm).1 hc⟩

/-- **The framing can be moved along the picture.** -/
theorem isFrameChange (hP : IsPicture J θ I G P) :
    IsFrameChange J θ P (F.frame θ τ) (F.path θ τ) where
  continuousAt_frame z _ := (ContinuousEval.continuous_eval.comp ((continuous_upright.comp
    ((F.factor.continuous.comp (continuous_target θ)).prodMk
      (continuous_snd.comp continuous_snd))).prodMk (F.continuous_timeAt θ τ))).continuousAt
  continuousAt_path z hz := ContinuousAt.comp
    (g := fun p : (unitInterval × unitInterval) × _ => reframe p.1.1 p.1.2 p.2)
    (f := fun z : PicturePoint l => ((F.factor (z.target θ), F.timeAt θ τ z), z.2.2))
    ((F.isTubePath hP hz).continuousAt_reframe _)
    (((F.factor.continuous.comp (continuous_target θ)).prodMk (F.continuous_timeAt θ τ)).prodMk
      (continuous_snd.comp continuous_snd)).continuousAt
  isUnit_det z hz := (F.isTubePath hP hz).isUnit_det_upright _
  path_zero z hz := (F.isTubePath hP hz).reframe_zero_mul _
  det_pos z hz t ht := (F.isTubePath hP hz).det_reframe_pos _ (hP.det_pos z hz t ht)
  path_one z hz := (F.isTubePath hP hz).reframe_apply_one _
  exists_isOpen := by
    obtain ⟨O, hO, hslab, htime⟩ := F.exists_isOpen
    refine ⟨O, hO, hslab, fun z hz hzO => ?_⟩
    rw [frame, timeAt, htime _ hzO, max_eq_left unitInterval.le_one', upright_one]
    exact hP.path_one z hz

/-- The directions of the strands and the slabs can be kept apart from given closed sets. -/
theorem exists_frameMotion {C C' : Set (SpacePoint J.dim)} (hC : IsClosed C) (hC' : IsClosed C')
    (h : ∀ y ∈ C, ¬ J.InSlab 0 y ∧ ¬ J.InSlab 1 y) (h' : ∀ y ∈ C', ¬ J.InSlab 2 y) :
    ∃ F : FrameMotion J, (∀ y ∈ C, F.time y = 0) ∧ ∀ y ∈ C', F.factor y = 0 := by
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_continuous_zero_one_of_isClosed hC
    ((J.isClosed_setOf_inSlab 0).union (J.isClosed_setOf_inSlab 1))
    (Set.disjoint_left.2 fun y hy hy' => hy'.elim (h y hy).1 (h y hy).2)
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_continuous_zero_one_of_isClosed hC' (J.isClosed_setOf_inSlab 2)
    (Set.disjoint_left.2 fun y hy hy' => h' y hy hy')
  refine ⟨⟨⟨fun y => ⟨g y, hg y⟩, by fun_prop⟩,
    ⟨fun y => Set.projIcc 0 1 zero_le_one (2 * f y), by fun_prop⟩, fun y hy h₀ => ?_,
    {y | 1 / 2 < f y}, isOpen_lt continuous_const f.continuous, fun y _ hy => ?_, fun y hy => ?_⟩,
    fun y hy => ?_, fun y hy => ?_⟩
  · exact one_ne_zero ((hg₁ hy).symm.trans (congrArg Subtype.val h₀))
  · exact (by norm_num : (1 / 2 : ℝ) < 1).trans_eq (hf₁ hy).symm
  · have : 1 / 2 < f y := hy
    exact Set.projIcc_of_right_le zero_le_one (by linarith)
  · exact Set.projIcc_of_le_left zero_le_one (by simp [hf₀ hy])
  · exact Subtype.ext (hg₀ hy)

end FrameMotion

namespace PictureTuple

variable {J : Cell}

/-- The bordisms with pictures whose framing is moved by the motion `F` up to the time `τ`. -/
def reframe (F : FrameMotion J) (τ : C(ExtSimplex l, unitInterval)) (p : PictureTuple J m k l) :
    PictureTuple J m k l :=
  p.turned (F.frame p.1.1 τ) (F.path p.1.1 τ) fun β => F.isFrameChange τ (p.2 β)

variable (F : FrameMotion J) (τ : C(ExtSimplex l, unitInterval))

/-- At the time zero nothing has changed. -/
theorem reframe_zero (p : PictureTuple J m k l) : p.reframe F (ContinuousMap.const _ 0) = p := by
  refine turned_eq_self p _ (fun β z hz => ?_) fun β z hz => ?_
  · rw [FrameMotion.frame, FrameMotion.timeAt_zero, upright_one]
    exact (p.2 β).path_one z hz
  · rw [FrameMotion.path, FrameMotion.timeAt_zero]
    exact (F.isTubePath (p.2 β) hz).reframe_one ((p.2 β).path_one z hz)

/-- **After the motion the pictures are adapted to the framing**: where the paths have been followed
to their beginning, the first two coordinates of the picture are those of the framing. -/
theorem reframe_apply_of_ne {p : PictureTuple J m k l} {β : Fin m} {z : PicturePoint l}
    (hz : z ∈ (p.reframe F (ContinuousMap.const _ 1)).1.2.2 β)
    (h : F.time (z.target p.1.1) = 0) {i : Fin 3} (hi : i ≠ 2) (t : unitInterval) :
    z.2.2 t i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i := by
  obtain ⟨z, hz, rfl⟩ := hz
  have h₀ : F.timeAt p.1.1 (ContinuousMap.const _ 1) z = 0 := (F.timeAt_one _ z).trans h
  change F.path p.1.1 _ z t i = _
  rw [FrameMotion.path, h₀]
  exact (F.isTubePath (p.2 β) hz).reframe_zero_apply_of_ne hi t

/-- Where also the factor vanishes the framing is the derivative of the picture. -/
theorem reframe_eq_one {p : PictureTuple J m k l} {β : Fin m} {z : PicturePoint l}
    (hz : z ∈ (p.reframe F (ContinuousMap.const _ 1)).1.2.2 β)
    (h : F.time (z.target p.1.1) = 0) (h' : F.factor (z.target p.1.1) = 0) : z.2.2 = 1 := by
  obtain ⟨z, hz, rfl⟩ := hz
  have h₀ : F.timeAt p.1.1 (ContinuousMap.const _ 1) z = 0 := (F.timeAt_one _ z).trans h
  have h₁ : F.factor (z.target p.1.1) = 0 := h'
  have := F.isTubePath (p.2 β) hz
  rw [h₁] at this
  change F.path p.1.1 _ z = _
  rw [FrameMotion.path, h₀, h₁]
  exact this.zero_reframe_zero

/-- Moving the framings commutes with the spatial structure maps. -/
theorem reframe_spatial (f : Fin (l' + 1) →o Fin (l + 1)) (p : PictureTuple J m k l) :
    (p.reframe F τ).spatial f =
      (p.spatial f).reframe F (τ.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) := by
  have h : ∀ z : PicturePoint l', F.timeAt (p.spatial f).1.1
      (τ.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) z =
      F.timeAt p.1.1 τ (TotalInf.map f z.1, z.2) := fun z =>
    congrArg (fun y => max (F.time y) _) (target_map f z)
  refine turned_spatial f p _ _ (fun z => ?_) fun z => ?_
  · rw [FrameMotion.frame, h]
    exact congrArg (fun y => upright (F.factor y) _ _) (target_map f z)
  · rw [FrameMotion.path, h]
    exact congrArg (fun y => Supplements.reframe (F.factor y) _ _) (target_map f z)

/-- Moving the framings commutes with the simplicial structure maps. -/
theorem reframe_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (p : PictureTuple J m k l) : (p.reframe F τ).reindex g = (p.reindex g).reframe F τ :=
  turned_reindex g p _ _

/-- Moving the framings commutes with the action of pointed maps. -/
theorem reframe_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : PictureTuple J m k l) :
    (p.reframe F τ).gamma f = (p.gamma f).reframe F τ :=
  turned_gamma f p _ _

end PictureTuple

end Supplements
