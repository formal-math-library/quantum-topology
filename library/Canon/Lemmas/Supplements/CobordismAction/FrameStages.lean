import Canon.Lemmas.Supplements.CobordismAction.PictureFrames

/-!
# Motions of the framings of bordisms with pictures

The framing of a bordism with a picture can be moved along the picture, it can be followed by a path
of frames of the cell, and the paths of the picture can be straightened.  Each of these is natural,
so that it joins maps of bordisms with pictures by a homotopy.

## Main definitions

* `Supplements.FrameMotion.toPictureMotion`: the motion of the framing along the picture.
* `Supplements.CellFrames`: the paths of frames of a cell, and the motion that they give.
* `Supplements.PictureTuple.straighten`: the straightening of the paths of pictures.
-/

open scoped Matrix Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l l' m m' : ℕ} {k k' : Fin 3 → ℕ} {J : Cell}

/-- The time of a simplex of the interval as a function to the unit interval. -/
def unitTime (θ : Fin (l + 1) →o Fin 2) : C(ExtSimplex l, unitInterval) :=
  ⟨fun s => ⟨motionTime θ s, motionTime_mem_Icc θ s⟩, (continuous_motionTime θ).subtype_mk _⟩

/-- The time of a restricted simplex of the interval. -/
theorem unitTime_comp (θ : Fin (l + 1) →o Fin 2) (f : Fin (l' + 1) →o Fin (l + 1)) :
    unitTime (θ.comp f) = (unitTime θ).comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ :=
  ContinuousMap.ext fun s => Subtype.ext (motionTime_comp θ f s)

/-- The time of the first vertex is zero. -/
theorem unitTime_zero : unitTime (OrderHom.const (Fin (l + 1)) (0 : Fin 2)) = .const _ 0 :=
  ContinuousMap.ext fun s => Subtype.ext (motionTime_zero s)

/-- The time of the second vertex is one. -/
theorem unitTime_one : unitTime (OrderHom.const (Fin (l + 1)) (1 : Fin 2)) = .const _ 1 :=
  ContinuousMap.ext fun s => Subtype.ext (motionTime_one s)

/-- The motion of the framing along the picture. -/
def FrameMotion.toPictureMotion (F : FrameMotion J) : PictureMotion J where
  move θ p := p.reframe F (unitTime θ)
  spatial f θ p := by
    rw [unitTime_comp]
    exact PictureTuple.reframe_spatial F (unitTime θ) f p
  reindex g θ p := PictureTuple.reframe_reindex F (unitTime θ) g p
  gamma f θ p := PictureTuple.reframe_gamma F (unitTime θ) f p

/-- The motion of the framing along the picture begins with the given framing. -/
theorem FrameMotion.toPictureMotion_zero (F : FrameMotion J) (p : PictureTuple J m k l) :
    F.toPictureMotion.move (OrderHom.const _ 0) p = p :=
  (congrArg (p.reframe F) unitTime_zero).trans (PictureTuple.reframe_zero F p)

/-- The end of the motion of the framing along the picture. -/
theorem FrameMotion.toPictureMotion_one (F : FrameMotion J) (p : PictureTuple J m k l) :
    F.toPictureMotion.move (OrderHom.const _ 1) p = p.reframe F (ContinuousMap.const _ 1) :=
  congrArg (p.reframe F) unitTime_one

variable (J) in
/-- A path of frames of a cell that begins at the standard frame and rests next to the intervals of
the first two directions. -/
structure CellFrames where
  /-- The frames at a time and a point. -/
  frame : C(unitInterval × SpacePoint J.dim, Matrix (Fin 3) (Fin 3) ℝ)
  /-- The frames are positive. -/
  det_pos : ∀ q, 0 < (frame q).det
  /-- The path begins at the standard frame. -/
  frame_zero : ∀ y, frame (0, y) = 1
  /-- The path rests next to the intervals of the first two directions. -/
  exists_isOpen : ∃ O, IsOpen O ∧ (∀ y ∈ boxFamily J.I, J.InSlab 0 y ∨ J.InSlab 1 y → y ∈ O) ∧
    ∀ y ∈ O, ∀ s, frame (s, y) = 1

namespace CellFrames

variable (L : CellFrames J) (θ : Fin (l + 1) →o Fin (J.dim + 1)) (τ : C(ExtSimplex l, unitInterval))

/-- The frame of the cell at a point of a picture. -/
def frameAt (z : PicturePoint l) : Matrix (Fin 3) (Fin 3) ℝ :=
  L.frame (τ z.1.2.2, z.target θ)

/-- The path of a picture when the framing has been followed by the frames of the cell. -/
def path (z : PicturePoint l) : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) where
  toFun t := z.2.2 t * (L.frame (τ z.1.2.2 * unitInterval.symm t, z.target θ))⁻¹
  continuous_toFun := z.2.2.continuous.mul
    (continuous_inv_matrix (by fun_prop) fun t => (L.det_pos _).ne')

/-- **The framing can be followed by the frames of the cell.** -/
theorem isFrameChange {θ : Fin (l + 1) →o Fin (J.dim + 1)} {I : ∀ i : Fin 3, IntSimplex (k i) l}
    {G : Set (FramedGraph l)} {P : Set (PicturePoint l)} (hP : IsPicture J θ I G P) :
    IsFrameChange J θ P (L.frameAt θ τ) (L.path θ τ) where
  continuousAt_frame z _ := by
    have := continuous_target θ
    have : Continuous (L.frameAt θ τ) := by
      unfold frameAt
      fun_prop
    exact this.continuousAt
  continuousAt_path z _ := by
    have h : Continuous (L.path θ τ) := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have := continuous_target θ
      refine Continuous.mul (f := fun q : PicturePoint l × unitInterval => q.1.2.2 q.2)
        (by fun_prop) (continuous_inv_matrix (by fun_prop) fun q => (L.det_pos _).ne')
    exact h.continuousAt
  isUnit_det z _ := (L.det_pos _).ne'.isUnit
  path_zero z _ := by
    have h : L.path θ τ z 0 = z.2.2 0 * (L.frameAt θ τ z)⁻¹ := by
      simp [path, frameAt]
    rw [h]
    exact Matrix.nonsing_inv_mul_cancel_right _ _ (L.det_pos _).ne'.isUnit
  det_pos z hz t ht := by
    change 0 < (z.2.2 t * (L.frame _)⁻¹).det
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (hP.det_pos z hz t ht) (inv_pos.2 (L.det_pos _))
  path_one z hz := by
    simp [path, L.frame_zero, hP.path_one z hz]
  exists_isOpen := by
    obtain ⟨O, hO, hslab, h⟩ := L.exists_isOpen
    exact ⟨O, hO, hslab, fun z _ hzO => h _ hzO _⟩

/-- The motion in which the framing is followed by the frames of the cell. -/
def toPictureMotion : PictureMotion J where
  move θ p := p.turned (L.frameAt p.1.1 (unitTime θ)) (L.path p.1.1 (unitTime θ))
    fun β => L.isFrameChange (unitTime θ) (p.2 β)
  spatial f θ p := PictureTuple.turned_spatial f p _ _ (fun z => by
      simp only [frameAt, unitTime_comp]
      exact congrArg (fun y => L.frame (_, y)) (target_map f z)) fun z => by
      simp only [unitTime_comp]
      exact ContinuousMap.ext fun t => congrArg (fun y => z.2.2 t * (L.frame (_, y))⁻¹)
        (target_map f z)
  reindex g θ p := PictureTuple.turned_reindex g p _ _
  gamma f θ p := PictureTuple.turned_gamma f p _ _

/-- The motion begins with the given framing. -/
theorem toPictureMotion_zero (p : PictureTuple J m k l) :
    L.toPictureMotion.move (OrderHom.const _ 0) p = p :=
  PictureTuple.turned_eq_self p (fun β => L.isFrameChange (unitTime _) (p.2 β))
    (fun _ z _ => by simp [frameAt, unitTime_zero, L.frame_zero])
    fun _ z _ => ContinuousMap.ext fun t => by simp [path, unitTime_zero, L.frame_zero]

end CellFrames

/-- The path `h` moved, up to the time `s`, to the straight path from its beginning to the
identity. -/
def straightPath (s : unitInterval) (h : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)) :
    C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) where
  toFun t := (1 - (s : ℝ)) • h t + (s : ℝ) • ((1 - (t : ℝ)) • h 0 + (t : ℝ) • 1)
  continuous_toFun := by fun_prop

/-- The moved path depends continuously on the time and the given path. -/
theorem continuous_straightPath : Continuous fun q : unitInterval × C(unitInterval, _) =>
    straightPath q.1 q.2 :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun q : (unitInterval × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)) ×
      unitInterval => (1 - (q.1.1 : ℝ)) • q.1.2 q.2 +
        (q.1.1 : ℝ) • ((1 - (q.2 : ℝ)) • q.1.2 0 + (q.2 : ℝ) • 1)
    fun_prop)

/-- The path can be straightened through matrices of positive determinant. -/
def IsStraightenable (h : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)) : Prop :=
  ∀ s t : unitInterval, 0 < t → 0 < (straightPath s h t).det

/-- Paths of lower triangular matrices with positive diagonals can be straightened. -/
theorem isStraightenable_of_isLowerTriangular {h : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (hl : ∀ t, (h t).IsLowerTriangular) (hpos : ∀ t, 0 < t → ∀ i, 0 < h t i i) :
    IsStraightenable h := fun s t ht => by
  have h0 : ∀ i, 0 ≤ h 0 i i := fun i => by
    have hc : Continuous fun t => h t i i := h.continuous.matrix_elem i i
    have h0 : (0 : unitInterval) ∈ closure (Set.Ioi (0 : unitInterval)) := by
      rw [closure_Ioi' ⟨1, zero_lt_one⟩]
      exact Set.self_mem_Ici
    exact closure_minimal (fun t ht => (hpos t ht i).le) (isClosed_le continuous_const hc) h0
  have e : ∀ i j, straightPath s h t i j = (1 - (s : ℝ)) * h t i j +
      s * ((1 - (t : ℝ)) * h 0 i j + t * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := fun i j => rfl
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [e, hl t hij, hl 0 hij, Matrix.blockTriangular_one hij]
    simp]
  refine Finset.prod_pos fun i _ => ?_
  have h1 : 0 < (1 - (t : ℝ)) * h 0 i i + t := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.2 t.2.2) (h0 i)) ht
  rw [e, Matrix.one_apply_eq, mul_one]
  rcases s.2.1.eq_or_lt with hs | hs
  · rw [← hs]
    simpa using hpos t ht i
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) (hpos t ht i).le)
      (mul_pos hs h1)

/-- The paths of a picture can be straightened. -/
theorem isFrameChange_straightPath {θ : Fin (l + 1) →o Fin (J.dim + 1)}
    {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}
    (τ : C(ExtSimplex l, unitInterval)) (hP : IsPicture J θ I G P)
    (h : ∀ z ∈ P, IsStraightenable z.2.2) :
    IsFrameChange J θ P (fun _ => 1) fun z => straightPath (τ z.1.2.2) z.2.2 where
  continuousAt_frame _ _ := continuousAt_const
  continuousAt_path z _ := (continuous_straightPath.comp (by fun_prop :
    Continuous fun z : PicturePoint l => (τ z.1.2.2, z.2.2))).continuousAt
  isUnit_det _ _ := by simp
  path_zero z _ := by simp [straightPath, ← add_smul]
  det_pos z hz := h z hz _
  path_one z hz := by simp [straightPath, hP.path_one z hz, ← add_smul]
  exists_isOpen := ⟨Set.univ, isOpen_univ, fun _ _ _ => trivial, fun _ _ _ => rfl⟩

namespace PictureMotion

variable (M : PictureMotion J)
  (hM : ∀ {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (q : PictureTuple J m k l), ∀ β,
    ∀ z ∈ (M.move (OrderHom.const _ 1) q).1.2.2 β, IsStraightenable z.2.2)

include hM in
/-- The paths of the pictures at the end of a motion can be straightened. -/
theorem isFrameChange_straightPath_one {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} {θ : Fin (l + 1) →o Fin 2}
    {q : PictureTuple J m k l} {q' : PictureTuple J m k l}
    (e : q' = M.move (OrderHom.const _ 1) q) (β : Fin m) :
    IsFrameChange J q'.1.1 (q'.1.2.2 β) (fun _ => 1)
      fun z => straightPath (unitTime θ z.1.2.2) z.2.2 := by
  subst e
  exact isFrameChange_straightPath _ ((M.move _ q).2 β) (hM q β)

/-- The motion that straightens the paths of the pictures at the end of another motion. -/
def straighten : PictureMotion J where
  move θ q := (M.move (OrderHom.const _ 1) q).turned (fun _ => 1)
    (fun z => straightPath (unitTime θ z.1.2.2) z.2.2) (M.isFrameChange_straightPath_one hM rfl)
  spatial f θ q := by
    have e := M.spatial f (OrderHom.const _ 1) q
    refine (PictureTuple.turned_spatial f _ _ (M.isFrameChange_straightPath_one hM e)
      (fun _ => rfl) fun z => ?_).trans (PictureTuple.turned_congr e _ _)
    rw [unitTime_comp]
    rfl
  reindex g θ q := by
    have e := M.reindex g (OrderHom.const _ 1) q
    exact (PictureTuple.turned_reindex g _ _ (M.isFrameChange_straightPath_one hM e)).trans
      (PictureTuple.turned_congr e _ _)
  gamma f θ q := by
    have e := M.gamma f (OrderHom.const _ 1) q
    exact (PictureTuple.turned_gamma f _ _ (M.isFrameChange_straightPath_one hM e)).trans
      (PictureTuple.turned_congr e _ _)

/-- The straightening begins at the end of the other motion. -/
theorem straighten_zero (q : PictureTuple J m k l) :
    (M.straighten hM).move (OrderHom.const _ 0) q = M.move (OrderHom.const _ 1) q :=
  PictureTuple.turned_eq_self _ (M.isFrameChange_straightPath_one hM rfl) (fun _ _ _ => rfl)
    fun _ z _ => ContinuousMap.ext fun t => by simp [straightPath, unitTime_zero]

/-- At the end of the straightening the paths of the pictures are straight. -/
theorem straighten_one_apply {q : PictureTuple J m k l} {β : Fin m} {z : PicturePoint l}
    (hz : z ∈ ((M.straighten hM).move (OrderHom.const _ 1) q).1.2.2 β) (t : unitInterval) :
    z.2.2 t = (1 - (t : ℝ)) • z.2.2 0 + (t : ℝ) • 1 := by
  obtain ⟨z, hz, rfl⟩ := hz
  change straightPath _ _ t = (1 - (t : ℝ)) • straightPath _ _ 0 + _
  simp [straightPath, unitTime_one]

end PictureMotion

end Supplements
