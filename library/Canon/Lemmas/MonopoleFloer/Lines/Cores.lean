/-
The parts between the cylinders of lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic

/-!
# The parts between the cylinders of a line

A line between two data runs out of each compact part, and each of its components passes through the
part between the cylinders.  So does each component of a joined line for both halves.  Both halves
are identified with parts of the joined line, and on their outer cylinders the times agree.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_time_pos`
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.left_apply`,
  `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.right_apply`: the outer cylinders.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.nonempty_inter_interior_left`
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.isCompact_cores`
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.cores_subset`: the parts between the cylinders
  of both halves are between the cylinders of the joined line.
-/

open scoped Manifold ContDiff
open Set Filter
open FurtherProofs.PropertyP (lateTime_lt_iff lateTime_pos_iff)

noncomputable section

/-- A clopen set of a product with the line contains the line through each of its points. -/
theorem IsClopen.mk_mem {Y : Type*} [TopologicalSpace Y] {U : Set (ℝ × Y)} (hU : IsClopen U)
    {t : ℝ} {y : Y} (h : (t, y) ∈ U) (t' : ℝ) : (t', y) ∈ U :=
  (isPreconnected_univ.image _ (Continuous.prodMk_left y).continuousOn).subset_isClopen hU
    ⟨(t, y), ⟨t, trivial, rfl⟩, h⟩ ⟨t', trivial, rfl⟩

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Frames

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The direction of the time. -/
private abbrev timeField (p : ℝ × Y) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p :=
  ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))

private theorem hasMFDerivAt_line (s t : ℝ) (y : Y) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (s + t, y)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (timeField (s + t, y))) := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) t).const_add s).hasMFDerivAt.prodMk
    (hasMFDerivAt_const (I' := 𝓡 3) y t)
  refine h.congr_mfderiv (ContinuousLinearMap.ext fun a => Prod.ext ?_ ?_)
  · exact (mul_one (M := ℝ) a).symm
  · exact (smul_zero (A := EuclideanSpace ℝ (Fin 3)) (M := ℝ) a).symm

variable [IsManifold (𝓡 3) ∞ Y] {T T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {A : Set ℝ}
  (hA : IsOpen A) {s t : ℝ} (ht : t ∈ A)
include hA ht

/-- Identifications which carry the time to the time keep it. -/
private theorem apply_add_eq [T2Space Y] {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)}
    (h : T'.IsIdentification T j) (hA' : IsPreconnected A) {s' t₀ : ℝ} {y : Y}
    (hs : ∀ t ∈ A, (s' + t, y) ∈ j.source)
    (hT' : ∀ t ∈ A, ∀ z, T'.frame 0 (s' + t, z) = timeField (s' + t, z))
    (hT : ∀ t ∈ A, ∀ z, T.frame 0 (s + t, z) = timeField (s + t, z))
    (ht₀ : t₀ ∈ A) (h0 : j (s' + t₀, y) = (s + t₀, y)) : j (s' + t, y) = (s + t, y) := by
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent 1 fun p =>
      (⟨p, timeField p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
        fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact contMDiff_equivTangentBundleProd_symm.comp ((h1.comp contMDiff_fst).prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := Y))).comp contMDiff_snd))
  have hj (t : ℝ) (ht : t ∈ A) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun t => j (s' + t, y)) t ((1 : ℝ →L[ℝ] ℝ).smulRight (T.frame 0 (j (s' + t, y)))) := by
    refine (((h.contMDiffAt (hs t ht)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (hasMFDerivAt_line s' t y)).congr_mfderiv (ContinuousLinearMap.ext fun a => ?_)
    rw [← h.mfderiv_frame 0 _ (hs t ht), hT' t ht]
    exact (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) j (s' + t, y)).map_smul (a : ℝ) _
  have hU : IsOpen {t | t ∈ A ∧ j (s' + t, y) = (s + t, y)} := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    refine inter_mem (hA.mem_nhds ht.1) (isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      hv.contMDiffAt ?_ (.of_forall fun t => hasMFDerivAt_line s t y) ht.2)
    have h1 : ContinuousAt (fun t => (j (s' + t, y)).1 - s) t :=
      (hj t ht.1).continuousAt.fst.sub continuousAt_const
    have h2 : (j (s' + t, y)).1 - s ∈ A := by
      rw [ht.2, add_sub_cancel_left]
      exact ht.1
    filter_upwards [hA.mem_nhds ht.1, h1.eventually_mem (hA.mem_nhds h2)] with x hx hx'
    have h3 := hT _ hx' (j (s' + x, y)).2
    rw [add_sub_cancel] at h3
    exact (hj x hx).congr_mfderiv (congrArg _ h3)
  refine (hA'.subset_of_closure_inter_subset hU ⟨t₀, ht₀, ht₀, h0⟩ (fun t ht => ⟨ht.2, ?_⟩) ht).2
  exact tendsto_nhds_unique_of_frequently_eq (hj t ht.2).continuousAt
    (hasMFDerivAt_line s t y).continuousAt ((mem_closure_iff_frequently.1 ht.1).mono fun _ h => h.2)

/-- On a cylinder the time is a part of the frame. -/
private theorem frame_eq {D : SliceDatum} {φ : OpenPartialHomeomorph (ℝ × D.Slice) (ℝ × Y)}
    (h : D.metric.cylinder.IsIdentification T φ) {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (hφ : ∀ t ∈ A, ∀ y, (t, y) ∈ φ.source ∧ φ (t, y) = (s + t, f y)) (y : Y) :
    T.frame 0 (s + t, y) = timeField (s + t, y) := by
  obtain ⟨y, rfl⟩ := f.surjective y
  have h0 : (0 + t, y) ∈ φ.source := by simpa using (hφ t ht y).1
  have h1 : φ (0 + t, y) = (s + t, f y) := by simpa using (hφ t ht y).2
  have h2 := (((h.contMDiffAt h0).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hasMFDerivAt_line 0 t y)).congr_of_eventuallyEq (f₁ := fun t => (s + t, f y)) (by
      filter_upwards [hA.mem_nhds ht] with t ht
      simp [(hφ t ht y).2])
  have h3 := congrArg (fun L : ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L 1)
    (hasMFDerivAt_unique h2 (hasMFDerivAt_line s t (f y)))
  have h4 := h.mfderiv_frame 0 _ h0
  exact (congrArg (fun p => (T.frame 0 p : ℝ × EuclideanSpace ℝ (Fin 3))) h1.symm).trans
    (h4.symm.trans ((congrArg _ (one_smul ℝ _).symm).trans (h3.trans (one_smul ℝ _))))

end Frames

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f')
  {V' : D'.Line D'' f' f''} {U : Set (ℝ × Y)}

/-- **Each component of a line** runs into the ends. -/
theorem exists_time_pos (hU : IsClopen U) (hne : U.Nonempty) : ∃ x ∈ U, 0 < V.ends.time x := by
  obtain ⟨⟨t, y⟩, hy⟩ := hne
  refine ⟨_, hU.mk_mem hy (V.stop + 21), ?_⟩
  have h1 := V.cylinders.isEndSystem.apply_map (.inr ()) (21, f'.symm y)
    ((V.cylinders.mem_source_map (.inr ()) _).2 (by norm_num))
  have h2 := V.map_inr 21 (f'.symm y) (by norm_num)
  rw [f'.apply_symm_apply] at h2
  have h3 : V.cylinders.time (V.stop + 21, y) = 1 * 21 := (congrArg _ h2.symm).trans h1
  show 0 < V.cylinders.time _ - 20
  rw [h3]
  norm_num

/-- Each component of a line passes through the part between the cylinders. -/
theorem nonempty_inter_interior_core (hU : IsClopen U) (hne : U.Nonempty) :
    (U ∩ interior V.core).Nonempty := by
  obtain ⟨⟨t, y⟩, hy⟩ := hne
  obtain ⟨s, hs⟩ := exists_between V.start_lt_stop
  exact ⟨_, hU.mk_mem hy s, mem_interior_iff_mem_nhds.2 (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    Filter.univ_mem)⟩

theorem isCompact_core [CompactSpace Y] : IsCompact V.core := isCompact_Icc.prod isCompact_univ

private theorem frame_inl {t : ℝ} (ht : t ∈ Iio 0) (y : Y) :
    V.frame.frame 0 (V.start + t, y) = timeField (V.start + t, y) :=
  frame_eq isOpen_Iio ht (V.cylinders.isIdentification (.inl ())) (fun t ht y =>
    ⟨(V.cylinders.mem_source_map (.inl ()) _).2 (by simpa using ht), V.map_inl t y ht⟩) y

private theorem frame_inr {t : ℝ} (ht : t ∈ Ioi 0) (y : Y) :
    V.frame.frame 0 (V.stop + t, y) = timeField (V.stop + t, y) :=
  frame_eq isOpen_Ioi ht (V.cylinders.isIdentification (.inr ())) (fun t ht y =>
    ⟨(V.cylinders.mem_source_map (.inr ()) _).2 (by simpa using ht), V.map_inr t y ht⟩) y

namespace Joint

variable {V} (J : V.Joint V')

/-- The left half up to the second cylinder. -/
theorem mem_source_left {p : ℝ × Y} (hp : p.1 ≤ V.stop) : p ∈ J.neck.left.source := by
  rw [J.neck.isNeckHalf_left.source_eq]
  exact (lateTime_lt_iff (mul_pos two_pos J.neck.pos)).2 (by linarith [J.neck.pos])

/-- The right half from the first cylinder on. -/
theorem mem_source_right {p : ℝ × Y} (hp : V'.start ≤ p.1) : p ∈ J.neck.right.source := by
  rw [J.neck.isNeckHalf_right.source_eq]
  exact (lateTime_lt_iff (mul_pos two_pos J.neck.pos)).2 (by linarith [J.neck.pos])

/-- On the outer cylinder of the left half the times agree. -/
theorem left_apply {t : ℝ} (ht : t < 0) (y : Y) :
    J.neck.left (V.start + t, y) = (J.line.start + t, y) := by
  have := f.toHomeomorph.t2Space
  refine apply_add_eq isOpen_Iio ht J.neck.isNeckHalf_left.toIsIdentification isPreconnected_Iio
    (fun t ht => J.mem_source_left ?_) (fun t ht => V.frame_inl ht)
    (fun t ht => J.line.frame_inl ht) (t₀ := -1 + -1 * 20) (by norm_num) ?_
  · exact (add_lt_of_neg_right _ ht).le.trans V.start_lt_stop.le
  · have h1 := J.hasOuterEnds.apply_left () (-1, f.symm y)
      ((J.line.ends.mem_source_map (.inl ()) _).2 (by norm_num))
    have h2 := V.map_inl (-1 + -1 * 20) (f.symm y) (by norm_num)
    have h3 := J.line.map_inl (-1 + -1 * 20) (f.symm y) (by norm_num)
    rw [f.apply_symm_apply] at h2 h3
    exact (congrArg _ h2.symm).trans (h1.symm.trans h3)

/-- On the outer cylinder of the right half the times agree. -/
theorem right_apply {t : ℝ} (ht : 0 < t) (y : Y) :
    J.neck.right (V'.stop + t, y) = (J.line.stop + t, y) := by
  have := f.toHomeomorph.t2Space
  refine apply_add_eq isOpen_Ioi ht J.neck.isNeckHalf_right.toIsIdentification isPreconnected_Ioi
    (fun t ht => J.mem_source_right ?_) (fun t ht => V'.frame_inr ht)
    (fun t ht => J.line.frame_inr ht) (t₀ := 1 + 1 * 20) (by norm_num) ?_
  · exact V'.start_lt_stop.le.trans (lt_add_of_pos_right _ ht).le
  · have h1 := J.hasOuterEnds.apply_right () (1, f''.symm y)
      ((J.line.ends.mem_source_map (.inr ()) _).2 (by norm_num))
    have h2 := V'.map_inr (1 + 1 * 20) (f''.symm y) (by norm_num)
    have h3 := J.line.map_inr (1 + 1 * 20) (f''.symm y) (by norm_num)
    rw [f''.apply_symm_apply] at h2 h3
    exact (congrArg _ h2.symm).trans (h1.symm.trans h3)

/-- **Each component of a joined line** passes through the left half. -/
theorem nonempty_inter_interior_left (hU : IsClopen U) (hne : U.Nonempty) :
    (U ∩ interior (J.neck.left '' V.core)).Nonempty := by
  obtain ⟨⟨t, y⟩, hy⟩ := hne
  obtain ⟨s, hs⟩ := exists_between V.start_lt_stop
  have h0 : V.start + -1 ∈ Iic V.stop := by
    rw [mem_Iic]
    linarith [V.start_lt_stop]
  have h3 : J.neck.left '' (Iic V.stop ×ˢ {y}) ⊆ U :=
    ((isPreconnected_Iic.prod isPreconnected_singleton).image _ (J.neck.left.continuousOn.mono
      fun p hp => J.mem_source_left hp.1)).subset_isClopen hU
        ⟨_, ⟨_, mk_mem_prod h0 rfl, J.left_apply (by norm_num) y⟩, hU.mk_mem hy _⟩
  have h4 : J.neck.left '' (Ioo V.start V.stop ×ˢ univ) ⊆ interior (J.neck.left '' V.core) :=
    interior_maximal (image_mono (prod_mono_left Ioo_subset_Icc_self))
      (J.neck.left.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ)
        fun p hp => J.mem_source_left hp.1.2.le)
  exact ⟨J.neck.left (s, y), h3 ⟨(s, y), ⟨hs.2.le, rfl⟩, rfl⟩, h4 ⟨(s, y), ⟨hs, trivial⟩, rfl⟩⟩

theorem nonempty_inter_interior_cores (hU : IsClopen U) (hne : U.Nonempty) :
    (U ∩ interior (J.neck.left '' V.core ∪ J.neck.right '' V'.core)).Nonempty :=
  (J.nonempty_inter_interior_left hU hne).mono
    (inter_subset_inter_right _ (interior_mono subset_union_left))

/-- The parts between the cylinders of both halves are compact. -/
theorem isCompact_cores [CompactSpace Y] :
    IsCompact (J.neck.left '' V.core ∪ J.neck.right '' V'.core) :=
  (V.isCompact_core.image_of_continuousOn (J.neck.left.continuousOn.mono fun _ hp =>
    J.mem_source_left hp.1.2)).union (V'.isCompact_core.image_of_continuousOn
      (J.neck.right.continuousOn.mono fun _ hp => J.mem_source_right hp.1.1))

/-- The parts between the cylinders of both halves are between the cylinders of the joined line. -/
theorem cores_subset : J.neck.left '' V.core ∪ J.neck.right '' V'.core ⊆ J.line.core := by
  -- the outer cylinders of the joined line
  have h1 {q : ℝ × Y} (hq : q.1 < J.line.start) :
      ∃ p ∈ J.neck.left.source, p.1 < V.start ∧ J.neck.left p = q := by
    have h := J.left_apply (sub_neg.2 hq) q.2
    rw [add_sub_cancel] at h
    exact ⟨_, J.mem_source_left (by show V.start + _ ≤ _; linarith [V.start_lt_stop]),
      by show V.start + _ < _; linarith, h⟩
  have h2 {q : ℝ × Y} (hq : J.line.stop < q.1) :
      ∃ p ∈ J.neck.right.source, V'.stop < p.1 ∧ J.neck.right p = q := by
    have h := J.right_apply (sub_pos.2 hq) q.2
    rw [add_sub_cancel] at h
    exact ⟨_, J.mem_source_right (by show _ ≤ V'.stop + _; linarith [V'.start_lt_stop]),
      by show _ < V'.stop + _; linarith, h⟩
  have h3 {p q : ℝ × Y} (hp : p ∈ J.neck.left.source) (hq : q ∈ J.neck.right.source)
      (h : J.neck.left p = J.neck.right q) : V.stop < p.1 ∧ q.1 < V'.start := by
    have h3 := lateTime_pos_iff.1 (J.neck.mem_source_trans_iff.1
      ⟨hp, (h ▸ J.neck.right.map_source hq : J.neck.left p ∈ J.neck.right.target)⟩).1
    have h4 := lateTime_pos_iff.1 (J.neck.swap.mem_source_trans_iff.1
      ⟨hq, (h ▸ J.neck.left.map_source hp : J.neck.right q ∈ J.neck.left.target)⟩).1
    constructor <;> linarith
  rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · have hp' := J.mem_source_left hp.1.2
    refine ⟨⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩, trivial⟩
    · obtain ⟨p', h4, h5, h6⟩ := h1 h
      exact h5.not_ge (J.neck.left.injOn h4 hp' h6 ▸ hp.1.1)
    · obtain ⟨p', h4, h5, h6⟩ := h2 h
      exact (h3 hp' h4 h6.symm).1.not_ge hp.1.2
  · have hp' := J.mem_source_right hp.1.1
    refine ⟨⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩, trivial⟩
    · obtain ⟨p', h4, h5, h6⟩ := h1 h
      exact (h3 h4 hp' h6).2.not_ge hp.1.1
    · obtain ⟨p', h4, h5, h6⟩ := h2 h
      exact h5.not_ge (J.neck.right.injOn h4 hp' h6 ▸ hp.1.2)

end Joint

end SliceDatum.Line

end FurtherProofs.MonopoleKnot
