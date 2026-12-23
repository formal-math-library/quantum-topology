/-
A marked point added away from two crossing curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CappedCuts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TorusFrames

/-!
# The descent frame exists

In coordinates in which two crossing curves are the axes some disc of the open first quadrant
misses the finitely many marked points.  It is off both curves, so capped it gives the frame in
which a marked point is added to the two cuts.

## Main results

* `FarTopology.ConformalBlocks.exists_capChart`: a disc off two crossing curves.
* `FarTopology.ConformalBlocks.nonempty_descentFrame_of_hasRankLE`: the frame.
-/

open Set Function Filter Metric
open Manifold BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {Y : MarkedSurface}

/-- **A disc off two curves which cross once.** -/
theorem exists_capChart {A B : Set Y.surface.carrier} (h : CrossesOnce A B) :
    ∃ φ : CapChart Y, ∀ x ∈ ball (0 : E2) 4, φ.toFun x ∉ A ∧ φ.toFun x ∉ B := by
  obtain ⟨f, -, hfi, hfl, hfA, hfB⟩ := h
  let Q : Set E2 := {v | 0 < v 0} ∩ {v | 0 < v 1} ∩ (f ⁻¹' (Y.points : Set Y.surface.carrier))ᶜ
  have hfin : (f ⁻¹' (Y.points : Set Y.surface.carrier)).Finite :=
    Y.points.finite_toSet.preimage hfi.injOn
  have hQo : IsOpen Q :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).inter
      hfin.isClosed.isOpen_compl
  obtain ⟨u, hu⟩ : Q.Nonempty := by
    have hinf : ((fun t : ℝ => (!₂[t, t] : E2)) '' Ioi 0).Infinite :=
      (Ioi_infinite 0).image fun s _ t _ hst => by
        simpa using congrArg (fun v : E2 => v 0) hst
    obtain ⟨_, ⟨t, ht, rfl⟩, hv⟩ := (hinf.diff hfin).nonempty
    exact ⟨!₂[t, t], ⟨by simpa using ht, by simpa using ht⟩, hv⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hQo u hu
  let F : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofPlaneMatrix 1 0 0 (-1) (by norm_num)).toContinuousLinearEquiv
  have hFn : ∀ x : E2, ‖F x‖ = ‖x‖ := fun x => by
    simp [F, EuclideanSpace.norm_eq, LinearEquiv.ofPlaneMatrix_apply, Fin.sum_univ_two]
  have hFo : ∀ x : E2,
      (-Orientation.euclidean 2).PreservesAt (Orientation.euclidean 2) F x := fun x => by
    refine Orientation.preservesAt_neg_left_iff.2 ((Orientation.preservesAt_or_neg
      (Orientation.euclidean 2) (Orientation.euclidean 2) ?_).resolve_left fun h => ?_)
    · rw [mfderiv_eq_fderiv, F.fderiv]
      exact F.bijective
    · rw [Orientation.euclidean_preservesAt_iff_det_pos, F.fderiv, Module.Basis.det_apply,
        Matrix.det_fin_two] at h
      simp [F, Module.Basis.toMatrix_apply, LinearEquiv.ofPlaneMatrix_apply] at h
      linarith
  let g : E2 → Y.surface.carrier := fun x => f (u + (r / 5) • x)
  have hmem : ∀ {x : E2}, x ∈ ball (0 : E2) 4 → u + (r / 5) • x ∈ Q := fun {x} hx => hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have := mem_ball_zero_iff.1 hx
    nlinarith [norm_nonneg x]
  have hgl : ∀ x : E2, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g x := fun x => by
    refine IsLocalDiffeomorphAt.comp (𝓡 2) _ (f := fun z : E2 => u + (r / 5) • z) ?_ (hfl _)
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun z => (contDiffAt_const.add (contDiffAt_id.const_smul _)
        ).contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, show fderiv ℝ (fun z : E2 => u + (r / 5) • z) x = _ from
      (((hasFDerivAt_id x).const_smul (r / 5)).const_add u).fderiv]
    exact (LinearEquiv.smulOfNeZero ℝ E2 (r / 5) (by positivity)).bijective
  have hgi : InjOn g (ball 0 4) := fun x _ y _ hxy =>
    smul_right_injective E2 (show r / 5 ≠ 0 by positivity) (add_right_injective u (hfi hxy))
  have hoff : ∀ {x : E2}, x ∈ ball (0 : E2) 4 → g x ∉ A ∧ g x ∉ B ∧ g x ∉ Y.points := fun hx => by
    obtain ⟨⟨h0, h1⟩, h2⟩ := hmem hx
    exact ⟨fun h => h1.ne' ((Set.ext_iff.1 hfA _).1 h),
      fun h => h0.ne' ((Set.ext_iff.1 hfB _).1 h), h2⟩
  have hF4 : ∀ {x : E2}, x ∈ ball (0 : E2) 4 → F x ∈ ball (0 : E2) 4 := fun {x} hx => by
    rwa [mem_ball_zero_iff, hFn, ← mem_ball_zero_iff]
  rcases Orientation.forall_preservesAt_or_forall_neg (-Orientation.euclidean 2)
    Y.surface.orientation (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    (convex_ball (0 : E2) 4).isPreconnected (fun x _ => hgl x) with ho | ho
  · exact ⟨⟨g, fun x _ => hgl x, hgi, ho, fun x hx => (hoff hx).2.2⟩,
      fun x hx => ⟨(hoff hx).1, (hoff hx).2.1⟩⟩
  · have hFl : ∀ x : E2, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F x :=
      F.toDiffeomorph.isLocalDiffeomorph
    have ho' : ∀ x ∈ ball (0 : E2) 4,
        (Orientation.euclidean 2).PreservesAt Y.surface.orientation g x := fun x hx => by
      have h := Orientation.preservesAt_neg_left_iff.1 (ho x hx)
      rwa [Orientation.neg_neg] at h
    refine ⟨⟨g ∘ F, fun x hx => (hFl x).comp (𝓡 2) _ (hgl _), hgi.comp F.injective.injOn
      fun x hx => hF4 hx, fun x hx => (ho' _ (hF4 hx)).comp (hFo x)
        ((hgl _).mdifferentiableAt (by simp)) ((hFl x).mdifferentiableAt (by simp)),
      fun x hx => (hoff (hF4 hx)).2.2⟩,
      fun x hx => ⟨(hoff (hF4 hx)).1, (hoff (hF4 hx)).2.1⟩⟩

/-- **A marked point can be added away from two crossing cuts into spheres.** -/
theorem nonempty_descentFrame_of_hasRankLE [ConnectedSpace Y.surface.carrier]
    (hY : HasRankLE 1 Y) (D D' : SurfaceCut Y) (hD : HasRankLE 0 D.source)
    (hD' : HasRankLE 0 D'.source) (h : CrossesOnce D.curve D'.curve) :
    Nonempty (DescentFrame D D') := by
  obtain ⟨φ, hφ⟩ := exists_capChart h
  obtain ⟨κ⟩ := nonempty_capModel
  obtain ⟨c, L, hL, -⟩ := φ.exists_glueing κ
  obtain ⟨A, QA, MA, hA, hA0, hAD⟩ :=
    φ.exists_cappedCut κ D hD (fun x hx => (hφ x hx).1) L hL
  obtain ⟨B, QB, MB, hB, hB0, hBD⟩ :=
    φ.exists_cappedCut κ D' hD' (fun x hx => (hφ x hx).2) L hL
  exact ⟨{
    base := φ.base
    point := φ.point
    connectedSpace := ‹_›
    hasRankLE_base := hY
    cutA := A
    cutB := B
    crossesOnce := by rw [hA, hB]; exact h
    hasRankLE_cutA := hA0
    hasRankLE_cutB := hB0
    target := Y
    glueingMap := c
    glueing := L
    diffeo := idDiffeo Y
    sumA := QA
    sumB := QB
    liftA := MA
    liftB := MB
    chainA := by rw [hAD]
    chainB := by rw [hBD] }⟩

end FarTopology.ConformalBlocks

end
