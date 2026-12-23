import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceSpace

/-!
# Trivialising the tangent spaces of the trace from handle data

Linear isomorphisms along the handles that agree with the differential of attaching off the solid
torus `|z| < 1` combine with a linear isomorphism of four-space to a continuous trivialisation of
the tangent spaces of the interior of the trace.

## Main results

* `Canon.RokhlinTrace.exists_trivialization`.
-/

noncomputable section

open Set Function Topology Metric Module TopologicalSpace Filter
open scoped Manifold ContDiff Quaternion

namespace Canon.RokhlinTrace

open SpinBall Link.IsOpenTubeFamily

variable {L : Link} [NeZero L.numComponents]
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : L.IsOpenTubeFamily τ)

/-- The handles, as an open part of the interior of the trace. -/
def handlePiece :
    PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) (Handles L.numComponents) (TraceInterior h) ∞ :=
  OpenGluing.isLocalDiffeomorph_right.toPartialDiffeomorphOfInjective OpenGluing.right_injective

/-- The ball piece, as an open part of the interior of the trace. -/
def ballPiece : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) (ballPart L) (TraceInterior h) ∞ :=
  OpenGluing.isLocalDiffeomorph_left.toPartialDiffeomorphOfInjective OpenGluing.left_injective

/-- The coordinates of the handles, read on the trace. -/
def handleReading (x : TraceInterior h) : ℂ × ℂ :=
  handleCoord ((handlePiece h).symm x)

/-- The coordinates of the ball piece, read on the trace. -/
def ballReading (x : TraceInterior h) : V :=
  ((ballPiece h).symm x).1

theorem handlePiece_symm_right (b : Handles L.numComponents) :
    (handlePiece h).symm (OpenGluing.right _ b) = b :=
  (handlePiece h).left_inv (mem_univ b)

theorem ballReading_left (a : ballPart L) : ballReading h (OpenGluing.left _ a) = (a : V) :=
  congrArg Subtype.val ((ballPiece h).left_inv (mem_univ a))

theorem isLocalDiffeomorphAt_handleReading {x : TraceInterior h}
    (hx : x ∈ (handlePiece h).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ × ℂ) ∞ (handleReading h) x :=
  (show IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (handlePiece h).symm x from
    ⟨(handlePiece h).symm, hx, fun _ _ ↦ rfl⟩).comp _ _ (isLocalDiffeomorph_handleCoord _)

theorem isLocalDiffeomorphAt_ballReading {x : TraceInterior h} (hx : x ∈ (ballPiece h).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (ballReading h) x :=
  (show IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (ballPiece h).symm x from
    ⟨(ballPiece h).symm, hx, fun _ _ ↦ rfl⟩).comp _ _ ((ballPart L).isLocalDiffeomorph_val _)

omit [NeZero L.numComponents] in
/-- Linear maps applied to the differential of a smooth map depend continuously on the tangent
vector. -/
theorem continuousOn_apply_differential {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → E} {A : X → E →L[ℝ] F} {U : Set X}
    (hU : IsOpen U) (hf : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f x) (hA : ContinuousOn A U) :
    ContinuousOn (fun v : TangentBundle 𝓘(ℝ, V) X ↦
      A v.proj (differential 𝓘(ℝ, V) 𝓘(ℝ, E) f v.proj v.2)) (Bundle.TotalSpace.proj ⁻¹' U) := by
  have hf' : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f U := fun x hx ↦ (hf x hx).contMDiffWithinAt
  have ht : ContinuousOn (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, E) f) (Bundle.TotalSpace.proj ⁻¹' U) :=
    (hf'.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr fun v hv ↦
      (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ hv)
        ((hf _ hv).mdifferentiableAt (by simp))).symm
  have hv : ContinuousOn (fun v : TangentBundle 𝓘(ℝ, V) X ↦
      differential 𝓘(ℝ, V) 𝓘(ℝ, E) f v.proj v.2) (Bundle.TotalSpace.proj ⁻¹' U) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous).comp_continuousOn
      ht
  exact (hA.comp (FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V))).continuousOn
    (mapsTo_preimage _ _)).clm_apply hv

/-- The reading in the ball piece is that in a handle followed by attaching. -/
theorem ballReading_eventuallyEq {b : Handles L.numComponents} (hb : b ∈ (gluingMap h).source) :
    ballReading h =ᶠ[𝓝 (OpenGluing.right (gluingMap h) b)]
      (attach τ ∘ handlePoint (slot b)) ∘ handleReading h := by
  have hr := OpenGluing.isOpenEmbedding_right (Φ := gluingMap h)
  rw [← hr.map_nhds_eq b, EventuallyEq, eventually_map]
  filter_upwards [eventually_slot_eq b, (gluingMap h).open_source.mem_nhds hb] with c hc hcs
  simp only [comp_apply, handleReading, handlePiece_symm_right]
  rw [OpenGluing.right_of_mem hcs, ballReading_left, coe_gluingMap h hcs, ← hc,
    handlePoint_handleCoord]

open scoped Classical in
/-- The trivialisation given by handle data `Q` and an isomorphism `e` of four-space. -/
def glueTrivialization (e : V ≃L[ℝ] ℍ[ℝ])
    (Q : Fin L.numComponents → ℂ × ℂ → (ℂ × ℂ →L[ℝ] ℍ[ℝ])) (x : TraceInterior h) :
    V →L[ℝ] ℍ[ℝ] :=
  if x ∈ range (OpenGluing.right (gluingMap h)) then
    (Q (slot ((handlePiece h).symm x)) (handleReading h x)).comp
      (differential 𝓘(ℝ, V) 𝓘(ℝ, ℂ × ℂ) (handleReading h) x)
  else (e : V →L[ℝ] ℍ[ℝ]).comp (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballReading h) x)

/-- The trivialisation is the one of four-space away from the solid tori `|z| ≤ 1`. -/
theorem glueTrivialization_eq {e : V ≃L[ℝ] ℍ[ℝ]}
    {Q : Fin L.numComponents → ℂ × ℂ → (ℂ × ℂ →L[ℝ] ℍ[ℝ])}
    (hQ : ∀ i p, 1 ≤ ‖p.1‖ →
      Q i p = (e : V →L[ℝ] ℍ[ℝ]).comp (fderiv ℝ (attach τ ∘ handlePoint i) p))
    {x : TraceInterior h}
    (hx : x ∉ OpenGluing.right (gluingMap h) '' {b | ‖(handleCoord b).1‖ ≤ 1}) :
    glueTrivialization h e Q x =
      (e : V →L[ℝ] ℍ[ℝ]).comp (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballReading h) x) := by
  unfold glueTrivialization
  split_ifs with hr
  swap
  · rfl
  obtain ⟨b, rfl⟩ := hr
  have hz : 1 < ‖(handleCoord b).1‖ := lt_of_not_ge fun hle ↦ hx ⟨b, hle, rfl⟩
  have hb : b ∈ (gluingMap h).source :=
    mem_source_gluingMap.2 (norm_pos_iff.1 (one_pos.trans hz))
  have hF : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ × ℂ) ∞ (handleReading h)
      (OpenGluing.right _ b) := isLocalDiffeomorphAt_handleReading h (mem_range_self b)
  have hcoord : handleReading h (OpenGluing.right _ b) = handleCoord b :=
    congrArg handleCoord (handlePiece_symm_right h b)
  have hg : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, V) ∞ (attach τ ∘ handlePoint (slot b))
      (handleReading h (OpenGluing.right _ b)) := by
    rw [hcoord]
    refine ContMDiffAt.comp _ ?_ (contMDiff_handlePoint _ _)
    rw [handlePoint_handleCoord]
    exact (isLocalDiffeomorphAt_attach h hb).contMDiffAt
  have hd : differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballReading h) (OpenGluing.right _ b) =
      (fderiv ℝ (attach τ ∘ handlePoint (slot b)) (handleCoord b)).comp
        (differential 𝓘(ℝ, V) 𝓘(ℝ, ℂ × ℂ) (handleReading h) (OpenGluing.right _ b)) := by
    rw [show differential 𝓘(ℝ, V) 𝓘(ℝ, V) (ballReading h) (OpenGluing.right _ b) =
        differential 𝓘(ℝ, V) 𝓘(ℝ, V) ((attach τ ∘ handlePoint (slot b)) ∘ handleReading h)
          (OpenGluing.right _ b) from (ballReading_eventuallyEq h hb).mfderiv_eq,
      differential_comp (hg.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)),
      show differential 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, V) (attach τ ∘ handlePoint (slot b))
          (handleReading h (OpenGluing.right _ b)) =
        fderiv ℝ (attach τ ∘ handlePoint (slot b)) (handleReading h (OpenGluing.right _ b))
        from mfderiv_eq_fderiv, hcoord]
  rw [handlePiece_symm_right, hcoord, hQ _ _ hz.le, hd, ContinuousLinearMap.comp_assoc]

/-- Points outside the handles have neighbourhoods free of their solid tori `|z| ≤ 1`. -/
theorem eventually_notMem_solidTori {x : TraceInterior h}
    (hx : x ∉ range (OpenGluing.right (gluingMap h))) :
    ∀ᶠ y in 𝓝 x, y ∉ OpenGluing.right (gluingMap h) '' {b | ‖(handleCoord b).1‖ ≤ 1} := by
  obtain ⟨c, hc0, hxc⟩ : ∃ c : ℝ, 0 ≤ c ∧ height h x < Real.exp c :=
    ⟨max (height h x) 0, le_max_right _ _,
      (le_max_left _ _).trans_lt ((lt_add_one _).trans_le (Real.add_one_le_exp _))⟩
  let K := OpenGluing.right (gluingMap h) ''
    ⋃ i, handlePoint i '' closedBall (0 : ℂ × ℂ) (c + 2)
  have hK : IsClosed K :=
    ((isCompact_iUnion fun i ↦ (isCompact_closedBall _ _).image
      (contMDiff_handlePoint i).continuous).image
        OpenGluing.isOpenEmbedding_right.continuous).isClosed
  have hxK : x ∉ K := fun ⟨b, _, hb⟩ ↦ hx ⟨b, hb⟩
  filter_upwards [hK.isOpen_compl.mem_nhds hxK,
    ((continuous_height h).isOpen_preimage _ isOpen_Iio).mem_nhds hxc] with y hyK hy
  rintro ⟨b, hb, rfl⟩
  refine hyK ⟨b, mem_iUnion.2 ⟨slot b, handleCoord b, mem_closedBall_zero_iff.2 ?_,
    handlePoint_handleCoord b⟩, rfl⟩
  rw [mem_preimage, height_right, mem_Iio, Real.exp_lt_exp] at hy
  have hb : ‖(handleCoord b).1‖ ≤ 1 := hb
  refine max_le (by linarith) ?_
  nlinarith [norm_nonneg (handleCoord b).1, norm_nonneg (handleCoord b).2]

/-- Handle data agreeing with attaching off the solid tori `|z| < 1` give a trivialisation of the
tangent spaces of the interior of the trace, that of four-space near the origin. -/
theorem exists_trivialization (e : V ≃L[ℝ] ℍ[ℝ])
    (Q : Fin L.numComponents → ℂ × ℂ → (ℂ × ℂ →L[ℝ] ℍ[ℝ])) (hc : ∀ i, Continuous (Q i))
    (hb : ∀ i p, Bijective (Q i p))
    (hQ : ∀ i p, 1 ≤ ‖p.1‖ →
      Q i p = (e : V →L[ℝ] ℍ[ℝ]).comp (fderiv ℝ (attach τ ∘ handlePoint i) p)) :
    ∃ T : TraceInterior h → V →L[ℝ] ℍ[ℝ],
      Continuous (fun v : TangentBundle 𝓘(ℝ, V) (TraceInterior h) ↦ T v.proj v.2) ∧
      (∀ x, Bijective (T x)) ∧
      ∀ a : ballPart L, ‖(a : V)‖ < Real.exp (-1) → ∀ v : V,
        T (OpenGluing.left (gluingMap h) a)
            (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (OpenGluing.left (gluingMap h)) a v) =
          e (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : ballPart L → V) a v) := by
  have hball : ∀ x ∉ range (OpenGluing.right (gluingMap h)), x ∈ (ballPiece h).target :=
    fun x hx ↦ (OpenGluing.exists_left_or_right x).elim (fun ⟨a, ha⟩ ↦ ⟨a, ha⟩)
      fun ⟨b, _, hb⟩ ↦ absurd ⟨b, hb⟩ hx
  refine ⟨glueTrivialization h e Q, continuous_iff_continuousAt.2 fun v ↦ ?_, fun x ↦ ?_,
    fun a ha v ↦ ?_⟩
  · have hp := FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V) (M := TraceInterior h))
    by_cases hx : v.proj ∈ range (OpenGluing.right (gluingMap h))
    · have hU : IsOpen (range (OpenGluing.right (gluingMap h))) :=
        OpenGluing.isOpenEmbedding_right.isOpen_range
      have hA : ContinuousOn (fun y ↦ Q (slot ((handlePiece h).symm y)) (handleReading h y))
          (range (OpenGluing.right (gluingMap h))) := by
        intro y hy
        obtain ⟨b, rfl⟩ := hy
        refine ContinuousAt.continuousWithinAt (((hc (slot b)).continuousAt.comp
          (isLocalDiffeomorphAt_handleReading h (mem_range_self b)).contMDiffAt.continuousAt
          ).congr_of_eventuallyEq ?_)
        rw [← OpenGluing.isOpenEmbedding_right.map_nhds_eq b, EventuallyEq, eventually_map]
        filter_upwards [eventually_slot_eq b] with d hd
        show Q (slot ((handlePiece h).symm (OpenGluing.right (gluingMap h) d))) _ = _
        rw [handlePiece_symm_right, hd]
        rfl
      refine ((continuousOn_apply_differential hU
        (fun y hy ↦ (isLocalDiffeomorphAt_handleReading h hy).contMDiffAt) hA).continuousAt
          ((hU.preimage hp).mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage hp).mem_nhds hx] with w hw
      rw [glueTrivialization,
        if_pos (show w.proj ∈ range (OpenGluing.right (gluingMap h)) from hw)]
      rfl
    · have hU : IsOpen (ballPiece h).target := (ballPiece h).open_target
      refine ((continuousOn_apply_differential (A := fun _ ↦ (e : V →L[ℝ] ℍ[ℝ])) hU
        (fun y hy ↦ (isLocalDiffeomorphAt_ballReading h hy).contMDiffAt)
        continuousOn_const).continuousAt
          ((hU.preimage hp).mem_nhds (hball _ hx))).congr_of_eventuallyEq ?_
      filter_upwards [hp.continuousAt.eventually (eventually_notMem_solidTori h hx)] with w hw
      rw [glueTrivialization_eq h hQ hw]
      rfl
  · by_cases hx : x ∈ range (OpenGluing.right (gluingMap h))
    · rw [glueTrivialization, if_pos hx]
      exact (hb _ _).comp (bijective_differential (isLocalDiffeomorphAt_handleReading h hx)
        (by simp))
    · rw [glueTrivialization, if_neg hx]
      exact e.bijective.comp
        (bijective_differential (isLocalDiffeomorphAt_ballReading h (hball x hx)) (by simp))
  · have hmem : OpenGluing.left (gluingMap h) a ∉
        OpenGluing.right (gluingMap h) '' {b | ‖(handleCoord b).1‖ ≤ 1} := by
      rintro ⟨b, hb1, hba⟩
      have hH := congrArg (height h) hba
      rw [height_right, height_left] at hH
      rw [← hH, Real.exp_lt_exp] at ha
      have hb1 : ‖(handleCoord b).1‖ ≤ 1 := hb1
      nlinarith [norm_nonneg (handleCoord b).1, sq_nonneg ‖(handleCoord b).2‖]
    have hcomp : ballReading h ∘ OpenGluing.left (gluingMap h) = Subtype.val :=
      funext (ballReading_left h)
    rw [glueTrivialization_eq h hQ hmem, ← hcomp, differential_comp
      ((isLocalDiffeomorphAt_ballReading h (mem_range_self a)).mdifferentiableAt (by simp))
      ((OpenGluing.isLocalDiffeomorph_left (Φ := gluingMap h) a).mdifferentiableAt (by simp))]
    rfl

end Canon.RokhlinTrace

end
