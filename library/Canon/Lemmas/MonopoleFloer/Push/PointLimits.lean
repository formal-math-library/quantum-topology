/-
Points of the blow-up which converge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowPath

/-!
# Converging points

If points of the blow-up converge in all Sobolev norms, then so do their pairs, and their triples
converge in every order.  On a trajectory every sequence of times has a subsequence on which the
points converge, since the trajectory has limits at both ends.

## Main results

* `MonopoleFloer.TendsToPair.tendsto_toPair`: the pairs of converging points.
* `MonopoleFloer.TendsToPair.tendsto_embed`: their triples.
* `MonopoleFloer.TendsToPair.of_isNear`: points near points which converge.
* `MonopoleFloer.IsTrajectory.exists_subseq_tendsToPair`: points on a trajectory.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm_clm_le jetNorm_nonneg)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

section Points

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- Points which converge with all derivatives converge in all Sobolev norms. -/
theorem TendsToPoint.tendsToPair {l : Filter ℝ} {γ : ℝ → BlownUp Y} {c : BlownUp Y}
    (h : TendsToPoint e l γ c) (hγ : ∀ t, IsConfiguration e (γ t)) (hc : IsConfiguration e c)
    {t : ℕ → ℝ} (ht : Tendsto t atTop l) : TendsToPair e (fun i => γ (t i)) c := by
  have h1 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Y → V} {f₀ : Y → V}
      (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f t)) (hf₀ : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f₀)
      (h : TendsSmoothly e l f f₀) : TendsSmoothly e l (fun t => f t - f₀) 0 := fun w ε hε => by
    refine (h w ε hε).mono fun t ht y => ?_
    have h2 := congrFun (foldr_frameDeriv_sub he (hf t) hf₀ w) y
    have h3 := congrFun (foldr_frameDeriv_sub he hf₀ hf₀ w) y
    rw [sub_self, Pi.sub_apply, sub_self] at h3
    rw [iteratedFrameDeriv, iteratedFrameDeriv, h3, sub_zero]
    exact (congrArg norm h2).trans_lt (ht y)
  refine ⟨fun m => ?_, h.2.1.comp ht⟩
  have h2 := ((tendsto_jetNorm he (h1 (fun t => (hγ t).1.2) hc.1.2 h.2.2) m).add
    ((tendsto_jetNorm he (h1 (fun t => (hγ t).1.1) hc.1.1 h.1) m).const_mul 3)).const_mul
      (m + 1 : ℝ)
  simp only [mul_zero, add_zero] at h2
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => ?_) (h2.comp ht)
  have h3 : IsSmoothField ((γ (t i)).form - c.form, (γ (t i)).spinor - c.spinor) :=
    ⟨(hγ (t i)).1.1.sub hc.1.1, (hγ (t i)).1.2.sub hc.1.2⟩
  refine (fieldNorm_le_jetNorm he h3 m).trans (mul_le_mul_of_nonneg_left (add_le_add_right
    ((Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (nsmul_eq_mul _ _)) _) (by positivity))
  exact (jetNorm_clm_le he (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ) m h3.1).trans
    (mul_le_of_le_one_left (jetNorm_nonneg _ _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun x => (norm_le_pi_norm x k).trans_eq (one_mul _).symm))

/-- Points near points which converge have the same limit. -/
theorem TendsToPair.of_isNear {c c' : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    (hc : ∀ i, IsConfiguration e (c i)) (hc' : ∀ i, IsConfiguration e (c' i))
    (hc₀ : IsConfiguration e c₀) (h' : ∀ m r, 0 < r → ∀ᶠ i in atTop, IsNear e m r (c i) (c' i)) :
    TendsToPair e c' c₀ := by
  refine ⟨fun m => Metric.tendsto_nhds.2 fun r hr => ?_, Metric.tendsto_nhds.2 fun r hr => ?_⟩
  · filter_upwards [h' m (r / 2) (half_pos hr), Metric.tendsto_nhds.1 (h.tendsto_fieldNorm m)
      (r / 2) (half_pos hr)] with i h1 h2
    have h0 (x : Field Y) : |fieldNorm e m x| = fieldNorm e m x :=
      abs_of_nonneg (Real.sqrt_nonneg _)
    rw [Real.dist_eq, sub_zero, h0] at h2 ⊢
    have h3 := fieldNorm_add_le he m
      (x := ((c' i).form - (c i).form, (c' i).spinor - (c i).spinor))
      (y := ((c i).form - c₀.form, (c i).spinor - c₀.spinor))
      ⟨(hc' i).1.1.sub (hc i).1.1, (hc' i).1.2.sub (hc i).1.2⟩
      ⟨(hc i).1.1.sub hc₀.1.1, (hc i).1.2.sub hc₀.1.2⟩
    rw [Prod.mk_add_mk, sub_add_sub_cancel, sub_add_sub_cancel] at h3
    linarith [h1.1]
  · filter_upwards [h' 0 (r / 2) (half_pos hr), Metric.tendsto_nhds.1 h.tendsto_radius
      (r / 2) (half_pos hr)] with i h1 h2
    have h3 := dist_triangle (c' i).radius (c i).radius c₀.radius
    rw [Real.dist_eq (c' i).radius (c i).radius] at h3
    linarith [h1.2]

end Points

section Triples

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}

/-- **The pairs of converging points converge.** -/
theorem TendsToPair.tendsto_toPair {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (h : TendsToPair e c c₀)
    (hc : ∀ i, IsConfiguration e (c i)) (hc₀ : IsConfiguration e c₀) (m : ℕ) :
    Tendsto (fun i => fieldNorm e m ((c i).toPair - c₀.toPair)) atTop (𝓝 0) := by
  have h0 : IsSmoothField ((0, c₀.spinor) : Field Y) := ⟨contMDiff_const, hc₀.1.2⟩
  have h1 := ((h.tendsto_fieldNorm m).add (h.tendsto_radius.abs.mul (h.tendsto_fieldNorm m))).add
    ((h.tendsto_radius.sub_const c₀.radius).abs.mul_const (fieldNorm e m (0, c₀.spinor)))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at h1
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => ?_) h1
  have h2 : IsSmoothField (((c i).form - c₀.form, (c i).spinor - c₀.spinor) : Field Y) :=
    ⟨(hc i).1.1.sub hc₀.1.1, (hc i).1.2.sub hc₀.1.2⟩
  have h3 : IsSmoothField ((0, (c i).spinor - c₀.spinor) : Field Y) := ⟨contMDiff_const, h2.2⟩
  have h4 : (c i).toPair - c₀.toPair = ((c i).form - c₀.form, (c i).spinor - c₀.spinor) +
      (c i).radius • (0, (c i).spinor - c₀.spinor) +
      ((c i).radius - c₀.radius) • (0, c₀.spinor) := by
    refine Prod.ext (by simp [BlownUp.toPair]) ?_
    simp only [BlownUp.toPair, Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
    module
  rw [h4]
  refine (fieldNorm_add_le he m ?_ (isSmoothField_smul h0 _)).trans (add_le_add
    ((fieldNorm_add_le he m h2 (isSmoothField_smul h3 _)).trans (add_le_add_right ?_ _))
    (fieldNorm_smul he m h0 _).le)
  · exact ⟨h2.1.add (isSmoothField_smul h3 _).1, h2.2.add (isSmoothField_smul h3 _).2⟩
  · rw [fieldNorm_smul he m h3]
    exact mul_le_mul_of_nonneg_left (fieldNorm_snd_le he h2) (abs_nonneg _)

/-- **The triples of converging points converge** in every order. -/
theorem TendsToPair.tendsto_embed {o : Manifold.Orientation (𝓡 3) Y}
    {e : InstantonFloer.Closed.OrientedFrame o}
    {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}
    (hj : IsJetScale hT) (h : TendsToPair e.toFun c c₀)
    (hc : ∀ i, IsConfiguration e.toFun (c i)) (hc₀ : IsConfiguration e.toFun c₀) (m : ℕ) :
    Tendsto (fun i => hT.embed m (FurtherProofs.MonopoleKnot.pairSection e.isFrame
      (hc i).isSmoothField_toPair)) atTop (𝓝 (hT.embed m
        (FurtherProofs.MonopoleKnot.pairSection e.isFrame hc₀.isSmoothField_toPair))) := by
  obtain ⟨C, -, hC⟩ := exists_norm_embed_pairSection_le hj m
  have h3 := (h.tendsto_toPair e.isFrame hc hc₀ m).const_mul C
  rw [mul_zero] at h3
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun i => ?_) h3)
  have h4 := (hc i).isSmoothField_toPair
  have h5 := hc₀.isSmoothField_toPair
  refine le_trans (le_of_eq ?_) (hC ((c i).toPair - c₀.toPair) ⟨h4.1.sub h5.1, h4.2.sub h5.2⟩)
  rw [← map_sub]
  exact congrArg (fun v => ‖hT.embed m v‖) (FrameFields.ext'
    ((map_sub extendedSection (0, (c i).toPair) (0, c₀.toPair)).symm.trans
      (congrArg extendedSection (Prod.ext (sub_zero _) rfl))))

end Triples

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- On a trajectory every sequence of times has a subsequence on which the points converge. -/
theorem IsTrajectory.exists_subseq_tendsToPair {q : Field Y → Field Y} {a b : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) (t : ℕ → ℝ) :
    ∃ c : BlownUp Y, IsConfiguration e c ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendsToPair e (fun i => γ (t (φ i))) c := by
  obtain ⟨hγs, hγc, -, ⟨c₀, hc₀, h₀⟩, ⟨c₁, hc₁, h₁⟩⟩ := hγ
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq fun i => (t i : EReal)
  induction x with
  | bot => exact ⟨c₀, hc₀.1.1, φ, hφ, h₀.tendsToPair he hγc hc₀.1.1
      (EReal.tendsto_coe_nhds_bot_iff.1 hx)⟩
  | top => exact ⟨c₁, hc₁.1.1, φ, hφ, h₁.tendsToPair he hγc hc₁.1.1
      (EReal.tendsto_coe_nhds_top_iff.1 hx)⟩
  | coe t₀ =>
    have h2 := EReal.tendsto_coe.1 hx
    refine ⟨γ t₀, hγc t₀, φ, hφ, fun m => ?_, (hγs.2.continuous.tendsto t₀).comp h2⟩
    have h3 : IsSmoothFamily fun t => ((γ t).form - (γ t₀).form, (γ t).spinor - (γ t₀).spinor) :=
      ⟨hγs.1.1.sub ((hγc t₀).1.1.comp contMDiff_snd), hγs.1.2.sub ((hγc t₀).1.2.comp contMDiff_snd)⟩
    have h4 := ((continuous_fieldNorm_family he h3 m).tendsto t₀).comp h2
    exact h4.trans_eq (congrArg 𝓝 (tendsto_const_nhds_iff.1
      ((tendsToPair_const (he := he) (hγc t₀).1).tendsto_fieldNorm m)))

end MonopoleFloer
