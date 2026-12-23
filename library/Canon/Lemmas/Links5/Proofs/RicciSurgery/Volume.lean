/-
The volume does not grow when standard caps are glued in along long necks.
-/
import Canon.Lemmas.Links5.Proofs.RicciSurgery.Capped
import Canon.Lemmas.Riemannian.Surgery.Existence.CapGeometry
import Canon.Lemmas.Riemannian.Surgery.Existence.Step.Volume
import Canon.Published5.RicciSurgery.ScalarCurvature

/-!
# The volume lost at a surgery

The core of a standard cap has at most the volume of the half of a neck of the same scale, if the
neck is long enough. So the volume does not grow at a surgery.

## Main results

* `Links5.exists_volumeMeasure_cap_le`: the core of a cap and the half of a neck.
* `Links5.volumeMeasure_le_of_isCapped`: the volume after capping off.
-/

open Set Metric MeasureTheory Riemannian Riemannian.Coord TopologicalSpace
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 2

noncomputable section

namespace Links5

open Published5.RicciSurgery (RiemannianMetric IsCapped)

/-- **The core of a cap has at most the volume of half a neck** of the same scale, if the quality of
both is good enough. -/
theorem exists_volumeMeasure_cap_le : ∃ δ₀ > (0 : ℝ), ∀ {M N : Type*} [TopologicalSpace M]
      [T2Space M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M] [TopologicalSpace N] [T2Space N] [ChartedSpace (Space 3) N]
      [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] {g : RiemannianMetric 3 M}
      {g' : RiemannianMetric 3 N} {δ Q : ℝ} {φ : Space 3 → M} {ψ : Space 3 → N}, δ ≤ δ₀ →
      Surgery.IsNeck g δ Q φ → Surgery.IsSurgeryCap g' δ Q ψ →
      Riemannian.volumeMeasure g' (ψ '' closedBall 0 1) ≤
        Riemannian.volumeMeasure g (φ '' {z ∈ Surgery.shell 3 δ⁻¹ | ‖z‖ < 1}) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space 3) 1).exists_bound_of_continuousOn
    ((StandardCap.isMetricOn_capCoord (E := Space 3)).contDiffOn.continuousOn.mono (subset_univ _))
  set C := |B| + 1
  set T : Set (Space 3) := {x | Real.exp (-1) < ‖x‖ ∧ ‖x‖ < 1}
  have hT : volume T ≠ 0 := by
    have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    obtain ⟨x, hx⟩ := exists_norm_eq (Space 3) (c := (Real.exp (-1) + 1) / 2) (by positivity)
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measure_ne_zero volume
        ⟨x, by rw [mem_ofPred_eq, hx]; linarith, by rw [mem_ofPred_eq, hx]; linarith⟩
  have hT' : volume T ≠ ⊤ := ((measure_mono fun x hx => mem_ball_zero_iff.2 hx.2).trans_lt
    (measure_ball_lt_top (x := (0 : Space 3)) (r := 1))).ne
  set X := ENNReal.ofReal (√C ^ 3) * volume (closedBall (0 : Space 3) 1)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (r := X / volume T) (ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) hT)
  have hX : X ≤ N * volume T := (ENNReal.div_le_iff hT hT').1 hN.le
  refine ⟨((N : ℝ) + 1)⁻¹, by positivity, ?_⟩
  intro M N' _ _ _ _ _ _ _ _ _ _ _ _ g g' δ Q φ ψ hδ hφ hψ
  have hδ0 := hφ.quality_pos
  have hQ := hφ.scale_pos
  have hinv : (N : ℝ) + 1 ≤ δ⁻¹ := (le_inv_comm₀ hδ0 (by positivity)).1 hδ
  have hδ1 : δ ≤ 1 := hδ.trans (inv_le_one_of_one_le₀ (by linarith [N.cast_nonneg (α := ℝ)]))
  have hsub : closedBall (0 : Space 3) 1 ⊆ ball 0 (Real.exp δ⁻¹) :=
    closedBall_subset_ball (Real.one_lt_exp_iff.2 (inv_pos.2 hδ0))
  -- the metric on the core of the cap
  have hle : ∀ z ∈ closedBall (0 : Space 3) 1, ∀ v,
      Surgery.pullback g' ψ z v v ≤ C / Q * ⟪v, v⟫ := fun z hz v => by
    have h1 := (abs_le.1 (hψ.abs_sub_capCoord_le hδ0 (hsub hz) v v)).2
    have h2 : StandardCap.capCoord z v v ≤ |B| * ‖v‖ * ‖v‖ :=
      ((Real.le_norm_self _).trans ((StandardCap.capCoord z).le_opNorm₂ v v)).trans (by
        gcongr
        exact (hB z hz).trans (le_abs_self B))
    have h3 : δ / (1 + ‖z‖) ^ 2 * ‖v‖ * ‖v‖ ≤ 1 * ‖v‖ * ‖v‖ := by
      gcongr
      exact (div_le_self hδ0.le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))).trans hδ1
    rw [div_mul_eq_mul_div, le_div_iff₀ hQ, real_inner_self_eq_norm_sq]
    simp only [C]
    nlinarith
  have hup : Riemannian.volumeMeasure g' (ψ '' closedBall 0 1) ≤
      ENNReal.ofReal (√(C / Q) ^ 3) * volume (closedBall (0 : Space 3) 1) := by
    rw [volumeMeasure_image_eq_lintegral_gramDensity isOpen_ball hψ.contMDiffOn
      (G := Surgery.pullback g' ψ) (fun _ _ _ _ => rfl) isClosed_closedBall.measurableSet hsub
      (hψ.injOn.mono hsub), ← setLIntegral_const]
    refine setLIntegral_mono' isClosed_closedBall.measurableSet fun z hz => ?_
    have h := Global.gramDensity_le_ofReal_mul (G := fun _ => innerSL ℝ) (c := C / Q)
      (P := Surgery.pullback g' ψ z) Surgery.isMetricOn_innerSL (mem_univ z)
      (fun v w => g'.symm (ψ z) _ _) (by positivity)
      (fun v => Global.inner_apply_self_nonneg (h := g') (ψ z) (mfderiv (𝓡 3) (𝓡 3) ψ z v))
      fun v => (hle z hz v).trans_eq (congrArg _ (innerSL_apply_apply ℝ v v).symm)
    rwa [Flat.gramDensity_innerSL, mul_one] at h
  refine hup.trans (le_trans ?_ (hφ.natCast_mul_le_volumeMeasure_half_neck hδ1 (N := N)
    (by linarith)))
  rw [Real.sqrt_div' _ hQ.le, div_pow, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    mul_assoc, mul_left_comm (N : ℝ≥0∞)]
  exact mul_le_mul' le_rfl hX

section Old

variable {M N ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace (Space 3) N]
  [IsManifold (𝓡 3) ∞ N] {ρ : ℝ} {e : ι → OpenPartialHomeomorph M (Space 3)} {K : Opens M}
  {φ : K → N} {c : ι → OpenPartialHomeomorph N (Space 3)} {g : RiemannianMetric 3 M}
  {g' : RiemannianMetric 3 N}

/-- The inverse of the embedding of the kept part is an isometry if the embedding is one. -/
theorem exists_old_of_isCapped [Nonempty N] (h : IsCapped ρ e φ c)
    (hiso : ∀ (p : K) (v w : TangentSpace (𝓡 3) p),
      g'.inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p v) (mfderiv (𝓡 3) (𝓡 3) φ p w) =
        g.inner p (mfderiv (𝓡 3) (𝓡 3) Subtype.val p v) (mfderiv (𝓡 3) (𝓡 3) Subtype.val p w)) :
    ∃ old : OpenPartialHomeomorph N M, old.source = range φ ∧ old.target = K ∧
      (∀ p, old (φ p) = p) ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ old old.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ old.symm old.target ∧ ∀ x ∈ old.source, ∀ v w, g.inner (old x)
        (mfderiv (𝓡 3) (𝓡 3) old x v) (mfderiv (𝓡 3) (𝓡 3) old x w) = g'.inner x v w := by
  have (n : N) : ∃ m : M, ∀ x, φ x = n → m = x := by
    by_cases hn : n ∈ range φ
    · obtain ⟨x, rfl⟩ := hn
      exact ⟨x, fun y hy => congrArg _ (h.injective hy).symm⟩
    · obtain ⟨i, -⟩ := mem_iUnion.1 (h.compl_range.subset hn)
      exact ⟨(e i).symm 0, fun x hx => absurd ⟨x, hx⟩ hn⟩
  choose j hj using this
  have hj' : ∀ x, j (φ x) = x := fun x => hj _ x rfl
  have hc := isCapped_of_leftInverse h hj'
  have hr := compl_iUnion_eq_range h
  obtain ⟨old, hs, hold, h₁, h₂⟩ := exists_openPartialHomeomorph
    h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range (hr ▸ hc.isLocalDiffeomorphOn)
    (hr ▸ hc.injOn)
  refine ⟨old, hs, ?_, fun p => hold ▸ hj' p, h₁, h₂, ?_⟩
  · rw [← old.image_source_eq_target, hs, hold, ← hr, hc.image_eq]
  · intro x hx v w
    obtain ⟨p, rfl⟩ := hs.subset hx
    have hp : old (φ p) = p := hold ▸ hj' p
    have hd := (h₁.contMDiffAt (old.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    let A : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) φ p
    let B : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) old (φ p)
    have hBA : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : K → M) p = B.comp A := by
      rw [show (Subtype.val : K → M) = old ∘ φ from funext fun q => (hold ▸ hj' q).symm]
      exact mfderiv_comp p hd ((h.isLocalDiffeomorph p).contMDiffAt.mdifferentiableAt (by simp))
    obtain ⟨v, rfl⟩ : ∃ v', A v' = v :=
      ((h.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).surjective v
    obtain ⟨w, rfl⟩ : ∃ w', A w' = w :=
      ((h.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).surjective w
    refine Eq.trans ?_ (hiso p v w).symm
    let G : M → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := fun q => g.inner q
    show G (old (φ p)) (B (A v)) (B (A w)) = G p _ _
    rw [hp]
    exact congrArg (fun L : Space 3 →L[ℝ] Space 3 => G p (L v) (L w)) hBA.symm

/-- **The volume does not grow** when balls are glued in that have at most the volumes of the inner
halves of their necks. -/
theorem volumeMeasure_le_of_isCapped [CompactSpace M] [CompactSpace N] [MeasurableSpace M]
    [BorelSpace M] [MeasurableSpace N] [BorelSpace N] (h : IsCapped ρ e φ c)
    (hiso : ∀ (p : K) (v w : TangentSpace (𝓡 3) p),
      g'.inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p v) (mfderiv (𝓡 3) (𝓡 3) φ p w) =
        g.inner p (mfderiv (𝓡 3) (𝓡 3) Subtype.val p v) (mfderiv (𝓡 3) (𝓡 3) Subtype.val p w))
    (hle : ∀ i, Riemannian.volumeMeasure g' ((c i).symm '' closedBall 0 1) ≤
      Riemannian.volumeMeasure g ((e i).source ∩ e i ⁻¹' ball 0 1)) :
    Riemannian.volumeMeasure g' univ ≤ Riemannian.volumeMeasure g univ := by
  rcases isEmpty_or_nonempty N with hN | hN
  · simp [univ_eq_empty_iff.2 hN]
  obtain ⟨old, hs, ht, -, hold, -, hi⟩ := exists_old_of_isCapped h hiso
  have := ChartedSpace.secondCountable_of_sigmaCompact (Space 3) M
  have hne : ∀ i, (e i).source.Nonempty := fun i => by
    obtain ⟨v, hv⟩ := exists_norm_eq (Space 3) (zero_le_one (α := ℝ))
    refine ⟨_, (e i).map_target (x := v) ?_⟩
    rw [h.neck_target]
    exact ⟨by simpa [hv] using h.one_lt, by simpa [hv] using inv_lt_one_of_one_lt₀ h.one_lt⟩
  have := h.neck_disjoint.countable_of_isOpen_disjoint (fun i => (e i).open_source) hne
  have hK : Riemannian.volumeMeasure g' (range φ) = Riemannian.volumeMeasure g K := by
    have hmap : (((Riemannian.volumeMeasure g).restrict old.target).map old.symm) univ =
        ((Riemannian.volumeMeasure g').restrict old.source) univ :=
      congrArg (fun μ : Measure N => μ univ)
        (Global.map_restrict_volumeMeasure (g := g') (h := g) hold hi)
    rw [Measure.map_apply_of_aemeasurable (old.continuousOn_symm.aemeasurable
      old.open_target.measurableSet) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, hs, ht] at hmap
    exact hmap.symm
  have hU : ∀ i, IsOpen ((e i).source ∩ e i ⁻¹' ball 0 1) := fun i =>
    (e i).isOpen_inter_preimage isOpen_ball
  have hr : MeasurableSet (range φ) := hs ▸ old.open_source.measurableSet
  rw [← measure_add_measure_compl hr, hK, ← compl_iUnion_eq_range h, compl_compl]
  refine (add_le_add le_rfl ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hle))).trans ?_
  rw [← measure_iUnion (fun i k hik => (h.neck_disjoint hik).mono inter_subset_left
    inter_subset_left) fun i => (hU i).measurableSet, ← measure_union (disjoint_iUnion_right.2
      fun i => ?_) (MeasurableSet.iUnion fun i => (hU i).measurableSet)]
  · exact measure_mono (subset_univ _)
  · exact disjoint_left.2 fun x hxK hx =>
      ((h.neck_inter i x hx.1).1 hxK).not_gt (mem_ball_zero_iff.1 hx.2)

end Old

end Links5
