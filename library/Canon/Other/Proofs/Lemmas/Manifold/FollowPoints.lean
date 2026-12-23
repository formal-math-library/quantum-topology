import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Finitely many points followed along short curves

Finitely many points of a manifold without boundary, each with a smooth curve leaving it, are
followed for a short time by one smooth family of diffeomorphisms that starts at the identity: in
a ball around each point a bump times a short vector carries it along.

## Main results

* `Canon.exists_family_follow_points`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A smooth map into the ball of radius `κ` around the origin that fixes the short vectors. -/
lemma exists_clip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 < κ) : ∃ c : E → E, ContDiff ℝ ∞ c ∧
      (∀ v, ‖c v‖ ≤ κ) ∧ c 0 = 0 ∧ ∀ v, ‖v‖ ≤ κ / 2 → c v = v := by
  let b : ContDiffBump (0 : E) := ⟨κ / 2, κ, half_pos hκ, half_lt_self hκ⟩
  refine ⟨fun v ↦ b v • v, b.contDiff.smul contDiff_id, fun v ↦ ?_, smul_zero _, fun v hv ↦ ?_⟩
    <;> dsimp only
  · rcases lt_or_ge ‖v‖ κ with h | h
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h.le
    · rw [b.zero_of_le_dist (x := v) (by rwa [dist_zero_right]), zero_smul, norm_zero]
      exact hκ.le
  · rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv), one_smul]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A family of diffeomorphisms of the space, indexed by a vector and supported in one ball, that
carries the origin to each short vector. -/
lemma exists_push_origin : ∃ (κ : ℝ) (g : E → E → E), 0 < κ ∧
    ContDiff ℝ ∞ (uncurry g) ∧ (∀ v, Bijective (g v)) ∧
    (∀ v q, Bijective (fderiv ℝ (g v) q)) ∧ (∀ q, g 0 q = q) ∧
    (∀ v, ‖v‖ ≤ κ → g v 0 = v) ∧ ∀ v q, q ∉ Metric.closedBall (0 : E) 2 → g v q = q := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((b.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  let κ : ℝ := 1 / (2 * (|C| + 1))
  have hκ : 0 < κ := by positivity
  obtain ⟨c, hc, hcn, hc0, hcid⟩ := exists_clip (E := E) hκ
  let g : E → E → E := fun v q ↦ q + b q • c v
  have hg : ContDiff ℝ ∞ (uncurry g) :=
    contDiff_snd.add ((b.contDiff.comp contDiff_snd).smul (hc.comp contDiff_fst))
  have hinv : ∀ v, ∃ u : E → E, ContDiff ℝ ∞ u ∧ (∀ q, u (g v q) = q) ∧ ∀ q, g v (u q) = q := by
    intro v
    have hX : ContDiff ℝ ∞ fun q ↦ b q • c v := b.contDiff.smul contDiff_const
    obtain ⟨T, U, -, hU, hUT, hTU, -, hT1, -⟩ := exists_displacement_isotopy hX fun q ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const
        (b.contDiffAt (n := ⊤) |>.differentiableAt (by simp)),
        ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ b q‖ * ‖c v‖ ≤ (|C| + 1) * κ :=
            mul_le_mul ((hC q).trans (by linarith [le_abs_self C])) (hcn v) (norm_nonneg _)
              (by positivity)
        _ = ((1 / 2 : NNReal) : ℝ) := by simp only [κ]; push_cast; field_simp
    exact ⟨U 1, hU.comp (contDiff_const.prodMk contDiff_id),
      fun q ↦ (congrArg (U 1) (hT1 q).symm).trans (hUT 1 q),
      fun q ↦ ((hT1 (U 1 q)).symm.trans (hTU 1 q) :)⟩
  refine ⟨κ / 2, g, half_pos hκ, hg, fun v ↦ ?_, fun v q ↦ ?_, fun q ↦ by simp [g, hc0],
    fun v hv ↦ ?_, fun v q hq ↦ ?_⟩
  · obtain ⟨u, -, hl, hr⟩ := hinv v
    exact ⟨LeftInverse.injective hl, RightInverse.surjective hr⟩
  · obtain ⟨u, hu, hl, -⟩ := hinv v
    have hgv : ContDiff ℝ ∞ (g v) := hg.comp (contDiff_const.prodMk contDiff_id)
    have h := fderiv_comp q (hu.differentiable (by simp) (g v q)) (hgv.differentiable (by simp) q)
    rw [show u ∘ g v = id from funext hl, fderiv_id] at h
    have hi : Injective (fderiv ℝ (g v) q) := fun a a' e ↦
      (DFunLike.congr_fun h a).trans ((congrArg _ e).trans (DFunLike.congr_fun h a').symm)
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (g v) q).toLinearMap)).1 hi⟩
  · simp only [g, zero_add, hcid v hv]
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul]
  · simp [g, b.zero_of_le_dist (x := q) (le_of_lt (not_le.1 hq))]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A copy of the space around a point inside a given open set. -/
lemma exists_ball_embedding {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ e : E → M, IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e ∧
      (∀ q, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q)) ∧ e 0 = x ∧ range e ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    ((chartAt E x).symm.isOpen_inter_preimage hU) (chartAt E x x)
    ⟨mem_chart_target E x, by
      show (chartAt E x).symm (chartAt E x x) ∈ U
      rwa [(chartAt E x).left_inv (mem_chart_source E x)]⟩
  let e := (OpenPartialHomeomorph.univBall (chartAt E x x) r).trans (chartAt E x).symm
  have hbs : ∀ q, OpenPartialHomeomorph.univBall (chartAt E x x) r q ∈
      (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' U := fun q => hball (by
    rw [← OpenPartialHomeomorph.univBall_target (chartAt E x x) hr]
    exact OpenPartialHomeomorph.map_source _ (by simp))
  have hes : e.source = univ := eq_univ_of_forall fun q => ⟨by simp, (hbs q).1⟩
  have hdiff : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) := by
    refine OpenPartialHomeomorph.MDifferentiable.trans ⟨?_, ?_⟩
      (mdifferentiable_chart x).symm
    · exact (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.mdifferentiable
        (by simp) |>.mdifferentiableOn
    · rw [OpenPartialHomeomorph.univBall_target _ hr]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) |>.contMDiffOn
        |>.mdifferentiableOn (by simp)
  refine ⟨e, e.isOpenEmbedding hes, contMDiffOn_chart_symm.comp_contMDiff
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff fun q => (hbs q).1,
    fun q => hdiff.mfderiv_bijective (by simp [hes]), by simp [e], ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (hbs q).2

variable {ι : Type*} [Finite ι] {p : ι → M}

/-- Finitely many points are followed along short curves by a smooth family of bijections with
bijective differentials, over the interval, that starts at the identity. -/
theorem exists_family_follow_points (hp : Injective p) {γ : ι → ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ (γ i) (Icc 0 ε)) (h0 : ∀ i, γ i 0 = p i) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ f : M × Icc (0 : ℝ) 1 → M,
      ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ f ∧
      (∀ a, Bijective fun x => f (x, a)) ∧
      (∀ a x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => f (y, a)) x)) ∧
      (∀ x, f (x, 0) = x) ∧ ∀ i a, f (p i, a) = γ i (δ * (a : ℝ)) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨κ, g, hκ, hg, hgb, hgd, hgz, hg0, hgC⟩ := exists_push_origin (E := E)
  have hne : ∀ i, p i ∈ (p '' {j | j ≠ i})ᶜ := fun i ⟨j, hj, e⟩ => hj (hp e)
  choose e heo hes hed he0 her using fun i =>
    exists_ball_embedding (E := E) ((((Set.toFinite _).image p).isClosed).isOpen_compl) (hne i)
  have hC : ∀ i, IsClosed (e i '' Metric.closedBall 0 2) := fun i =>
    ((isCompact_closedBall _ _).image (heo i).continuous).isClosed
  have hfar : ∀ i j, j ≠ i → p j ∉ e i '' Metric.closedBall 0 2 := fun i j hj h =>
    her i (image_subset_range _ _ h) ⟨j, hj, rfl⟩
  -- short times keep each curve in its ball and outside the others
  have hs : ∀ i, ∀ᶠ z in 𝓝[Icc 0 ε] (0 : ℝ), γ i z ∈ e i '' Metric.ball 0 κ ∧
      ∀ j, j ≠ i → γ i z ∉ e j '' Metric.closedBall 0 2 := fun i => by
    have hc : Tendsto (γ i) (𝓝[Icc 0 ε] 0) (𝓝 (p i)) := h0 i ▸
      (hγ i 0 (left_mem_Icc.2 hε.le)).continuousWithinAt
    refine (hc.eventually (((heo i).isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self hκ, he0 i⟩)).and (eventually_all.2 fun j => ?_)
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact (hc.eventually ((hC j).isOpen_compl.mem_nhds (hfar j i (Ne.symm hj)))).mono
        fun _ h _ => h
  obtain ⟨τ, hτ, hτs⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_all.2 hs)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hτ hε)] with δ hδ
  have hmem : ∀ a : Icc (0 : ℝ) 1, δ * (a : ℝ) ∈ Icc 0 ε := fun a =>
    ⟨mul_nonneg hδ.1.le a.2.1, by nlinarith [a.2.2, hδ.1, hδ.2, min_le_right τ ε]⟩
  have hshort : ∀ i (a : Icc (0 : ℝ) 1), γ i (δ * (a : ℝ)) ∈ e i '' Metric.ball 0 κ ∧
      ∀ j, j ≠ i → γ i (δ * (a : ℝ)) ∉ e j '' Metric.closedBall 0 2 := fun i a =>
    hτs ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hmem a).1]
      nlinarith [a.2.1, a.2.2, hδ.1, hδ.2, min_le_left τ ε], hmem a⟩ i
  let v : ι → Icc (0 : ℝ) 1 → E := fun i a => invFun (e i) (γ i (δ * (a : ℝ)))
  have hv : ∀ i, ContMDiff (𝓡∂ 1) 𝓘(ℝ, E) ∞ (v i) := fun i => by
    have hinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (invFun (e i)) (range (e i)) := by
      refine contMDiffOn_of_rightInvOn isOpen_univ (heo i).isOpen_range (hes i).contMDiffOn ?_
        (fun _ _ => mem_univ _) (fun y hy => invFun_eq hy) fun y _ => hed i _
      refine (continuousOn_open_iff (heo i).isOpen_range).2 fun W hW => ?_
      rw [show range (e i) ∩ invFun (e i) ⁻¹' W = e i '' W by
        ext y
        refine ⟨fun ⟨hy, hyW⟩ => ⟨_, hyW, invFun_eq hy⟩, ?_⟩
        rintro ⟨q, hq, rfl⟩
        exact ⟨mem_range_self q, by rwa [mem_preimage, leftInverse_invFun (heo i).injective q]⟩]
      exact (heo i).isOpenMap W hW
    exact hinv.comp_contMDiff ((hγ i).comp_contMDiff
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc) hmem)
      fun a => image_subset_range _ _ (hshort i a).1
  have hev : ∀ i a, ‖v i a‖ ≤ κ ∧ e i (v i a) = γ i (δ * (a : ℝ)) := fun i a => by
    obtain ⟨q, hq, hq'⟩ := (hshort i a).1
    rw [show v i a = q by simp only [v, ← hq']; exact leftInverse_invFun (heo i).injective q]
    exact ⟨(mem_ball_zero_iff.1 hq).le, hq'⟩
  have hzero : ∀ i, v i 0 = 0 := fun i => by
    show invFun (e i) (γ i (δ * ((0 : Icc (0 : ℝ) 1) : ℝ))) = 0
    rw [Icc.coe_zero, mul_zero, h0, ← he0 i]
    exact leftInverse_invFun (heo i).injective 0
  choose Φ hΦs hΦe hΦid hΦout using fun i =>
    exists_diffeomorph_extend (P := E) (heo i) (hes i) (hed i)
      (show ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun q : E × E => g q.1 q.2 from
        hg.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
      hgb (fun s q => by rw [mfderiv_eq_fderiv]; exact hgd s q) (isCompact_closedBall (0 : E) 2) hgC
  suffices h : ∀ s : Finset ι, ∃ f : M × Icc (0 : ℝ) 1 → M,
      ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ f ∧
      (∀ a, Bijective fun x => f (x, a)) ∧
      (∀ a x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => f (y, a)) x)) ∧
      (∀ x, f (x, 0) = x) ∧ (∀ i ∈ s, ∀ a, f (p i, a) = γ i (δ * (a : ℝ))) ∧
      ∀ i ∉ s, ∀ a, f (p i, a) = p i by
    obtain ⟨f, hf, hb, hd, h00, hin, -⟩ := h Finset.univ
    exact ⟨f, hf, hb, hd, h00, fun i => hin i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    refine ⟨Prod.fst, contMDiff_fst, fun a => bijective_id, fun a x => ?_, fun x => rfl,
      fun i hi => absurd hi (Finset.notMem_empty i), fun i _ a => rfl⟩
    rw [show (fun y : M => (y, a).1) = id from rfl, mfderiv_id]
    exact bijective_id
  | @insert j s hj ih =>
    obtain ⟨f, hf, hb, hd, h00, hin, hout⟩ := ih
    refine ⟨fun q => Φ j (v j q.2) (f q), (hΦs j).comp
      (((hv j).comp contMDiff_snd).prodMk hf), fun a => (Φ j (v j a)).bijective.comp (hb a),
      fun a x => ?_, fun x => ?_, fun i hi a => ?_, fun i hi a => ?_⟩
    · have hfa : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun y => f (y, a) :=
        hf.comp (contMDiff_id.prodMk contMDiff_const)
      rw [show (fun y => Φ j (v j (y, a).2) (f (y, a))) = (Φ j (v j a)) ∘ fun y => f (y, a)
        from rfl,
        mfderiv_comp x ((Φ j (v j a)).mdifferentiable (by simp) _)
          (hfa.mdifferentiableAt (by simp))]
      exact (((Φ j (v j a)).mfderivToContinuousLinearEquiv (by simp) _).bijective).comp (hd a x)
    · show Φ j (v j 0) (f (x, 0)) = x
      rw [hzero, h00]
      exact hΦid j 0 (funext hgz) x
    · rcases Finset.mem_insert.1 hi with rfl | hi'
      · show Φ i (v i a) (f (p i, a)) = _
        rw [hout i hj, ← he0 i, hΦe, hg0 _ (hev i a).1, (hev i a).2]
      · show Φ j (v j a) (f (p i, a)) = _
        rw [hin i hi']
        exact hΦout j _ _ ((hshort i a).2 j fun e => hj (e ▸ hi'))
    · rw [Finset.mem_insert, not_or] at hi
      show Φ j (v j a) (f (p i, a)) = _
      rw [hout i hi.2]
      exact hΦout j _ _ (hfar j i hi.1)

end

end Canon

end
