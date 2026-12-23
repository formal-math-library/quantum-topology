/-
The ends of the lines of fields that are different near the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePrimitive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsCollar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Rotations
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# The ends of lines at the zeros of a plug

We change the field of a Heegaard plug in small balls about its zeros, so that the time still grows
and the planes of the lines that begin or end at the zeros stay invariant. Then a line that begins
or ends at a zero does so in its plane. It leaves the plane where a line of a point of the curve
does, and the integral of the one-form is the same for both.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.IsEnd`: the end of a line.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_forall_isEnd`: lines end in the planes.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The distance from the plane of a chart, and its growth along an exact field. -/
private theorem exists_distance [T2Space M] {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (hs : closedBall 0 (1 / 2) ⊆ f.source)
    (G : ExactField o) : ∃ Y D : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Y ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D ∧ (∀ {γ : ℝ → M}, G.IsTrajectory γ → ∀ t,
        HasDerivAt (fun t => Y (γ t)) (D (γ t)) t) ∧ ∀ p ∈ ball (0 : ℂ × ℝ) (1 / 3), Y (f p) = p.2 ∧
          ∀ q : ℂ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p q = G.vector (G.field (f p)) (f p) →
            D (f p) = q.2 := by
  let χ : ContDiffBump (0 : ℂ × ℝ) := ⟨1 / 3, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨Y, hY, hYf, -⟩ := hf.exists_contMDiff (g := fun p => χ p * p.2)
    (χ.contDiff.mul contDiff_snd).contMDiff.contMDiffOn (isCompact_closedBall 0 (1 / 2)) hs
    fun p hp => by
      rw [χ.zero_of_le_dist (le_of_not_ge fun h => hp.2 h), zero_mul]
  have hD := (isSmoothForm_differential hY).contMDiff_apply_vectorField G.contMDiff_vector
  refine ⟨Y, _, hY, hD, fun {γ} hγ t => ?_, fun p hp => ⟨?_, fun q hq => ?_⟩⟩
  · refine (hγ.hasDerivAt (hY.mdifferentiableAt (by simp))).congr_deriv ?_
    exact (differential_apply (hY.mdifferentiableAt (by simp)) _).symm
  · rw [hYf p (hs (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hp)),
      χ.one_of_mem_closedBall (ball_subset_closedBall hp), one_mul]
  · have hps := hs (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hp)
    have h1 : Y ∘ f =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [f.open_source.mem_nhds hps, isOpen_ball.mem_nhds hp] with q hq hq'
      exact (hYf q hq).trans (by rw [χ.one_of_mem_closedBall (ball_subset_closedBall hq'), one_mul])
    have h2 := mfderiv_comp p (hY.mdifferentiableAt (by simp) (x := f p))
      (hf.mdifferentiable.mdifferentiableAt hps)
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv, fderiv_snd] at h2
    refine (differential_apply (hY.mdifferentiableAt (by simp)) _).trans ?_
    rw [← hq]
    exact (congrArg (fun A => A q) h2).symm

/-- A line that comes from the zero lies in the plane until it leaves the flat ball. -/
private theorem exists_first_time [T2Space M] {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (hs : closedBall 0 (1 / 2) ⊆ f.source) {σ : ℝ}
    (hσ : σ * σ = 1) {G : ExactField o}
    (h1 : ∀ p ∈ f.source, p.2 = 0 → ∃ z : ℂ,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (z, (0 : ℝ)) = G.vector (G.field (f p)) (f p))
    (h2 : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), ∃ q : ℂ × ℝ,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p q = G.vector (G.field (f p)) (f p) ∧ σ * (p.2 * q.2) ≤ 0)
    {γ : ℝ → M} (hγ : G.IsTrajectory γ) (hl : Tendsto (fun t => γ (-(σ * t))) atTop (𝓝 (f 0)))
    (ht : ∃ t, γ t ∉ f.target) {R : ℝ} (hR : R ∈ Ioo 0 (1 / 3)) :
    ∃ t₀, (∀ t, σ * t ≤ σ * t₀ → ∃ q ∈ closedBall (0 : ℂ × ℝ) R, q.2 = 0 ∧ f q = γ t) ∧
      ∃ z : ℂ, ‖z‖ = R ∧ f (z, 0) = γ t₀ := by
  obtain ⟨Y, D, hY, hD, hYD, hYf⟩ := exists_distance hf hs G
  have hB : closedBall (0 : ℂ × ℝ) R ⊆ ball 0 (1 / 3) := closedBall_subset_ball hR.2
  have hBs : closedBall (0 : ℂ × ℝ) R ⊆ f.source :=
    (closedBall_subset_closedBall (by linarith [hR.2])).trans hs
  have h0 : (0 : ℂ × ℝ) ∈ f.source := hBs (mem_closedBall_self hR.1.le)
  -- the line in the direction away from the zero
  set α : ℝ → M := fun s => γ (σ * s) with hα
  have hαγ (t : ℝ) : α (σ * t) = γ t := by rw [hα]; simp only [← mul_assoc, hσ, one_mul]
  have hαc : Continuous α := hγ.continuous.comp (continuous_const.mul continuous_id)
  have hαl : Tendsto α atBot (𝓝 (f 0)) :=
    (hl.comp tendsto_neg_atBot_atTop).congr fun s => by simp [hα]
  have hy (s : ℝ) : HasDerivAt (fun s => Y (α s)) (σ * D (α s)) s := by
    refine ((hYD hγ (σ * s)).comp s ((hasDerivAt_id s).const_mul σ)).congr_deriv ?_
    rw [mul_one, mul_comm]
  -- the first time outside the ball
  have hU : IsOpen (f '' ball (0 : ℂ × ℝ) R) :=
    f.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hBs)
  have hC : IsClosed (f '' closedBall (0 : ℂ × ℝ) R) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (f.continuousOn.mono hBs)).isClosed
  set N : Set ℝ := {s | α s ∉ f '' ball 0 R} with hN
  have hNc : IsClosed N := hU.isClosed_compl.preimage hαc
  have hN0 : N.Nonempty := by
    obtain ⟨t, ht⟩ := ht
    refine ⟨σ * t, fun h => ht ?_⟩
    obtain ⟨p, hp, h⟩ := h
    rw [← hαγ, ← h]
    exact f.map_source (hBs (ball_subset_closedBall hp))
  have hNb : BddBelow N := by
    obtain ⟨s, hs⟩ := eventually_atBot.1
      (hαl.eventually (hU.mem_nhds ⟨0, mem_ball_self hR.1, rfl⟩))
    exact ⟨s, fun r hr => le_of_not_ge fun h => hr (hs r h)⟩
  set s₁ := sInf N with hs₁
  have hs₁N : s₁ ∈ N := hNc.csInf_mem hN0 hNb
  have h3 (s : ℝ) (hs : s ≤ s₁) : α s ∈ f '' closedBall 0 R := by
    have h4 : Iio s₁ ⊆ α ⁻¹' (f '' closedBall 0 R) := fun r hr =>
      image_mono ball_subset_closedBall (not_not.1 (notMem_of_lt_csInf hr hNb))
    have h5 := closure_minimal h4 (hC.preimage hαc)
    rw [closure_Iio] at h5
    exact h5 hs
  -- the line begins in the plane
  obtain ⟨s₂, hs₂, h4⟩ : ∃ s₂ ≤ s₁, ∀ s ≤ s₂, Y (α s) = 0 := by
    have h4 := ((f.continuousAt_symm (f.map_source h0)).tendsto.comp hαl)
    rw [f.left_inv h0] at h4
    obtain ⟨s₂, h5⟩ := eventually_atBot.1 (h4.eventually h2)
    have h6 : AntitoneOn (fun s => Y (α s) ^ 2) (Iic (min s₁ s₂)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun s _ => ((hy s).fun_pow 2).continuousAt.continuousWithinAt)
        (fun s _ => ((hy s).fun_pow 2).differentiableAt.differentiableWithinAt) fun s hs => ?_
      have hs' := interior_subset hs
      obtain ⟨p, hp, h7⟩ := h3 s (le_trans hs' (min_le_left _ _))
      obtain ⟨q, hq, h8⟩ := h5 s (le_trans hs' (min_le_right _ _))
      rw [Function.comp_apply, ← h7, f.left_inv (hBs hp)] at hq h8
      rw [((hy s).fun_pow 2).deriv, ← h7, (hYf p (hB hp)).1, (hYf p (hB hp)).2 q hq]
      norm_num
      linarith
    have h7 : Tendsto (fun s => Y (α s) ^ 2) atBot (𝓝 0) := by
      have h7 := ((hY.continuous.tendsto (f 0)).comp hαl).pow 2
      rwa [(hYf 0 (mem_ball_self (by norm_num))).1, Prod.snd_zero, zero_pow two_ne_zero] at h7
    refine ⟨min s₁ s₂, min_le_left _ _, fun s hs => ?_⟩
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (ge_of_tendsto h7 ?_) (sq_nonneg _))
    filter_upwards [eventually_le_atBot s] with r hr
    exact h6 (hr.trans hs) hs hr
  -- it stays there
  have h5 : ∀ s ≤ s₁, Y (α s) = 0 := by
    have h5 : ContDiffOn ℝ ∞ (fun p => D (f p)) f.source :=
      (hD.comp_contMDiffOn hf.contMDiffOn).contDiffOn
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ × ℝ) R).exists_bound_of_continuousOn
      ((h5.continuousOn_fderiv_of_isOpen f.open_source (by simp)).mono hBs)
    have h6 (p : ℂ × ℝ) (hp : p ∈ closedBall 0 R) : |D (f p)| ≤ K * |p.2| := by
      have h7 : ((p.1, 0) : ℂ × ℝ) ∈ closedBall 0 R := by
        rw [mem_closedBall_zero_iff] at hp ⊢
        exact (max_le (norm_fst_le p) (by simp)).trans hp
      obtain ⟨z, hz⟩ := h1 _ (hBs h7) rfl
      have h8 := (convex_closedBall (0 : ℂ × ℝ) R).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq => (h5.contDiffAt (f.open_source.mem_nhds (hBs hq))).differentiableAt (by simp))
        hK h7 hp
      rw [(hYf _ (hB h7)).2 _ hz, sub_zero] at h8
      refine h8.trans_eq ?_
      rw [Prod.norm_def]
      simp
    intro s hs
    rcases le_total s s₂ with h7 | h7
    · exact h4 s h7
    · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := s₂) (b := s₁) (K := K)
        (fun s _ => (hy s).continuousAt.continuousWithinAt)
        (fun s _ => (hy s).hasDerivWithinAt) (h4 s₂ le_rfl) (fun s hs => ?_) s ⟨h7, hs⟩
      obtain ⟨p, hp, h8⟩ := h3 s hs.2.le
      have h9 : |σ| = 1 := by rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
      rw [Real.norm_eq_abs, abs_mul, h9, one_mul, ← h8, (hYf p (hB hp)).1]
      exact h6 p hp
  refine ⟨σ * s₁, fun t ht => ?_, ?_⟩
  · rw [← mul_assoc, hσ, one_mul] at ht
    obtain ⟨q, hq, h6⟩ := h3 _ ht
    refine ⟨q, hq, ?_, h6.trans (hαγ t)⟩
    rw [← (hYf q (hB hq)).1, h6, h5 _ ht]
  · obtain ⟨q, hq, h6⟩ := h3 s₁ le_rfl
    have h7 : q = (q.1, 0) := Prod.ext rfl (by rw [← (hYf q (hB hq)).1, h6, h5 s₁ le_rfl])
    have h8 : ‖q‖ = ‖q.1‖ := by
      rw [h7, Prod.norm_mk, norm_zero]
      exact max_eq_left (norm_nonneg _)
    refine ⟨q.1, h8.symm.trans ((mem_closedBall_zero_iff.1 hq).antisymm (le_of_not_gt fun h =>
      hs₁N ⟨q, mem_ball_zero_iff.2 h, h6⟩)), ?_⟩
    rw [← h7, h6]

/-- The radii in the plane of a zero run along the lines of the points of the curve. -/
private theorem exists_page_eq_radius [T2Space M] [RiemannSurface S]
    (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T) (j : Fin g ⊕ Fin g)
    {τ : ℂ × ℝ → ℝ} (hτ : ContinuousAt τ 0) (hτ0 : τ 0 = (3 - zeroSign j) / 2)
    (hτW : ∀ p ∈ (Sum.elim F.lower F.upper j).source,
      F.winding (Sum.elim F.lower F.upper j p) = exp (2 * π / T * (τ p * I))) :
    ∃ R₀ > 0, (∀ p ∈ closedBall (0 : ℂ × ℝ) R₀, |τ p - τ 0| < 1 / 4) ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∃ p ∈ range (Sum.elim a b j), ∀ R ∈ Ioc 0 R₀,
        (p, τ (R * u, 0)) ∈ F.page.source ∧
          F.page (p, τ (R * u, 0)) = Sum.elim F.lower F.upper j (R * u, 0) := by
  obtain ⟨δ, R₁, P, hδ, hR₁, h⟩ : ∃ (δ R₁ : ℝ) (P : ℂ → S), 0 < δ ∧ 0 < R₁ ∧
      F.HasCollar (zeroSign j) 1 δ R₁ (Sum.elim F.lower F.upper j) (range (Sum.elim a b j)) P := by
    cases j
    exacts [F.exists_hasCollar_lower hD _ one_pos, F.exists_hasCollar_upper hD _ one_pos]
  obtain ⟨ε, hε, hετ⟩ := Metric.continuousAt_iff.1 hτ (1 / 4) (by norm_num)
  refine ⟨min R₁ (ε / 2), lt_min hR₁ (half_pos hε), fun p hp => hετ ?_, fun u hu =>
    ⟨P ((arg u / (2 * π) : ℝ) : ℂ), (h.isCollar.mem_iff _ (by rwa [ofReal_im, abs_zero])).2
      (ofReal_im _), fun R hR => ?_⟩⟩
  · rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.1 hp).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
  have h1 : flatPoint (zeroSign j) F.scale 1 R ((arg u / (2 * π) : ℝ) : ℂ) = (R * u, 0) := by
    refine Prod.ext ?_ (by simp only [flatPoint, ofReal_im, mul_zero, zero_div])
    have h2 : 2 * π * (((arg u / (2 * π) : ℝ) : ℂ).re) / (1 : ℝ) * I = arg u * I := by
      rw [ofReal_re]
      push_cast
      field_simp
    have h3 := norm_mul_exp_arg_mul_I u
    rw [hu, ofReal_one, one_mul] at h3
    rw [flatPoint, h2, h3]
  obtain ⟨h2, t, ht, h3⟩ := h.exists_page_eq ((arg u / (2 * π) : ℝ) : ℂ) R hR.1
    (hR.2.trans (min_le_left _ _)) (by rw [ofReal_im, abs_zero]; exact mul_pos hδ (pow_pos hR.1 2))
  rw [h1] at h2 h3
  have h4 : t = τ (R * u, 0) := by
    have h5 := hτW _ h2
    rw [← h3, F.winding_page _ ht] at h5
    have h6 : |τ (R * u, 0) - τ 0| < 1 / 4 := hετ (by
      rw [dist_zero_right, Prod.norm_mk, norm_mul, hu, mul_one, norm_real, norm_zero,
        Real.norm_of_nonneg hR.1.le, max_eq_left hR.1.le]
      exact hR.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε)))
    rw [hτ0] at h6
    rw [F.page_source] at ht
    have h7 := ht.2.1
    have h8 := hD.lt
    refine eq_of_exp_eq (h' := 0) (by linarith) ?_ (h5.trans (by rw [ofReal_zero, zero_add]))
    have h9 := abs_lt.1 h6
    have h10 : zeroSign j = 1 ∨ zeroSign j = -1 := by cases j <;> simp [zeroSign]
    rw [abs_lt]
    rcases h10 with h10 | h10 <;> rw [h10] at h9 <;> constructor <;>
      linarith [h7.1, h7.2, h9.1, h9.2]
  exact h4 ▸ ⟨ht, h3⟩

/-- A monotone change of the parameter in the fundamental theorem of calculus. -/
private theorem integral_eq_of_comp {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r)
    {s s' A A' l : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 r))
    (hs' : ∀ R ∈ Ioo 0 r, HasDerivAt s (s' R) R ∧ 0 ≤ σ * s' R)
    (hA : ∀ R ∈ Icc 0 r, HasDerivAt A (A' R) R) (hA' : ContinuousOn A' (Icc 0 r))
    (h : ∀ R ∈ Ioo 0 r, A' R = s' R * l (s R)) :
    IntervalIntegrable l volume (s 0) (s r) ∧ ∫ t in s 0..s r, l t = A r - A 0 := by
  have h0 : uIcc 0 r = Icc 0 r := uIcc_of_le hr.le
  have h1 : IntervalIntegrable A' volume 0 r := (h0 ▸ hA').intervalIntegrable
  have h2 : EqOn A' (fun R => (l ∘ s) R * s' R) (uIoo 0 r) := fun R hR => by
    rw [uIoo_of_le hr.le] at hR
    exact (h R hR).trans (mul_comm _ _)
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (h0 ▸ hA) h1
  rw [intervalIntegral.integral_congr_uIoo h2] at h3
  have h4 := h1.congr_uIoo h2
  rw [← h0] at hs
  have h5 : Ioo (min 0 r) (max 0 r) = Ioo 0 r := by rw [min_eq_left hr.le, max_eq_right hr.le]
  rw [← h5] at hs'
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hs'
    exact ⟨(intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hs
      (fun R hR => (hs' R hR).1) fun R hR => (hs' R hR).2).1 h4,
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hs
      (fun R hR => (hs' R hR).1) fun R hR => (hs' R hR).2).symm.trans h3⟩
  · simp only [neg_mul, one_mul, Left.nonneg_neg_iff] at hs'
    exact ⟨(intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos hs
      (fun R hR => (hs' R hR).1) fun R hR => (hs' R hR).2).1 h4,
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hs
      (fun R hR => (hs' R hR).1) fun R hR => (hs' R hR).2).symm.trans h3⟩

/-- The time grows along the radii in the plane of a zero. -/
private theorem differentiableAt_time {U : Set (ℂ × ℝ)} (hU : IsOpen U) {σ : ℝ} {τ : ℂ × ℝ → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ U) (hτ0 : ∀ p ∈ U, p ≠ 0 → 0 < σ * fderiv ℝ τ p (p.1, -2 * p.2)) {u : ℂ}
    (hu : ‖u‖ = 1) {R : ℝ} (hs : ((R * u, 0) : ℂ × ℝ) ∈ U) :
    DifferentiableAt ℝ (fun R : ℝ => τ (R * u, 0)) R ∧
      (0 < R → 0 < σ * deriv (fun R : ℝ => τ (R * u, 0)) R) := by
  have h1 : HasDerivAt (fun R : ℝ => R * u) u R := by
    simpa using ((hasDerivAt_id R).ofReal_comp).mul_const u
  have h2 := ((hτ.contDiffAt (hU.mem_nhds hs)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt R (h1.prodMk (hasDerivAt_const R (0 : ℝ)))
  refine ⟨h2.differentiableAt, fun hR => ?_⟩
  have h3 : ((R * u, -2 * 0) : ℂ × ℝ) = R • ((u, 0) : ℂ × ℝ) := by simp
  have h4 := hτ0 _ hs fun h => by
    have h5 := congrArg (fun p => ‖p.1‖) h
    simp only [norm_mul, hu, mul_one, norm_real, Prod.fst_zero, norm_zero, norm_eq_zero] at h5
    exact hR.ne' h5
  rw [h3, map_smul, smul_eq_mul, mul_left_comm] at h4
  exact h2.deriv ▸ (mul_pos_iff_of_pos_left hR).1 h4

/-- The integral of the one-form over a line of the pages that is a radius in the plane of a zero.
-/
private theorem linePart_eq (F : PlugField o ι a b c thin T L)
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : ℂ × ℝ → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ f.source)
    (hτ0 : ∀ p ∈ f.source, p ≠ 0 → 0 < σ * fderiv ℝ τ p (p.1, -2 * p.2)) {B : ℂ → ℝ}
    (hB : ContDiffOn ℝ ∞ B (ball 0 1))
    (hBF : ∀ w ∈ ball 0 1, IsPrimitiveAt F.form (fun w : ℂ => f (w, 0)) B w)
    {u : ℂ} (hu : ‖u‖ = 1) {p : S} (h : ∀ R ∈ Ioc 0 r, (p, τ (R * u, 0)) ∈ F.page.source ∧
      F.page (p, τ (R * u, 0)) = f (R * u, 0)) (hs : ∀ R ∈ Icc 0 r, ((R * u, 0) : ℂ × ℝ) ∈ f.source)
    (hr : 0 < r) (hr' : r < 1) :
    IntervalIntegrable (F.lineDensity p) volume (τ 0) (τ (r * u, 0)) ∧
      F.linePart (τ 0) (τ (r * u, 0)) p = B (r * u) - B 0 := by
  have h1 (R : ℝ) : HasDerivAt (fun R : ℝ => R * u) u R := by
    simpa using ((hasDerivAt_id R).ofReal_comp).mul_const u
  have h2 (R : ℝ) (hR : R ∈ Icc 0 r) : (R * u : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg hR.1]
    exact hR.2.trans_lt hr'
  have h3 (R : ℝ) (hR : R ∈ Icc 0 r) := differentiableAt_time f.open_source hτ hτ0 hu (hs R hR)
  have h4 (R : ℝ) (hR : R ∈ Icc 0 r) :
      HasDerivAt (fun R : ℝ => B (R * u)) (fderiv ℝ B (R * u) u) R :=
    ((hB.contDiffAt (isOpen_ball.mem_nhds (h2 R hR))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt R (h1 R)
  have h5 : ContinuousOn (fun R : ℝ => fderiv ℝ B (R * u) u) (Icc 0 r) :=
    ((hB.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp
      (continuous_ofReal.mul continuous_const).continuousOn h2).clm_apply continuousOn_const
  have h6 := integral_eq_of_comp (l := F.lineDensity p) hσ hr
    (fun R hR => (h3 R hR).1.continuousAt.continuousWithinAt)
    (fun R hR => ⟨(h3 R (Ioo_subset_Icc_self hR)).1.hasDerivAt,
      ((h3 R (Ioo_subset_Icc_self hR)).2 hR.1).le⟩) h4 h5 fun R hR => ?_
  · simp only [ofReal_zero, zero_mul] at h6
    exact h6
  · have hR' := Ioo_subset_Icc_self hR
    have h6 := (hBF _ (h2 R hR')).comp (φ := fun R : ℝ => R * u) (h1 R).differentiableAt
    have h7 : (fun w : ℂ => f (w, 0)) ∘ (fun R : ℝ => R * u) =ᶠ[𝓝 R]
        fun R => F.page (p, τ (R * u, 0)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hR] with r hr using (h r ⟨hr.1, hr.2.le⟩).2.symm
    exact (h4 R hR').deriv.symm.trans ((h6.congr h7).deriv_eq (s := fun R => τ (R * u, 0))
      (h3 R hR').1 (h R ⟨hR.1, hR.2.le⟩).1)

/-- The value of a one-form on the field is continuous. -/
theorem ExactField.continuous_apply_field (G : ExactField o)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 3) η) :
    Continuous fun x => η x fun _ => G.vector (G.field x) x := by
  simpa only [Matrix.vec_single_eq_const] using
    (hη.contMDiff_apply_vectorField G.contMDiff_vector).continuous

/-- The integral of a one-form over a line that comes from a zero in its plane. -/
private theorem tendsto_integral {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 3) η) {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) {σ : ℝ} (hσ : σ * σ = 1) {B : ℂ → ℝ}
    (hB : ∀ w ∈ ball 0 1, IsPrimitiveAt η (fun w : ℂ => f (w, 0)) B w) {G : ExactField o}
    (h1 : ∀ p ∈ f.source, p.2 = 0 → ∃ z : ℂ,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (z, (0 : ℝ)) = G.vector (G.field (f p)) (f p)) {γ : ℝ → M}
    (hγ : G.IsTrajectory γ) (hl : Tendsto (fun t => γ (-(σ * t))) atTop (𝓝 (f 0))) {t₀ R : ℝ}
    (hR : R < 1) (hRs : closedBall 0 R ⊆ f.source)
    (ht : ∀ t, σ * t ≤ σ * t₀ → ∃ q ∈ closedBall (0 : ℂ × ℝ) R, q.2 = 0 ∧ f q = γ t) {z : ℂ}
    (hz : f (z, 0) = γ t₀) (hzR : ‖z‖ = R) :
    Tendsto (fun t => ∫ x in (-(σ * t))..t₀, η (γ x) fun _ => G.vector (G.field (γ x)) (γ x))
      atTop (𝓝 (B z - B 0)) := by
  have h0 : (0 : ℂ × ℝ) ∈ f.source := hRs (mem_closedBall_self (hzR ▸ norm_nonneg z))
  have hzs : (z, (0 : ℝ)) ∈ f.source := hRs (by
    rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg z), hzR])
  have h2 (x : ℝ) (hx : σ * x ≤ σ * t₀) : HasDerivAt (fun x => B (f.symm (γ x)).1)
      (η (γ x) fun _ => G.vector (G.field (γ x)) (γ x)) x := by
    obtain ⟨⟨w, s⟩, hq, hs, hqx⟩ := ht x hx
    obtain rfl : s = 0 := hs
    obtain ⟨v, hv⟩ := h1 _ (hRs hq) rfl
    have hw : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
      ((norm_fst_le (w, (0 : ℝ))).trans_lt ((mem_closedBall_zero_iff.1 hq).trans_lt hR))
    have h3 := hf.mdifferentiable.mdifferentiableAt (hRs hq)
    have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => B (f.symm y).1) (f (w, 0)) := by
      have h4 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (fun p => B p.1) (f.symm (f (w, 0))) := by
        rw [f.left_inv (hRs hq)]
        exact ((hB _ hw).2.1.comp (w, (0 : ℝ)) differentiableAt_fst).mdifferentiableAt
      exact h4.comp _ (hf.mdifferentiable.mdifferentiableAt_symm (f.map_source (hRs hq)))
    have h5 := mfderiv_comp (w, (0 : ℝ)) h4 h3
    have h6 : (fun y => B (f.symm y).1) ∘ f =ᶠ[𝓝 (w, 0)] fun p => B p.1 := by
      filter_upwards [f.open_source.mem_nhds (hRs hq)] with p hp
      rw [Function.comp_apply, f.left_inv hp]
    rw [h6.mfderiv_eq, mfderiv_eq_fderiv] at h5
    have h7 : fderiv ℝ (fun p : ℂ × ℝ => B p.1) (w, 0) (v, 0) = fderiv ℝ B w v :=
      congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A (v, 0)) (HasFDerivAt.comp (w, (0 : ℝ))
        (f := Prod.fst) (hB _ hw).2.1.hasFDerivAt hasFDerivAt_fst).fderiv
    refine (hγ.hasDerivAt (hqx ▸ h4)).congr_deriv ?_
    rw [← hqx, ← hv]
    refine (congrArg (fun A => A (v, (0 : ℝ))) h5).symm.trans
      (h7.trans (((hB _ hw).2.2 v).trans (congrArg (η (f (w, 0))) (funext fun _ => ?_))))
    have h8 : HasFDerivAt (fun w : ℂ => (w, (0 : ℝ))) (.inl ℝ ℂ ℝ) w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const 0 w)
    exact congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
      (h3.hasMFDerivAt.comp w h8.hasMFDerivAt).mfderiv
  have h3 := (G.continuous_apply_field hη).comp hγ.continuous
  have h4 : ∀ᶠ t in atTop, B z - B (f.symm (γ (-(σ * t)))).1 =
      ∫ x in (-(σ * t))..t₀, η (γ x) fun _ => G.vector (G.field (γ x)) (γ x) := by
    filter_upwards [eventually_ge_atTop (-(σ * t₀))] with t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => h2 x ?_)
      (h3.intervalIntegrable _ _), ← hz, f.left_inv hzs]
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · rw [uIcc_of_le (by linarith)] at hx
      linarith [hx.2]
    · rw [uIcc_of_ge (by linarith)] at hx
      linarith [hx.1]
  refine Tendsto.congr' h4 (tendsto_const_nhds.sub ?_)
  have h5 := (f.continuousAt_symm (f.map_source h0)).tendsto.comp hl
  rw [f.left_inv h0] at h5
  exact (hB 0 (mem_ball_self one_pos)).2.1.continuousAt.tendsto.comp
    ((continuous_fst.tendsto _).comp h5)

/-- Up to the time `t₀` the trajectory `γ` of `G` lies in the plane of the zero `j`, where it begins
or ends. Then it meets the line of the point `p` of the curve at the time `s` of the plug. The
integral of the one-form over this part of `γ` is that over the line of `p`. -/
structure PlugField.IsEnd (F : PlugField o ι a b c thin T L) (G : ExactField o) (γ : ℝ → M)
    (j : Fin g ⊕ Fin g) (t₀ s : ℝ) (p : S) : Prop where
  mem_range : p ∈ range (Sum.elim a b j)
  mem_source : (p, s) ∈ F.page.source
  apply_eq : γ t₀ = F.page (p, s)
  exists_eq (t : ℝ) (ht : zeroSign j * t ≤ zeroSign j * t₀) :
    ∃ q ∈ (Sum.elim F.lower F.upper j).source, q.2 = 0 ∧ Sum.elim F.lower F.upper j q = γ t
  intervalIntegrable : IntervalIntegrable (F.lineDensity p) volume ((3 - zeroSign j) / 2) s
  tendsto_integral : Tendsto (fun t => ∫ x in (-(zeroSign j * t))..t₀,
    F.form (γ x) fun _ => G.vector (G.field (γ x)) (γ x)) atTop
      (𝓝 (F.linePart ((3 - zeroSign j) / 2) s p))

/-- The ends of the lines at one zero. -/
private theorem exists_forall_isEnd_of_eq [T2Space M] [RiemannSurface S]
    (hD : IsPlugDiagram a b c T) {F : PlugField o ι a b c thin T L} {j : Fin g ⊕ Fin g}
    {τ : ℂ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (Sum.elim F.lower F.upper j).source)
    (hτ0 : τ 0 = (3 - zeroSign j) / 2) (hτW : ∀ p ∈ (Sum.elim F.lower F.upper j).source,
      F.winding (Sum.elim F.lower F.upper j p) = exp (2 * π / T * (τ p * I)) ∧
        (p ≠ 0 → 0 < zeroSign j * fderiv ℝ τ p (p.1, -2 * p.2))) :
    ∃ κ > 0, ∀ (G : ExactField o) (u v : M → ℝ) (r μ : ℝ),
      F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ → ∀ γ : ℝ → M, G.IsTrajectory γ →
        Tendsto (fun t => γ (-(zeroSign j * t))) atTop (𝓝 (Sum.elim F.lower F.upper j 0)) →
        (∃ t, γ t ∉ (Sum.elim F.lower F.upper j).target) → ∃ t₀ s p, F.IsEnd G γ j t₀ s p ∧
          zeroSign j * (s - (3 - zeroSign j) / 2) ∈ Ico κ (1 / 4) := by
  set f := Sum.elim F.lower F.upper j
  have hf : F.IsFlatZero (zeroSign j) F.scale f := F.isFlatZero j
  have hσ : zeroSign j = 1 ∨ zeroSign j = -1 := by cases j <;> simp [zeroSign]
  have hs := hf.closedBall_subset
  have h0 : (0 : ℂ × ℝ) ∈ f.source := hs (mem_closedBall_self (by norm_num))
  obtain ⟨R₀, hR₀, hτR, hp⟩ := exists_page_eq_radius F hD j
    (hτ.continuousOn.continuousAt (f.open_source.mem_nhds h0)) hτ0 fun p hp => (hτW p hp).1
  obtain ⟨B, hB, hBF⟩ := hf.exists_isPrimitiveAt
  obtain ⟨R, hR, hRR₀⟩ : ∃ R ∈ Ioo (0 : ℝ) (1 / 3), R ≤ R₀ :=
    ⟨min R₀ (1 / 4), ⟨lt_min hR₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      min_le_left _ _⟩
  have hRs : closedBall 0 R ⊆ f.source :=
    (closedBall_subset_closedBall (by linarith [hR.2])).trans hs
  have h1 {z : ℂ} (hz : ‖z‖ ≤ R) : ((z, 0) : ℂ × ℝ) ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_zero]
    exact max_le hz hR.1.le
  have h2 {u : ℂ} (hu : ‖u‖ = 1) (r : ℝ) (hr : r ∈ Icc 0 R) : ((r * u, 0) : ℂ × ℝ) ∈ f.source :=
    hRs (h1 (by rw [norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg hr.1]; exact hr.2))
  have h3 {z : ℂ} (hz : ‖z‖ = R) : ‖z / R‖ = 1 ∧ R * (z / R) = z := by
    have h3 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.1.ne'
    exact ⟨by rw [norm_div, hz, norm_real, Real.norm_of_nonneg hR.1.le, div_self hR.1.ne'],
      mul_div_cancel₀ z h3⟩
  -- the time on the circle
  have h4 (z : ℂ) (hz : ‖z‖ = R) : 0 < zeroSign j * (τ (z, 0) - τ 0) := by
    obtain ⟨hu, hzu⟩ := h3 hz
    have h5 (r : ℝ) (hr : r ∈ Icc 0 R) :=
      differentiableAt_time f.open_source hτ (fun p hp => (hτW p hp).2) hu (h2 hu r hr)
    have h6 := strictMonoOn_of_deriv_pos (convex_Icc 0 R)
      (f := fun r : ℝ => zeroSign j * τ (r * (z / R), 0))
      (fun r hr => ((h5 r hr).1.const_mul _).continuousAt.continuousWithinAt) fun r hr => by
        rw [interior_Icc] at hr
        rw [deriv_const_mul _ (h5 r (Ioo_subset_Icc_self hr)).1]
        exact (h5 r (Ioo_subset_Icc_self hr)).2 hr.1
    have h7 := h6 (left_mem_Icc.2 hR.1.le) (right_mem_Icc.2 hR.1.le) hR.1
    simp only [hzu, ofReal_zero, zero_mul] at h7
    rw [mul_sub]
    exact sub_pos.2 h7
  obtain ⟨z₀, hz₀, h5⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMinOn
    (f := fun z => zeroSign j * (τ (z, 0) - τ 0)) ⟨R, by simp [abs_of_pos hR.1]⟩
    (continuousOn_const.mul ((hτ.continuousOn.comp (by fun_prop) fun z hz =>
      hRs (h1 (mem_sphere_zero_iff_norm.1 hz).le)).sub continuousOn_const))
  refine ⟨_, h4 z₀ (mem_sphere_zero_iff_norm.1 hz₀), fun G u v r μ h γ hγ hl ht => ?_⟩
  have hσ' : zeroSign j * zeroSign j = 1 := mul_self_eq_one_iff.2 hσ
  obtain ⟨t₀, h6, z, hz, hz'⟩ := exists_first_time hf.isSmoothChart hs hσ' (h.exists_mfderiv_eq j)
    (h.eventually_le j) hγ hl ht hR
  obtain ⟨hu, hzu⟩ := h3 hz
  obtain ⟨p, hp, hpR⟩ := hp _ hu
  have h7 := linePart_eq F hσ hτ (fun p hp => (hτW p hp).2) hB hBF hu
    (fun r hr => hpR r ⟨hr.1, hr.2.trans hRR₀⟩) (h2 hu) hR.1 (by linarith [hR.2])
  have h8 := hpR R ⟨hR.1, hRR₀⟩
  rw [hzu] at h7 h8
  rw [hτ0] at h7
  refine ⟨t₀, τ (z, 0), p, ⟨hp, h8.1, hz'.symm.trans h8.2.symm, fun t ht => ?_, h7.1, ?_⟩, ?_, ?_⟩
  · obtain ⟨q, hq, h9⟩ := h6 t ht
    exact ⟨q, hRs hq, h9⟩
  · rw [h7.2]
    exact tendsto_integral F.isSmoothForm hf.isSmoothChart hσ' hBF (h.exists_mfderiv_eq j) hγ hl
      (by linarith [hR.2]) hRs h6 hz' hz
  · rw [← hτ0]
    exact h5 (mem_sphere_zero_iff_norm.2 hz)
  · have h9 := hτR (z, 0) (closedBall_subset_closedBall hRR₀ (h1 hz.le))
    rw [← hτ0]
    refine (le_abs_self _).trans_lt ?_
    rwa [abs_mul, (abs_eq zero_le_one).2 hσ, one_mul]

/-- **Lines end in the planes of the zeros**, and leave the planes on lines of points of the
curves. -/
theorem PlugField.exists_forall_isEnd [T2Space M] [RiemannSurface S] (hD : IsPlugDiagram a b c T)
    {F : PlugField o ι a b c thin T L} (hF : F.HasTime) :
    ∃ κ ∈ Ioo (0 : ℝ) (1 / 4), ∃ r ∈ Ioo (0 : ℝ) (1 / 2), (∀ j, ∀ p ∈ closedBall (0 : ℂ × ℝ) r,
      ∃ t : ℝ, |t - (3 - zeroSign j) / 2| < κ ∧
        F.winding (Sum.elim F.lower F.upper j p) = exp (2 * π / T * (t * I))) ∧
      ∀ (G : ExactField o) (u v : M → ℝ) (μ : ℝ),
        F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ → ∀ (γ : ℝ → M) (j : Fin g ⊕ Fin g),
        G.IsTrajectory γ →
        Tendsto (fun t => γ (-(zeroSign j * t))) atTop (𝓝 (Sum.elim F.lower F.upper j 0)) →
        (∃ t, γ t ∉ (Sum.elim F.lower F.upper j).target) → ∃ t₀ s p, F.IsEnd G γ j t₀ s p ∧
          zeroSign j * (s - (3 - zeroSign j) / 2) ∈ Ioo κ (1 / 4) := by
  choose τ hτ hτ0 hτW using F.exists_time hD hF
  choose κ' hκ' h1 using fun j =>
    exists_forall_isEnd_of_eq hD (hτ j) (hτ0 j) fun p hp => ⟨(hτW j p hp).1, (hτW j p hp).2.2⟩
  obtain ⟨κ, hκ, h2⟩ : ∃ κ ∈ Ioo (0 : ℝ) (1 / 4), ∀ j, κ < κ' j :=
    (Eventually.and (Ioo_mem_nhdsGT (by norm_num)) (eventually_all.2 fun j =>
      nhdsWithin_le_nhds (gt_mem_nhds (hκ' j)))).exists
  have h3 (j : Fin g ⊕ Fin g) : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), |τ j p - (3 - zeroSign j) / 2| < κ ∧
      F.winding (Sum.elim F.lower F.upper j p) = exp (2 * π / T * (τ j p * I)) := by
    have h3 := (Sum.elim F.lower F.upper j).open_source.mem_nhds (F.zero_mem_source j)
    have h4 := Metric.tendsto_nhds.1 ((hτ j).continuousOn.continuousAt h3) κ hκ.1
    rw [hτ0] at h4
    filter_upwards [h3, h4] with p hp h5 using ⟨h5, (hτW j p hp).1⟩
  obtain ⟨r, hr, h4⟩ : ∃ r ∈ Ioo (0 : ℝ) (1 / 2), ∀ j, _ :=
    (Eventually.and (Ioo_mem_nhdsGT (by norm_num)) (eventually_all.2 fun j =>
      nhdsWithin_le_nhds (eventually_closedBall_subset (h3 j)))).exists
  refine ⟨κ, hκ, r, hr, fun j p hp => ⟨τ j p, h4 j hp⟩, fun G u v μ h γ j hγ hl ht => ?_⟩
  obtain ⟨t₀, s, p, h5, h6⟩ := h1 j G u v r μ h γ hγ hl ht
  exact ⟨t₀, s, p, h5, (h2 j).trans_le h6.1, h6.2⟩

end SeibergWitten.HeegaardPlug
