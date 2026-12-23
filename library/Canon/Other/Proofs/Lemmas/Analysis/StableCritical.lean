import Canon.Other.Proofs.Lemmas.Analysis.SecondDerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Non-degenerate critical points persist

Near a non-degenerate critical point a function close to the given one with its first two
derivatives has exactly one critical point, again non-degenerate and a local minimum or maximum
exactly when the old one is.

## Main statements

* `exists_stable_critical`.
-/

open Set Filter Function Metric
open scoped Topology NNReal

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A non-degenerate symmetric form that is not positive definite is negative somewhere. -/
private lemma exists_neg {B : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ u v, B u v = B v u)
    (hinj : Injective B) (h : ¬ ∀ v, v ≠ 0 → 0 < B v v) : ∃ v, B v v < 0 := by
  push Not at h
  obtain ⟨v, hv, hvv⟩ := h
  by_contra hne
  push Not at hne
  have hzero : B v v = 0 := le_antisymm hvv (hne v)
  refine hv (hinj (a₁ := v) (a₂ := 0) ?_)
  ext u
  have key : ∀ t : ℝ, 0 ≤ 2 * t * B v u + t ^ 2 * B u u := fun t => by
    have := hne (v + t • u)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hzero, hsymm u v] at this
    nlinarith
  rcases le_or_gt (B u u) 0 with hu | hu
  · have h1 := key 1
    have h2 := key (-1)
    simp only [map_zero, zero_apply]
    nlinarith [hne u]
  · have := key (-(B v u) / B u u)
    field_simp at this
    simp only [map_zero, zero_apply]
    nlinarith [sq_nonneg (B v u)]

/-- A positive definite form keeps a positive bound. -/
private lemma exists_coercive {B : E →L[ℝ] E →L[ℝ] ℝ} (h : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ μ > 0, ∀ v, μ * ‖v‖ ^ 2 ≤ B v v := by
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact absurd he (Set.Nonempty.ne_empty ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩)
  have hc : Continuous fun v => B v v := by fun_prop
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hc.continuousOn
  refine ⟨B u u, h u (by rintro rfl; simp at hu), fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h1 : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin (by simp [norm_smul, hv])
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have : 0 < ‖v‖ := norm_pos_iff.2 hv
  field_simp at h1
  exact h1

omit [FiniteDimensional ℝ E] in
/-- Where the Hessians stay positive definite a critical point is a local minimum. -/
private lemma isLocalMin_of_forall_pos {h : E → ℝ} {z x₀ : E} {r : ℝ}
    (hh : ∀ x ∈ closedBall x₀ r, ContDiffAt ℝ 2 h x) (hz : z ∈ ball x₀ r)
    (h0 : fderiv ℝ h z = 0)
    (hpos : ∀ x ∈ closedBall x₀ r, ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ h) x v v) : IsLocalMin h z := by
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  set L : ℝ → E := fun s => z + s • (y - z)
  have hL : ∀ s, HasDerivAt L (y - z) s := fun s => by
    simpa [L] using ((hasDerivAt_id s).smul_const (y - z)).const_add z
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, L s ∈ closedBall x₀ r := fun s hs =>
    (convex_closedBall x₀ r).add_smul_sub_mem (ball_subset_closedBall hz)
      (ball_subset_closedBall hy) hs
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => h (L s)) (fderiv ℝ h (L s) (y - z)) s := fun s hs =>
    ((hh _ (hmem s hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hL s)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => fderiv ℝ h (L s) (y - z))
      (fderiv ℝ (fderiv ℝ h) (L s) (y - z) (y - z)) s := fun s hs => by
    have := (((hh _ (hmem s hs)).fderiv_right (m := 1) le_rfl).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hL s)
    exact (ContinuousLinearMap.apply ℝ ℝ (y - z)).hasFDerivAt.comp_hasDerivAt s this
  have hmono : MonotoneOn (fun s => fderiv ℝ h (L s) (y - z)) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (h2 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h2 s (interior_subset hs)).hasDerivWithinAt)
      fun s hs => hpos _ (hmem s (interior_subset hs)) _
  have hincr : MonotoneOn (fun s => h (L s)) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (h1 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h1 s (interior_subset hs)).hasDerivWithinAt)
      fun s hs => by
        have := hmono ⟨le_rfl, zero_le_one⟩ (interior_subset hs) (interior_subset hs).1
        simpa [L, h0] using this
  simpa [L] using hincr ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

/-- A non-degenerate critical point persists, alone near its place and of its type. -/
theorem exists_stable_critical {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀)
    (hcrit : fderiv ℝ f x₀ = 0) (hnd : Injective (fderiv ℝ (fderiv ℝ f) x₀)) {U : Set E}
    (hU : U ∈ 𝓝 x₀) :
    ∃ r > 0, closedBall x₀ r ⊆ U ∧ ∃ ε > 0, ∀ h : E → ℝ,
      (∀ x ∈ closedBall x₀ r, ContDiffAt ℝ 2 h x ∧ ‖fderiv ℝ h x - fderiv ℝ f x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε) →
      ∃ z ∈ ball x₀ r, fderiv ℝ h z = 0 ∧
        (∀ y ∈ closedBall x₀ r, fderiv ℝ h y = 0 → y = z) ∧
        Injective (fderiv ℝ (fderiv ℝ h) z) ∧
        (IsLocalMin h z ↔ IsLocalMin f x₀) ∧ (IsLocalMax h z ↔ IsLocalMax f x₀) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 hU
    refine ⟨r, hr, hrU, 1, one_pos, fun h _ => ⟨x₀, mem_ball_self hr, ?_,
      fun y _ _ => Subsingleton.elim _ _, injective_of_subsingleton _, ?_, ?_⟩⟩
    · ext v; rw [Subsingleton.elim v 0]; simp
    all_goals refine iff_of_true ?_ ?_ <;>
      exact Eventually.of_forall fun y => le_of_eq (by rw [Subsingleton.elim y x₀])
  set B := fderiv ℝ (fderiv ℝ f) x₀
  have hsymm : ∀ u v, B u v = B v u := (hf.isSymmSndFDerivAt (by simp)).eq
  let e : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
    (LinearEquiv.ofBijective B.toLinearMap ⟨hnd,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.toLinearMap)
        (by simp [
          ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq])).1
        hnd⟩).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E →L[ℝ] ℝ) = B := by ext u v; rfl
  have hN : 0 < ‖(e.symm : (E →L[ℝ] ℝ) →L[ℝ] E)‖₊ := e.nnnorm_symm_pos
  set N := ‖(e.symm : (E →L[ℝ] ℝ) →L[ℝ] E)‖₊
  have hlow : ∀ v, ‖v‖ ≤ N * ‖B v‖ := fun v => by
    have := (e.symm : (E →L[ℝ] ℝ) →L[ℝ] E).le_opNorm (e v)
    rwa [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, show e v = B v from
      DFunLike.congr_fun he v] at this
  -- the type of the point, with a margin
  obtain ⟨μ, hμ, htype⟩ : ∃ μ > 0,
      (∀ v, μ * ‖v‖ ^ 2 ≤ B v v) ∨ (∀ v, μ * ‖v‖ ^ 2 ≤ -B v v) ∨
        (∃ u, μ * ‖u‖ ^ 2 < B u u) ∧ ∃ v, μ * ‖v‖ ^ 2 < -B v v := by
    by_cases hp : ∀ v, v ≠ 0 → 0 < B v v
    · obtain ⟨μ, hμ, h⟩ := exists_coercive hp
      exact ⟨μ, hμ, Or.inl h⟩
    by_cases hn : ∀ v, v ≠ 0 → 0 < (-B) v v
    · obtain ⟨μ, hμ, h⟩ := exists_coercive hn
      exact ⟨μ, hμ, Or.inr (Or.inl fun v => by simpa using h v)⟩
    obtain ⟨v, hv⟩ := exists_neg hsymm hnd hp
    obtain ⟨u, hu⟩ := exists_neg (B := -B) (fun a b => by simp [hsymm a b])
      (fun a b e => hnd (by simpa using e)) hn
    simp only [neg_apply, neg_lt_zero] at hu
    refine ⟨min (B u u / (2 * (‖u‖ ^ 2 + 1))) (-B v v / (2 * (‖v‖ ^ 2 + 1))),
      lt_min (by positivity) (div_pos (by linarith) (by positivity)),
      Or.inr (Or.inr ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩)⟩
    · calc _ ≤ B u u / (2 * (‖u‖ ^ 2 + 1)) * ‖u‖ ^ 2 := by gcongr; exact min_le_left _ _
        _ < B u u := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    · calc _ ≤ -B v v / (2 * (‖v‖ ^ 2 + 1)) * ‖v‖ ^ 2 := by gcongr; exact min_le_right _ _
        _ < -B v v := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  set c : ℝ := min ((N : ℝ)⁻¹ / 2) (μ / 2)
  have hc : 0 < c := lt_min (by positivity) (by linarith)
  -- the ball
  have hev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 f x ∧ x ∈ U ∧
      ‖fderiv ℝ (fderiv ℝ f) x - B‖ ≤ c / 2 := by
    refine (hf.eventually (by simp)).and ((eventually_mem_set.2 hU).and ?_)
    have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x₀ :=
      ((hf.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
    filter_upwards [hcont.eventually
      (eventually_mem_set.2 (closedBall_mem_nhds B (half_pos hc)))] with x hx
    exact (dist_eq_norm _ B).symm.trans_le (mem_closedBall.1 hx)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 hev
  refine ⟨r, hr, fun x hx => (hball hx).2.1, min (c / 2) ((N : ℝ)⁻¹ / 2 * (r / 2)),
    lt_min (half_pos hc) (by positivity), fun h hh => ?_⟩
  have hclose : ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ h) x - B‖ ≤ c := fun x hx => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fderiv ℝ h) x)
      (fderiv ℝ (fderiv ℝ f) x) B
    linarith [(hball hx).2.2, (hh x hx).2.2.trans (min_le_left _ _)]
  have hcN : c ≤ (N : ℝ)⁻¹ / 2 := min_le_left _ _
  have happ : ApproximatesLinearOn (fderiv ℝ h) (e : E →L[ℝ] E →L[ℝ] ℝ) (closedBall x₀ r)
      ⟨c, hc.le⟩ := fun x hx y hy => by
    rw [he]
    exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => ((hh z hz).1.fderiv_right (m := 1) le_rfl).differentiableAt (by simp))
      hclose hy hx
  obtain ⟨z, hz, hz0⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse
    e.toNonlinearRightInverse (half_pos hr).le (closedBall_subset_closedBall (by linarith))
    (show (0 : E →L[ℝ] ℝ) ∈ _ by
      have h1 := (hh x₀ (mem_closedBall_self hr.le)).2.1.trans (min_le_right _ _)
      rw [hcrit, sub_zero] at h1
      rw [mem_closedBall, dist_zero_left]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (half_pos hr).le)
      show (N : ℝ)⁻¹ / 2 ≤ (N : ℝ)⁻¹ - c
      linarith)
  have hzr : z ∈ ball x₀ r := mem_ball.2 ((mem_closedBall.1 hz).trans_lt (half_lt_self hr))
  have hzc := ball_subset_closedBall hzr
  have hinv : ∀ v, ‖v‖ ≤ 2 * N * (‖B v‖ - c * ‖v‖) := fun v => by
    have h1 := hlow v
    have h2 : (N : ℝ) * c ≤ 1 / 2 := by
      calc (N : ℝ) * c ≤ N * ((N : ℝ)⁻¹ / 2) := by gcongr
        _ = 1 / 2 := by field_simp
    nlinarith [norm_nonneg v]
  refine ⟨z, hzr, hz0, fun y hy hy0 => sub_eq_zero.1 (norm_le_zero_iff.1 ?_), ?_, ?_⟩
  · have h1 : ‖B (y - z)‖ ≤ c * ‖y - z‖ := by
      have h1 := happ y hy z hzc
      rw [hy0, hz0, sub_zero, zero_sub, norm_neg, he] at h1
      exact h1
    exact (hinv (y - z)).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  · refine (injective_iff_map_eq_zero _).2 fun v hv => norm_le_zero_iff.1 ?_
    have h1 : ‖B v‖ ≤ c * ‖v‖ := by
      simpa [hv] using (fderiv ℝ (fderiv ℝ h) z - B).le_of_opNorm_le (hclose z hzc) v
    exact (hinv v).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hform : ∀ x ∈ closedBall x₀ r, ∀ v,
      |fderiv ℝ (fderiv ℝ h) x v v - B v v| ≤ μ / 2 * ‖v‖ ^ 2 := fun x hx v => by
    have h1 := ((fderiv ℝ (fderiv ℝ h) x - B) v).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ h) x - B).le_of_opNorm_le
        ((hclose x hx).trans (min_le_right _ _)) v) v
    simp only [sub_apply, Real.norm_eq_abs] at h1
    calc _ ≤ _ := h1
      _ = μ / 2 * ‖v‖ ^ 2 := by ring
  have hfB : ∀ x ∈ closedBall x₀ r, ∀ v,
      |fderiv ℝ (fderiv ℝ f) x v v - B v v| ≤ μ / 2 * ‖v‖ ^ 2 := fun x hx v => by
    have h1 := ((fderiv ℝ (fderiv ℝ f) x - B) v).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ f) x - B).le_of_opNorm_le
        ((hball hx).2.2.trans ((half_le_self hc.le).trans (min_le_right _ _))) v) v
    simp only [sub_apply, Real.norm_eq_abs] at h1
    calc _ ≤ _ := h1
      _ = μ / 2 * ‖v‖ ^ 2 := by ring
  have hx₀ := mem_closedBall_self (x := x₀) hr.le
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hμv : 0 < μ / 2 * ‖v₀‖ ^ 2 := by positivity
  rcases htype with hp | hn | ⟨⟨u, hu⟩, v, hv⟩
  · refine ⟨iff_of_true (isLocalMin_of_forall_pos (fun x hx => (hh x hx).1) hzr hz0 ?_)
      (isLocalMin_of_forall_pos (fun x hx => (hball hx).1) (mem_ball_self hr) hcrit ?_),
      iff_of_false (Manifold.not_isLocalMax_of_hessian_pos (v := v₀) (hh z hzc).1 hz0 ?_)
        (Manifold.not_isLocalMax_of_hessian_pos (v := v₀) hf hcrit ?_)⟩
    · exact fun x hx v => by
        nlinarith [abs_le.1 (hform x hx v), hp v, mul_nonneg hμ.le (sq_nonneg ‖v‖)]
    · exact fun x hx v => by
        nlinarith [abs_le.1 (hfB x hx v), hp v, mul_nonneg hμ.le (sq_nonneg ‖v‖)]
    · linarith [(abs_le.1 (hform z hzc v₀)).1, hp v₀]
    · linarith [(abs_le.1 (hfB x₀ hx₀ v₀)).1, hp v₀]
  · have hneg : ∀ g : E → ℝ, ∀ x, fderiv ℝ (fderiv ℝ fun y => -g y) x =
        -fderiv ℝ (fderiv ℝ g) x := fun g x => by
      rw [show fderiv ℝ (fun y => -g y) = fun y => -fderiv ℝ g y from
        funext fun y => fderiv_fun_neg, fderiv_fun_neg]
    refine ⟨iff_of_false (Manifold.not_isLocalMin_of_hessian_neg (v := v₀) (hh z hzc).1 hz0 ?_)
        (Manifold.not_isLocalMin_of_hessian_neg (v := v₀) hf hcrit ?_),
      iff_of_true ?_ ?_⟩
    · linarith [(abs_le.1 (hform z hzc v₀)).2, hn v₀]
    · linarith [(abs_le.1 (hfB x₀ hx₀ v₀)).2, hn v₀]
    · have h1 : IsLocalMin (fun y => -h y) z := isLocalMin_of_forall_pos
        (fun x hx => (hh x hx).1.neg) hzr (by rw [fderiv_fun_neg, hz0, neg_zero]) fun x hx v => by
          rw [hneg]
          simp only [neg_apply]
          nlinarith [abs_le.1 (hform x hx v), hn v, mul_nonneg hμ.le (sq_nonneg ‖v‖)]
      simpa [IsLocalMax, IsMaxFilter, IsLocalMin, IsMinFilter] using h1
    · have h1 : IsLocalMin (fun y => -f y) x₀ := isLocalMin_of_forall_pos
        (fun x hx => (hball hx).1.neg) (mem_ball_self hr)
        (by rw [fderiv_fun_neg, hcrit, neg_zero]) fun x hx v => by
          rw [hneg]
          simp only [neg_apply]
          nlinarith [abs_le.1 (hfB x hx v), hn v, mul_nonneg hμ.le (sq_nonneg ‖v‖)]
      simpa [IsLocalMax, IsMaxFilter, IsLocalMin, IsMinFilter] using h1
  · have hμv' : 0 ≤ μ * ‖v‖ ^ 2 ∧ 0 ≤ μ * ‖u‖ ^ 2 := ⟨by positivity, by positivity⟩
    refine ⟨iff_of_false (Manifold.not_isLocalMin_of_hessian_neg (v := v) (hh z hzc).1 hz0 ?_)
        (Manifold.not_isLocalMin_of_hessian_neg (v := v) hf hcrit ?_),
      iff_of_false (Manifold.not_isLocalMax_of_hessian_pos (v := u) (hh z hzc).1 hz0 ?_)
        (Manifold.not_isLocalMax_of_hessian_pos (v := u) hf hcrit ?_)⟩
    · linarith [(abs_le.1 (hform z hzc v)).2]
    · linarith [(abs_le.1 (hfB x₀ hx₀ v)).2]
    · linarith [(abs_le.1 (hform z hzc u)).1]
    · linarith [(abs_le.1 (hfB x₀ hx₀ u)).1]

end Canon
