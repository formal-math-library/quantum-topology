/-
Functions that vanish to second order on the zeros of a section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.Retraction

/-!
# Functions that vanish on the zeros of a section

Let `σ` be a section with uniformly transverse zeros. A function with bounded derivatives that
vanishes at the zeros of `σ` is bounded by a multiple of `|σ|`. If its derivatives along the normal
vectors of the zeros vanish too, it is bounded by a multiple of `|σ|²`. The second statement is also
true on a part of `ℝ × Y`.

## Main results

* `SeibergWitten.VortexSurface.IsTransverseSection.exists_norm_le_sq`: functions that vanish to
  second order.
* `SeibergWitten.VortexSurface.IsTransverseSection.exists_norm_le_mul`: functions that vanish.
-/

open Filter Manifold Metric Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Functions that vanish on the curve do not change along it. -/
theorem IsRetraction.pathDeriv_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℝ × Y} (hR : IsRetraction e σ d foot R) {g : ℝ → Y → G}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) (fun q : ℝ × Y => g q.1 q.2) p)
    (hσ : Continuous fun q : ℝ × Y => σ q.1 q.2) (h0 : σ p.1 p.2 = 0)
    (h : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 → g q.1 q.2 = 0) (a : ℍ[ℝ]) :
    pathDeriv e g p.1 p.2 (R p.1 p.2 a) = 0 := by
  have h1 : {q : ℝ × Y | ‖σ q.1 q.2‖ < d} ∈ 𝓝 p :=
    (isOpen_lt hσ.norm continuous_const).mem_nhds (by simpa [h0] using hR.pos)
  have h2 := hR.contMDiffOn.contMDiffAt h1
  have h3 := hR.eq_self p h0
  have h4 : ∀ᶠ q in 𝓝 p, g (foot q).1 (foot q).2 = 0 := by
    have h5 := h2.continuousAt
    rw [ContinuousAt, h3] at h5
    filter_upwards [h5.eventually h, h1] with q h6 hq
    exact h6 (hR.eq_zero q hq)
  have h5 := hg.hasMFDerivAt
  have h6 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) (fun q : ℝ × Y => g q.1 q.2) (foot p)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) (fun q : ℝ × Y => g q.1 q.2) (foot p)) := by
    rw [← h3] at hg
    exact hg.hasMFDerivAt
  have h7 := hasMFDerivAt_unique (h6.comp p (h2.mdifferentiableAt (by simp)).hasMFDerivAt)
    ((hasMFDerivAt_const (0 : G) p).congr_of_eventuallyEq h4)
  have h8 := congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] G => L (tangentVector e p a)) h7
  have h9 := hR.mfderiv_apply p (by simpa [h0] using hR.pos) a
  have h10 := pathDeriv_eq_mfderiv (e := e) h6 (R p.1 p.2 a)
  rw [← h9] at h10
  refine Eq.trans ?_ (h10.trans h8)
  rw [h3]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hn hv

/-- At the zeros of a section the tangent vectors are sums of tangent vectors of the curve and of
normal vectors. -/
theorem IsTransverseSection.pathDeriv_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hσ : IsTransverseSection he u v σ) (hR : IsRetraction e σ d foot R) {g : ℝ → Y → G}
    {t : ℝ} {y : Y}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) (fun q : ℝ × Y => g q.1 q.2) (t, y))
    (h0 : σ t y = 0) (h : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), σ q.1 q.2 = 0 → g q.1 q.2 = 0)
    (h' : ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
      pathDeriv e g t y (normalVector e σ t y w) = 0) (a : ℍ[ℝ]) : pathDeriv e g t y a = 0 := by
  obtain ⟨c, hc, hc'⟩ := hσ.exists_le
  obtain ⟨C, hC⟩ := hR.exists_norm_le
  have h1 (a : ℍ[ℝ]) := imQ_mul_pathDeriv (p := (t, y)) hn hv.contMDiff
    (hσ.contMDiff.mdifferentiableAt (by simp)) (.of_forall fun q => hσ.imQ_mul q.1 q.2) h0 a
  have h2 := hR.pathDeriv_eq_zero (p := (t, y)) (hσ.contMDiff.mdifferentiableAt (by simp))
    hσ.contMDiff.continuous h0 (.of_forall fun q hq => hq)
  have h3 := hR.pathDeriv_eq_zero (p := (t, y)) hg hσ.contMDiff.continuous h0 h
  set L := (isLinearMap_pathDeriv (e := e) σ t y).mk'
  set Φ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := (R t y).toLinearMap + (normalCLM e σ t y).toLinearMap ∘ₗ L
  have hΦ (b : ℍ[ℝ]) : Φ b = R t y b + normalVector e σ t y (pathDeriv e σ t y b) := by
    rw [← normalCLM_apply]
    rfl
  have h4 : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun b hb => by
    rw [hΦ] at hb
    set w := pathDeriv e σ t y b
    have h5 : pathDeriv e σ t y (normalVector e σ t y w) = 0 := by
      have h6 := congrArg L hb
      rw [map_add, map_zero] at h6
      have h7 : L (R t y b) = 0 := h2 b
      rw [h7, zero_add] at h6
      exact h6
    have h6 : normalVector e σ t y w = 0 := by
      have h7 := inner_pathDeriv (e := e) σ t y (normalVector e σ t y w) w
      rw [h5, inner_zero_left] at h7
      exact inner_self_eq_zero.1 h7.symm
    have h7 : w = 0 := by
      have h8 := hc' t y (by simpa [h0] using hc) w (h1 b)
      rw [h6, norm_zero] at h8
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h8 hc)
    have h8 := hC t y (by simpa [h0] using hR.pos) b
    rw [h6, add_zero] at hb
    rw [hb, show pathDeriv e σ t y b = 0 from h7, norm_zero, add_zero, mul_zero] at h8
    exact norm_le_zero_iff.1 h8
  obtain ⟨b, rfl⟩ := LinearMap.surjective_of_injective h4 a
  rw [hΦ, (isLinearMap_pathDeriv (e := e) g t y).map_add, h' _ (h1 b), add_zero]
  exact h3 b

omit hn hv in
/-- Functions with bounded derivatives have bounded second derivatives near the three-manifold in
the ambient space. -/
theorem Ambient.exists_norm_fderiv_fderiv_le [CompactSpace Y] {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] (A : Ambient e V) {q : ℝ → Y → G}
    (hq : HasBoundedDerivs e q) {δ : ℝ} (hδA : cthickening δ (range A.emb) ⊆ A.dom) :
    ∃ C, 0 ≤ C ∧ ∀ (p : ℝ × Y) (x : ℝ × V), x ∈ ball (p.1, A.emb p.2) δ →
      ‖q x.1 (A.retract x.2)‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ fun x : ℝ × V => q x.1 (A.retract x.2)) x‖ ≤ C := by
  have h (N : ℕ) := A.derivBoundOn_comp he hq.contMDiff (hq.hasPathBound univ)
    (fun _ => zero_le_one) ((isCompact_range A.contMDiff_emb.continuous).cthickening (r := δ)) hδA N
  obtain ⟨C₀, h0⟩ := (h 0).exists_norm_le
  obtain ⟨C₂, h2⟩ := (h 2).fderiv.fderiv.exists_norm_le
  refine ⟨max |C₀| |C₂|, by positivity, fun p x hx => ?_⟩
  rw [← ball_prod_same] at hx
  have hx' : x ∈ {q : ℝ × V | q.2 ∈ cthickening δ (range A.emb) ∧
      (q.1, A.retract q.2) ∈ (univ : Set (ℝ × Y))} :=
    ⟨thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨_, mem_range_self p.2, hx.2⟩),
      trivial⟩
  refine ⟨(h0 x hx').trans ?_, (h2 x hx').trans ?_⟩ <;> rw [mul_one]
  · exact (le_abs_self _).trans (le_max_left _ _)
  · exact (le_abs_self _).trans (le_max_right _ _)

variable [CompactSpace Y] [T2Space Y]

include hn1 hv1

/-- **Functions that vanish to second order** on the curve where `χ` is not zero. -/
theorem IsTransverseSection.exists_norm_le_sq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hσ : IsTransverseSection he u v σ) {χ : ℝ → Y → ℝ}
    (hχ : HasBoundedDerivs e χ) {q : ℝ → Y → G} (hq : HasBoundedDerivs e q)
    (h : ∀ t y, χ t y ≠ 0 → σ t y = 0 → q t y = 0 ∧ ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        pathDeriv e q t y (normalVector e σ t y w) = 0) :
    ∃ C, ∀ t y, χ t y = 1 → ‖q t y‖ ≤ C * ‖σ t y‖ ^ 2 := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨0, fun _ y => hY.elim y⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient he
  obtain ⟨d, C, foot, R, hR, hfoot, -⟩ := hσ.exists_isRetraction_norm_le hn hn1 hv hv1 A
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_range A.contMDiff_emb.continuous).exists_cthickening_subset_open
    A.isOpen_dom (range_subset_iff.2 A.emb_mem)
  obtain ⟨D, hD, hqD⟩ := A.exists_norm_fderiv_fderiv_le he hq hδA
  obtain ⟨D', hD', hχD⟩ := A.exists_norm_comp_sub_le he hχ.contMDiff (hχ.hasPathBound univ) hδA
  have hO := isOpen_univ.prod A.isOpen_dom (X := ℝ)
  have hball (p : ℝ × Y) : ball (p.1, A.emb p.2) δ ⊆ (univ ×ˢ A.dom : Set (ℝ × _)) := fun x hx => by
    rw [← ball_prod_same] at hx
    exact ⟨trivial, hδA (thickening_subset_cthickening _ _
      (mem_thickening_iff.2 ⟨_, mem_range_self p.2, hx.2⟩))⟩
  set Q := fun x : ℝ × EuclideanSpace ℝ (Fin m) => q x.1 (A.retract x.2)
  have hQ : ContDiffOn ℝ ∞ Q (univ ×ˢ A.dom) := A.contDiffOn_comp hq.contMDiff
  -- the derivative vanishes on the curve
  have h1 (t : ℝ) (y : Y) (hχ0 : χ t y ≠ 0) (h0 : σ t y = 0) : fderiv ℝ Q (t, A.emb y) = 0 := by
    refine ContinuousLinearMap.ext fun a => ?_
    refine (A.fderiv_comp hq.contMDiff t (A.emb_mem y) a).trans ?_
    rw [A.retract_emb]
    refine hσ.pathDeriv_eq_zero hn hv hR (hq.contMDiff.mdifferentiableAt (by simp)) h0 ?_
      (h t y hχ0 h0).2 _
    filter_upwards [hχ.contMDiff.continuous.continuousAt.eventually_ne hχ0] with p hp hp0
    exact (h p.1 p.2 hp hp0).1
  obtain ⟨C, hC, hfoot⟩ : ∃ C, 0 ≤ C ∧ ∀ p, ‖σ p.1 p.2‖ < d →
      ‖((foot p).1, A.emb (foot p).2) - (p.1, A.emb p.2)‖ ≤ C * ‖σ p.1 p.2‖ :=
    ⟨|C|, abs_nonneg C, fun p hp => (hfoot p hp).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))⟩
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ s < η, 0 ≤ s → s < d ∧ C * s < δ ∧ D' * (C * s) < 1 := by
    refine ⟨min d (min δ 1 / (C + D' * C + 1)), lt_min hR.pos (by positivity), fun s hs hs0 => ?_⟩
    have h2 := hs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ D' * C * s := by positivity
    have h4 : 0 ≤ C * s := by positivity
    refine ⟨hs.trans_le (min_le_left _ _), ?_, ?_⟩
    · linarith [min_le_left δ 1]
    · linarith [min_le_right δ 1]
  refine ⟨max (D * C ^ 2) (D / η ^ 2), fun t y hχ1 => ?_⟩
  rcases lt_or_ge ‖σ t y‖ η with hty | hty
  · obtain ⟨h2, h3, h4⟩ := hη' _ hty (norm_nonneg _)
    have h5 := hfoot (t, y) h2
    have h6 := hR.eq_zero (t, y) h2
    set p := foot (t, y)
    set x₀ : ℝ × EuclideanSpace ℝ (Fin m) := (p.1, A.emb p.2)
    set x : ℝ × EuclideanSpace ℝ (Fin m) := (t, A.emb y)
    rw [norm_sub_rev] at h5
    have hx : x ∈ ball x₀ δ := mem_ball_iff_norm.2 (h5.trans_lt h3)
    have hx₀ : x₀ ∈ ball x₀ δ := mem_ball_self hδ
    have hQx : Q x = q t y := by simp only [Q, x, A.retract_emb]
    have hχ0 : χ p.1 p.2 ≠ 0 := by
      have h7 := hχD p x (mem_ball_iff_norm.1 hx)
      simp only [x, A.retract_emb, hχ1] at h7
      intro h8
      rw [h8, sub_zero, norm_one] at h7
      linarith [mul_le_mul_of_nonneg_left h5 hD']
    have h7 (z) (hz : z ∈ closedBall x₀ ‖x - x₀‖) : ‖fderiv ℝ Q z‖ ≤ D * ‖x - x₀‖ := by
      have hz' : z ∈ ball x₀ δ :=
        mem_ball_iff_norm.2 ((mem_closedBall_iff_norm.1 hz).trans_lt (mem_ball_iff_norm.1 hx))
      have h8 := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ Q)
        (fun z hz => ((hQ.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt
          (hO.mem_nhds (hball p hz))).differentiableAt (by simp))
        (fun z hz => (hqD p z hz).2) hx₀ hz'
      rw [h1 _ _ hχ0 h6, sub_zero] at h8
      exact h8.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hD)
    have h8 := (convex_closedBall x₀ ‖x - x₀‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Q)
      (fun z hz => (hQ.contDiffAt (hO.mem_nhds (hball p (mem_ball_iff_norm.2
        ((mem_closedBall_iff_norm.1 hz).trans_lt (mem_ball_iff_norm.1 hx)))))).differentiableAt
          (by simp)) h7 (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
    have h9 : Q x₀ = 0 := by simpa only [Q, x₀, A.retract_emb] using (h _ _ hχ0 h6).1
    rw [h9, sub_zero, hQx, mul_assoc] at h8
    refine h8.trans ((mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) h5)
      hD).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    ring
  · have h2 := (hqD (t, y) (t, A.emb y) (mem_ball_self hδ)).1
    rw [A.retract_emb] at h2
    refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hty 2) hD

/-- Functions that vanish with the section. -/
theorem IsTransverseSection.exists_norm_le_mul (hσ : IsTransverseSection he u v σ)
    {q : ℝ → Y → ℍ[ℝ]} (hq : IsSteady e q) (h : ∀ t y, σ t y = 0 → q t y = 0) :
    ∃ C, 0 ≤ C ∧ ∀ t y, ‖q t y‖ ≤ C * ‖σ t y‖ := by
  have hχ : HasBoundedDerivs e fun (_ : ℝ) (_ : Y) => (1 : ℝ) :=
    (IsSteady.const he contMDiff_const).1
  obtain ⟨C, hC⟩ := hσ.exists_norm_le_sq hn hn1 hv hv1 hχ (hq.inner he hq).1 fun t y _ h0 =>
    ⟨by rw [h t y h0, inner_zero_right], fun w _ =>
      (hq.pathDeriv_bilin_of_eq_zero hq.1
        (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap (h t y h0) _).trans
          (by rw [h t y h0, map_zero, zero_apply])⟩
  refine ⟨√|C|, Real.sqrt_nonneg _, fun t y => ?_⟩
  have h1 := hC t y rfl
  rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (by positivity)] at h1
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (abs_nonneg C)]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

end SeibergWitten.VortexSurface
