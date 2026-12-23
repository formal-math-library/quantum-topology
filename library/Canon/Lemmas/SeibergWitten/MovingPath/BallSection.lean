/-
Unit sections of the line bundle of the vacuum on balls.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartSection
import Canon.Lemmas.SeibergWitten.MovingPath.StartPositions

/-!
# Unit sections on balls

At a point `y` the unit vector `v` gives a complex line of spinors `q` with `v q = q n`, the line of
the vacuum. On a ball these lines have a unit section: it is carried along the radii.

## Main results

* `SeibergWitten.MovingPath.exists_unit_section_of_bound`: these sections.
* `SeibergWitten.MovingPath.HaveBoundsOver.eventually_forall_exists_isUnitSection`: for the fields
  of solutions with bounds.
-/

open EmbeddedContact Filter Manifold Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- Unit sections for nearby fields. -/
private theorem exists_unit_section_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {v n v' n' : E → Fin 3 → ℝ} (hv : ContDiffOn ℝ ∞ v V) (hn : ContDiffOn ℝ ∞ n V)
    (h1 : ∀ p ∈ V, v p ⬝ᵥ v p = 1 ∧ n p ⬝ᵥ n p = 1 ∧ v' p ⬝ᵥ v' p = 1 ∧ n' p ⬝ᵥ n' p = 1)
    (h : ∀ p ∈ V, ‖imQ (v p) - imQ (v' p)‖ + ‖imQ (n p) - imQ (n' p)‖ ≤ 1) {q : E → ℍ[ℝ]}
    (hq : ContDiffOn ℝ ∞ q V) (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v' p) * q p = q p * imQ (n' p)) :
    ∃ q : E → ℍ[ℝ], ContDiffOn ℝ ∞ q V ∧
      ∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v p) * q p = q p * imQ (n p) := by
  let α p := alphaPart (v p) (n p) (q p)
  have hα (p) (hp : p ∈ V) : α p ≠ 0 := fun h2 => by
    obtain ⟨-, h3, h4, h5⟩ := h1 p hp
    have h6 : alphaPart (v' p) (n' p) (q p) = q p := by
      rw [alphaPart, (hq1 p hp).2, mul_assoc, imQ_mul_self_of_dotProduct_self h5, mul_neg_one,
        sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    have h7 := norm_alphaPart_sub_alphaPart_le (v := v p) (n' := n' p) h3 h4 (q p)
    rw [show alphaPart _ _ _ = α p from rfl, h2, h6, zero_sub, norm_neg, (hq1 p hp).1] at h7
    linarith [h p hp]
  have hs : ContDiffOn ℝ ∞ α V := (hq.sub (((imQCLM.contDiff.comp_contDiffOn hv).mul hq).mul
    (imQCLM.contDiff.comp_contDiffOn hn))).const_smul _
  refine ⟨fun p => ‖α p‖⁻¹ • α p, ((hs.norm ℝ hα).inv fun p hp => norm_ne_zero_iff.2 (hα p hp)).smul
    hs, fun p hp => ⟨norm_smul_inv_norm (hα p hp), ?_⟩⟩
  rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (h1 p hp).1 (h1 p hp).2.1]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Unit sections** of the line bundle of the vacuum exist on balls. -/
theorem exists_unit_section_of_bound
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {D C R : ℝ} (hR : 0 < R) {l : ℝ → Y → ℝ}
    {v : ℝ → Y → Fin 3 → ℝ} {Φ : ℂ × ℂ → ℝ × Y}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ (ball 0 R))
    (hv : ∀ p ∈ ball 0 R, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      ∀ x, ‖boxQuaternion he Φ p x‖ ≤ C * ‖x‖) :
    ∃ q : ℂ × ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ q (ball 0 R) ∧ ∀ p ∈ ball (0 : ℂ × ℂ) R, ‖q p‖ = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2) := by
  have h0 : (0 : ℂ × ℂ) ∈ ball 0 R := mem_ball_self hR
  obtain ⟨M, hM0, hM⟩ := exists_derivSize_const_le he hdir 1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℝ, 0 < N ∧ ∀ w, ‖imQ w‖ ≤ N * ‖w‖ := imQCLM.bound
  have hvs := (hv 0 h0).1.smooth_direction
  have hns : IsSmoothFunctionFamily fun _ : ℝ => direction he u :=
    LargeField.isSmoothFunctionFamily_const hdir
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans ((hv 0 h0).2 (1, 0))
  have hΦ' {p : ℂ × ℂ} (hp : p ∈ ball 0 R) :=
    (hΦ.contMDiffAt (isOpen_ball.mem_nhds hp)).mdifferentiableAt (by simp)
  -- the directions change slowly
  have h1 {f : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) {B : ℝ} (hB : 0 ≤ B)
      (h : ∀ p ∈ ball 0 R, derivSize e 1 f (Φ p).1 (Φ p).2 ≤ B) (p : ℂ × ℂ) (hp : p ∈ ball 0 R)
      (p' : ℂ × ℂ) (hp' : p' ∈ ball 0 R) :
      ‖imQ (f (Φ p').1 (Φ p').2) - imQ (f (Φ p).1 (Φ p).2)‖ ≤ N * (B * C * ‖p' - p‖) := by
    have h2 := (convex_ball 0 R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun q => f (Φ q).1 (Φ q).2) (C := B * C) (fun p hp =>
        (hasFDerivAt_comp_box he hf (hΦ' hp)).differentiableAt) (fun p hp =>
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_) hp hp'
    · exact (congrArg norm (map_sub imQCLM _ _).symm).trans_le ((hN' _).trans (by gcongr))
    · refine (norm_fderiv_comp_le_derivSize (he := he) hf (hΦ' hp) x).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (h p hp) ((hv p hp).2 x) (norm_nonneg _) hB
  have h2 := h1 hvs (abs_nonneg D) fun p hp => (derivSize_mono (by norm_num) _ _ _).trans
    ((hv p hp).1.derivSize_direction_le.trans (le_abs_self D))
  have h3 := h1 hns hM0 fun p _ => hM _ _
  obtain ⟨n, hn0, hn1⟩ : ∃ n : ℕ, 0 < n ∧ N * ((|D| + M) * C * R) ≤ n := by
    obtain ⟨n, hn⟩ := exists_nat_ge (N * ((|D| + M) * C * R))
    exact ⟨n + 1, n.succ_pos, hn.trans (by simp)⟩
  have h4 (k : ℕ) (hk : k ≤ n) (p) (hp : p ∈ ball (0 : ℂ × ℂ) R) :
      ((k / n : ℝ) • p) ∈ ball (0 : ℂ × ℂ) R := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (by exact_mod_cast hk)
      (by positivity))).trans_lt hp
  have h5 {f : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) (k : ℕ) (hk : k ≤ n) :
      ContDiffOn ℝ ∞ (fun p => f (Φ ((k / n : ℝ) • p)).1 (Φ ((k / n : ℝ) • p)).2) (ball 0 R) :=
    (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hΦ)).comp (by fun_prop) (h4 k hk)
  -- carry a spinor along the radii
  have h6 (k : ℕ) (hk : k ≤ n) : ∃ q : ℂ × ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ q (ball 0 R) ∧
      ∀ p ∈ ball (0 : ℂ × ℂ) R, ‖q p‖ = 1 ∧
        imQ (v (Φ ((k / n : ℝ) • p)).1 (Φ ((k / n : ℝ) • p)).2) * q p =
          q p * imQ (direction he u (Φ ((k / n : ℝ) • p)).2) := by
    induction k with
    | zero =>
      obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v (Φ 0).1 (Φ 0).2) (direction he u (Φ 0).2)
      refine ⟨fun _ => _, contDiffOn_const, fun p hp => ⟨norm_smul_inv_norm (𝕜 := ℝ) hq, ?_⟩⟩
      rw [Nat.cast_zero, zero_div, zero_smul, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart
        (hv 0 h0).1.eventually_dotProduct_self.self_of_nhds (hn _)]
    | succ k ih =>
      obtain ⟨q, hq, hq1⟩ := ih (by omega)
      refine exists_unit_section_of_near (h5 hvs _ hk) (h5 hns _ hk) (fun p hp =>
        ⟨(hv _ (h4 _ hk p hp)).1.eventually_dotProduct_self.self_of_nhds, hn _,
          (hv _ (h4 k (by omega) p hp)).1.eventually_dotProduct_self.self_of_nhds, hn _⟩)
        (fun p hp => ?_) hq hq1
      have h6 := h4 k (by omega) p hp
      have h7 := h4 _ hk p hp
      have h8 : ‖((k + 1 : ℕ) / n : ℝ) • p - (k / n : ℝ) • p‖ ≤ R / n := by
        rw [← sub_smul, ← sub_div, Nat.cast_succ, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
        gcongr
        exact (mem_ball_zero_iff.1 hp).le
      refine (add_le_add (h2 _ h6 _ h7) (h3 _ h6 _ h7)).trans ?_
      have h9 : N * ((|D| + M) * C) * ‖((k + 1 : ℕ) / n : ℝ) • p - (k / n : ℝ) • p‖ ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_one (by positivity)]
        linarith
      linarith
  simpa [div_self (Nat.cast_ne_zero (R := ℝ).2 hn0.ne')] using h6 n le_rfl

variable [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d v : ℝ → Y → Fin 3 → ℝ} {O : Set Y} {ι : Type*}
  {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hz : HaveBoundsOver he u r W d O z) {A : Set Y}
  (hA : IsCompact A) (hAO : A ⊆ O)

include hdir hn hr hz hA hAO

/-- The fields of solutions with bounds have unit sections in all coordinates with bounds. -/
theorem HaveBoundsOver.eventually_forall_exists_isUnitSection (K : ℝ) : ∀ᶠ n in atTop, ∀ v Ψ J,
    IsFieldChart he v K (ball 0 2) Ψ J → MapsTo Ψ (ball 0 2) (univ ×ˢ A) →
      ∃ q, IsUnitSection he u (W n) Ψ q := by
  obtain ⟨D, hD⟩ := hz A hA hAO
  filter_upwards [hD, hr.eventually_gt_atTop 0] with n ⟨l, w, h, _⟩ hr0 v Ψ J hΨ hΨA
  obtain ⟨q, hq, hq1⟩ := exists_unit_section_of_bound (l := l) (v := w) hdir hn two_pos
    hΨ.contMDiffOn fun p hp => ⟨(h _ _ (hΨA hp).2).2.1, hΨ.norm_boxQuaternion_apply_le hp⟩
  refine ⟨q, hq, fun p hp => ?_⟩
  obtain ⟨h1, h2, -⟩ := h (Ψ p).1 _ (hΨA hp).2
  rw [fieldDirection_eq (mul_pos hr0 h2.length_bounds.2.1)
    h2.eventually_dotProduct_self.self_of_nhds h1]
  exact hq1 p hp

/-- The fields of solutions with bounds have unit sections in given coordinates. -/
theorem HaveBoundsOver.eventually_exists_isUnitSection {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsFieldChart he v K (ball 0 2) Ψ J)
    (hΨA : MapsTo Ψ (ball 0 2) (univ ×ˢ A)) :
    ∀ᶠ n in atTop, ∃ q, IsUnitSection he u (W n) Ψ q :=
  (hz.eventually_forall_exists_isUnitSection hdir hn hr hA hAO K).mono fun _ h => h v Ψ J hΨ hΨA

end SeibergWitten.MovingPath
