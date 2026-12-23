/-
The zeros of sequences of sections near stable sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeRoots
import Canon.Lemmas.SeibergWitten.VortexPosition.WeakerSection

/-!
# Sequences of sections near stable sheets

The zeros of sections that are holomorphic up to exponentially small errors converge to stable
sheets where the ends begin. Then they are everywhere as near to the sheets as there, up to a factor
and errors that are smaller than all powers.

## Main results

* `SeibergWitten.VortexPosition.IsStableTube.exists_start`: where the ends begin.
* `SeibergWitten.VortexPosition.IsStableTube.exists_eventually_hasRootsNear`: the zeros.
-/

open Complex EmbeddedContact.Ends Filter Metric SeibergWitten.VortexEnd Set Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- Roots of exponentially small errors are smaller than all powers. -/
theorem eventually_mul_rpow_le {K : ℝ} (hK : 0 < K) (C : ℝ) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ r : ℝ in atTop, Real.exp (-(√r / K)) * r ^ N ≤ 1 ∧
      C * (Real.exp (-(√r / K)) * r ^ N) ^ (1 / (N : ℝ)) ≤ 1 / r := by
  have h1 (n : ℕ) : Tendsto (fun r : ℝ => Real.exp (-(√r / K)) * r ^ n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r => √r / K) atTop atTop :=
      Real.tendsto_sqrt_atTop.atTop_div_const hK
    have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * n)).comp h2).const_mul
      (K ^ (2 * n))
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [Function.comp_apply, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hK.ne', pow_mul,
      Real.sq_sqrt hr, mul_comm]
  have h4 := ((h1 (N + N)).rpow_const (p := 1 / (N : ℝ)) (.inr (by positivity))).const_mul C
  rw [Real.zero_rpow (by positivity), mul_zero] at h4
  filter_upwards [(h1 N).eventually_le_const one_pos, h4.eventually_le_const one_pos,
    eventually_gt_atTop 0] with r h5 h6 hr
  refine ⟨h5, (le_div_iff₀ hr).2 (le_trans (le_of_eq ?_) h6)⟩
  rw [pow_add, ← mul_assoc, Real.mul_rpow (x := Real.exp (-(√r / K)) * r ^ N) (by positivity)
    (by positivity), one_div, Real.pow_rpow_inv_natCast hr.le hN.ne', mul_assoc]

/-- The winding number on a circle about all the points. -/
theorem HasRootsNear.hasWinding_of_norm_add_lt {f : ℂ → ℂ} {d ε s : ℝ} {m : ℕ} {y : Fin m → ℂ}
    (h : HasRootsNear f d ε y) (hs : 0 < s) (hsd : s < d) (hy : ∀ i, ‖y i‖ + ε < s) (hε : 0 ≤ ε) :
    HasWinding (fun t => f (s * exp (2 * Real.pi * t * I))) 1 m := by
  classical
  have h1 := h.2 0 s hs (closedBall_subset_ball hsd) fun i => by
    rw [sub_zero]
    exact lt_abs.2 (.inr (by linarith [hy i]))
  have h2 : ({i | y i ∈ ball 0 s} : Finset (Fin m)) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => mem_ball_zero_iff.2 (by linarith [hy i])
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  simpa using h1

variable {τ φ S : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ} {a' : Fin q' → ℂ → ℂ}
  (hs : IsStableTube τ φ S k a a')

include hs

/-- **Where the ends begin**: there stable sheets are short, but not too short. -/
theorem IsStableTube.exists_start {D : ℝ} (hD : 0 < D) : ∃ S' D₀ : ℝ, S < S' - D ∧ 0 < S' ∧
    0 < D₀ ∧ D₀ ≤ D ∧ (∀ c : ℂ, S' - D ≤ c.re → (∀ i, ‖a i c‖ ≤ D) ∧ ∀ i, ‖a' i c‖ ≤ D) ∧
      ∀ c : ℂ, S' < c.re → c.re < S' + 3 → (∀ i, D₀ ≤ ‖a i c‖) ∧ ∀ i, D₀ ≤ ‖a' i c‖ := by
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, ∀ c : ℂ, S₁ ≤ c.re →
      (∀ i, ‖a i c‖ ≤ D) ∧ ∀ i, ‖a' i c‖ ≤ D := by
    have h1 {l : ℕ} {φ : ℝ} {f : Fin l → ℂ → ℂ} (hf : IsSheets τ φ S f) :
        ∀ᶠ x in atTop, ∀ c : ℂ, c.re = x → ∀ i, ‖f i c‖ ≤ D :=
      eventually_comap.1 (eventually_all.2 fun i => (hf.tendsto i).norm.eventually_le_const
        (by rwa [norm_zero]))
    obtain ⟨S₁, h2⟩ := eventually_atTop.1 ((h1 hs.isSheets).and (h1 hs.isSheets_neg))
    exact ⟨S₁, fun c hc => ⟨(h2 _ hc).1 c rfl, (h2 _ hc).2 c rfl⟩⟩
  obtain ⟨S', hS', h0⟩ : ∃ S', S < S' - D ∧ 0 < S' ∧ S₁ ≤ S' - D :=
    ⟨max (max S S₁) 0 + D + 1, by linarith [le_max_left S S₁, le_max_left (max S S₁) 0],
      by linarith [le_max_right (max S S₁) 0],
      by linarith [le_max_right S S₁, le_max_left (max S S₁) 0]⟩
  have hS3 : S < S' := by linarith
  obtain ⟨c₁, hc₁, h1⟩ := hs.isSheets.exists_le_of_ne_zero hs.pos (fun c hc => (hs.ne_zero c hc).1)
    hS3 (S' + 3)
  obtain ⟨c₂, hc₂, h2⟩ := hs.isSheets_neg.exists_le_of_ne_zero hs.pos
    (fun c hc => (hs.ne_zero c hc).2) hS3 (S' + 3)
  exact ⟨S', min D (min c₁ c₂), hS', h0.1, by positivity, min_le_left _ _,
    fun c hc => hS₁ c (h0.2.trans hc), fun c hc hc' =>
      ⟨fun i => ((min_le_right _ _).trans (min_le_left _ _)).trans ((h1 c hc hc').1 i),
        fun i => ((min_le_right _ _).trans (min_le_right _ _)).trans ((h2 c hc hc').1 i)⟩⟩

/-- **Stability for sequences**: sections that are holomorphic up to exponentially small errors,
and whose zeros converge to stable sheets where the ends begin. -/
theorem IsStableTube.exists_eventually_hasRootsNear {D D₀ S' : ℝ} (hS : S < S') (hS' : 0 ≤ S')
    (hD₀ : 0 < D₀) (hD : 2 * D₀ ≤ D) (ha : ∀ c : ℂ, S' < c.re → c.re < S' + 3 →
      (∀ i, 2 * D₀ ≤ ‖a i c‖ ∧ ‖a i c‖ ≤ D / 8) ∧ ∀ i, 2 * D₀ ≤ ‖a' i c‖ ∧ ‖a' i c‖ ≤ D / 8)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (hw : ∃ K, 0 < K ∧ ∀ᶠ n in atTop, IsFlatSection K (r n) (Real.exp (-(√(r n) / K))) D (k + q)
      {c | S' < c.re} (w n) (A n))
    (hw' : ∃ K, 0 < K ∧ ∀ᶠ n in atTop, IsFlatSection K (r n) (Real.exp (-(√(r n) / K))) D (k + q')
      {c | c.re < -S'} (w n) (A n))
    (hw₀ : k ≠ 0 → ∃ K, 0 < K ∧ ∀ᶠ n in atTop, IsFlatSection K (r n) (Real.exp (-(√(r n) / K))) D₀ k
      {c | |c.re| < S' + 3} (w n) (A n))
    (hper : ∀ᶠ n in atTop, ∀ b : ℂ, ∀ z ∈ ball (0 : ℂ) D,
      w n (b + τ * I, z) = w n (b, exp (φ * I) * z) ∧
        ∀ x, A n (b + τ * I, z) (0, x) = A n (b, exp (φ * I) * z) (0, exp (φ * I) * x))
    (hroots : ∀ ε > 0, ∀ᶠ n in atTop, ∀ c : ℂ, S' < c.re → c.re < S' + 3 →
      HasRootsNear (fun x => w n (c, x)) (3 / 4 * D) ε (Fin.append (0 : Fin k → ℂ) (a · c)) ∧
        HasRootsNear (fun x => w n (-c, x)) (3 / 4 * D) ε (Fin.append (0 : Fin k → ℂ) (a' · c))) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ δ ≥ 0, (∀ c x : ℂ, S' < c.re → c.re < S' + 3 → ‖x‖ < 5 / 8 * D →
        (w n (c, x) = 0 → ‖x‖ ≤ 5 / 8 * D₀ ∨ ∃ j, ‖x - a j c‖ ≤ δ) ∧
        (w n (-c, x) = 0 → ‖x‖ ≤ 5 / 8 * D₀ ∨ ∃ j, ‖x - a' j c‖ ≤ δ)) →
      (∀ c : ℂ, S' < c.re →
        HasRootsNear (fun x => w n (c, x)) (5 / 8 * D) (C * δ + 1 / r n)
          (Fin.append (0 : Fin k → ℂ) (a · c)) ∧
        HasRootsNear (fun x => w n (-c, x)) (5 / 8 * D) (C * δ + 1 / r n)
          (Fin.append (0 : Fin k → ℂ) (a' · c))) ∧
      (k ≠ 0 → ∀ c : ℂ, |c.re| < S' + 1 →
        HasRootsNear (fun x => w n (c, x)) (5 / 8 * D₀) (1 / r n) (0 : Fin k → ℂ)) := by
  obtain ⟨K₁, hK₁, hw₁⟩ := hw
  obtain ⟨K₂, hK₂, hw₂⟩ := hw'
  obtain ⟨K₃, hK₃, hw₃⟩ : ∃ K, 0 < K ∧ ∀ᶠ n in atTop, k ≠ 0 → IsFlatSection K (r n)
      (Real.exp (-(√(r n) / K))) D₀ k {c | |c.re| < S' + 3} (w n) (A n) := by
    by_cases hk : k = 0
    · exact ⟨1, one_pos, .of_forall fun n hk' => absurd hk hk'⟩
    · obtain ⟨K, hK, h⟩ := hw₀ hk
      exact ⟨K, hK, h.mono fun n hn _ => hn⟩
  obtain ⟨K, hKK₁, hKK₂, hKK₃⟩ : ∃ K, K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K :=
    ⟨max K₁ (max K₂ K₃), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hK0 : 0 < K := hK₁.trans_le hKK₁
  have hη {K' : ℝ} (hK' : 0 < K') (hKK' : K' ≤ K) (r : ℝ) :
      Real.exp (-(√r / K')) ≤ Real.exp (-(√r / K)) := by gcongr
  obtain ⟨C, δ₀, N, hN, hδ₀, h5⟩ := hs.exists_hasRootsNear K (d := D) hD₀ (by linarith) hS hS'
  obtain ⟨δ₁, hδ₁, hδ₁₀, hδ₁D⟩ : ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ δ₁ ≤ D₀ / 2 :=
    ⟨min δ₀ (D₀ / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨C, ?_⟩
  filter_upwards [hw₁, hw₂, hw₃, hroots δ₁ hδ₁, hr.eventually (eventually_mul_rpow_le hK0 C hN),
    hr.eventually_ge_atTop (N : ℝ), hper] with n g1 g2 g3 g4 g6 g7 g8
  intro δ hδ hstrip
  have hr : 0 ≤ r n := le_trans (by positivity) g7
  -- the zeros where the ends begin
  have key {l : ℕ} {f : Fin l → ℂ → ℂ} {c b : ℂ} (h8 : ∀ i, 2 * D₀ ≤ ‖f i c‖ ∧ ‖f i c‖ ≤ D / 8)
      (h9 : HasRootsNear (fun x => w n (b, x)) (3 / 4 * D) δ₁ (Fin.append (0 : Fin k → ℂ) (f · c)))
      (h10 : ∀ x, ‖x‖ < 5 / 8 * D → w n (b, x) = 0 → ‖x‖ ≤ 5 / 8 * D₀ ∨ ∃ j, ‖x - f j c‖ ≤ δ) :
      HasRootsNear (fun x => w n (b, x)) (3 / 4 * D) δ₀ (Fin.append (0 : Fin k → ℂ) (f · c)) ∧
        ∀ x ∈ ball (0 : ℂ) (3 / 4 * D), w n (b, x) = 0 → ‖x‖ ≤ δ₀ ∨ ∃ i, ‖x - f i c‖ ≤ δ := by
    refine ⟨h9.mono le_rfl hδ₁₀, fun x hx h0 => ?_⟩
    obtain ⟨i, hi⟩ := h9.1 x hx h0
    induction i using Fin.addCases with
    | left i => exact .inl (by simpa using hi.trans hδ₁₀)
    | right i =>
      rw [Fin.append_right] at hi
      have h11 := abs_le.1 ((abs_norm_sub_norm_le x (f i c)).trans hi)
      refine (h10 x (by linarith [(h8 i).2]) h0).imp (fun h12 => ?_) id
      linarith [(h8 i).1]
  have h8 := h5 (r n) (Real.exp (-(√(r n) / K))) δ _ _ g7 (Real.exp_pos _) g6.1 hδ
    (g1.mono hr hKK₁ (hη hK₁ hKK₁ _)) (g2.mono hr hKK₂ (hη hK₂ hKK₂ _))
    (fun hk => (g3 hk).mono hr hKK₃ (hη hK₃ hKK₃ _)) g8 fun c hc hc' =>
      ⟨key (ha c hc hc').1 (g4 c hc hc').1 fun x hx => (hstrip c x hc hc' hx).1,
        key (ha c hc hc').2 (g4 c hc hc').2 fun x hx => (hstrip c x hc hc' hx).2⟩
  have h9 : C * δ + C * (Real.exp (-(√(r n) / K)) * r n ^ N) ^ (1 / (N : ℝ)) ≤
      C * δ + 1 / r n := by linarith [g6.2]
  exact ⟨fun c hc => ⟨(h8.1 c hc).1.mono le_rfl h9, (h8.1 c hc).2.mono le_rfl h9⟩,
    fun hk c hc => (h8.2 hk c hc).mono le_rfl g6.2⟩

end SeibergWitten.VortexPosition
