/-
Two solutions along a flat ray differ by a phase before its start.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AxisConfinement
import Canon.Lemmas.SeibergWitten.FlatRay.AxisPhase
import Canon.Lemmas.SeibergWitten.FlatRay.Backward
import Canon.Lemmas.SeibergWitten.FlatRay.NoZeros
import Canon.Lemmas.SeibergWitten.FlatRay.SlowCube
import Canon.Lemmas.SeibergWitten.FlatRay.Window

/-!
# Phases before the start of a flat ray

The length of the field along a flat ray is `c t ^ 3`, with a small number `c`.  Where `t` is
negative, the field points backward, and the zeros of a solution do not wind round the ray.  So
there are none near it, and two solutions differ by a phase.

## Main result

* `SeibergWitten.FlatRay.exists_hasPhase_before`: **phases before the start of the ray**.
-/

open Complex Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

namespace SeibergWitten.FlatRay

/-- The length of the field far from the start of a flat ray is nearly constant. -/
private theorem slowCube_mem {a δ θ θ₁ t : ℝ} (ha : δ / 3 ≤ a) (ha' : a ≤ 2 / 3 * δ) (ha0 : 0 ≤ a)
    (hδ1 : δ ≤ 1 / 100) (hθ : |θ| ≤ 1 / 12) (hθt : |θ * t| ≤ 1 / 12) (hθ₁ : |θ| ≤ θ₁) :
    δ / 4 ≤ slowCube a θ t ∧ slowCube a θ t ≤ δ ∧ |deriv (slowCube a θ) t| ≤ θ₁ ∧
      |iteratedDeriv 2 (slowCube a θ) t| ≤ θ₁ := by
  obtain ⟨h1, h2⟩ := slowCube_bounds ha0 hθt
  have h3 (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) : |iteratedDeriv n (slowCube a θ) t| ≤ θ₁ := by
    refine (abs_iteratedDeriv_slowCube_le ha0 hθt hθ hn hn4).trans (le_trans ?_ hθ₁)
    exact mul_le_of_le_one_left (abs_nonneg θ) (by linarith)
  exact ⟨by linarith, by linarith, iteratedDeriv_one (f := slowCube a θ) ▸ h3 1 le_rfl (by simp),
    h3 2 (by simp) (by simp)⟩

/-- **Solutions before the start of a ray**, at another scale and in the mirror. -/
private theorem exists_isAxisSolution_zoom (D M : ℝ) (hM : 1 ≤ M) {k₁ : ℝ} (hk₁ : 0 < k₁) :
    ∃ D' : ℝ, ∀ {L κ l : ℝ} {b : ℂ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ},
      4 ≤ L → 1 ≤ κ → (∀ t, k (-t) = -k t) →
      IsFlatProfile (1 / 100) (M + L) (zoomProfile b.im l k) →
      (∀ t, |t| < M + 1 → k₁ ≤ zoomProfile b.im l k t) →
      IsAlongRay D L κ (ball 0 M) (zoomProfile (conj b).im l k) (zoomForm (conj b) l A)
        (zoomSection (conj b) l α) (zoomSection (conj b) l β) →
      IsAxisSolution 0 D' M κ (zoomProfile b.im l k)
        (zoomForm b l fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ))
        (zoomSection b l fun p => β (mirror p)) (zoomSection b l fun p => -α (mirror p)) := by
  obtain ⟨D', h⟩ := exists_isAxisSolution_mirror D M hM hk₁
  refine ⟨D', fun {L κ l b k A α β} hL hκ hk hkM hk1 hA => ?_⟩
  have h1 : zoomProfile (conj b).im l k = fun t => -zoomProfile b.im l k (-t) := by
    funext t
    rw [zoomProfile, zoomProfile, ← neg_div, ← hk, conj_im]
    congr 2
    ring
  have h2 (p : ℂ × ℂ) : mirror ((b, 0) + l • p) = (conj b, 0) + l • mirror p := by
    simp [mirror]
  rw [h1] at hA
  convert h hL hκ ⟨(hkM.contDiff.comp contDiff_neg).neg, fun t ht n hn => ?_⟩
    (fun t ht => neg_le_neg (hk1 (-t) (by rwa [abs_neg]))) hA using 1
  · simp
  · funext p
    rw [zoomForm, zoomForm, h2, ContinuousLinearMap.smul_comp]
  · funext p
    rw [zoomSection, zoomSection, h2]
  · funext p
    rw [zoomSection, zoomSection, h2, mul_neg]
  · change |iteratedDeriv n (fun t => -zoomProfile b.im l k (-t)) t| ≤ _
    rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, abs_neg, smul_eq_mul, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
    exact hkM.abs_iteratedDeriv_le _ (by rwa [abs_neg]) n hn

/-- **Before the start of a flat ray** a solution has no zeros: in the mirror, at a scale at which
the field is nearly constant, it is a solution along an axis with a long part along the field. -/
private theorem exists_mirrorWindow : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ δ₀ : ℝ,
    0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ D₂ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ N, ∃ K : ℝ,
      0 < K ∧ ∀ {κ : ℝ} {b : ℂ}, 0 < b.im → b.im ≤ 3 / 4 → K ≤ κ * (c * b.im ^ 3) ^ 3 →
        ∃ l : ℝ, 0 < l ∧ l ≤ 1 / 48 * b.im ∧ N ≤ l ^ 3 * κ ∧ δ / 3 * l ≤ c * b.im ^ 3 ∧
          c * b.im ^ 3 ≤ 2 / 3 * δ * l ∧ ∀ {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ},
            IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β →
            IsAxisSolution 0 D₂ 2 (l ^ 3 * κ) (zoomProfile b.im l fun t => c * t ^ 3)
              (zoomForm b l fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ))
              (zoomSection b l fun p => β (mirror p)) (zoomSection b l fun p => -α (mirror p)) ∧
            ∀ z : ℂ, ‖z‖ < 2 * l → 3 / 4 ≤ ‖rayPart (fun t => c * t ^ 3) (fun p => β (mirror p))
              (fun p => -α (mirror p)) (b, z)‖ ^ 2 := by
  obtain ⟨D₀, hw⟩ := exists_window
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, hw⟩ := hw D hD
  refine ⟨max L₀ 4, fun L hL => ?_⟩
  obtain ⟨hL, hL4⟩ := max_le_iff.1 hL
  obtain ⟨δ₀, hδ₀, hw⟩ := hw L hL
  refine ⟨min δ₀ (1 / 100), by positivity, fun δ hδ hδ' => ?_⟩
  obtain ⟨hδ', hδ1⟩ := le_min_iff.1 hδ'
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨D₂, hD₂⟩ := exists_isAxisSolution_zoom D 2 (by norm_num) hδ4
  obtain ⟨η, K₀, hη, h0⟩ := exists_le_norm_rayPart_sq hδ hδ1 D₂
  obtain ⟨M, θ₁, hM, hθ₁, h1⟩ := exists_norm_snd_le δ hη
  obtain ⟨D₃, hD₃⟩ := exists_isAxisSolution_zoom D M (by linarith) hδ4
  obtain ⟨K₁, h1⟩ := h1 D₃
  obtain ⟨c₀, hc₀, hw⟩ := hw (2 / 3 * δ) M (min (1 / (48 * (M + L))) θ₁) (by positivity)
    (by linarith) (by positivity)
  refine ⟨D₂, c₀, hc₀, fun c hc hcc N => ?_⟩
  obtain ⟨K, hK, hw⟩ := hw c hc hcc (max N (max 1 (max K₀ K₁)))
  refine ⟨K, hK, fun {κ b} hb hb1 hκ => ?_⟩
  have h2 : |c * (conj b).im ^ 3| = c * b.im ^ 3 := by
    rw [conj_im, abs_mul, abs_pow, abs_neg, abs_of_pos hc, abs_of_pos hb]
  have h3 : |(conj b).im| = b.im := by
    rw [conj_im, abs_neg, abs_of_pos hb]
  obtain ⟨l, hl, hlb, hNl, hl1, hl2, -, h4⟩ := hw (h3.trans_le hb1) (h2.symm ▸ hκ)
  rw [h2] at hl1 hl2
  rw [h3, ← div_le_iff₀ hb, le_min_iff, le_div_iff₀ (by positivity)] at hlb
  obtain ⟨hN, hκ1⟩ := max_le_iff.1 hNl
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hκ1
  obtain ⟨hκ2, hκ3⟩ := max_le_iff.1 hκ2
  -- the length of the field at this scale
  have hk : zoomProfile b.im l (fun t => c * t ^ 3) = slowCube (c * b.im ^ 3 / l) (l / b.im) := by
    funext t
    simp only [zoomProfile, slowCube]
    field_simp
  have ha : δ / 3 ≤ c * b.im ^ 3 / l := (le_div_iff₀ hl).2 (by linarith)
  have ha' : c * b.im ^ 3 / l ≤ 2 / 3 * δ := (div_le_iff₀ hl).2 hl2
  have hθ : |l / b.im| = l / b.im := abs_of_pos (by positivity)
  have hθ0 : |l / b.im| * (M + L) ≤ 1 / 48 := by
    rw [hθ]
    linarith [hlb.1]
  have hθ1 : |l / b.im| ≤ 1 / 48 :=
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith)).trans hθ0
  have h5 {X : ℝ} (hX : X ≤ M) :
      IsFlatProfile (1 / 100) (X + L) (zoomProfile b.im l fun t => c * t ^ 3) := by
    rw [hk]
    exact isFlatProfile_slowCube (by positivity) (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans (hθ0.trans (by norm_num)))
  have h6 {X : ℝ} (hX : X ≤ M) (t : ℝ) (ht : |t| < X + 1) :=
    slowCube_mem ha ha' (by positivity) hδ1 (hθ1.trans (by norm_num)) (t := t) (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans
        (hθ0.trans (by norm_num))) (hθ.trans_le hlb.2)
  rw [← hk] at h6
  have h7 (t : ℝ) : c * (-t) ^ 3 = -(c * t ^ 3) := by ring
  refine ⟨l, hl, ?_, hN, by linarith, hl2, fun {A α β} h => ?_⟩
  · rw [← div_le_iff₀ hb, ← hθ]
    exact hθ1
  · have h8 := (h4 h).1
    have h9 := hD₂ hL4 hκ1 h7 (h5 hM) (fun t ht => (h6 hM t ht).1)
      fun x hx => h8 x (ball_subset_ball hM hx)
    have h10 := h1 hκ3 (h5 le_rfl).contDiff (fun t ht => ?_)
      (hD₃ hL4 hκ1 h7 (h5 le_rfl) (fun t ht => (h6 le_rfl t ht).1) h8)
    · refine ⟨h9, fun z hz => ?_⟩
      have h11 := h0 hκ2 (hk ▸ isFlatProfile_slowCube (by positivity) (by linarith) (by linarith)
        (by linarith)) (fun t ht => (h6 hM t (by linarith)).1) h9 h10 (l⁻¹ • z) (by
          rwa [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hl.le,
            inv_mul_lt_iff₀ hl, mul_comm])
      rwa [rayPart_zoom hl, mk_add_smul_inv_smul hl.ne'] at h11
    · obtain ⟨h9, h10⟩ := h6 le_rfl t (by linarith)
      exact ⟨hδ4.trans_le h9, h10⟩

/-- **Phases before the start of the ray.** -/
theorem exists_hasPhase_before : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ δ₀ : ℝ,
    0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ ε R, 0 < ε → 0 < R →
      ∃ K : ℝ, 0 < K ∧ ∀ {κ : ℝ} {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ}
        {b z : ℂ},
        (∀ i, IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) (A i) (α i) (β i)) →
        -(1 / 2) ≤ b.im → b.im < 0 → K ≤ κ * |c * b.im ^ 3| ^ 3 → δ * ‖z‖ ≤ |c * b.im ^ 3| →
          HasPhase ε R κ |c * b.im ^ 3| A α β (b, z) := by
  obtain ⟨D₀, h0⟩ := exists_mirrorWindow
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, h0⟩ := h0 D hD
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨δ₀, hδ₀, h0⟩ := h0 L hL
  refine ⟨min δ₀ 1, by positivity, fun δ hδ hδδ => ?_⟩
  obtain ⟨hδ₁, hδ₂⟩ := le_min_iff.1 hδδ
  obtain ⟨D₂, c₀, hc₀, h0⟩ := h0 (δ / 4) (by positivity) (by linarith)
  refine ⟨c₀, hc₀, fun c hc hcc ε R hε hR => ?_⟩
  obtain ⟨K₁, hK₁, h1⟩ := exists_hasPhase_of_le_norm_rayPart_sq D₂ (q := δ / 12) (by positivity) hε
    hR.le
  obtain ⟨K₂, hK₂, h0⟩ := h0 c hc hcc K₁
  refine ⟨8 * K₂, by positivity, fun {κ A α β b z} h hb' hb hκ hz => hasPhase_of_mirror ?_⟩
  -- the mirror image of the point
  obtain ⟨b, rfl⟩ : ∃ b', b = conj b' := ⟨conj b, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = conj z' := ⟨conj z, by simp⟩
  rw [conj_im] at hb hb'
  replace hb : 0 < b.im := by linarith
  have hk : |c * (conj b).im ^ 3| = c * b.im ^ 3 := by
    rw [conj_im, abs_mul, abs_pow, abs_neg, abs_of_pos hc, abs_of_pos hb]
  rw [hk] at hκ hz
  rw [RCLike.norm_conj] at hz
  have hκ0 : 0 < κ := (pos_iff_pos_of_mul_pos (lt_of_lt_of_le (by positivity) hκ)).2 (by positivity)
  obtain ⟨l, hl, hlb, hKl, hl1, hl2, h3⟩ := h0 (κ := κ) hb (by linarith) (by linarith)
  have hzl : ‖z‖ ≤ l / 6 := le_of_mul_le_mul_left (hz.trans (hl2.trans_eq (by ring))) hδ
  have h4 := h1 hκ0 hl hKl (l' := c * b.im ^ 3) (le_trans (mul_le_mul_of_nonneg_right
    ((pow_le_of_le_one (by positivity) (by linarith) two_ne_zero).trans_eq (by ring)) hl.le) hl1)
    (by linarith) (fun i => (h3 (h i)).1) fun i p hp => ?_
  · rw [hk]
    simpa [mirror] using h4
  · obtain ⟨hp1, hp2, hκp, hkp⟩ :=
      le_cube_of_mem_closedBall hκ0.le hc.le hb (by linarith) hlb hκ hp
    obtain ⟨l', hl', -, -, -, hl2', h3'⟩ := h0 (κ := κ) hp1 hp2 hκp
    have hll : l / 4 ≤ l' := le_of_mul_le_mul_left (by linarith) hδ
    refine (h3' (h i)).2 p.2 ?_
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at hp
    linarith [norm_le_norm_add_norm_sub' p.2 z, hp.2]

end SeibergWitten.FlatRay
