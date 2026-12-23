/-
Solutions along a flat ray at the critical scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.FromFirstScale
import Canon.Lemmas.SeibergWitten.FlatRay.RayPart
import Canon.Lemmas.SeibergWitten.FlatRay.Window
import Canon.Lemmas.SeibergWitten.MovingField.PhaseOfSquares
import Canon.Lemmas.SeibergWitten.ZeroLine.Potential
import Canon.Lemmas.SeibergWitten.ZeroLine.SliceLimit

/-!
# A flat ray at the critical scale

Let the length of the field along a flat ray be `c t ^ 3`.  On the scale `κ ^ (-1 / 3)`, near the
start of the ray, solutions tend to those which do not change along a line of zeros.  So their zeros
are near the ray, and two solutions are near each other up to a phase.

## Main results

* `SeibergWitten.FlatRay.exists_norm_le_critical`: the zeros.
* `SeibergWitten.FlatRay.exists_hasPhase_critical`: the phases.
-/

open Complex EmbeddedContact Filter Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

/-- Solutions for other components of the perturbation along the first factor. -/
theorem IsAlongZeros.of_abs_sub_le {κ c c' K δ δ' R : ℝ} {m : ℂ} {w α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (h : IsAlongZeros κ c m K δ R w A α β) (hc : |c - c'| + δ ≤ δ') :
    IsAlongZeros κ c' m K δ' R w A α β := by
  have hδ : δ ≤ δ' := by linarith [abs_nonneg (c - c')]
  obtain ⟨c₁, h₁, h₂⟩ := h.exists_isSolutionOn
  exact { h with
    norm_sub_le := fun p hp => (h.norm_sub_le p hp).trans hδ
    norm_fderiv_sub_le := fun p hp x => (h.norm_fderiv_sub_le p hp x).trans (by gcongr)
    exists_isSolutionOn := ⟨c₁, h₁, fun p hp => by
      have h₃ := abs_add_le (c₁ p - c) (c - c')
      rw [sub_add_sub_cancel] at h₃
      linarith [h₂ p hp]⟩ }

end SeibergWitten.ZeroLine

namespace SeibergWitten.FlatRay

variable {c κ l D L N : ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}

/-- Where the part of the spinor along the field vanishes, the product of the two parts is far from
its vacuum value. -/
theorem norm_raySnd_le_of_rayPart_eq_zero {k : ℝ → ℝ} {p : ℂ × ℂ} (hk : 0 < rayFst k p)
    (h : rayPart k α β p = 0) : ‖raySnd k p‖ ≤ ‖conj (α p) * β p - raySnd k p‖ := by
  have h₁ : 0 < √((rayLength k p + rayFst k p) / 2) := by
    have : 0 ≤ rayLength k p := Real.sqrt_nonneg _
    positivity
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ∧ rayVacuumFst k p = s := ⟨_, h₁, rfl⟩
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h₂ : s ^ 2 * α p + conj (raySnd k p) * β p = 0 := by
    rw [rayPart, firstPart, div_eq_zero_iff, ofReal_eq_zero, rayVacuumSnd, hs'] at h
    rcases h with h | h
    · rw [map_div₀, conj_ofReal] at h
      field_simp at h
      linear_combination h
    · have : 0 < ‖(s : ℂ)‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖raySnd k p / s‖]
  have h₃ : (conj (raySnd k p) * (conj (α p) * β p)).re ≤ 0 := by
    have h₄ : conj (raySnd k p) * (conj (α p) * β p) = (-(s ^ 2 * ‖α p‖ ^ 2) : ℝ) := by
      push_cast
      rw [← conj_mul']
      linear_combination conj (α p) * h₂
    rw [h₄, ofReal_re]
    exact neg_nonpos.2 (by positivity)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h₄ := norm_sub_sq_real (conj (α p) * β p) (raySnd k p)
  have h₅ : inner ℝ (conj (α p) * β p) (raySnd k p) =
      (conj (raySnd k p) * (conj (α p) * β p)).re := by
    rw [Complex.inner]
    simp
    ring
  rw [h₄, h₅]
  linarith [sq_nonneg ‖conj (α p) * β p‖]

/-- At the critical scale the points of the ray are near its start. -/
private theorem exists_abs_le (hc : 0 < c) (N : ℝ) {η : ℝ} (hη : 0 < η) : ∃ l₀ : ℝ, 0 < l₀ ∧
    ∀ {l t : ℝ}, 0 < l → l ≤ l₀ → |c * t ^ 3| ≤ N * l → |t| ≤ η := by
  refine ⟨c * η ^ 3 / (|N| + 1), by positivity, fun {l t} hl0 hl ht => ?_⟩
  by_contra! h
  rw [le_div_iff₀ (by positivity)] at hl
  have h₁ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hη.le three_ne_zero) hc
  rw [abs_mul, abs_pow, abs_of_pos hc] at ht
  nlinarith [le_abs_self N]

/-- **At the critical scale** solutions along a ray are solutions along a line of zeros. -/
private theorem exists_isAlongZeros_cube : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ N, ∃ K : ℝ, 0 < K ∧ ∀ δ R, 0 < δ → δ ≤ 1 → 0 < R →
      ∃ K' : ℝ, ∀ {κ l : ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, K' ≤ κ →
        l = κ ^ (-(1 / 3) : ℝ) → IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β →
        |c * b.im ^ 3| ≤ N * l → 0 < l ∧ l ^ 3 * κ = 1 ∧ |b.im| ≤ 1 ∧
          IsAlongZeros 1 (c * b.im ^ 3 / l) (-(I / 2)) K δ R
            (raySnd (zoomProfile b.im l fun t => c * t ^ 3)) (zoomForm b l A) (zoomSection b l α)
            (zoomSection b l β) := by
  obtain ⟨D₀, H⟩ := exists_isAlongZeros
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₁, δ₁, hδ₁, H⟩ := H D hD
  refine ⟨L₁ + 1, fun L hL => ⟨δ₁ / (6 * (|L₁| + 2) ^ 2), by positivity, fun c hc hc₀ N => ?_⟩⟩
  obtain ⟨K, hK, H⟩ := H N
  refine ⟨K, hK, fun δ R hδ hδ1 hR => ?_⟩
  obtain ⟨K₁, H⟩ := H δ R hδ hδ1 hR
  set η := min 1 (δ / (24 * c * (R + 1))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨l₀, hl₀, h₁⟩ := exists_abs_le hc N hη0
  refine ⟨max K₁ ((1 / l₀ + R / η) ^ 3), fun {κ l α β A b} hκ hl h hb => ?_⟩
  obtain ⟨hl0, hκl, hlT⟩ := scale_bounds (by positivity) ((le_max_right _ _).trans hκ) hl
  have hlR : 0 ≤ l * (R / η) := by positivity
  have hll : 0 ≤ l * (1 / l₀) := by positivity
  have h₂ : l * (1 / l₀) ≤ 1 := by linarith
  have h₃ : l * (R / η) ≤ 1 := by linarith
  rw [mul_one_div, div_le_one hl₀] at h₂
  rw [mul_div_assoc', div_le_one hη0] at h₃
  have h₄ := h₁ hl0 h₂ hb
  have hb1 : |b.im| ≤ 1 := h₄.trans (min_le_left _ _)
  refine ⟨hl0, hκl, hb1, ?_⟩
  have hk : zoomProfile b.im 1 (fun t => c * t ^ 3) = fun x => c * (b.im + x) ^ 3 := by
    funext x
    simp [zoomProfile]
  have h₅ := H (b := 0) ((le_max_left _ _).trans hκ) hl
    (k := zoomProfile b.im 1 fun t => c * t ^ 3) (A := zoomForm b 1 A) (α := zoomSection b 1 α)
    (β := zoomSection b 1 β) ?_ ?_ ?_ ?_ fun b' hb' => (h b hb1).zoom_one
      (by linarith [mem_ball_zero_iff.1 hb'])
  · rw [zero_im, zoomForm_zoomForm, zoomSection_zoomSection _ zero_le_one,
      zoomSection_zoomSection _ zero_le_one, zoomProfile_zoomProfile, one_mul] at h₅
    simpa [zoomProfile] using h₅
  · rw [hk]
    fun_prop
  · intro t ht n hn hn4
    rw [hk, iteratedDeriv_comp_const_add n (fun t => c * t ^ 3)]
    rw [zero_im, sub_zero] at ht
    have h₅ := abs_add_le b.im t
    refine (abs_iteratedDeriv_cube_le hc.le (R := |L₁| + 2) (by linarith [abs_nonneg L₁])
      (by linarith [le_abs_self L₁]) hn hn4).trans ?_
    linarith [(le_div_iff₀ (by positivity)).1 hc₀]
  · intro t ht
    rw [zero_im, sub_zero] at ht
    have h₅ : |b.im + 1 * t| ≤ 2 * η := by
      have := abs_add_le b.im t
      rw [one_mul]
      linarith
    have h₆ : deriv (fun t : ℝ => c * t ^ 3) (b.im + 1 * t) = 3 * c * (b.im + 1 * t) ^ 2 := by
      simp
      ring
    rw [deriv_zoomProfile one_ne_zero, h₆, abs_mul, abs_pow, abs_of_pos (by positivity)]
    have h₇ : η * (24 * c * (R + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h₈ : |b.im + 1 * t| ^ 2 ≤ 4 * η := by
      have := pow_le_pow_left₀ (abs_nonneg _) h₅ 2
      nlinarith [min_le_left 1 (δ / (24 * c * (R + 1)))]
    have h₉ : 3 * c * |b.im + 1 * t| ^ 2 * (R + 1) ≤ 3 * c * (4 * η) * (R + 1) := by gcongr
    linarith
  · simpa [zoomProfile] using hb

/-- **Between the critical scale and the scale one** the zeros are near the ray. -/
private theorem exists_norm_sub_le_cube : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ N, ∃ M : ℝ, 0 < M ∧ ∀ {κ l : ℝ}
      {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b z : ℂ}, 0 < l → l ^ 3 * κ = 1 →
        IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β → |b.im| ≤ 1 →
        |c * b.im ^ 3| ≤ N * l → M * l ≤ ‖z‖ → ‖z‖ < 2 →
          ‖conj (α (b, z)) * β (b, z) - raySnd (fun t => c * t ^ 3) (b, z)‖ ≤ ‖z‖ / 16 := by
  obtain ⟨D₀, H⟩ := exists_isRaySolutionTo
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₁, δ₁, hL₁, hδ₁, -, H⟩ := H D hD
  refine ⟨L₁, fun L hL => ⟨δ₁ / (6 * (|L₁| + 2) ^ 2), by positivity, fun c hc hc₀ N => ?_⟩⟩
  obtain ⟨M, hM, H⟩ := H N
  refine ⟨2 * M, by positivity, fun {κ l α β A b z} hl hκ h hb1 hb hz hz2 => ?_⟩
  have h₁ := (h b hb1).zoom_one (b := 0) (L' := L₁) (by rwa [norm_zero, zero_add])
  rw [zero_im, zoomForm_zoomForm, zoomSection_zoomSection _ zero_le_one,
    zoomSection_zoomSection _ zero_le_one, zoomProfile_zoomProfile, one_mul] at h₁
  have h₂ := H hl hκ le_rfl (k := fun t => c * t ^ 3) (by fun_prop) (fun t ht n hn hn4 => ?_) hb h₁
  · exact (h₂.norm_sub_le (by linarith) (by positivity) (p := (b, z))
      (by simp; positivity) (by linarith) hz2).1
  · have h₂ := abs_add_le (t - b.im) b.im
    rw [sub_add_cancel] at h₂
    refine (abs_iteratedDeriv_cube_le hc.le (R := |L₁| + 2) (by linarith [abs_nonneg L₁])
      (by linarith [le_abs_self L₁]) hn hn4).trans ?_
    linarith [(le_div_iff₀ (by positivity)).1 hc₀]

/-- **The limit at the critical scale.** -/
private theorem exists_subseq_tendsto {K : ℝ} (hK : 0 < K) {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ N) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℝ), StrictMono φ ∧ Continuous g ∧ ∀ {w α β : ℕ → ℂ × ℂ → ℂ}
      {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, (∀ n, IsAlongZeros 1 (a n) (-(I / 2)) K (1 / (n + 1))
        (n + 1) (w n) (A n) (α n) (β n)) → ∀ B,
          TendstoUniformlyOn (fun n p => ‖β (φ n) p‖) (fun p => ‖betaSection (-(I / 2)) g p.2‖)
            atTop (closedBall 0 B) ∧
          TendstoUniformlyOn (fun n p => conj (α (φ n) p) * β (φ n) p)
            (fun p => -(I / 2) * conj p.2) atTop (closedBall 0 B) := by
  obtain ⟨a₀, -, φ, hφ, ha₀⟩ := isCompact_Icc.tendsto_subseq fun n => abs_le.1 (ha n)
  have hm : -(I / 2) ≠ 0 := by simp
  obtain ⟨g, hg⟩ := exists_isPotential one_pos hm a₀
  have hφ' : Tendsto (fun n => (φ n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  refine ⟨φ, g, hφ, hg.contDiff.continuous, fun {w α β A} h B => (tendstoUniformlyOn_norm one_pos hm
    hK (δ := fun n => |a (φ n) - a₀| + 1 / (φ n + 1)) (R := fun n => φ n + 1) ?_ hφ'
      (fun n => (h (φ n)).of_abs_sub_le le_rfl) hg B).2⟩
  have h₁ := (ha₀.sub_const a₀).abs.add (tendsto_inv_atTop_zero.comp hφ')
  rw [sub_self, abs_zero, add_zero] at h₁
  exact h₁.congr fun n => by simp

/-- **At the critical scale** the zeros are near the ray. -/
theorem exists_norm_le_critical : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ c₀ : ℝ,
    0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ N ε, 0 < ε → ∃ K : ℝ, ∀ {κ : ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {α β : ℂ × ℂ → ℂ} {b z : ℂ}, K ≤ κ →
      IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) A α β → 0 < b.im →
      c * b.im ^ 3 ≤ N * κ ^ (-(1 / 3) : ℝ) → ‖z‖ < 2 →
      rayPart (fun t => c * t ^ 3) α β (b, z) = 0 → ‖z‖ ≤ ε * κ ^ (-(1 / 3) : ℝ) := by
  obtain ⟨D₁, H₁⟩ := exists_isAlongZeros_cube
  obtain ⟨D₂, H₂⟩ := exists_norm_sub_le_cube
  refine ⟨max D₁ D₂, fun D hD => ?_⟩
  obtain ⟨L₁, H₁⟩ := H₁ D ((le_max_left _ _).trans hD)
  obtain ⟨L₂, H₂⟩ := H₂ D ((le_max_right _ _).trans hD)
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  obtain ⟨c₁, hc₁, H₁⟩ := H₁ L ((le_max_left _ _).trans hL)
  obtain ⟨c₂, hc₂, H₂⟩ := H₂ L ((le_max_right _ _).trans hL)
  refine ⟨min (min c₁ c₂) (1 / 6), by positivity, fun c hc hc₀ N ε hε => ?_⟩
  have hc6 := hc₀.trans (min_le_right _ _)
  obtain ⟨K, hK, H₁⟩ := H₁ c hc (hc₀.trans ((min_le_left _ _).trans (min_le_left _ _))) N
  obtain ⟨M, hM, H₂⟩ := H₂ c hc (hc₀.trans ((min_le_left _ _).trans (min_le_right _ _))) N
  choose K' H₁ using fun n : ℕ => H₁ (1 / (n + 1)) (n + 1) (by positivity)
    (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)) (by positivity)
  by_contra! h
  choose κ A α β b z hκ hA hb0 hb hz2 hz hε' using fun n : ℕ => h (K' n)
  set l : ℕ → ℝ := fun n => κ n ^ (-(1 / 3) : ℝ) with hl
  have h₁ (n : ℕ) : |c * (b n).im ^ 3| ≤ N * l n := by
    rw [abs_of_pos (mul_pos hc (pow_pos (hb0 n) 3))]
    exact hb n
  choose hl0 hκl hb1 hZ using fun n => H₁ n (hκ n) rfl (hA n) (h₁ n)
  have hraySnd (n : ℕ) : ‖z n‖ / 4 ≤ ‖raySnd (fun t => c * t ^ 3) (b n, z n)‖ := by
    have h₂ : |deriv (fun t : ℝ => c * t ^ 3) (b n).im| ≤ 1 / 2 := by
      have h₃ : deriv (fun t : ℝ => c * t ^ 3) (b n).im = 3 * c * (b n).im ^ 2 := by
        simp
        ring
      rw [h₃, abs_of_nonneg (by positivity)]
      have := (sq_le_one_iff_abs_le_one _).2 (hb1 n)
      nlinarith
    have h₃ := norm_sub_norm_le (conj (z n))
      (deriv (fun t : ℝ => c * t ^ 3) (b n).im * (z n).re : ℝ)
    rw [norm_conj, norm_real, Real.norm_eq_abs, abs_mul] at h₃
    have h₄ : |deriv (fun t : ℝ => c * t ^ 3) (b n).im| * |(z n).re| ≤ 1 / 2 * ‖z n‖ :=
      mul_le_mul h₂ (abs_re_le_norm _) (abs_nonneg _) (by norm_num)
    rw [raySnd, norm_mul]
    simp only [norm_neg, norm_div, norm_I, Complex.norm_ofNat]
    linarith
  have h₂ (n : ℕ) := norm_raySnd_le_of_rayPart_eq_zero (k := fun t => c * t ^ 3) (p := (b n, z n))
    (mul_pos hc (pow_pos (hb0 n) 3)) (hz n)
  have h₃ (n : ℕ) : ‖z n‖ < M * l n := by
    by_contra! h₄
    have h₅ := H₂ (hl0 n) (hκl n) (hA n) (hb1 n) (h₁ n) h₄ (hz2 n)
    have h₆ : 0 < ‖z n‖ := (mul_pos hM (hl0 n)).trans_le h₄
    linarith [h₂ n, hraySnd n]
  obtain ⟨φ, g, hφ, -, h₄⟩ := exists_subseq_tendsto (N := N) hK
    (a := fun n => c * (b n).im ^ 3 / l n) fun n => by
      rw [abs_div, abs_of_pos (hl0 n), div_le_iff₀ (hl0 n)]
      exact h₁ n
  have h₅ := (h₄ hZ M).2
  rw [Metric.tendstoUniformlyOn_iff] at h₅
  have h₆ : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < ε / 8 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually_lt_const
      (by positivity)
  obtain ⟨n, ⟨hn, hn'⟩, hnM⟩ := (((h₅ (ε / 8) (by positivity)).and h₆).and
    ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop M)).exists
  have hln := hl0 (φ n)
  have hln' : (l (φ n) : ℂ) ≠ 0 := ofReal_ne_zero.2 hln.ne'
  set p : ℂ × ℂ := (0, z (φ n) / l (φ n)) with hp
  have hp2 : ‖p.2‖ = ‖z (φ n)‖ / l (φ n) := by
    rw [hp, norm_div, norm_real, Real.norm_of_nonneg hln.le]
  have hpz : (b (φ n), 0) + l (φ n) • p = (b (φ n), z (φ n)) := by
    ext
    · simp [hp]
    · simp [hp, mul_div_cancel₀ _ hln']
  have hpM : ‖p‖ < M := by
    rw [Prod.norm_def, hp2, norm_zero, max_lt_iff, div_lt_iff₀ hln]
    exact ⟨hM, h₃ _⟩
  have h₇ := hn p (mem_closedBall_zero_iff.2 hpM.le)
  have h₈ := (hZ (φ n)).norm_sub_le p (mem_ball_zero_iff.2 (by
    simp only [Function.comp_apply] at hnM
    linarith))
  have h₉ : ‖raySnd (zoomProfile (b (φ n)).im (l (φ n)) fun t => c * t ^ 3) p‖ ≤
      ‖conj (zoomSection (b (φ n)) (l (φ n)) (α (φ n)) p) *
        zoomSection (b (φ n)) (l (φ n)) (β (φ n)) p -
          raySnd (zoomProfile (b (φ n)).im (l (φ n)) fun t => c * t ^ 3) p‖ := by
    rw [conj_zoomSection_mul _ p hln, raySnd_zoomProfile _ p hln.ne', hpz, ← smul_sub, norm_smul,
      norm_smul]
    gcongr
    exact h₂ (φ n)
  have h₁₀ : ‖-(I / 2) * conj p.2‖ = ‖p.2‖ / 2 := by
    rw [norm_mul, norm_conj]
    simp
    ring
  have h₁₁ : ε < ‖p.2‖ := by
    rw [hp2, lt_div_iff₀ hln]
    exact hε' _
  rw [dist_eq_norm'] at h₇
  generalize conj (zoomSection (b (φ n)) (l (φ n)) (α (φ n)) p) *
    zoomSection (b (φ n)) (l (φ n)) (β (φ n)) p = x at *
  generalize raySnd (zoomProfile (b (φ n)).im (l (φ n)) fun t => c * t ^ 3) p = w at *
  have h₁₂ := norm_sub_norm_le (-(I / 2) * conj p.2) w
  have h₁₃ := norm_sub_le_norm_sub_add_norm_sub x (-(I / 2) * conj p.2) w
  rw [norm_sub_rev (-(I / 2) * conj p.2) w] at h₁₂ h₁₃
  linarith

/-- **Phases at the critical scale.** -/
theorem exists_hasPhase_critical : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ c₀ : ℝ,
    0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → ∀ N ε R, 0 < ε → 0 < R → ∃ K : ℝ, ∀ {κ : ℝ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : Fin 2 → ℂ × ℂ → ℂ} {b z : ℂ}, K ≤ κ →
      (∀ i, IsAlongRay D L κ {b | |b.im| ≤ 1} (fun t => c * t ^ 3) (A i) (α i) (β i)) →
      |c * b.im ^ 3| ≤ N * κ ^ (-(1 / 3) : ℝ) → ‖z‖ ≤ N * κ ^ (-(1 / 3) : ℝ) →
        HasPhase ε R κ (κ ^ (-(1 / 3) : ℝ)) A α β (b, z) := by
  obtain ⟨D₀, H⟩ := exists_isAlongZeros_cube
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, H⟩ := H D hD
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H L hL
  refine ⟨c₀, hc₀, fun c hc hcc N ε R hε hR => ?_⟩
  obtain ⟨K, hK, H⟩ := H c hc hcc N
  choose K' H using fun n : ℕ => H (1 / (n + 1)) (n + 1) (by positivity)
    (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)) (by positivity)
  by_contra! h
  choose κ A α β b z hκ hA hb hz hph using fun n : ℕ => h (K' n)
  have hZ (n : ℕ) (i : Fin 2) := H n (hκ n) rfl (hA n i) (hb n)
  obtain ⟨φ, g, hφ, hg, h₁⟩ := exists_subseq_tendsto (N := N) hK
    (a := fun n => c * (b n).im ^ 3 / κ n ^ (-(1 / 3) : ℝ)) fun n => by
      rw [abs_div, abs_of_pos (hZ n 0).1, div_le_iff₀ (hZ n 0).1]
      exact hb n
  set B := |N| + R + 2 with hB
  have hB0 : 0 < B := by positivity
  -- the second part of the limit is bounded below
  obtain ⟨δ₁, hδ₁, h₂⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ z ∈ closedBall (0 : ℂ) B,
      2 * δ₁ ≤ ‖betaSection (-(I / 2)) g z‖ := by
    obtain ⟨z₀, -, h₂⟩ := (isCompact_closedBall (0 : ℂ) B).exists_isMinOn
      ⟨0, mem_closedBall_self hB0.le⟩ (f := fun z => ‖betaSection (-(I / 2)) g z‖) (by
        unfold betaSection
        fun_prop)
    refine ⟨‖betaSection (-(I / 2)) g z₀‖ / 2, ?_, fun z hz => ?_⟩
    · have : betaSection (-(I / 2)) g z₀ ≠ 0 := by simp [betaSection]
      positivity
    · linarith [isMinOn_iff.1 h₂ z hz]
  obtain ⟨C, hC⟩ : ∃ C, |N| + 1 + (1 + B) + (1 + K * (1 + B)) + 1 / δ₁ ≤ C := ⟨_, le_rfl⟩
  obtain ⟨δ, hδ, H₁⟩ := exists_phase_of_squares C hε
  have h₃ (i : Fin 2) := h₁ (fun n => (hZ n i).2.2.2) B
  simp only [Metric.tendstoUniformlyOn_iff] at h₃
  obtain ⟨n, ⟨hn, hn'⟩, hnB⟩ := (((eventually_all.2 fun i => (h₃ i).1 (min δ₁ (δ / 2))
    (by positivity)).and (eventually_all.2 fun i => (h₃ i).2 (δ / 2) (by positivity))).and
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop B)).exists
  refine hph (φ n) ?_
  obtain ⟨hl0, hκl, -, -⟩ := hZ (φ n) 0
  have hzN := hz (φ n)
  have hbN := hb (φ n)
  have hZ (i : Fin 2) := (hZ (φ n) i).2.2.2
  generalize κ (φ n) ^ (-(1 / 3) : ℝ) = l at *
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0.ne'
  have hU : ball (0 : ℂ × ℂ) B ⊆ ball 0 ((φ n : ℝ) + 1) := ball_subset_ball (by
    simp only [Function.comp_apply] at hnB
    linarith)
  choose c' hc' hc'' using fun i => (hZ i).exists_isSolutionOn
  have h₄ := H₁ isOpen_ball (fun i => (hc' i).mono hU) ?_ ?_
  · obtain ⟨g', hg', h₄⟩ := h₄
    have h₅ := hasPhase_of_zoom (ε := ε) (R := R) (κ := κ (φ n)) (l := 1) (A := A (φ n))
      (α := α (φ n)) (β := β (φ n)) (b := b (φ n)) (p := (0, z (φ n) / l)) hl0 ?_
    · have hpz : (b (φ n), 0) + l • ((0, z (φ n) / l) : ℂ × ℂ) = (b (φ n), z (φ n)) := by
        ext
        · simp
        · simp [mul_div_cancel₀ _ hl']
      rwa [mul_one, hpz] at h₅
    · have h₅ : ‖((0, z (φ n) / l) : ℂ × ℂ)‖ ≤ |N| := by
        rw [Prod.norm_def, norm_zero, norm_div, norm_real, Real.norm_of_nonneg hl0.le, max_le_iff,
          div_le_iff₀ hl0]
        exact ⟨abs_nonneg N, hzN.trans (by gcongr; exact le_abs_self N)⟩
      have h₆ (q : ℂ × ℂ) (hq : q ∈ ball ((0, z (φ n) / l) : ℂ × ℂ) R) :
          closedBall q 1 ⊆ ball 0 B := closedBall_subset_ball' (by
        rw [dist_zero_right]
        have := norm_sub_norm_le q (0, z (φ n) / l)
        linarith [mem_ball_iff_norm.1 hq])
      rw [hκl]
      refine ⟨g', ?_, ?_⟩
      · simp only [mul_one, Real.sqrt_one, div_one]
        exact hg'.mono fun q hq => h₆ q hq (mem_closedBall_self zero_le_one)
      · simp only [mul_one, Real.sqrt_one, div_one]
        exact fun q hq => h₄ q (h₆ q hq)
  · intro i q hq
    have hqB := mem_ball_zero_iff.1 hq
    have hq2 : ‖q.2‖ ≤ B := (norm_snd_le q).trans hqB.le
    have h₅ : 1 / ((φ n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [(φ n).cast_nonneg (α := ℝ)]) (by positivity)
    have h₆ : K * (1 + ‖q.2‖) ≤ K * (1 + B) := by gcongr
    have hKB : 0 ≤ K * (1 + B) := by positivity
    have hδ' : 0 < 1 / δ₁ := by positivity
    have h₇ := (hZ i).norm_sq_le q (hU hq)
    have h₈ {t t' : ℝ} (h : t ^ 2 + t' ^ 2 ≤ K * (1 + ‖q.2‖)) : t ≤ C := by
      nlinarith [sq_nonneg (t - 1), sq_nonneg t', abs_nonneg N]
    refine ⟨?_, ?_, h₈ h₇, h₈ ((add_comm _ _).trans_le h₇), ?_, fun x => ?_⟩
    · have h₉ := hc'' i q (hU hq)
      have h₁₀ : |c * (b (φ n)).im ^ 3 / l| ≤ |N| := by
        rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
        exact hbN.trans (by gcongr; exact le_abs_self N)
      linarith [abs_sub_abs_le_abs_sub (c' i q) (c * (b (φ n)).im ^ 3 / l)]
    · have h₉ := (hZ i).norm_sub_le q (hU hq)
      have h₁₀ := norm_sub_norm_le (raySnd (zoomProfile (b (φ n)).im l fun t => c * t ^ 3) q)
        (-(I / 2) * conj q.2)
      have h₁₁ : ‖-(I / 2) * conj q.2‖ = ‖q.2‖ / 2 := by
        rw [norm_mul, norm_conj]
        simp
        ring
      linarith [abs_nonneg N]
    · have h₉ := hn i q (ball_subset_closedBall hq)
      have h₁₀ := h₂ q.2 (mem_closedBall_zero_iff.2 hq2)
      rw [Real.dist_eq] at h₉
      have h₁₁ := (abs_lt.1 (h₉.trans_le (min_le_left _ _))).2
      calc 1 = 1 / δ₁ * δ₁ := by field_simp
        _ ≤ C * ‖zoomSection (b (φ n)) l (β (φ n) i) q‖ := by
          gcongr <;> linarith [abs_nonneg N]
    · have h₉ : K * (1 + ‖q.2‖) * ‖x‖ ≤ C * ‖x‖ := by
        gcongr
        linarith [abs_nonneg N]
      exact ((hZ i).norm_covariantDeriv_le q (hU hq) x).imp h₉.trans' h₉.trans'
  · intro q hq
    have hq' := ball_subset_closedBall hq
    have h₅ := hn 0 q hq'
    have h₆ := hn 1 q hq'
    have h₇ := hn' 0 q hq'
    have h₈ := hn' 1 q hq'
    rw [Real.dist_eq] at h₅ h₆
    rw [dist_eq_norm'] at h₇
    rw [dist_eq_norm] at h₈
    have h₉ := abs_lt.1 (h₅.trans_le (min_le_right _ _))
    have h₁₀ := abs_lt.1 (h₆.trans_le (min_le_right _ _))
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_lt_add h₇ h₈).trans_eq (add_halves δ)).le⟩

end SeibergWitten.FlatRay
