/-
The strips behind the pages of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineDomain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck

/-!
# The strips behind the pages

Behind the pages of an aligned field the circles are squeezed, and then the lines run through the
neck of a small handle. In strips along the lines, all the way to the core, the quarter turn about
the lines is known.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsScaled.isLineMap`: the lines in the neck of a handle.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_forall_mem_strip`: the strips.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- In the neck of a handle the quarter turn about the lines is known. -/
theorem ExactField.IsScaled.isLineMap {N : ExactField o} {σ : ℝ}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (h : N.IsScaled H.toExactField σ μ B φ) (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) {n : ℂ × ℝ → M}
    {D : Set (ℂ × ℝ)} (hn : N.IsLineStrip (-σ) w D n) {t : ℝ}
    (hnφ : ∀ (z : ℂ) (s : ℝ), 0 < s → |z.im| < H.stretch s ^ 2 →
      neckPoint w H.radius (z, s) ∈ ball 0 B →
        n (z.re + σ * μ ^ 2 * z.im * I, t - μ * s) = φ (neckPoint w H.radius (z, s)))
    {z : ℂ} {s : ℝ} (hs : 0 < s) (hz : |z.im| < H.stretch s ^ 2)
    (hB : neckPoint w H.radius (z, s) ∈ ball 0 B)
    (hp : (z.re + σ * μ ^ 2 * z.im * I, t - μ * s) ∈ D) :
    N.IsLineMap (-σ) (μ ^ 2 * H.stretch s ^ 2 * I) n
      (z.re + σ * μ ^ 2 * z.im * I, t - μ * s) := by
  have hτ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have h0 : 0 < (μ ^ 2 * H.stretch s ^ 2 * I : ℂ).im := by
    have h1 := H.stretch_pos s
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul, im_ofReal_mul, I_im, mul_one]
    positivity
  obtain ⟨-, ℓ, -, hℓ⟩ := hn.exists_isLineFrame hτ (ν := fun _ => μ ^ 2 * H.stretch s ^ 2 * I)
    contDiffOn_const (fun _ _ => h0) fun _ _ _ => rfl
  refine (hn.isLineMap_iff hτ hp rfl h0 (hℓ _ hp).1).2 ?_
  have h1 := H.isLineMap z s hs hz.le
  have h2 : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, s), n (q.1.re + σ * μ ^ 2 * q.1.im * I, t - μ * q.2) =
      φ (neckPoint w H.radius q) := by
    have h3 : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, s), 0 < q.2 :=
      (continuous_snd.tendsto _).eventually (lt_mem_nhds hs)
    have h4 : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, s), |q.1.im| < H.stretch q.2 ^ 2 := by
      have h5 := H.contDiff_stretch.continuous
      exact (isOpen_lt (f := fun q : ℂ × ℝ => |q.1.im|) (by fun_prop) (by fun_prop)).mem_nhds hz
    filter_upwards [h3, h4, h1.contMDiffAt.continuousAt (isOpen_ball.mem_nhds hB)] with q h3 h4 h5
    exact hnφ q.1 q.2 h3 h4 h5
  have h3 := h1.hasSameLengths (H.stretch_pos s) h.isSmoothChart (h.source_eq ▸ hB) hσ hμ
    (hn.contMDiffAt _ hp) h2 (hℓ _ hp).1
  rw [hnφ z s hs hz hB]
  refine fun a b hab =>
    h3 a b (Eq.trans (Finset.sum_congr rfl fun k _ => congrArg (a k • ·) ?_) hab)
  refine (congrArg (μ⁻¹ • ·) ((pushedFrame_apply (h.source_eq ▸ hB) k).trans
    (h.mfderiv_frame _ hB k))).trans (inv_smul_smul₀ hμ.ne' _)

namespace AlignedField

/-- Behind the front the circles are squeezed until they fit to the neck of the handle. -/
theorem mul_exp_eq (N : AlignedField F A H P ν ε δ μ B) (hδ : 0 < δ) (hμ : 0 < μ)
    (j : Fin g ⊕ Fin g) {k : ℝ}
    (hk : ∀ z t, |z.im| < δ → 1 ≤ t → ν j (z, t) = k * Real.exp (-2 * t) * I) :
    k * Real.exp (-2 * (N.delay j / μ)) =
      (μ * (H.stretch (d + 1) * Real.exp (-(d + 1)))) ^ 2 := by
  have h0 := N.lt_delay j
  have h1 := N.turn_eq j 0 μ (by simpa using hδ) ⟨le_rfl, by linarith⟩
  rw [div_self hμ.ne', hk 0 1 (by simpa using hδ) le_rfl] at h1
  have h2 : k * Real.exp (-2 * 1) = μ ^ 2 * H.stretch ((N.delay j - μ) / μ) ^ 2 := by
    refine ofReal_injective ?_
    rw [ofReal_mul, ofReal_mul, ofReal_pow, ofReal_pow]
    exact mul_right_cancel₀ I_ne_zero h1
  have h3 : d + 1 ≤ (N.delay j - μ) / μ := (le_div_iff₀ hμ).2 (by linarith)
  rw [H.stretch_eq h3] at h2
  have h4 : Real.exp (-2 * (N.delay j / μ)) =
      Real.exp (-2 * 1) * Real.exp (2 - 2 * (N.delay j / μ)) := by
    rw [← Real.exp_add]
    ring_nf
  have h5 : Real.exp ((N.delay j - μ) / μ - (d + 1)) ^ 2 * Real.exp (2 - 2 * (N.delay j / μ)) =
      Real.exp (-(d + 1)) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h4, ← mul_assoc, h2]
  linear_combination μ ^ 2 * H.stretch (d + 1) ^ 2 * h5

/-- **The strips behind the pages**, in which the quarter turn about the lines is known. -/
theorem exists_forall_mem_strip (hw : 0 < w) (hδ : 0 < δ) (hν : ∀ j, IsSqueeze w δ (P j) (ν j))
    (hB : H.radius (d + 1) + 1 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ > 0, ∀ N : AlignedField F A H P ν ε δ μ B, ∀ j, ∀ p ∈ N.strip η j,
      p ∈ lineDomain δ μ (-δ) (N.delay j) ∧ 0 < (N.turn j p).im ∧
        N.IsLineMap (-zeroSign j) (N.turn j p) (N.line j) p := by
  choose k hk hkν using fun j => (hν j).exists_eq_exp
  obtain ⟨K, hK⟩ := Finite.exists_le k
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := d + 1)).exists_bound_of_continuousOn
    H.contDiff_stretch.continuous.continuousOn
  have h0 (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * a < b := by
    have h1 : Tendsto (fun η : ℝ => η * a) (𝓝[>] 0) (𝓝 (0 * a)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const a
    exact h1.eventually_lt_const (by simpa using hb)
  have hm : 0 < (H.stretch (d + 1) * Real.exp (-(d + 1))) ^ 2 :=
    pow_pos (mul_pos (H.stretch_pos _) (Real.exp_pos _)) 2
  obtain ⟨η, h1, h2, h3, h4, h5⟩ := ((h0 K hδ).and ((h0 (C ^ 2 * K) (mul_pos hδ hm)).and
    ((h0 1 one_pos).and ((h0 (w * C ^ 2 / (π * H.core ^ 2)) one_pos).and
      self_mem_nhdsWithin)))).exists
  refine ⟨η, h5, fun μ hμ N j p hp => ?_⟩
  obtain ⟨ht, hy⟩ := hp
  replace h5 : 0 < η := h5
  set s := (N.delay j - p.2) / μ with hs
  replace hy : |p.1.im| < η * (μ ^ 2 * H.stretch s ^ 2) := hy
  have hs0 : 0 < s := div_pos (sub_pos.2 ht.2) hμ
  have hps : N.delay j - μ * s = p.2 := by
    rw [hs, mul_div_cancel₀ _ hμ.ne', sub_sub_cancel]
  have hexp := N.mul_exp_eq hδ hμ j (hkν j)
  have hSC (hs : s ≤ d + 1) : H.stretch s ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (H.stretch_pos s).le ((le_abs_self _).trans (hC s ⟨hs0.le, hs⟩)) 2
  have h6 : |p.1.im| < δ * Real.exp (-2 * max p.2 0 / μ) := by
    rw [max_eq_left ht.1.le, mul_div_assoc]
    rcases le_or_gt (d + 1) s with h6 | h6
    · rw [← Handle.exp_eq_stretch hexp hμ h6, hps, ← mul_assoc] at hy
      refine hy.trans_le (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact (mul_le_mul_of_nonneg_left (hK j) h5.le).trans h1.le
    · have h7 : η * (μ ^ 2 * H.stretch s ^ 2) ≤ δ * Real.exp (-2 * (N.delay j / μ)) := by
        refine le_of_mul_le_mul_left ?_ (hk j)
        rw [mul_left_comm (k j) δ, hexp, mul_pow, mul_left_comm δ]
        have h8 := mul_le_mul (hK j) (hSC h6.le) (sq_nonneg _) ((hk j).le.trans (hK j))
        nlinarith [mul_le_mul_of_nonneg_left h8 (mul_pos h5 (pow_pos hμ 2)).le,
          mul_lt_mul_of_pos_left h2 (pow_pos hμ 2)]
      refine hy.trans_le (h7.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hδ.le))
      have h8 := div_le_div_of_nonneg_right ht.2.le hμ.le
      linarith
  have h7 : |p.1.im| < δ := h6.trans_le (mul_exp_max_le hδ.le hμ _)
  have h8 : p ∈ lineDomain δ μ (-δ) (N.delay j) := ⟨⟨by linarith [ht.1], ht.2⟩, h6⟩
  have h9 (hp : μ ≤ p.2) : N.turn j p = μ ^ 2 * H.stretch s ^ 2 * I := by
    refine (if_neg hp.not_gt).trans (congrArg (· * I) ?_)
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul]
    rfl
  refine ⟨h8, ?_⟩
  rcases lt_or_ge (d + 1) s with h10 | h10
  · have h11 : p.2 < N.delay j - μ * (d + 1) := by
      have h11 := mul_lt_mul_of_pos_left h10 hμ
      linarith
    have h12 : N.turn j p = ν j (p.1, p.2 / μ) := by
      by_cases h12 : p.2 < μ
      · exact if_pos h12
      · rw [h9 (not_lt.1 h12), N.turn_eq j p.1 p.2 h7 ⟨not_lt.1 h12, h11.le⟩]
    rw [h12]
    exact ⟨(hν j).im_pos _ _ h7, N.isLineMap j p.1 p.2 ⟨by linarith [ht.1], h11⟩ h6⟩
  · have h11 : μ ≤ p.2 := by
      have h11 := mul_le_mul_of_nonneg_left h10 hμ.le
      linarith [N.lt_delay j]
    have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
    have hσσ : zeroSign j * zeroSign j = 1 := by rcases hσ with h | h <;> simp [h]
    let z : ℂ := ⟨p.1.re, zeroSign j * p.1.im / μ ^ 2⟩
    have h12 : p = (z.re + zeroSign j * μ ^ 2 * z.im * I, N.delay j - μ * s) := by
      refine Prod.ext (Complex.ext ?_ ?_) hps.symm
      · simp [z, ← ofReal_pow]
      · simp [z, ← ofReal_pow]
        field_simp
        linear_combination -p.1.im * hσσ
    have h13 : |z.im| < η * H.stretch s ^ 2 := by
      have h13 : |(zeroSign j : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
      rw [abs_div, abs_mul, h13, one_mul, abs_of_pos (pow_pos hμ 2), div_lt_iff₀ (pow_pos hμ 2)]
      linarith
    have h14 : |z.im| < H.stretch s ^ 2 :=
      h13.trans_le (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
    have h15 : neckPoint w H.radius (z, s) ∈ ball 0 B := by
      refine mem_ball_zero_iff.2 ((H.norm_neckPoint_le hw.le ⟨hs0.le, h10⟩
        (h13.le.trans (mul_le_mul_of_nonneg_left (hSC h10) h5.le))).trans_lt ?_)
      have h16 : w * (η * C ^ 2) / (π * H.core ^ 2) = η * (w * C ^ 2 / (π * H.core ^ 2)) := by ring
      linarith
    have h16 := (N.isScaled j).isLineMap hσ hμ (N.isLineStrip j) (N.line_eq_handle j) hs0 h14 h15
      (h12 ▸ h8)
    rw [h9 h11]
    rw [← h12] at h16
    refine ⟨?_, h16⟩
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul, im_ofReal_mul, I_im, mul_one]
    exact mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos s) 2)

end AlignedField

end SeibergWitten.HeegaardPlug
