/-
The necks of small handles in the flat ball about a zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledLines

/-!
# Necks of small handles

A small handle lies in the flat ball about a zero. The lines through its neck are the lines of the
flat ball, and behind the pages they become as close as the neck requires.

## Main results

* `SeibergWitten.HeegaardPlug.flatPoint_scale`: lines of the handle are lines of the flat ball.
* `SeibergWitten.HeegaardPlug.Handle.exists_neckPoint`: the last lines run through the neck.
* `SeibergWitten.HeegaardPlug.Handle.hasSameLengths`: they have the lengths of the handle.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ w d : ℝ}

/-- All points have coordinates. -/
theorem exists_spacePoint (p : EuclideanSpace ℝ (Fin 3)) : ∃ q, spacePoint q = p :=
  ⟨(⟨p 0, p 1⟩, p 2), by ext i; fin_cases i <;> simp [spacePoint]⟩

/-- The point of a flat ball at the distance `R` from the axis. -/
theorem norm_flatPoint_fst (ρ : ℝ) {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    ‖(flatPoint σ ρ w R z).1‖ = R := by
  have h1 : (2 * π * z.re / w * I : ℂ) = (2 * π * z.re / w : ℝ) * I := by
    push_cast
    ring
  rw [flatPoint, h1, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hR]

/-- Points of a small handle as points of the flat ball. -/
theorem flatPoint_scale {ρ l μ : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (hμ : ρ ^ 2 * l ^ 3 = μ ^ 2)
    (hσ : σ * σ = 1) (k : ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    flatPoint σ ρ w (l * r) (z.re + σ * μ ^ 2 * z.im * I + k) =
      (l * exp ((2 * π * k / w : ℝ) * I) * (r * exp (2 * π * z.re / w * I)),
        l * (w * z.im / (π * r ^ 2))) := by
  have h1 : (z.re + σ * μ ^ 2 * z.im * I + k : ℂ).re = z.re + k := by simp [← ofReal_pow]
  have h2 : (z.re + σ * μ ^ 2 * z.im * I + k : ℂ).im = σ * μ ^ 2 * z.im := by simp [← ofReal_pow]
  rw [flatPoint, h1, h2]
  refine Prod.ext ?_ ?_
  · have h3 : (2 * π * (z.re + k : ℝ) / w * I : ℂ) =
        (2 * π * k / w : ℝ) * I + 2 * π * z.re / w * I := by
      push_cast
      ring
    simp only [h3, exp_add]
    push_cast
    ring
  · have h3 : σ * w * (σ * μ ^ 2 * z.im) = w * z.im * μ ^ 2 := by
      linear_combination w * μ ^ 2 * z.im * hσ
    rw [h3, ← hμ]
    field_simp

/-! ### A small ball in the flat ball -/

section

variable {M : Type*} [TopologicalSpace M] {f : OpenPartialHomeomorph (ℂ × ℝ) M} {l α : ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

private theorem mem_source (hf : f.source = {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}) (hl : 0 < l) {q : ℂ × ℝ}
    (hq : l * ‖spacePoint q‖ < 1) : (l * exp (α * I) * q.1, l * q.2) ∈ f.source := by
  rw [hf]
  have h1 : ‖l * exp (α * I) * q.1‖ ^ 2 + (l * q.2) ^ 2 = (l * ‖spacePoint q‖) ^ 2 := by
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hl.le,
      mul_pow l ‖spacePoint q‖, norm_spacePoint_sq]
    ring
  exact h1.trans_lt (pow_lt_one₀ (by positivity) hq two_ne_zero)

/-- Points of the small ball are given by their coordinates. -/
theorem eq_of_scaled_eq (hf : f.source = {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}) (hl : 0 < l)
    (hφ : ∀ p : ℂ × ℝ, φ (spacePoint p) = f (l * exp (α * I) * p.1, l * p.2))
    {q q' : EuclideanSpace ℝ (Fin 3)} (hq : l * ‖q‖ < 1) (hq' : l * ‖q'‖ < 1) (h : φ q = φ q') :
    q = q' := by
  obtain ⟨q, rfl⟩ := exists_spacePoint q
  obtain ⟨q', rfl⟩ := exists_spacePoint q'
  rw [hφ, hφ] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (f.injOn (mem_source hf hl hq) (mem_source hf hl hq') h)
  have h3 : (l * exp (α * I) : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hl.ne') (exp_ne_zero _)
  exact congrArg spacePoint (Prod.ext (mul_left_cancel₀ h3 h1) (mul_left_cancel₀ hl.ne' h2))

/-- The distance from the axis for points of the small ball. -/
theorem le_norm_of_flatPoint_eq (hf : f.source = {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}) (hl : 0 < l)
    (hφ : ∀ p : ℂ × ℝ, φ (spacePoint p) = f (l * exp (α * I) * p.1, l * p.2)) {ρ R : ℝ} {z : ℂ}
    (hR : 0 ≤ R) (hz : flatPoint σ ρ w R z ∈ f.source) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : l * ‖q‖ < 1) (h : f (flatPoint σ ρ w R z) = φ q) : R ≤ l * ‖q‖ := by
  obtain ⟨q, rfl⟩ := exists_spacePoint q
  have h1 := congrArg (‖·.1‖) (f.injOn hz (mem_source hf hl hq) (h.trans (hφ q)))
  have h2 : ‖l * exp (α * I) * q.1‖ = l * ‖q.1‖ := by
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hl.le]
  have h3 : ‖q.1‖ ≤ ‖spacePoint q‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_spacePoint_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact ((norm_flatPoint_fst ρ hR z).symm.trans (h1.trans h2)).trans_le
    (mul_le_mul_of_nonneg_left h3 hl.le)

end

/-! ### The neck -/

namespace Handle

variable (H : Handle w d)

/-- The origin is a zero of a handle. -/
theorem field_zero : H.field 0 = 0 := by
  have h0 : H.speed 0 = 0 := by
    have h1 := H.isRayProfile.odd 0
    rw [neg_zero] at h1
    linarith
  have h1 := H.isFlatRay.field_apply 0 (.inl (by norm_num))
  have h2 : spacePoint 0 = 0 := by
    ext i
    fin_cases i <;> simp [spacePoint]
  rw [← h2, h1]
  ext i
  fin_cases i <;> simp [h0]

/-- The core of a handle is a ball. -/
theorem core_pos : 0 < H.core := by
  by_contra h
  have h4 := H.dotProduct_self 0 (by simpa using not_lt.1 h)
  simp [H.field_zero] at h4

/-- A handle is nowhere opposite to the field of a linear zero. -/
theorem eq_zero_of_vector_eq_smul {p : EuclideanSpace ℝ (Fin 3)} {k : ℝ} (hk : 0 ≤ k)
    (h : H.vector (H.field p) p = -k • !₂[p 0, p 1, -2 * p 2]) : p = 0 := by
  by_contra h0
  obtain ⟨f, -, hf⟩ := H.exists_rise
  obtain ⟨h1, h2⟩ := hf p h0
  rw [h] at h1
  have h3 := h1.trans_eq (map_smul (fderiv ℝ f p) (-k) _)
  rw [smul_eq_mul, neg_mul] at h3
  linarith [mul_nonneg hk h2.le]

/-- The neck becomes wider. -/
theorem strictMono_radius : StrictMono H.radius := strictMono_of_deriv_pos H.deriv_radius_pos

/-- The neck does not meet the axis. -/
theorem radius_pos {t : ℝ} (ht : 0 ≤ t) : 0 < H.radius t := H.core_pos.trans_le (H.le_radius t ht)

theorem radius_le_norm_neckPoint (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    H.radius t ≤ ‖neckPoint w H.radius (z, t)‖ := by
  have h1 := H.radius_pos ht
  have h2 : (2 * π * z.re / w * I : ℂ) = (2 * π * z.re / w : ℝ) * I := by
    push_cast
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [neckPoint, norm_spacePoint_sq, h2, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg h1.le]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The neck up to any time is bounded. -/
theorem norm_neckPoint_le (hw : 0 ≤ w) {K s s₀ : ℝ} (hs : s ∈ Icc 0 s₀) {z : ℂ} (hz : |z.im| ≤ K) :
    ‖neckPoint w H.radius (z, s)‖ ≤ H.radius s₀ + w * K / (π * H.core ^ 2) := by
  have h0 := H.core_pos
  have h1 := H.radius_pos hs.1
  have h2 : (2 * π * z.re / w * I : ℂ) = (2 * π * z.re / w : ℝ) * I := by
    push_cast
    ring
  have h3 : |w * z.im / (π * H.radius s ^ 2)| ≤ w * K / (π * H.core ^ 2) := by
    rw [abs_div, abs_mul, abs_of_nonneg hw, abs_of_pos (by positivity : 0 < π * H.radius s ^ 2)]
    have h4 := H.le_radius s hs.1
    have h5 : 0 ≤ K := (abs_nonneg _).trans hz
    gcongr
  have h4 := H.strictMono_radius.monotone hs.2
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (add_le_add h4 h3)
  rw [neckPoint, norm_spacePoint_sq, h2, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg h1.le, ← sq_abs (w * z.im / (π * H.radius s ^ 2))]
  nlinarith [abs_nonneg (w * z.im / (π * H.radius s ^ 2))]

/-- In the end the circles grow exponentially. -/
theorem stretch_eq {s : ℝ} (hs : d + 1 ≤ s) :
    H.stretch s = H.stretch (d + 1) * Real.exp (s - (d + 1)) := by
  have h1 (t : ℝ) (ht : d + 1 ≤ t) :
      HasDerivAt (fun t => H.stretch t * Real.exp (-(t - (d + 1)))) 0 t := by
    have h2 : HasDerivAt H.stretch (H.stretch t) t := by
      have h3 := (H.contDiff_stretch.differentiable (by simp) t).hasDerivAt
      rwa [H.deriv_stretch t ht] at h3
    have h3 : HasDerivAt (fun t => Real.exp (-(t - (d + 1)))) (-Real.exp (-(t - (d + 1)))) t := by
      simpa using (((hasDerivAt_id t).sub_const (d + 1)).neg).exp
    have h4 := h2.mul h3
    rwa [mul_neg, add_neg_cancel] at h4
  have h2 := constant_of_has_deriv_right_zero (a := d + 1) (b := s)
    (fun t ht => (h1 t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t ht.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩
  simp only [sub_self, neg_zero, Real.exp_zero, mul_one] at h2
  rw [← h2, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

variable {H}
variable {κ₀ μ D : ℝ}

/-- The lines of the squeezed collar become as close as those of the neck. -/
theorem exp_eq_stretch
    (hD : κ₀ * Real.exp (-2 * (D / μ)) = (μ * (H.stretch (d + 1) * Real.exp (-(d + 1)))) ^ 2)
    (hμ : 0 < μ) {s : ℝ} (hs : d + 1 ≤ s) :
    κ₀ * Real.exp (-2 * ((D - μ * s) / μ)) = μ ^ 2 * H.stretch s ^ 2 := by
  have h1 : -2 * ((D - μ * s) / μ) = -2 * (D / μ) + (s + s) := by
    field_simp
    ring
  rw [h1, Real.exp_add, ← mul_assoc, hD, H.stretch_eq hs, Real.exp_add, sub_eq_add_neg,
    Real.exp_add]
  ring

/-- In a thin strip the lines of the squeezed collar are closer to each other than those of the
neck. -/
theorem mul_exp_le_stretch
    (hD : κ₀ * Real.exp (-2 * (D / μ)) = (μ * (H.stretch (d + 1) * Real.exp (-(d + 1)))) ^ 2)
    (hd : 0 < d) (hμ : 0 < μ) (hκ₀ : 0 < κ₀) {δ : ℝ}
    (hδ : ∀ s ∈ Icc 0 (d + 1), δ * H.stretch (d + 1) ^ 2 ≤ κ₀ * H.stretch s ^ 2) {t : ℝ}
    (ht : t ≤ D) : δ * Real.exp (-2 * t / μ) ≤ μ ^ 2 * H.stretch ((D - t) / μ) ^ 2 := by
  set s := (D - t) / μ with hs
  have h0 : 0 ≤ s := div_nonneg (sub_nonneg.2 ht) hμ.le
  have h1 : -2 * t / μ = -2 * ((D - μ * s) / μ) := by
    rw [hs]
    field_simp
    ring
  rw [h1]
  have h2 := H.stretch_pos (d + 1)
  rcases le_total (d + 1) s with h3 | h3
  · rw [← exp_eq_stretch hD hμ h3]
    exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right (hδ (d + 1) ⟨by linarith, le_rfl⟩)
      (by positivity)) (Real.exp_pos _).le
  · have h4 : -2 * ((D - μ * s) / μ) = -2 * (D / μ) + 2 * s := by
      field_simp
      ring
    have h5 : Real.exp (-(d + 1)) ^ 2 * Real.exp (2 * s) ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by push_cast; linarith)
    refine le_of_mul_le_mul_left ?_ hκ₀
    calc κ₀ * (δ * Real.exp (-2 * ((D - μ * s) / μ)))
        = δ * H.stretch (d + 1) ^ 2 * μ ^ 2 * (Real.exp (-(d + 1)) ^ 2 * Real.exp (2 * s)) := by
          rw [h4, Real.exp_add]
          linear_combination δ * Real.exp (2 * s) * hD
      _ ≤ κ₀ * H.stretch s ^ 2 * μ ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hδ s ⟨h0, h3⟩) (sq_nonneg μ)) h5 (by positivity)
            (by positivity)
      _ = κ₀ * (μ ^ 2 * H.stretch s ^ 2) := by ring

variable {M : Type*} {n : ℂ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M} {K s₀ : ℝ}

/-- The last lines behind the pages run through the neck of the handle. -/
theorem exists_neckPoint (hσ : σ = 1 ∨ σ = -1) (hd : 0 < d) (hμ : 0 < μ)
    (hD : κ₀ * Real.exp (-2 * (D / μ)) = (μ * (H.stretch (d + 1) * Real.exp (-(d + 1)))) ^ 2)
    (hK : ∀ s ∈ Icc 0 s₀, H.stretch s ^ 2 < K)
    (hn : ∀ z : ℂ, ∀ s ∈ Ioc 0 s₀, |z.im| < K →
      n (z.re + σ * μ ^ 2 * z.im * I, D - μ * s) = φ (neckPoint w H.radius (z, s)))
    {p : ℂ × ℝ} {s : ℝ} (hs : d + 1 ≤ s) (hs' : s ≤ s₀) (hps : p.2 = D - μ * s)
    (hp : |p.1.im| ≤ κ₀ * Real.exp (-2 * (p.2 / μ))) :
    ∃ z : ℂ, |z.im| ≤ H.stretch s ^ 2 ∧ p.1 = z.re + σ * μ ^ 2 * z.im * I ∧
      n p = φ (neckPoint w H.radius (z, s)) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 : s ∈ Icc 0 s₀ := ⟨by linarith, hs'⟩
  have h1 : p.1 = (p.1.re : ℂ) + σ * μ ^ 2 * (σ * p.1.im / μ ^ 2 : ℝ) * I := by
    have h2 : (σ * μ ^ 2 * (σ * p.1.im / μ ^ 2 : ℝ) : ℂ) = p.1.im := by
      have h3 : σ * μ ^ 2 * (σ * p.1.im / μ ^ 2) = p.1.im := by
        field_simp
        linear_combination p.1.im * hσσ
      rw [← ofReal_pow, ← ofReal_mul, ← ofReal_mul, h3]
    rw [h2, re_add_im]
  have h2 : |σ * p.1.im / μ ^ 2| ≤ H.stretch s ^ 2 := by
    have h3 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [abs_div, abs_mul, h3, one_mul, abs_of_pos (by positivity : 0 < μ ^ 2),
      div_le_iff₀ (by positivity), mul_comm, ← exp_eq_stretch hD hμ hs, ← hps]
    exact hp
  refine ⟨⟨p.1.re, σ * p.1.im / μ ^ 2⟩, h2, h1, ?_⟩
  rw [← hn _ s ⟨by linarith, hs'⟩ (h2.trans_lt (hK s h0)), ← hps, ← h1]

/-- **The last lines behind the pages** have the lengths of the handle. -/
theorem hasSameLengths [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ) (hσ : σ = 1 ∨ σ = -1) (hd : 0 < d) (hμ : 0 < μ)
    (hD : κ₀ * Real.exp (-2 * (D / μ)) = (μ * (H.stretch (d + 1) * Real.exp (-(d + 1)))) ^ 2)
    (hK : ∀ s ∈ Icc 0 s₀, H.stretch s ^ 2 < K)
    (hn : ∀ z : ℂ, ∀ s ∈ Ioc 0 s₀, |z.im| < K →
      n (z.re + σ * μ ^ 2 * z.im * I, D - μ * s) = φ (neckPoint w H.radius (z, s)))
    {p : ℂ × ℝ} {s : ℝ} (hs : d + 1 ≤ s) (hs' : s < s₀) (hps : p.2 = D - μ * s)
    (hp : |p.1.im| ≤ κ₀ * Real.exp (-2 * (p.2 / μ)))
    (hnp : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p)
    (hφp : ∀ z : ℂ, |z.im| < K → n p = φ (neckPoint w H.radius (z, s)) →
      neckPoint w H.radius (z, s) ∈ φ.source)
    {ℓ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hℓ : IsLineFrame (-σ) (κ₀ * Real.exp (-2 * (p.2 / μ)) * I) n ℓ p) :
    HasSameLengths (fun k x => μ⁻¹ • pushedFrame (𝓡 3) (𝓡 3) φ H.frame k x) ℓ (n p) := by
  obtain ⟨z, hz, hzp, hzn⟩ := exists_neckPoint hσ hd hμ hD hK hn hs hs'.le hps hp
  have h0 : |z.im| < K := hz.trans_lt (hK s ⟨by linarith, hs'.le⟩)
  have h1 : p = (z.re + σ * μ ^ 2 * z.im * I, D - μ * s) := Prod.ext hzp hps
  have h2 : (κ₀ * Real.exp (-2 * (p.2 / μ)) * I : ℂ) = μ ^ 2 * H.stretch s ^ 2 * I := by
    rw [← ofReal_mul, hps, exp_eq_stretch hD hμ hs]
    push_cast
    rfl
  have h3 : ∀ᶠ q : ℂ × ℝ in 𝓝 (z, s), q.2 ∈ Ioo 0 s₀ ∧ |q.1.im| < K :=
    ((isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt (f := fun q : ℂ × ℝ => |q.1.im|)
      (by fun_prop) continuous_const)).mem_nhds ⟨⟨by linarith, hs'⟩, h0⟩
  have h4 := hφp z h0 hzn
  rw [h2, h1] at hℓ
  rw [h1] at hnp
  rw [hzn]
  refine (H.isLineMap z s (by linarith) hz).hasSameLengths (H.stretch_pos s) hφ h4 hσ hμ hnp ?_ hℓ
  filter_upwards [h3] with q hq
  exact hn q.1 q.2 ⟨hq.1.1, hq.1.2.le⟩ hq.2

end Handle

end SeibergWitten.HeegaardPlug
