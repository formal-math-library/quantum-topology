/-
The winding of a handle takes one still field to another one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckForm

/-!
# Wound still fields

A still field turns the lines in the neck of a handle, so that they lead a given point of the curve
to the axis. If the point moves once about the curve, then the lines are turned once more. So a
winding of the handle takes the one still field to the other one.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.exists_extDeriv_eq`: **the wound still field.**
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The length of the vector `(deriv (neckCurve d y) t, 1)`. -/
private def len (d y t : ℝ) : ℝ := √(1 + deriv (neckCurve d y) t ^ 2)

private theorem one_le_len (d y t : ℝ) : 1 ≤ len d y t :=
  Real.one_le_sqrt.2 (by linarith [sq_nonneg (deriv (neckCurve d y) t)])

private theorem contDiff_len (d y : ℝ) : ContDiff ℝ ∞ (len d y) :=
  (contDiff_const.add ((contDiff_deriv_neckCurve d y).pow 2)).sqrt fun t => by positivity

private theorem neckCurve_eq {d t : ℝ} (hd : 2 < d) (ht : d - 1 ≤ t) (y : ℝ) :
    neckCurve d y t = y := by
  rw [neckCurve, Real.smoothTransition.one_of_one_le, one_mul]
  exact (one_le_div (by linarith)).2 (by linarith)

private theorem len_eq_one {d t : ℝ} (hd : 2 < d) (ht : d - 1 < t) (y : ℝ) : len d y t = 1 := by
  have h1 : neckCurve d y =ᶠ[𝓝 t] fun _ => y :=
    (lt_mem_nhds ht).mono fun t ht => neckCurve_eq hd ht.le y
  rw [len, h1.deriv_eq]
  simp

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B η : ℝ}

/-- In the neck the wound field is the other still field. -/
private theorem AlignedField.IsStill.extDeriv_wound {N : AlignedField F A H P ν ε δ μ B}
    {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {G₀ G₁ G : ExactField o} (hG₀ : N.IsStill η x G₀)
    (hG₁ : N.IsStill η (Function.update x j (x j + w)) G₁) (hμ : 0 < μ) (hη : η ∈ Ioc 0 1)
    (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j))
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {κ : ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ → Ψ (neckPoint w H.radius (z, t)) =
      neckPoint w H.radius
        (⟨z.re + (w - neckCurve d w t), len d (x j) t / len d (x j + w) t * z.im⟩, t))
    {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (Ψ p))
    (hG : ∀ x, ∀ u : Fin 2 → TangentSpace (𝓡 3) x,
      extDeriv (𝓡 3) G.form (Φ x) (fun i => mfderiv (𝓡 3) (𝓡 3) Φ x (u i)) =
        extDeriv (𝓡 3) G₁.form x u) {q : ℂ × ℝ} (ht : q.2 ∈ Ioo 0 d)
    (hq : |q.1.im| * len d (x j + w) q.2 < min κ (η / 2)) :
    extDeriv (𝓡 3) G.form (N.neck j q) = extDeriv (𝓡 3) G₀.form (N.neck j q) := by
  let k (t : ℝ) : ℝ := len d (x j + w) t / len d (x j) t
  have hl (y t : ℝ) : len d y t ≠ 0 := (one_pos.trans_le (one_le_len d y t)).ne'
  have hk : ContDiff ℝ ∞ k := (contDiff_len _ _).div (contDiff_len _ _) (hl _)
  let ϑ (q : ℂ × ℝ) : ℂ × ℝ := (⟨q.1.re - (w - neckCurve d w q.2), k q.2 * q.1.im⟩, q.2)
  have hϑ : ContDiff ℝ ∞ ϑ :=
    (equivRealProdCLM.symm.contDiff.comp (((reCLM.contDiff.comp contDiff_fst).sub
      (contDiff_const.sub ((contDiff_neckCurve d w).comp contDiff_snd))).prodMk
        ((hk.comp contDiff_snd).mul (imCLM.contDiff.comp contDiff_fst)))).prodMk contDiff_snd
  have hϑq {q : ℂ × ℝ} : |(ϑ q).1.im| ≤ |q.1.im| * len d (x j + w) q.2 := by
    have h1 := one_pos.trans_le (one_le_len d (x j + w) q.2)
    simp only [ϑ, k]
    rw [abs_mul, abs_of_pos (div_pos h1 (one_pos.trans_le (one_le_len _ _ _))), mul_comm]
    exact mul_le_mul_of_nonneg_left (div_le_self h1.le (one_le_len _ _ _)) (abs_nonneg _)
  have hq1 : |q.1.im| < η / 2 := (le_mul_of_one_le_right (abs_nonneg _) (one_le_len _ _ _)).trans_lt
    (hq.trans_le (min_le_right _ _))
  have hη1 : η / 2 < 1 := by linarith [hη.1, hη.2]
  have hball {q : ℂ × ℝ} (ht : q.2 ∈ Ioo 0 d) (hq : |q.1.im| < η / 2) :
      neckPoint w H.radius q ∈ ball 0 B :=
    mem_ball_zero_iff.2 (hB q (hq.trans hη1).le ⟨ht.1.le, ht.2.le⟩)
  have hnum : (fun q => lineNumber d (Function.update x j (x j + w) j) (ϑ q)) =
      fun q => lineNumber d (x j) q - w := by
    funext q
    rw [Function.update_self]
    refine Complex.ext ?_ ?_
    · simp [lineNumber, ϑ, neckCurve]
      ring
    · have h1 := hl (x j) q.2
      have h2 := hl (x j + w) q.2
      simp only [len] at h1 h2
      simp [lineNumber, ϑ, k, len]
      field_simp
  have hΦq : ∀ᶠ q in 𝓝 q, Φ (N.neck j (ϑ q)) = N.neck j q := by
    have h1 : Continuous fun q : ℂ × ℝ => |q.1.im| * len d (x j + w) q.2 :=
      (by fun_prop : Continuous fun q : ℂ × ℝ => |q.1.im|).mul
        ((contDiff_len _ _).continuous.comp continuous_snd)
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds ht,
      h1.continuousAt.eventually_lt continuousAt_const hq] with q ht hq
    have h2 := hϑq.trans_lt hq
    refine (hΦ _ (hball (q := ϑ q) ht (h2.trans_le (min_le_right _ _)))).trans
      (congrArg (N.handle j) ((hΨ _ _ ht.1.le (h2.le.trans (min_le_left _ _))).trans ?_))
    have h3 := hl (x j) q.2
    have h4 := hl (x j + w) q.2
    congr 1
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · simp [ϑ]
    · simp only [ϑ, k]
      field_simp
  have h1 := hϑq.trans_lt (hq.trans_le (min_le_right _ _))
  ext v
  obtain ⟨u, hu⟩ : ∃ u : Fin 2 → ℂ × ℝ, ∀ i,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q (u i) = v i :=
    ⟨_, fun i => (N.exists_mfderiv_neck_eq j hμ ⟨ht.1, ht.2.le⟩ (hq1.trans hη1).le
      (hball ht hq1) (v i)).choose_spec⟩
  have h2 : v = ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q (u 0),
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q (u 1)] :=
    funext fun i => (hu i).symm.trans (by fin_cases i <;> rfl)
  rw [h2]
  refine (hG₁.extDeriv_moved (ϑ := ϑ) hμ hη hN hG (hϑ.differentiable (by simp) q) ht h1
    (hball (q := ϑ q) ht h1) hΦq ?_ (u 0) (u 1)).trans
      (hG₀.extDeriv_neck hμ hη hN ht hq1 (hball ht hq1) (u 0) (u 1)).symm
  rw [hnum]
  exact ((contDiff_lineNumber d (x j)).differentiable (by simp) q).hasFDerivAt.sub_const _

/-- The points behind the pages in the neck. -/
private theorem AlignedField.exists_neck_eq (N : AlignedField F A H P ν ε δ μ B)
    {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hμ : 0 < μ)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (ht : p.2 ∈ Ioo (N.delay j - μ * d) (N.delay j)) (hp : |p.1.im| < μ ^ 2) :
    ∃ q : ℂ × ℝ, |q.1.im| < 1 ∧ q.2 = (N.delay j - p.2) / μ ∧ N.line j p = N.neck j q := by
  have hσ : (zeroSign j : ℝ) * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have hσ1 : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
  let q : ℂ × ℝ := (⟨p.1.re, zeroSign j * p.1.im / μ ^ 2⟩, (N.delay j - p.2) / μ)
  have h1 : |q.1.im| < 1 := by
    simp only [q]
    rwa [abs_div, abs_mul, hσ1, one_mul, abs_of_pos (pow_pos hμ 2), div_lt_one (pow_pos hμ 2)]
  have h2 : 0 < q.2 := div_pos (sub_pos.2 ht.2) hμ
  have h3 : q.2 ≤ d := (div_le_iff₀ hμ).2 (by linarith [ht.1])
  refine ⟨q, h1, rfl, Eq.trans ?_ (N.line_eq_handle j q.1 q.2 h2 (by
    rwa [H.stretch_eq_one _ h3, one_pow]) (mem_ball_zero_iff.2 (hB q h1.le ⟨h2.le, h3⟩)))⟩
  congr 1
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp [q, ← ofReal_pow]
  · simp [q, ← ofReal_pow]
    field_simp
    linear_combination -p.1.im * hσ
  · simp only [q]
    field_simp
    ring

/-- The distance of a point of the neck from the axis and from the plane of the handle. -/
private theorem Handle.sqrt_neckPoint (H : Handle w d) (hw : 0 < w) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let p := neckPoint w H.radius (z, t)
    √(p 0 ^ 2 + p 1 ^ 2) = H.radius t ∧ π * H.radius t ^ 2 * |p 2| = w * |z.im| := by
  have h1 := H.radius_pos ht
  refine ⟨by rw [neckPoint_sq_add_sq, Real.sqrt_sq h1.le], ?_⟩
  rw [neckPoint_eq]
  simp only [cons_val]
  rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by positivity : 0 < π * _ ^ 2),
    mul_div_cancel₀ _ (by positivity)]

/-- The points of a handle that are not near its axis are in the neck. -/
private theorem Handle.exists_neckPoint_eq_of_le (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2)) :
    ∃ (z : ℂ) (t : ℝ), 1 ≤ t ∧ neckPoint w H.radius (z, t) = p := by
  have h1 : ‖(!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  obtain ⟨x, t, ht, h2, h3⟩ := H.exists_neckPoint_eq (p := !₂[p 0, p 1, 0]) rfl (a := 0)
    ((H.strictMono_radius one_pos).trans_le (hp.trans_eq h1.symm))
  have hw := H.period_ne_zero
  have ht' := H.radius_pos ht.le
  refine ⟨⟨x, π * H.radius t ^ 2 * p 2 / w⟩, t,
    H.strictMono_radius.le_iff_le.1 (h2 ▸ hp.trans_eq h1.symm), ?_⟩
  rw [neckPoint_eq] at h3 ⊢
  ext k
  have h5 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p k) h3
  fin_cases k
  · exact h5
  · exact h5
  · simp
    field_simp

/-- **The wound still field is the other still field** but for a part of the ball of the handle that
does not meet the plane of the handle. -/
theorem AlignedField.IsStill.exists_extDeriv_eq [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    {η κ l C₀ : ℝ} (hw : 0 < w) (hμ : 0 < μ) (hd : 2 < d) (hη : η ∈ Ioc 0 1) (hl : 0 < l)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hC₀ : C₀ < B) (hN : ∀ j, ∀ p ∈ N.strip η j, p ∈ lineDomain δ μ (-δ) (N.delay j))
    {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {G₀ G₁ G : ExactField o} (hG₀ : N.IsStill η x G₀)
    (hG₁ : N.IsStill η (Function.update x j (x j + w)) G₁)
    {Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΨ : ∀ p, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius 1 ∧ |p 2| ≤ 2 * l ∨ C₀ ≤ ‖p‖ → Ψ p = p)
    (hκ : 0 < κ) (hΨκ : ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ →
      let c (t : ℝ) : ℝ := Real.smoothTransition ((t - 1) / (d - 2))
      let k (y : ℝ) : ℝ := √(1 + (y * deriv c t) ^ 2)
      Ψ (neckPoint w H.radius (z, t)) =
        neckPoint w H.radius (⟨z.re + w * (1 - c t), k (x j) / k (x j + w) * z.im⟩, t))
    {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (Ψ p))
    (hΦ' : ∀ x ∉ (N.handle j).target, Φ x = x) (hG : ∀ x, ∀ u : Fin 2 → TangentSpace (𝓡 3) x,
      extDeriv (𝓡 3) G.form (Φ x) (fun i => mfderiv (𝓡 3) (𝓡 3) Φ x (u i)) =
        extDeriv (𝓡 3) G₁.form x u) :
    ∃ K ⊆ ball 0 B, IsCompact K ∧
      (∀ p ∈ K, p 2 ≠ 0 ∧ (H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * l ≤ |p 2|)) ∧
      ∀ x ∉ N.handle j '' K, extDeriv (𝓡 3) G.form x = extDeriv (𝓡 3) G₀.form x := by
  have hlen (y t : ℝ) : √(1 + (y * deriv (fun t => Real.smoothTransition
      ((t - 1) / (d - 2))) t) ^ 2) = len d y t := by
    rw [len, mul_comm]
    exact congrArg (fun s => √(1 + s ^ 2)) (deriv_mul_const_field y).symm
  replace hΨκ (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (hz : |z.im| ≤ κ) : Ψ (neckPoint w H.radius (z, t)) =
      neckPoint w H.radius
        (⟨z.re + (w - neckCurve d w t), len d (x j) t / len d (x j + w) t * z.im⟩, t) := by
    have h1 := hΨκ z t ht hz
    simp only [hlen] at h1
    rwa [mul_sub, mul_one, mul_comm w] at h1
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := d - 1)).exists_bound_of_continuousOn
    (contDiff_len d (x j + w)).continuous.continuousOn
  have hM1 : 1 ≤ M₁ := (one_le_len d (x j + w) 1).trans
    ((le_abs_self _).trans (hM₁ 1 ⟨le_rfl, by linarith⟩))
  have hB0 : 0 < B := (norm_nonneg _).trans_lt (hB (0, 0) (by simp) ⟨le_rfl, by linarith⟩)
  set m := min κ (η / 2)
  have hm : 0 < m := lt_min hκ (half_pos hη.1)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (by linarith [hη.2])
  obtain ⟨ρ, hρ, hρl, hρm⟩ : ∃ ρ > 0, ρ ≤ 2 * l ∧ π * B ^ 2 * ρ * M₁ < w * m := by
    have h1 : 0 < π * B ^ 2 * M₁ := by positivity
    refine ⟨min (2 * l) (w * m / 2 / (π * B ^ 2 * M₁)), lt_min (by linarith) (by positivity),
      min_le_left _ _, ?_⟩
    have h2 := min_le_right (2 * l) (w * m / 2 / (π * B ^ 2 * M₁))
    rw [le_div_iff₀ h1] at h2
    linarith [mul_pos hw hm]
  let r (p : EuclideanSpace ℝ (Fin 3)) : ℝ := √(p 0 ^ 2 + p 1 ^ 2)
  have hr : Continuous r := by fun_prop
  have hr2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 2| := by fun_prop
  -- the points of the neck near the plane of the handle
  have hneck {p} (hp : p ∈ ball 0 B) (hp2 : |p 2| < ρ) (h1 : H.radius 1 ≤ r p) :
      ∃ (z : ℂ) (t : ℝ), 1 ≤ t ∧ |z.im| * M₁ < m ∧ neckPoint w H.radius (z, t) = p := by
    obtain ⟨z, t, ht, rfl⟩ := H.exists_neckPoint_eq_of_le h1
    obtain ⟨h2, h3⟩ := H.sqrt_neckPoint hw z (zero_le_one.trans ht)
    refine ⟨z, t, ht, lt_of_mul_lt_mul_left ?_ hw.le, rfl⟩
    have h4 : H.radius t ≤ B := by
      refine h2 ▸ le_trans ?_ (mem_ball_zero_iff.1 hp).le
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      exact Real.sqrt_le_sqrt (by simp [sq_nonneg])
    have h5 := H.radius_pos (zero_le_one.trans ht)
    rw [← mul_assoc, ← h3]
    refine lt_of_le_of_lt ?_ hρm
    gcongr
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | ‖p‖ ≤ C₀ ∧ ρ ≤ |p 2| ∧ (H.radius 1 ≤ r p ∨ 2 * l ≤ |p 2|)} ∪
      {p | r p ∈ Icc (H.radius 1) (H.radius (d - 1)) ∧ π * r p ^ 2 * |p 2| ≤ w}
  have hmem {z : ℂ} {t : ℝ} (ht : t ∈ Icc 1 (d - 1)) (hz : |z.im| ≤ 1) :
      r (neckPoint w H.radius (z, t)) ∈ Icc (H.radius 1) (H.radius (d - 1)) ∧
        π * r (neckPoint w H.radius (z, t)) ^ 2 * |neckPoint w H.radius (z, t) 2| ≤ w := by
    obtain ⟨h1, h2⟩ := H.sqrt_neckPoint hw z (zero_le_one.trans ht.1)
    simp only [r, h1, h2]
    exact ⟨⟨H.strictMono_radius.monotone ht.1, H.strictMono_radius.monotone ht.2⟩,
      mul_le_of_le_one_right hw.le hz⟩
  have hKB : K ⊆ ball 0 B := by
    rintro p (hp | ⟨hp, hp2⟩)
    · exact mem_ball_zero_iff.2 (hp.1.trans_lt hC₀)
    · obtain ⟨z, t, ht, rfl⟩ := H.exists_neckPoint_eq_of_le hp.1
      obtain ⟨h1, h2⟩ := H.sqrt_neckPoint hw z (zero_le_one.trans ht)
      simp only [r, h1, h2] at hp hp2
      exact mem_ball_zero_iff.2 (hB (z, t) (le_of_mul_le_mul_left (by rwa [mul_one]) hw)
        ⟨by linarith, by linarith [H.strictMono_radius.le_iff_le.1 hp.2]⟩)
  have hK : IsClosed K :=
    ((isClosed_le continuous_norm continuous_const).inter ((isClosed_le continuous_const hr2).inter
      ((isClosed_le continuous_const hr).union (isClosed_le continuous_const hr2)))).union
        ((isClosed_Icc.preimage hr).inter
          (isClosed_le ((continuous_const.mul (hr.pow 2)).mul hr2) continuous_const))
  have hφK : IsCompact (N.handle j '' K) :=
    (isCompact_of_isClosed_isBounded hK (isBounded_ball.subset hKB)).image_of_continuousOn
      ((N.handle j).continuousOn.mono fun p hp => (N.isScaled j).source_eq ▸ hKB hp)
  -- elsewhere nothing is wound
  have hoff {y : M} (hy : y ∉ N.handle j '' K) : Φ y = y := by
    by_cases hy' : y ∈ (N.handle j).target
    swap
    · exact hΦ' y hy'
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ ball 0 B, N.handle j p = y :=
      ⟨_, (N.isScaled j).source_eq ▸ (N.handle j).map_target hy', (N.handle j).right_inv hy'⟩
    have hpK : p ∉ K := fun h => hy ⟨p, h, rfl⟩
    rw [hΦ p hp]
    refine congrArg (N.handle j) ?_
    by_contra hne
    have h1 : ¬ (r p ≤ H.radius 1 ∧ |p 2| ≤ 2 * l ∨ C₀ ≤ ‖p‖) := fun h => hne (hΨ p h)
    rw [not_or, not_and_or, not_le, not_le, not_le] at h1
    have h2 : |p 2| < ρ := by
      by_contra! h2
      exact hpK (.inl ⟨h1.2.le, h2, h1.1.imp le_of_lt le_of_lt⟩)
    have h3 : H.radius 1 < r p := h1.1.resolve_right (by linarith)
    obtain ⟨z, t, h4, h5, rfl⟩ := hneck hp h2 h3.le
    replace h5 : |z.im| < m := (le_mul_of_one_le_right (abs_nonneg _) hM1).trans_lt h5
    rcases le_or_gt t (d - 1) with h6 | h6
    · exact hpK (.inr (hmem ⟨h4, h6⟩ (h5.le.trans hm1)))
    · have h7 := hΨκ z t (by linarith) (h5.le.trans (min_le_left _ _))
      rw [neckCurve_eq hd h6.le, len_eq_one hd h6, len_eq_one hd h6] at h7
      exact hne (h7.trans (by simp))
  have hform {y : M} (hy : y ∉ N.handle j '' K) : G₀.form y = G₁.form y := by
    by_cases hy' : y ∈ ⋃ i, N.line i '' N.strip η i
    swap
    · exact (hG₀.form_eq y hy').trans (hG₁.form_eq y hy').symm
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy'
    refine ExactField.IsBent.form_eq_of_eq hG₀ hG₁ (by cases i <;> simp [zeroSign])
      (N.isLineStrip_strip hN i) hp ?_
    obtain rfl | hij := eq_or_ne i j
    swap
    · rw [Function.update_of_ne hij]
    have hD : μ * d ≤ N.delay i := by nlinarith [N.lt_delay i]
    by_cases h1 : p.2 < N.delay i - μ * (d - 1) ∨ N.delay i - μ < p.2
    · rw [cutForm_edgeGuide_eq_zero _ hμ hd hD h1, cutForm_edgeGuide_eq_zero _ hμ hd hD h1]
    rw [not_or, not_lt, not_lt] at h1
    have h2 : p.2 ∈ Ioo (N.delay i - μ * d) (N.delay i) := ⟨by linarith, by linarith⟩
    obtain ⟨q, h3, h4, h5⟩ := N.exists_neck_eq hμ hB h2 (((AlignedField.mem_strip_iff hμ h2).2.2.1
      hp).trans_le (mul_le_of_le_one_left (by positivity) hη.2))
    have h6 : q.2 ∈ Icc 1 (d - 1) :=
      h4 ▸ ⟨(le_div_iff₀ hμ).2 (by linarith), (div_le_iff₀ hμ).2 (by linarith)⟩
    exact (hy ⟨_, .inr (hmem h6 h3.le), h5.symm⟩).elim
  refine ⟨K ∩ {p | ρ ≤ |p 2|}, inter_subset_left.trans hKB, isCompact_of_isClosed_isBounded
    (hK.inter (isClosed_le continuous_const hr2)) (isBounded_ball.subset
      (inter_subset_left.trans hKB)), fun p hp => ⟨abs_pos.1 (hρ.trans_le hp.2),
        hp.1.elim (fun h => h.2.2) fun h => .inl h.1.1⟩, fun y hy => ?_⟩
  by_cases hyK : y ∈ N.handle j '' K
  · obtain ⟨p, hpK, rfl⟩ := hyK
    have hp2 : |p 2| < ρ := by
      by_contra! h1
      exact hy ⟨p, ⟨hpK, h1⟩, rfl⟩
    obtain ⟨hpr, -⟩ := hpK.resolve_left fun h => hp2.not_ge h.2.1
    obtain ⟨z, t, h1, h2, rfl⟩ := hneck (hKB hpK) hp2 hpr.1
    have h3 : t ≤ d - 1 := H.strictMono_radius.le_iff_le.1
      ((H.sqrt_neckPoint hw z (zero_le_one.trans h1)).1.symm.trans_le hpr.2)
    exact hG₀.extDeriv_wound hG₁ hμ hη hN hB hΨκ hΦ hG (q := (z, t)) ⟨by linarith, by linarith⟩
      ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM₁ t ⟨h1, h3⟩)) (abs_nonneg _)).trans_lt
        h2)
  have h1 := hφK.isClosed.isOpen_compl.eventually_mem hyK
  have h2 : Φ =ᶠ[𝓝 y] id := h1.mono fun z => hoff
  have h3 (v : EuclideanSpace ℝ (Fin 3)) :
      v = (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Φ y v) :=
    (congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => B v)
      (h2.mfderiv_eq.trans mfderiv_id)).symm
  let θ (y : M) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) G.form y
  rw [extDeriv_congr_of_eventuallyEq (h1.mono fun z => hform)]
  ext u
  exact (congrArg₂ (fun (y : M) (u : Fin 2 → EuclideanSpace ℝ (Fin 3)) => θ y u) (hoff hyK).symm
    (funext fun i => h3 (u i))).trans (hG y u)

end SeibergWitten.HeegaardPlug
