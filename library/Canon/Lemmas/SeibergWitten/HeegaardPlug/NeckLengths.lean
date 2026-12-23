/-
Lengths along a line that slides in the neck of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip

/-!
# Lengths along a sliding line

In the neck of a handle a line that moves slowly has coordinates in which lengths are known up to a
constant factor.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_forall_norm_sq_le`: **lengths in the
  coordinates of a sliding line.**
-/

open Complex Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

private theorem le_mul_of_le_mul {K c s l g x y p q A A' T β n m : ℝ} (hK : 1 ≤ K)
    (hc : c ∈ Icc (1 / 2) 1) (hs : 0 ≤ s ∧ s ≤ 1 / 8) (hl : |l - 1| ≤ 1 / 8)
    (hg : g = √(s ^ 2 + l ^ 2)) (hx : 0 ≤ x) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hA' : 0 ≤ A') (hβ : 0 ≤ β ∧ β ≤ p + q)
    (hX1 : l * x ≤ p * g + s * (c * A) + (A' / 8 + β / 8))
    (hX2 : p * g ≤ l * x + s * (c * A) + (A' / 8 + β / 8)) (hY1 : y ≤ q + β / 8)
    (hY2 : q ≤ y + β / 8) (hT1 : c * A' ≤ T ∧ x ≤ T ∧ y ≤ T ∧ c * A ≤ T)
    (hT2 : T ≤ c * A' + x + y + c * A) (hn : n ≤ A + A') (hm : A ≤ m ∧ A' ≤ m ∧ K * β ≤ m)
    (hpq : p ≤ K * m ∧ q ≤ K * m) : n ≤ 8 * K * T ∧ K * β ≤ 8 * K * T ∧ T ≤ 8 * K * m := by
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hg1 : 7 / 8 ≤ g := hg ▸ Real.le_sqrt_of_sq_le (by nlinarith)
  have hg2 : g ≤ 5 / 4 := hg ▸ Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h1 : 1 / 2 * A ≤ c * A := mul_le_mul_of_nonneg_right hc.1 hA
  have h2 : 1 / 2 * A' ≤ c * A' := mul_le_mul_of_nonneg_right hc.1 hA'
  have h3 : s * (c * A) ≤ 1 / 8 * (c * A) := mul_le_mul_of_nonneg_right hs.2 (by linarith)
  have h4 : p * (7 / 8) ≤ p * g := mul_le_mul_of_nonneg_left hg1 hp
  have h5 : p * g ≤ p * (5 / 4) := mul_le_mul_of_nonneg_left hg2 hp
  have h6 : 7 / 8 * x ≤ l * x := mul_le_mul_of_nonneg_right (by linarith) hx
  have h7 : l * x ≤ 9 / 8 * x := mul_le_mul_of_nonneg_right (by linarith) hx
  have h8 : c * A ≤ 1 * A := mul_le_mul_of_nonneg_right hc.2 hA
  have h9 : c * A' ≤ 1 * A' := mul_le_mul_of_nonneg_right hc.2 hA'
  have hT : 0 ≤ T := by linarith
  have h10 : T ≤ K * T := le_mul_of_one_le_left hT hK
  have h11 : β ≤ K * β := le_mul_of_one_le_left hβ.1 hK
  have h12 : m ≤ K * m := le_mul_of_one_le_left (by linarith) hK
  have h13 : β ≤ 8 * T := by linarith
  refine ⟨by linarith, ?_, by linarith⟩
  rw [mul_comm 8 K, mul_assoc]
  exact mul_le_mul_of_nonneg_left h13 (by linarith)

/-- Lengths in a nearly flat metric. -/
private theorem norm_sq_le {K c₁ σ σ' s l X Y : ℝ} {u a b : ℂ} (hK : ‖u‖ ≤ K ∧ ‖u‖⁻¹ ≤ K)
    (hu : u ≠ 0) (hc : c₁ ∈ Icc (1 / 2) 1) (hσ : |σ| = 1) (hσ' : |σ'| = 1) (hs : |s| ≤ 1 / 8)
    (hl : |l - 1| ≤ 1 / 8)
    (hX : |l * X - σ' * c₁ * s * a.re - (u * b).re * √(s ^ 2 + l ^ 2)| ≤
      |a.im| / 8 + ‖b‖ / (8 * K)) (hY : |Y - σ * (u * b).im| ≤ ‖b‖ / (8 * K)) :
    let T := (c₁ * a.im) ^ 2 + (X ^ 2 + Y ^ 2 + (c₁ * a.re) ^ 2)
    ‖(a, b)‖ ^ 2 ≤ (8 * K) ^ 2 * T ∧ T ≤ (8 * K) ^ 2 * ‖(a, b)‖ ^ 2 := by
  intro T
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hK1 : 1 ≤ K := by
    by_contra! h
    have h1 : ‖u‖ * ‖u‖⁻¹ = 1 := mul_inv_cancel₀ hu'.ne'
    have h2 := inv_pos.2 hu'
    nlinarith [hK.1, hK.2]
  have hK0 : 0 ≤ K := by linarith
  have hT : √T ^ 2 = T := Real.sq_sqrt (by positivity)
  have ha : ‖a‖ ≤ ‖(a, b)‖ := le_max_left _ _
  have hb : ‖b‖ ≤ ‖(a, b)‖ := le_max_right _ _
  have hub : ‖u * b‖ ≤ K * ‖(a, b)‖ := by
    rw [norm_mul]
    exact mul_le_mul hK.1 hb (norm_nonneg _) hK0
  have hβ : ‖b‖ = K * (‖b‖ / K) := by field_simp
  have hbu : ‖b‖ / K ≤ ‖u * b‖ := by
    rw [div_le_iff₀ (by linarith), norm_mul, mul_comm _ K, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [← inv_mul_cancel₀ hu'.ne']
    exact mul_le_mul_of_nonneg_right hK.2 hu'.le
  have hbK : ‖b‖ / (8 * K) = ‖b‖ / K / 8 := by rw [mul_comm, div_div]
  rw [hbK] at hX hY
  have h1 : |σ' * c₁ * s * a.re| = |s| * (c₁ * |a.re|) := by
    rw [mul_assoc, mul_assoc, abs_mul, hσ', one_mul, mul_left_comm, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ c₁ by linarith [hc.1])]
  have h2 : |σ * (u * b).im| = |(u * b).im| := by rw [abs_mul, hσ, one_mul]
  have h7 : |(u * b).re * √(s ^ 2 + l ^ 2)| = |(u * b).re| * √(s ^ 2 + l ^ 2) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h8 : |l * X| = l * |X| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ l by linarith [(abs_le.1 hl).1])]
  have h9 : |c₁ * a.re| = c₁ * |a.re| := by rw [abs_mul, abs_of_nonneg (by linarith [hc.1])]
  have h10 : |c₁ * a.im| = c₁ * |a.im| := by rw [abs_mul, abs_of_nonneg (by linarith [hc.1])]
  have h := le_mul_of_le_mul (K := K) (c := c₁) (s := |s|) (l := l) (g := √(s ^ 2 + l ^ 2))
    (x := |X|) (y := |Y|) (p := |(u * b).re|) (q := |(u * b).im|) (A := |a.re|) (A' := |a.im|)
    (T := √T) (β := ‖b‖ / K) (n := ‖a‖) (m := ‖(a, b)‖) hK1 hc
    ⟨abs_nonneg _, hs⟩ hl (by rw [sq_abs])
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    ⟨by positivity, hbu.trans (norm_le_abs_re_add_abs_im _)⟩ ?_ ?_ ?_ ?_ ?_ ?_
    (norm_le_abs_re_add_abs_im a) ⟨(abs_re_le_norm a).trans ha, (abs_im_le_norm a).trans ha,
      hβ ▸ hb⟩ ⟨(abs_re_le_norm _).trans hub, (abs_im_le_norm _).trans hub⟩
  · rw [← mul_pow, ← hT, ← mul_pow]
    have h11 := norm_nonneg (a, b)
    have h12 := Real.sqrt_nonneg T
    exact ⟨pow_le_pow_left₀ h11 (max_le h.1 (hβ ▸ h.2.1)) 2, pow_le_pow_left₀ h12 h.2.2 2⟩
  · rw [← h8, ← h7, ← h1]
    have := abs_add_three ((u * b).re * √(s ^ 2 + l ^ 2)) (σ' * c₁ * s * a.re)
      (l * X - σ' * c₁ * s * a.re - (u * b).re * √(s ^ 2 + l ^ 2))
    rw [show (u * b).re * √(s ^ 2 + l ^ 2) + σ' * c₁ * s * a.re +
      (l * X - σ' * c₁ * s * a.re - (u * b).re * √(s ^ 2 + l ^ 2)) = l * X by ring] at this
    linarith
  · rw [← h8, ← h7, ← h1]
    have h11 := abs_sub (l * X - σ' * c₁ * s * a.re)
      (l * X - σ' * c₁ * s * a.re - (u * b).re * √(s ^ 2 + l ^ 2))
    rw [sub_sub_cancel] at h11
    linarith [abs_sub (l * X) (σ' * c₁ * s * a.re)]
  · linarith [abs_sub_abs_le_abs_sub Y (σ * (u * b).im)]
  · linarith [abs_sub_abs_le_abs_sub (σ * (u * b).im) Y, abs_sub_comm Y (σ * (u * b).im)]
  · rw [← h9, ← h10]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Real.abs_le_sqrt ?_ <;>
      linarith [sq_nonneg (c₁ * a.im), sq_nonneg X, sq_nonneg Y, sq_nonneg (c₁ * a.re)]
  · rw [← h9, ← h10]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
        x ^ 2 + (y ^ 2 + z ^ 2 + w ^ 2) ≤ (x + y + z + w) ^ 2 := by
      linarith [mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hx hw, mul_nonneg hy hz,
        mul_nonneg hy hw, mul_nonneg hz hw]
    refine Eq.trans_le ?_ (this _ _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _))
    simp only [T, sq_abs]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **Lengths in the coordinates of a sliding line**: if the line moves slowly and `E₂` is nearly
the frame `u` of the flat neck, then lengths agree up to the factor `8 * K`. -/
theorem AlignedField.IsSlide.exists_forall_norm_sq_le (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4))
    {E : Slide} {k : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Kf : ℝ → ExactField o}
    (h : N.IsSlide k E Θ Kf)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {u : ℂ}
    (hu : u ≠ 0) {K : ℝ} (hK : ‖u‖ ≤ K ∧ ‖u‖⁻¹ ≤ K) :
    ∃ η > 0, ∀ {c : ℝ → ℝ} {E₂ : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ},
      let c₁ : ℝ := 1 - 2 * ε
      let s := c (c₁ * z.im)
      let t := N.neckTime k z
      let f (t : ℝ) : ℝ := E.density s (E.curve (s, t)) t
      let G (x : ℂ × ℂ) : ℝ × M := (c₁ * x.1.im,
        N.neck k (E.curve (c (c₁ * x.1.im), N.neckTime k x.1) + E₂ x.1 x.2, N.neckTime k x.1))
      DifferentiableAt ℝ c (c₁ * z.im) → s ∈ Icc 0 1 → |deriv c (c₁ * z.im)| ≤ η → t ∈ Ioo 0 d →
      DifferentiableAt ℝ E₂ z → (∀ b, ‖E₂ z b - ((u * b).re / (μ * f t) +
        zeroSign k * (u * b).im / μ * I : ℂ)‖ ≤ η * ‖b‖) →
      ∀ (a : ℂ × ℂ) (r : ℝ) (v : Fin 3 → ℝ),
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) a : ℝ × EuclideanSpace ℝ (Fin 3)) =
          (r, (Kf 0).vector v (G (z, 0)).2) →
        ‖a‖ ^ 2 ≤ (8 * K) ^ 2 * (r ^ 2 + v ⬝ᵥ v) ∧ r ^ 2 + v ⬝ᵥ v ≤ (8 * K) ^ 2 * ‖a‖ ^ 2 := by
  have hσ : |(zeroSign k : ℝ)| = 1 := by rcases k with k | k <;> simp [zeroSign]
  have hK0 : 0 < K := (norm_pos_iff.2 hu).trans_le hK.1
  obtain ⟨r₀, hr₀, hmet, -⟩ := h.exists_pos
  -- the speed of the points of the line
  have hcurve := h.isFlat.contDiff_curve
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) d)).exists_bound_of_continuousOn
      (f := fun p => fderiv ℝ E.curve p (1, 0))
      ((hcurve.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  refine ⟨min (1 / (8 * μ * (|C| + 1))) (1 / (8 * K * μ)), by positivity, ?_⟩
  intro c E₂ z c₁ s t f G hc hs hcd ht hE₂ hE a r v hav
  have hc₁ : c₁ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  -- the derivative of the coordinates
  have h1 : HasFDerivAt (fun x : ℂ × ℂ => c₁ * x.1.im) (c₁ • imCLM.comp (.fst ℝ ℂ ℂ)) (z, 0) :=
    (imCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt.const_mul c₁
  have h2 : HasFDerivAt (fun x : ℂ × ℂ => N.neckTime k x.1)
      ((-(zeroSign k * c₁ / μ)) • reCLM.comp (.fst ℝ ℂ ℂ)) (z, 0) := by
    refine (((reCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt.const_mul (-(zeroSign k * c₁ / μ))).const_add
      ((N.delay k + c₁ * (1 / 2 + zeroSign k / 2)) / μ)).congr_of_eventuallyEq
        (.of_forall fun x => ?_)
    simp only [neckTime, edgeCoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      reCLM_apply, c₁]
    ring
  have h3 := hc.hasDerivAt.comp_hasFDerivAt (z, (0 : ℂ)) h1
  have h4 := ((hcurve.differentiable (by simp)) (s, t)).hasFDerivAt.comp (z, (0 : ℂ))
    (h3.prodMk h2)
  have h5 := (ofRealCLM.hasFDerivAt.comp (z, (0 : ℂ)) h4).add
    ((hE₂.hasFDerivAt.comp (z, (0 : ℂ)) hasFDerivAt_fst).clm_apply hasFDerivAt_snd)
  let ρ := deriv c (c₁ * z.im) * c₁ * fderiv ℝ E.curve (s, t) (1, 0)
  let σ : ℝ := -(zeroSign k * c₁ / μ)
  obtain ⟨D, hD, hDa⟩ : ∃ D : ℂ × ℂ →L[ℝ] ℂ × ℝ, HasFDerivAt (fun x : ℂ × ℂ =>
      ((E.curve (c (c₁ * x.1.im), N.neckTime k x.1) : ℂ) + E₂ x.1 x.2, N.neckTime k x.1)) D (z, 0) ∧
      ∀ a : ℂ × ℂ, D a = (((ρ * a.1.im + σ * E.slope s t * a.1.re : ℝ) : ℂ) + E₂ z a.2,
        σ * a.1.re) := by
    refine ⟨_, h5.prodMk h2, fun a => Prod.ext ?_ ?_⟩
    · have h6 : E.slope s t = fderiv ℝ E.curve (s, t) (0, 1) :=
        (((hcurve.differentiable (by simp)) (s, t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
      have h7 (x y : ℝ) : fderiv ℝ E.curve (s, t) (x, y) =
          x * fderiv ℝ E.curve (s, t) (1, 0) + y * fderiv ℝ E.curve (s, t) (0, 1) := by
        rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
        simp
      refine congrArg₂ (· + ·) (congrArg ofReal ((h7 (deriv c (c₁ * z.im) * (c₁ * a.1.im))
        (σ * a.1.re)).trans ?_)) ?_
      · rw [h6]
        ring
      · simp
    · simp [σ]
  set q : ℂ × ℝ := ((E.curve (s, t) : ℂ) + E₂ z 0, t) with hq
  have hq0 : q = ((E.curve (s, t) : ℂ), t) := by rw [hq, map_zero, add_zero]
  have hqi : q.1.im = 0 := by rw [hq0]; exact ofReal_im _
  have h7 := (N.contMDiffAt_neck k (q := q) ⟨ht.1, ht.2.le⟩ (by rw [hqi]; simp)
    (mem_ball_zero_iff.2 (hB q (by rw [hqi]; simp) (Ioo_subset_Icc_self ht)))).mdifferentiableAt
      (by simp)
  have h8 := (h1.hasMFDerivAt.prodMk (HasMFDerivAt.comp (z, (0 : ℂ)) (g := N.neck k)
    (f := fun x : ℂ × ℂ => ((E.curve (c (c₁ * x.1.im), N.neckTime k x.1) : ℂ) + E₂ x.1 x.2,
      N.neckTime k x.1)) h7.hasMFDerivAt hD.hasMFDerivAt)).mfderiv
  have h9 := (congrArg (fun D : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => D a) h8).symm.trans hav
  have h10 : c₁ * a.1.im = r := congrArg Prod.fst h9
  have h11 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) q (D a) = (Kf 0).vector v (N.neck k q) :=
    congrArg Prod.snd h9
  have h12 := hmet q.1 t ht (by rw [hqi]; simpa) (D a) v h11
  rw [hDa, hq0] at h12
  -- lengths
  let x := E.curve (s, t)
  let m := E.slope s t + E.shear (x, t)
  let l := E.width (x, t)
  have hl : |l - 1| ≤ 1 / 8 := h.isFlat.abs_width_sub_le x t
  have hl0 : l ≠ 0 := by linarith [(abs_le.1 hl).1]
  have hη1 := (le_min_iff.1 hcd).1
  have hρ : |μ * ρ| ≤ 1 / 8 := by
    have h13 : |fderiv ℝ E.curve (s, t) (1, 0)| ≤ |C| + 1 :=
      (hC (s, t) ⟨hs, Ioo_subset_Icc_self ht⟩).trans ((le_abs_self C).trans (by linarith))
    have h14 : |ρ| ≤ 1 / (8 * μ * (|C| + 1)) * 1 * (|C| + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ c₁ by linarith [hc₁.1])]
      exact mul_le_mul (mul_le_mul hη1 hc₁.2 (by linarith [hc₁.1]) (by positivity)) h13
        (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left h14 hμ.le).trans_eq ?_
    have : |C| + 1 ≠ 0 := by positivity
    field_simp
  have hE' : μ * ‖E₂ z a.2 - ((u * a.2).re / (μ * f t) + zeroSign k * (u * a.2).im / μ * I : ℂ)‖ ≤
      ‖a.2‖ / (8 * K) := by
    refine (mul_le_mul_of_nonneg_left ((hE a.2).trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (norm_nonneg _))) hμ.le).trans_eq ?_
    field_simp
  have hw : ((u * a.2).re / (μ * f t) + zeroSign k * (u * a.2).im / μ * I : ℂ) =
      (((u * a.2).re * √(m ^ 2 + l ^ 2) / μ : ℝ) : ℂ) +
        ((zeroSign k * (u * a.2).im / μ : ℝ) : ℂ) * I := by
    have : f t = (√(m ^ 2 + l ^ 2))⁻¹ := rfl
    rw [this]
    push_cast
    rw [mul_comm (μ : ℂ), ← div_div, div_inv_eq_mul]
  rw [hw] at hE'
  set W := E₂ z a.2 - ((((u * a.2).re * √(m ^ 2 + l ^ 2) / μ : ℝ) : ℂ) +
    ((zeroSign k * (u * a.2).im / μ : ℝ) : ℂ) * I) with hW
  have hW1 : W.re = (E₂ z a.2).re - (u * a.2).re * √(m ^ 2 + l ^ 2) / μ := by simp [hW]
  have hW2 : W.im = (E₂ z a.2).im - zeroSign k * (u * a.2).im / μ := by simp [hW]
  have h13 := norm_sq_le (K := K) (c₁ := c₁) (σ := zeroSign k) (σ' := -zeroSign k) (s := m) (l := l)
    (X := μ * ((ρ * a.1.im + σ * E.slope s t * a.1.re + (E₂ z a.2).re + E.shear (x, t) *
      (σ * a.1.re)) / l)) (Y := μ * (E₂ z a.2).im) (u := u) (a := a.1) (b := a.2) hK hu hc₁ hσ
      (by rwa [abs_neg]) (h.isFlat.abs_slope_add_le s x t) hl ?_ ?_
  · have h14 : r ^ 2 + v ⬝ᵥ v = (c₁ * a.1.im) ^ 2 + ((μ * ((ρ * a.1.im +
        σ * E.slope s t * a.1.re + (E₂ z a.2).re + E.shear (x, t) * (σ * a.1.re)) / l)) ^ 2 +
          (μ * (E₂ z a.2).im) ^ 2 + (c₁ * a.1.re) ^ 2) := by
      rw [h10, h12]
      have h15 : (μ * σ) ^ 2 = c₁ ^ 2 := by
        rw [show μ * σ = -(zeroSign k * c₁) by simp only [σ]; field_simp, neg_sq, mul_pow,
          ← sq_abs (zeroSign k), hσ, one_pow, one_mul]
      simp only [add_re, add_im, ofReal_re, ofReal_im, zero_add]
      linear_combination a.1.re ^ 2 * h15
    rw [h14]
    exact h13
  · refine le_trans (le_of_eq ?_) ((abs_add_le (μ * ρ * a.1.im) (μ * W.re)).trans
      (add_le_add ?_ ?_))
    · rw [hW1]
      congr 1
      simp only [σ, m]
      field_simp
      ring
    · rw [abs_mul, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (hρ.trans_eq (by norm_num)) (abs_nonneg _)
    · rw [abs_mul, abs_of_pos hμ]
      exact (mul_le_mul_of_nonneg_left (abs_re_le_norm W) hμ.le).trans hE'
  · have h14 : μ * (E₂ z a.2).im - zeroSign k * (u * a.2).im = μ * W.im := by
      rw [hW2]
      field_simp
    rw [h14, abs_mul, abs_of_pos hμ]
    exact (mul_le_mul_of_nonneg_left (abs_im_le_norm W) hμ.le).trans hE'

end SeibergWitten.HeegaardPlug
