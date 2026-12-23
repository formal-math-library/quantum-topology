/-
The curvature of solutions of the Seiberg-Witten equations near the zeros of the field.
-/
import Canon.Lemmas.SeibergWitten.MovingField.DefectBounds
import Canon.Lemmas.SeibergWitten.MovingField.GradientBounds
import Canon.Lemmas.SeibergWitten.MovingField.Scaling
import Canon.Lemmas.SeibergWitten.MovingField.SpinorNearZeros
import Canon.Lemmas.SeibergWitten.MovingField.UniformVacuum

/-!
# The curvature near the zeros of the field

Let the field `(c, w)` have bounded derivatives, and let the curvature of a solution for `κ (c, w)`
be at most a multiple of `κ`. Where the field has the length `m`, which may be small, the curvature
is at most a multiple of `κ |h| / m + 1 / m ^ 3`, where `h` is the difference of `m` and the square
of the length of the spinor. At the scale `m` the field has no zeros, so this follows from the
bounds for such fields.

## Main result

* `SeibergWitten.MovingField.exists_pow_mul_curvature_le`
-/

open Complex EmbeddedContact Metric SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {κ D r l : ℝ} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  {U : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- A solution with a crude bound of the curvature, for a field with bounded derivatives. -/
private structure IsCrude (D κ : ℝ) (c : ℂ × ℂ → ℝ) (w α β : ℂ × ℂ → ℂ)
    (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (U : Set (ℂ × ℂ)) : Prop where
  isOpen : IsOpen U
  contDiffOn_fst : ContDiffOn ℝ ∞ c U
  contDiffOn_snd : ContDiffOn ℝ ∞ w U
  isSolutionOn : IsSolutionOn κ c w U A α β
  sum_sq_le (q : ℂ × ℂ) (hq : q ∈ U) : ∑ i, antiSelfDual A q i ^ 2 ≤ (D * κ) ^ 2
  norm_le (q : ℂ × ℂ) (hq : q ∈ U) (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n c q‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w q‖ ≤ D

private theorem IsCrude.sqrt_le (h : IsCrude D κ c w α β A U) (hp : p ∈ U) :
    0 ≤ D ∧ √(c p ^ 2 + 4 * ‖w p‖ ^ 2) ≤ 3 * D := by
  obtain ⟨h1, h2⟩ := h.norm_le p hp 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h1 h2
  have hD := (norm_nonneg _).trans h1
  refine ⟨hD, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [Real.norm_eq_abs, sq_abs] at h3
  linarith [sq_nonneg D]

/-- Where the field is small. -/
private theorem exists_of_le (D N : ℝ) (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ} {m h : ℝ}, IsCrude D κ c w α β A U → closedBall p r ⊆ U →
      m = √(c p ^ 2 + 4 * ‖w p‖ ^ 2) → h = m - (‖α p‖ ^ 2 + ‖β p‖ ^ 2) → κ * m ^ 3 ≤ N →
        -K ≤ κ * m ^ 2 * h ∧ ∀ i j, m ^ 3 * |curvature A i j p| ≤ K := by
  obtain ⟨K, hK, h1⟩ := exists_norm_sq_le_sqrt_add D hr
  refine ⟨K * (1 + |N|) + |N| * (1 + |D| + K + 6 * |D|), by positivity,
    fun κ hκ {U c w α β A p m h} hA hp hm hh hN => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hpU := hp (mem_closedBall_self hr.le)
  obtain ⟨hD, h2⟩ := hA.sqrt_le hpU
  have h3 := h1 κ hκ hA.isOpen (hA.contDiffOn_fst.of_le (by norm_cast))
    (hA.contDiffOn_snd.of_le (by norm_cast)) (fun q hq n hn => hA.norm_le q hq n (by lia))
    hA.isSolutionOn hp
  have hm0 : 0 ≤ m := hm ▸ Real.sqrt_nonneg _
  rw [← hm] at h2 h3
  have hN0 : N ≤ |N| := le_abs_self N
  set ε := κ ^ (-(1 / 3) : ℝ)
  have hε : 0 < ε := Real.rpow_pos_of_pos hκ0 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num)
  have hκε : κ * ε ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]
    norm_num [Real.rpow_neg_one, hκ0.ne']
  rw [abs_of_nonneg hD]
  refine ⟨?_, fun i j => ?_⟩
  · have h4 : κ * m ^ 2 * ε ≤ 1 + |N| := by
      have e1 : 0 ≤ κ * m ^ 2 := by positivity
      rcases le_total m ε with hmε | hmε
      · have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmε 2)
          (by positivity : 0 ≤ κ * ε)
        linarith [abs_nonneg N]
      · linarith [mul_le_mul_of_nonneg_left hmε e1]
    have h5 : 0 ≤ |N| * (1 + D + K + 6 * D) := by positivity
    have h6 := mul_le_mul_of_nonneg_left (by linarith : -(K * ε) ≤ h)
      (by positivity : 0 ≤ κ * m ^ 2)
    have h7 := mul_le_mul_of_nonneg_left h4 hK.le
    linarith
  · have h4 := abs_curvature_le_field hA.isSolutionOn hpU hκ0.le i j
    rw [← hm] at h4
    have h5 : √(1 + ∑ k, antiSelfDual A p k ^ 2) ≤ 1 + D * κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := hA.sum_sq_le p hpU
      have : 0 ≤ D * κ := by positivity
      linarith [add_sq 1 (D * κ)]
    have h6 : |curvature A i j p| ≤ κ * (1 + D + K + 6 * D) := by
      have h7 := mul_le_mul_of_nonneg_left hε1 hK.le
      have h8 := mul_le_mul_of_nonneg_left (by linarith : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 + m ≤ K + 6 * D)
        hκ0.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ m ^ 3)
    have h8 := mul_le_mul_of_nonneg_right (hN.trans hN0) (by positivity : 0 ≤ 1 + D + K + 6 * D)
    have h9 : 0 ≤ K * (1 + |N|) := by positivity
    linarith

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E} {x : ℂ × ℂ}

/-- The derivatives of a function at another scale. -/
private theorem norm_iteratedFDeriv_comp_scale_le (hl : 0 < l) (f : ℂ × ℂ → E) (n : ℕ)
    (x : ℂ × ℂ) : ‖iteratedFDeriv ℝ n (fun x => f (p + l • x)) x‖ ≤
      l ^ n * ‖iteratedFDeriv ℝ n f (p + l • x)‖ := by
  let e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne')
  have h1 := e.iteratedFDerivWithin_comp_right (fun y => f (p + y)) uniqueDiffOn_univ
    (Set.mem_univ (e x)) n
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left] at h1
  refine (congrArg norm h1).trans_le
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
  rw [Finset.prod_const, Finset.card_fin, mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ n) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hl.le fun y => ?_
  change ‖l • y‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hl.le]

/-- A function with bounded derivatives, divided by the scale. -/
private theorem norm_iteratedFDeriv_scale_le (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hD : ∀ q ∈ U, ∀ n ≤ 3, ‖iteratedFDeriv ℝ n f q‖ ≤ D) (hl : 0 < l) (hl1 : l ≤ 1)
    (hp : closedBall p l ⊆ U) (hx : x ∈ ball 0 1) : ‖l⁻¹ • f (p + l • x) - l⁻¹ • f p‖ ≤ D ∧
      ∀ n, 1 ≤ n → n ≤ 3 → ‖iteratedFDeriv ℝ n (fun x => l⁻¹ • f (p + l • x)) x‖ ≤ D := by
  have h1 : p + l • x ∈ closedBall p l := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    exact mul_le_of_le_one_right hl.le (mem_ball_zero_iff.1 hx).le
  have h2 := hp h1
  refine ⟨?_, fun n hn hn3 => ?_⟩
  · have h3 := (convex_closedBall p l).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
      (C := D) (fun q hq => (hf.contDiffAt (hU.mem_nhds (hp hq))).differentiableAt (by simp))
      (fun q hq => by
        rw [← norm_iteratedFDeriv_one]
        exact hD q (hp hq) 1 (by norm_num)) (mem_closedBall_self hl.le) h1
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl, mul_comm]
    exact h3.trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm])
      ((norm_nonneg _).trans (hD p (hp (mem_closedBall_self hl.le)) 0 (by norm_num))))
  · have h3 : ContDiffAt ℝ n (fun x => f (p + l • x)) x :=
      ((hf.contDiffAt (hU.mem_nhds h2)).of_le (by exact_mod_cast le_top)).comp x
        (contDiff_const.add (contDiff_const_smul l)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply' h3, norm_smul, norm_inv, Real.norm_of_nonneg hl.le,
      inv_mul_le_iff₀ hl]
    have h4 := hD _ h2 n hn3
    exact (norm_iteratedFDeriv_comp_scale_le hl f n x).trans
      (mul_le_mul (pow_le_of_le_one hl.le hl1 (by lia)) h4 (norm_nonneg _) hl.le)

end Scale

/-- The equations for a field that is equal on `U`. -/
theorem _root_.SeibergWitten.ZeroLine.IsSolutionOn.congr {c' : ℂ × ℂ → ℝ} {w' : ℂ × ℂ → ℂ}
    (h : IsSolutionOn κ c w U A α β) (hc : ∀ p ∈ U, c' p = c p) (hw : ∀ p ∈ U, w' p = w p) :
    IsSolutionOn κ c' w' U A α β where
  contDiffOn_form := h.contDiffOn_form
  contDiffOn_first := h.contDiffOn_first
  contDiffOn_second := h.contDiffOn_second
  dbarAlong_fst := h.dbarAlong_fst
  dbarAlong_snd := h.dbarAlong_snd
  curvature_eq p hp := by rw [hw p hp, h.curvature_eq p hp]
  trace_eq p hp := by rw [hc p hp, h.trace_eq p hp]

/-- The length of a field that changes little. -/
private theorem sqrt_le_sqrt_add {a b d : ℝ} {x y : ℂ} (h1 : |a - b| ≤ d) (h2 : ‖x - y‖ ≤ d) :
    √(a ^ 2 + 4 * ‖x‖ ^ 2) ≤ √(b ^ 2 + 4 * ‖y‖ ^ 2) + 3 * d := by
  have h3 : |b| ≤ √(b ^ 2 + 4 * ‖y‖ ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have h4 : 2 * ‖y‖ ≤ √(b ^ 2 + 4 * ‖y‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg b])
  have h5 : √(b ^ 2 + 4 * ‖y‖ ^ 2) ^ 2 = b ^ 2 + 4 * ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hd := (abs_nonneg _).trans h1
  set P := √(b ^ 2 + 4 * ‖y‖ ^ 2)
  have h6 : |a| ≤ |b| + d := by linarith [abs_sub_abs_le_abs_sub a b]
  have h7 : ‖x‖ ≤ ‖y‖ + d := by linarith [norm_sub_norm_le x y]
  have h8 := pow_le_pow_left₀ (abs_nonneg _) h6 2
  have h9 := pow_le_pow_left₀ (norm_nonneg _) h7 2
  have h10 := mul_le_mul_of_nonneg_right h3 hd
  have h11 := mul_le_mul_of_nonneg_right h4 hd
  rw [sq_abs, add_sq, sq_abs] at h8
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  linarith [sq_nonneg d]

/-- The length of the square of a vacuum. -/
private theorem norm_sq_add_norm_sq_eq_sqrt {a b z : ℂ} {x : ℝ} (h1 : ‖a‖ ^ 2 - ‖b‖ ^ 2 = x)
    (h2 : conj a * b = z) : ‖a‖ ^ 2 + ‖b‖ ^ 2 = √(x ^ 2 + 4 * ‖z‖ ^ 2) := by
  rw [← h1, ← h2, norm_mul, norm_conj, ← Real.sqrt_sq (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2)]
  ring_nf

/-- Where the field is large. -/
private theorem exists_of_ge (D : ℝ) (hr : 0 < r) : ∃ N K : ℝ, 0 < K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ} {m h : ℝ}, IsCrude D κ c w α β A U → closedBall p r ⊆ U →
      m = √(c p ^ 2 + 4 * ‖w p‖ ^ 2) → h = m - (‖α p‖ ^ 2 + ‖β p‖ ^ 2) → N ≤ κ * m ^ 3 →
        -K ≤ κ * m ^ 2 * h ∧ ∀ i j, m ^ 3 * |curvature A i j p| ≤ K * (1 + κ * m ^ 2 * |h|) := by
  obtain ⟨E, hE, hDE⟩ : ∃ E, 1 ≤ E ∧ |D| ≤ E := ⟨|D| + 1, by simp, by simp⟩
  have hE0 : 0 < E := one_pos.trans_le hE
  obtain ⟨a, ha, har, ha1⟩ : ∃ a, 0 < a ∧ 8 * E * a ≤ r ∧ 8 * E * a ≤ 1 := by
    refine ⟨min r 1 / (8 * E), by positivity, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ (by positivity)]
    exacts [min_le_left _ _, min_le_right _ _]
  obtain ⟨V, hV⟩ := exists_isVacuumOn_of_bounds (a⁻¹ + E)
  obtain ⟨K, hK, hK'⟩ := exists_curvature_le_mul V (r := 1 / 2) one_half_pos
  refine ⟨K / a ^ 3, K / a ^ 2 + K * E / a ^ 3, by positivity,
    fun κ hκ {U c w α β A p m h} hA hp hm hh hN => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hpU := hp (mem_closedBall_self hr.le)
  obtain ⟨hD, h2⟩ := hA.sqrt_le hpU
  rw [abs_of_nonneg hD] at hDE
  rw [← hm] at h2
  have hm0 : 0 < m := by
    have h3 := (show 0 < K / a ^ 3 by positivity).trans_le hN
    exact (hm ▸ Real.sqrt_nonneg _ : 0 ≤ m).lt_of_ne fun h4 => by simp [← h4] at h3
  obtain ⟨l, hl⟩ : ∃ l, l = a * m := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ mul_pos ha hm0
  have h3 : l ≤ 3 * E * a := by
    rw [hl]
    linarith [mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hDE zero_le_three))
      ha.le]
  have hEa : 0 < E * a := by positivity
  have hl1 : l ≤ 1 := by linarith
  have hlU : closedBall p l ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hp
  have hlm : l⁻¹ * m = a⁻¹ := by
    rw [hl]
    field_simp
  have hmap : ball (0 : ℂ × ℂ) 1 ⊆ (fun x => p + l • x) ⁻¹' U := fun x hx => hlU <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0.le]
    exact mul_le_of_le_one_right hl0.le (mem_ball_zero_iff.1 hx).le
  have hb {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ × ℂ → F}
      (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun x => l⁻¹ • f (p + l • x)) (ball 0 1) :=
    (hf.comp (contDiff_const.add (contDiff_const_smul l)).contDiffOn hmap).const_smul l⁻¹
  have hc (x : ℂ × ℂ) (hx : x ∈ ball 0 1) := norm_iteratedFDeriv_scale_le hA.isOpen
    hA.contDiffOn_fst (fun q hq n hn => (hA.norm_le q hq n hn).1.trans hDE) hl0 hl1 hlU hx
  have hw (x : ℂ × ℂ) (hx : x ∈ ball 0 1) := norm_iteratedFDeriv_scale_le hA.isOpen
    hA.contDiffOn_snd (fun q hq n hn => (hA.norm_le q hq n hn).2.trans hDE) hl0 hl1 hlU hx
  have h4 : √((l⁻¹ • c p) ^ 2 + 4 * ‖l⁻¹ • w p‖ ^ 2) = a⁻¹ := by
    rw [smul_eq_mul, norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, mul_pow, mul_pow,
      mul_left_comm, ← mul_add, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), ← hm,
      hlm]
  have ha2 : 8 * E ≤ a⁻¹ := by
    rwa [le_inv_comm₀ (by positivity) ha, ← one_div, le_div_iff₀ (by positivity), mul_comm]
  have h5 (x : ℂ × ℂ) (hx : x ∈ ball 0 1) :
      5 * E ≤ √((l⁻¹ • c (p + l • x)) ^ 2 + 4 * ‖l⁻¹ • w (p + l • x)‖ ^ 2) := by
    have h6 := sqrt_le_sqrt_add ((abs_sub_comm _ _).trans_le (hc x hx).1)
      ((norm_sub_rev _ _).trans_le (hw x hx).1)
    linarith
  have h6 : |l⁻¹ • c p| ≤ a⁻¹ ∧ ‖l⁻¹ • w p‖ ≤ a⁻¹ := by
    rw [← h4]
    exact ⟨Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity)), Real.le_sqrt_of_sq_le
      (by linarith [sq_nonneg (l⁻¹ • c p), sq_nonneg ‖l⁻¹ • w p‖])⟩
  have h8 : 1 ≤ a⁻¹ + E := by linarith
  obtain ⟨s, t, hs, hst⟩ : ∃ s t : ℂ × ℂ → ℂ, IsVacuumOn V (ball 0 1) s t ∧
      ∀ x ∈ ball 0 1, ‖s x‖ ^ 2 - ‖t x‖ ^ 2 = l⁻¹ • c (p + l • x) ∧
        conj (s x) * t x = l⁻¹ • w (p + l • x) := by
    refine hV isOpen_ball (hb hA.contDiffOn_fst) (hb hA.contDiffOn_snd)
      (fun x hx => ⟨one_le_mul_of_one_le_of_one_le h8 ?_, fun n hn => ?_⟩) ?_
    · rw [← Real.sq_sqrt (by positivity :
        0 ≤ (l⁻¹ • c (p + l • x)) ^ 2 + 4 * ‖l⁻¹ • w (p + l • x)‖ ^ 2)]
      exact one_le_pow₀ (by linarith [h5 x hx])
    · have : 0 < a⁻¹ := inv_pos.2 ha
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero]
        have h7 := norm_sub_norm_le (l⁻¹ • c (p + l • x)) (l⁻¹ • c p)
        have h8 := norm_sub_norm_le (l⁻¹ • w (p + l • x)) (l⁻¹ • w p)
        rw [Real.norm_eq_abs (l⁻¹ • c p)] at h7
        constructor <;> linarith [(hc x hx).1, (hw x hx).1]
      · constructor <;> linarith [(hc x hx).2 n hn0 hn, (hw x hx).2 n hn0 hn]
    · have h7 (x : ℂ × ℂ) (hx : x ∈ ball 0 1) := abs_le.1 (hc x hx).1
      rcases le_total 0 (c p) with h9 | h9
      · refine .inl fun x hx => one_le_mul_of_one_le_of_one_le h8 ?_
        have h10 : 0 ≤ l⁻¹ • c p := smul_nonneg (inv_pos.2 hl0).le h9
        linarith [h5 x hx, h7 x hx]
      · refine .inr fun x hx => one_le_mul_of_one_le_of_one_le h8 ?_
        have h10 : l⁻¹ • c p ≤ 0 := smul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hl0).le h9
        linarith [h5 x hx, h7 x hx]
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 1 := mem_ball_self one_pos
  have h9 := ((hA.isSolutionOn.comp_scale hl0 p).subset hmap).congr (fun x hx => (hst x hx).1)
    fun x hx => (hst x hx).2
  have h10 : a ^ 3 * (κ * m ^ 3) = l ^ 3 * κ := by
    rw [hl]
    ring
  obtain ⟨h11, h12⟩ := hK' (l ^ 3 * κ) (by rwa [← h10, ← div_le_iff₀' (by positivity)])
    (M := E / l) ((one_le_div hl0).2 (hl1.trans hE)) hs h9 (fun q hq => by
      have h11 : (E / l * (l ^ 3 * κ)) ^ 2 = (l ^ 2) ^ 2 * (E * κ) ^ 2 := by
        field_simp
      simp only [antiSelfDual_comp_scale, mul_pow (l ^ 2), ← Finset.mul_sum]
      rw [h11]
      refine mul_le_mul_of_nonneg_left ((hA.sum_sq_le _ (hmap hq)).trans ?_) (by positivity)
      gcongr) (closedBall_subset_ball (by norm_num))
  have h13 : defect s t (fun x => (√l)⁻¹ • α (p + l • x)) (fun x => (√l)⁻¹ • β (p + l • x)) 0 =
      l⁻¹ * h := by
    have h14 := norm_sq_add_norm_sq_eq_sqrt (hst 0 h0).1 (hst 0 h0).2
    have h15 : ‖(√l)⁻¹‖ ^ 2 = l⁻¹ := by
      rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hl0.le]
    rw [defect, h14, smul_zero, add_zero, h4, norm_smul, norm_smul, mul_pow, mul_pow, h15, hh,
      ← hlm]
    ring
  have h14 : l ^ 3 * κ * l⁻¹ = a ^ 2 * (κ * m ^ 2) := by
    rw [hl]
    field_simp
  have ha1' : a ≤ 1 := by nlinarith
  have hKa : 0 < K * E / a ^ 3 := by positivity
  rw [h13] at h11 h12
  rw [← mul_assoc, h14] at h11
  rw [abs_mul, abs_of_pos (inv_pos.2 hl0), ← mul_assoc, h14] at h12
  refine ⟨?_, fun i j => ?_⟩
  · have h15 : -(K / a ^ 2) ≤ κ * m ^ 2 * h := by
      rw [← neg_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  · have h15 := h12 i j
    have h16 : curvature (fun x => l • A (p + l • x)) i j 0 = l ^ 2 * curvature A i j p := by
      have := connectionCurvature_comp_scale (l := l) (A := A) p 0 (axis i) (axis j)
      rwa [smul_zero, add_zero] at this
    rw [h16, abs_mul, abs_of_nonneg (by positivity)] at h15
    have h17 : m ^ 3 = l / a ^ 3 * l ^ 2 := by
      rw [hl]
      field_simp
    have h18 : l / a ^ 3 * (K * (E / l) * (1 + a ^ 2 * (κ * m ^ 2) * |h|)) =
        K * E / a ^ 3 * (1 + a ^ 2 * (κ * m ^ 2 * |h|)) := by
      field_simp
    have h19 : a ^ 2 * (κ * m ^ 2 * |h|) ≤ κ * m ^ 2 * |h| :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha.le ha1')
    rw [h17, mul_assoc]
    refine (mul_le_mul_of_nonneg_left h15 (by positivity)).trans (h18.trans_le ?_)
    have h20 : 0 ≤ K / a ^ 2 * (1 + κ * m ^ 2 * |h|) := by positivity
    linarith [mul_le_mul_of_nonneg_left h19 hKa.le]

/-- **The curvature near the zeros of the field**, from a crude bound. -/
theorem exists_pow_mul_curvature_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ} {m h : ℝ}, IsOpen U → ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ w U →
      IsSolutionOn κ c w U A α β → (∀ q ∈ U, ∑ i, antiSelfDual A q i ^ 2 ≤ (D * κ) ^ 2 ∧ ∀ n ≤ 3,
        ‖iteratedFDeriv ℝ n c q‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w q‖ ≤ D) → closedBall p r ⊆ U →
      m = √(c p ^ 2 + 4 * ‖w p‖ ^ 2) → h = m - (‖α p‖ ^ 2 + ‖β p‖ ^ 2) →
        -K ≤ κ * m ^ 2 * h ∧ ∀ i j, m ^ 3 * |curvature A i j p| ≤ K * (1 + κ * m ^ 2 * |h|) := by
  obtain ⟨N, K, hK, h1⟩ := exists_of_ge D hr
  obtain ⟨K', hK', h2⟩ := exists_of_le D N hr
  refine ⟨K + K', by positivity, fun κ hκ {U c w α β A p m h} hU hc hw hA hD hp hm hh => ?_⟩
  have h3 : IsCrude D κ c w α β A U := ⟨hU, hc, hw, hA, fun q hq => (hD q hq).1,
    fun q hq n hn => (hD q hq).2 n hn⟩
  have h4 : 0 ≤ κ * m ^ 2 * |h| := by
    have : 0 ≤ κ := by linarith
    positivity
  rcases le_total N (κ * m ^ 3) with hN | hN
  · obtain ⟨h5, h6⟩ := h1 κ hκ h3 hp hm hh hN
    exact ⟨by linarith, fun i j => (h6 i j).trans (mul_le_mul_of_nonneg_right (by linarith)
      (by linarith))⟩
  · obtain ⟨h5, h6⟩ := h2 κ hκ h3 hp hm hh hN
    exact ⟨by linarith, fun i j => (h6 i j).trans
      (by linarith [mul_nonneg hK'.le h4, mul_nonneg hK.le h4])⟩

end SeibergWitten.MovingField
