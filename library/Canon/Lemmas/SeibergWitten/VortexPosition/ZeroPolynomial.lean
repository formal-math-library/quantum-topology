/-
The polynomials of the zeros of nearly holomorphic sections.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.DiscZeros
import Canon.Lemmas.SeibergWitten.VortexPosition.FibreSum
import Canon.Lemmas.SeibergWitten.VortexPosition.Newton

/-!
# The polynomials of the zeros

A section of a line bundle over a product of two discs that is holomorphic up to a small error has
finitely many zeros on each fibre, as many as it turns near the boundary. They are the roots of a
monic polynomial whose coefficients are nearly holomorphic functions on the base.

## Main results

* `SeibergWitten.VortexPosition.IsDiscSection.exists_hasWinding`: the polynomial on one fibre.
* `SeibergWitten.VortexPosition.exists_isZeroPolynomial`: **the polynomials of the zeros**.
-/

open Complex EmbeddedContact.Ends Metric Polynomial
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

variable {m : ℕ} {d K r η : ℝ} {D : Set ℂ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b b' : ℂ}

/-- If the section turns, the power sums of its zeros turn. -/
theorem fibreSum_eq_pow_mul (hd : 0 < d) (hw : DifferentiableOn ℝ (fun z => w (b, z)) (ball 0 d))
    (c : Circle) (h : ∀ z ∈ ball (0 : ℂ) d, w (b', z) = w (b, c * z) ∧
      ∀ x, A (b', z) (0, x) = A (b, c * z) (0, c * x)) (k : ℕ) :
    fibreSum d w A k b = c ^ k * fibreSum d w A k b' := by
  refine zeroSum_comp_mul hd hw c (fun z hz => (h z hz).1) (fun z hz => ?_) k
  have h1 (x : ℂ) : (A (b, c * z) (0, x) : ℂ) =
      x.re * A (b, c * z) (0, 1) + x.im * A (b, c * z) (0, I) := by
    have h2 : ((0, x) : ℂ × ℂ) = x.re • (0, 1) + x.im • (0, I) := by
      ext1
      · simp
      · simp [re_add_im]
    rw [h2, map_add, map_smul, map_smul]
    simp
  have e1 : I • ((0, 1) : ℂ × ℂ) = (0, I) := by simp
  have e2 : ((c : ℂ).re : ℂ) ^ 2 + ((c : ℂ).im : ℂ) ^ 2 = 1 := by
    have := c.normSq_coe
    rw [normSq_apply] at this
    exact_mod_cast (by linarith : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1)
  rw [barPart, barPart, e1, (h z hz).2, (h z hz).2, h1 (c * 1), h1 (c * I), mul_one, mul_I_re,
    mul_I_im]
  push_cast
  linear_combination (((c : ℂ).re - I * (c : ℂ).im) * A (b, c * z) (0, 1) +
      ((c : ℂ).im + I * (c : ℂ).re) * A (b, c * z) (0, I)) * (re_add_im (c : ℂ)).symm +
    (A (b, c * z) (0, 1) + I * A (b, c * z) (0, I)) * e2 +
    ((c : ℂ).re * (c : ℂ).im * A (b, c * z) (0, I) - (c : ℂ).im ^ 2 * A (b, c * z) (0, 1)) * I_sq

/-- Holomorphic functions of nearly holomorphic functions are nearly holomorphic. -/
theorem wirtingerBar_comp_pi {m n : ℕ} {E : (Fin n → ℂ) → Fin m → ℂ} {p : ℂ → Fin n → ℂ}
    (hE : DifferentiableAt ℂ E (p b)) (hp : DifferentiableAt ℝ p b) (j : Fin m) :
    wirtingerBar (fun b => E (p b) j) b =
      fderiv ℂ E (p b) (fun i => wirtingerBar (fun b => p b i) b) j := by
  have h1 : HasFDerivAt (fun b => E (p b) j) _ b :=
    (hasFDerivAt_pi'.1 ((hE.hasFDerivAt.restrictScalars ℝ).comp b hp.hasFDerivAt) j)
  have h2 (i : Fin n) : HasFDerivAt (fun b => p b i) _ b := hasFDerivAt_pi'.1 hp.hasFDerivAt i
  have h3 : (fun i => wirtingerBar (fun b => p b i) b) =
      (2⁻¹ : ℂ) • (fderiv ℝ p b 1 + I • fderiv ℝ p b I) := by
    ext i
    rw [wirtingerBar, (h2 i).fderiv]
    simp
    ring
  rw [h3, wirtingerBar, h1.fderiv, map_smul, map_add, map_smul]
  simp
  ring

open Classical in
/-- **The zeros of a nearly holomorphic section** on a disc are counted by the polynomial with these
power sums. -/
theorem IsDiscSection.exists_hasWinding (hd : 0 < d) (K : ℝ) {E : (Fin (m + 1) → ℂ) → Fin m → ℂ}
    (hE : ContDiff ℂ ∞ E) (hE' : ∀ P : ℂ[X], P.Monic → P.natDegree = m →
      E (fun i => (P.roots.map (· ^ (i : ℕ))).sum) = toFn m P) :
    ∃ (M : ℝ) (N : ℕ), ∀ {r η : ℝ} {q w : ℂ → ℂ}, N ≤ r → 0 < η → η * r ^ N ≤ 1 →
      IsDiscSection K r η d m q w → (fun i : Fin (m + 1) => zeroSum d q w i) ∈ closedBall 0 M ∧
        (∀ z ∈ ball 0 (3 / 4 * d), ‖(monicOfFn (E fun i => zeroSum d q w i)).eval z‖ ≤
          r ^ N * (‖w z‖ + η * r ^ N)) ∧ ∀ z s, 0 < s → closedBall z s ⊆ ball 0 (3 / 4 * d) →
          (∀ x ∈ sphere z s, η * r ^ N ≤ ‖w x‖) →
          HasWinding (fun t => w (z + s * exp (2 * Real.pi * t * I))) 1
            (((monicOfFn (E fun i => zeroSum d q w i)).roots.filter (· ∈ ball z s)).card) := by
  obtain ⟨n, hn⟩ := exists_eval_mul_exp hd K m (R := 7 / 8 * d) (by linarith) (by linarith)
  choose C hC using fun i : Fin (m + 1) =>
    exists_norm_zeroSum_sub_le hd (R := 7 / 8 * d) (by linarith) i
  set c := 4 * ∑ i, |C i|
  set M := m * (1 + d) ^ m + c
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Fin (m + 1) → ℂ) M).exists_bound_of_continuousOn
    (hE.continuous_fderiv (by simp)).continuousOn
  set c' := m * (1 + d) ^ m * (|L| * c)
  have hc : 0 ≤ c := by positivity
  have hc' : 0 ≤ c' := by positivity
  refine ⟨M, 2 * n + 8 + ⌈2 * c' + 3⌉₊, fun {r η q w} hr hη hηr h => ?_⟩
  set N := 2 * n + 8 + ⌈2 * c' + 3⌉₊
  have hr' : 8 ≤ r ∧ n ≤ r ∧ 2 * c' + 3 ≤ r := by
    have := Nat.le_ceil (2 * c' + 3)
    simp only [N] at hr
    push_cast at hr
    have : (0 : ℝ) ≤ n := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hr0 : 0 < r := by linarith
  have hrN : (2 * c' + 3) * r ^ (2 * n) ≤ r ^ N :=
    (mul_le_mul_of_nonneg_right hr'.2.2 (by positivity)).trans
      ((pow_succ' r (2 * n)).ge.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have hrn : 8 * r ^ n ≤ r ^ N := (mul_le_mul_of_nonneg_right hr'.1 (by positivity)).trans
    ((pow_succ' r n).ge.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have hn2 : r ^ n ≤ r ^ (2 * n) := pow_le_pow_right₀ (by linarith) (by omega)
  have hrn0 : 1 ≤ r ^ n := one_le_pow₀ (by linarith)
  have hηn : η * r ^ n ≤ 1 / 8 := by nlinarith
  obtain ⟨P, v, hP, hPm, hP0, hv, hvz⟩ := hn hr'.2.1 hη.le (by linarith) h
  set p : Fin (m + 1) → ℂ := fun i => zeroSum d q w i
  set y : Fin (m + 1) → ℂ := fun i => (P.roots.map (· ^ (i : ℕ))).sum
  have hpy : ‖p - y‖ ≤ c * (η * r ^ n) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (hC i (δ := 4 * (η * r ^ n)) hP.ne_zero (h.contDiffOn.mono (ball_subset_ball
      (by linarith))) hv (fun z hz => (hvz z hz).1) hP0 (by linarith) fun z hz hz' => ?_).trans ?_
    · have h1 := h.half_lt_norm (z := z) (by linarith [mem_ball_zero_iff.1 hz]) hz'
      have h2 := (hvz z hz).2.2.2
      have h3 := norm_sub_norm_le (w z) (P.eval z * exp (v z))
      nlinarith [norm_nonneg (w z - P.eval z * exp (v z))]
    · have h1 : |C i| ≤ ∑ i, |C i| :=
        Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans h1
      have h3 : 0 ≤ η * r ^ n := by positivity
      simp only [c]
      nlinarith
  have hy : ‖y‖ ≤ m * (1 + d) ^ m := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ ((1 + d) ^ m)
      fun x hx => ?_).trans_eq ?_)
    · simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [norm_pow]
      have h1 := hP0 a ((mem_roots hP.ne_zero).1 ha)
      exact (pow_le_pow_left₀ (norm_nonneg a) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) i.is_le)
    · rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul, ← hPm,
        (IsAlgClosed.splits P).natDegree_eq_card_roots]
  have hyM : y ∈ closedBall 0 M := mem_closedBall_zero_iff.2 (by linarith)
  have hpM : p ∈ closedBall 0 M := by
    have h1 := norm_sub_norm_le p y
    rw [mem_closedBall_zero_iff]
    nlinarith
  have hQP (x : ℂ) (hx : ‖x‖ ≤ d) :
      ‖(monicOfFn (E p)).eval x - P.eval x‖ ≤ c' * (η * r ^ n) := by
    have h1 := (convex_closedBall (0 : Fin (m + 1) → ℂ) M).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (fun x _ => hE.differentiable (by simp) x)
      (fun x hx => (hL x hx).trans (le_abs_self L)) hyM hpM
    have h2 := norm_eval_monicOfFn_sub_le (E p) (toFn m P) hx
    rw [monicOfFn_toFn hP hPm, ← hE' P hP hPm] at h2
    refine h2.trans ?_
    rw [mul_assoc (m * (1 + d) ^ m), mul_assoc |L|]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hpy (abs_nonneg L)))
      (by positivity)
  refine ⟨hpM, fun z hz => ?_, fun z s hs hzs hw => ?_⟩
  · have hz0 := mem_ball_zero_iff.1 hz
    obtain ⟨-, -, h1, h2⟩ := hvz z (mem_ball_zero_iff.2 (by linarith))
    have h3 := norm_sub_norm_le (P.eval z * exp (v z)) (w z)
    rw [norm_sub_rev] at h3
    have h4 : ‖P.eval z‖ ≤ (‖w z‖ + η * r ^ n) * r ^ n := by
      have h5 : P.eval z = P.eval z * exp (v z) * exp (-v z) := by
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      rw [h5, norm_mul]
      exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
    have h5 := norm_sub_norm_le ((monicOfFn (E p)).eval z) (P.eval z)
    have h6 := hQP z (by linarith)
    have h7 : r ^ n ≤ r ^ N := by linarith
    have h8 : η * r ^ n * r ^ n + c' * (η * r ^ n) ≤ r ^ N * (η * r ^ N) := by
      have h9 : r ^ (2 * n) + c' * r ^ n ≤ r ^ N := by nlinarith
      have h10 := mul_le_mul_of_nonneg_left h9 hη.le
      have h11 : η * r ^ N ≤ r ^ N * (η * r ^ N) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
      refine (le_of_eq ?_).trans (h10.trans h11)
      ring
    nlinarith [norm_nonneg (w z)]
  set γ : ℝ → ℂ := fun t => z + s * exp (2 * Real.pi * t * I)
  have hγ : Continuous γ := by fun_prop
  have hγ1 : γ 1 = γ 0 := by simp [γ]
  have hγs (t : ℝ) : γ t ∈ sphere z s := circle_mem_sphere z hs.le t
  have hsd (x : ℂ) (hx : x ∈ sphere z s) : ‖x‖ < 3 / 4 * d :=
    mem_ball_zero_iff.1 (hzs (sphere_subset_closedBall hx))
  have hsR (x : ℂ) (hx : x ∈ sphere z s) : x ∈ ball 0 (7 / 8 * d) :=
    mem_ball_zero_iff.2 ((hsd x hx).trans (by linarith))
  have hPs (x : ℂ) (hx : x ∈ sphere z s) : 2 * (c' * (η * r ^ n)) < ‖P.eval x‖ ∧
      η * r ^ n < ‖P.eval x * exp (v x)‖ := by
    obtain ⟨-, h1, -, h2⟩ := hvz x (hsR x hx)
    have h3 := norm_sub_norm_le (w x) (P.eval x * exp (v x))
    have h4 : η * ((2 * c' + 2) * r ^ (2 * n)) ≤ ‖P.eval x * exp (v x)‖ := by
      have h5 := mul_le_mul_of_nonneg_left (show (2 * c' + 2) * r ^ (2 * n) ≤ r ^ N - r ^ n by
        linarith) hη.le
      linarith [hw x hx]
    have h5 : 0 < η * r ^ n := by positivity
    have h6 : (2 * c' + 2) * (η * r ^ n) ≤ ‖P.eval x‖ := by
      refine le_of_mul_le_mul_right ?_ (show 0 < r ^ n by positivity)
      rw [norm_mul] at h4
      refine (le_of_eq ?_).trans (h4.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
      ring
    refine ⟨by linarith, lt_of_lt_of_le ?_ h4⟩
    have h7 := mul_le_mul_of_nonneg_left hn2 hη.le
    nlinarith [mul_nonneg hc' (h5.le.trans h7)]
  have hQs (x : ℂ) (hx : x ∈ sphere z s) : ‖P.eval x - (monicOfFn (E p)).eval x‖ <
      ‖(monicOfFn (E p)).eval x‖ := by
    have h1 := hQP x ((hsd x hx).le.trans (by linarith))
    have h2 := (hPs x hx).1
    have h3 := norm_sub_norm_le (P.eval x) ((monicOfFn (E p)).eval x)
    rw [norm_sub_rev] at h1
    linarith
  have w1 := hasWinding_eval hs (Q := monicOfFn (E p)) fun x hx => norm_pos_iff.1
    ((norm_nonneg _).trans_lt (hQs x hx))
  have w2 := w1.of_norm_sub_lt (r := 1) ((monicOfFn (E p)).continuous.comp hγ)
    (congrArg (monicOfFn (E p)).eval hγ1) (P.continuous.comp hγ) (congrArg P.eval hγ1)
      fun t => by simpa using hQs _ (hγs t)
  have hvγ : Continuous fun t => v (γ t) :=
    hv.continuousOn.comp_continuous hγ fun t => hsR _ (hγs t)
  have w3 := w2.mul (hasWinding_exp hvγ (congrArg v hγ1))
  rw [add_zero] at w3
  refine w3.of_norm_sub_lt (r := 1) ((P.continuous.comp hγ).mul hvγ.cexp) (by simp [hγ1])
    (h.contDiffOn.continuousOn.comp_continuous hγ fun t =>
      ball_subset_ball (by linarith) (hsR _ (hγs t))) (congrArg w hγ1) fun t => ?_
  simpa using ((hvz _ (hsR _ (hγs t))).2.2.2.trans_lt (hPs _ (hγs t)).2)

open Classical in
/-- **The polynomials of the zeros** of a section that is holomorphic up to small errors: their
coefficients are holomorphic up to such errors, and they count the zeros and are small where the
section is small. -/
theorem exists_isZeroPolynomial {K d : ℝ} (hd : 0 < d) (m : ℕ) : ∃ N : ℕ, ∀ (r η : ℝ) D w A, N ≤ r →
    0 < η → η * r ^ N ≤ 1 → IsOpen D → IsFlatSection K r η d m D w A → ∃ Q : ℂ → ℂ[X],
      (∀ j, ContDiffOn ℝ 1 (fun b => (Q b).coeff j) D) ∧
      (∀ b ∈ D, (Q b).Monic ∧ (Q b).natDegree = m ∧
        (∀ j, ‖(Q b).coeff j‖ ≤ N ∧ ‖wirtingerBar (fun b => (Q b).coeff j) b‖ ≤ η * r ^ N) ∧
        (∀ z ∈ ball (0 : ℂ) (3 / 4 * d), ‖(Q b).eval z‖ ≤ r ^ N * (‖w (b, z)‖ + η * r ^ N)) ∧
        ∀ z s, 0 < s → closedBall z s ⊆ ball 0 (3 / 4 * d) →
          (∀ x ∈ sphere z s, η * r ^ N ≤ ‖w (b, x)‖) →
          HasWinding (fun t => w (b, z + s * exp (2 * Real.pi * t * I))) 1
            (((Q b).roots.filter (· ∈ ball z s)).card)) ∧
      ∀ b ∈ D, ∀ b' ∈ D, ∀ φ : ℝ, (∀ z ∈ ball (0 : ℂ) d, w (b', z) = w (b, exp (φ * I) * z) ∧
          ∀ x, A (b', z) (0, x) = A (b, exp (φ * I) * z) (0, exp (φ * I) * x)) →
        ∀ j, (Q b').coeff j * exp (m * φ * I) = exp (j * φ * I) * (Q b).coeff j := by
  obtain ⟨E, hE, hE1, hE2⟩ := exists_toFn_eq m
  obtain ⟨M, N₀, h0⟩ := IsDiscSection.exists_hasWinding hd K hE hE1
  choose C hC using fun i : Fin (m + 1) => exists_norm_wirtingerBar_fibreSum_le hd i
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Fin (m + 1) → ℂ) M).exists_bound_of_continuousOn
    (hE.continuous_fderiv (by simp)).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin (m + 1) → ℂ) M).exists_bound_of_continuousOn
    hE.continuous.continuousOn
  set c := ∑ i, |C i|
  refine ⟨N₀ + 1 + ⌈|B|⌉₊ + ⌈|L| * c⌉₊, fun r η D w A hr hη hηr hD h => ?_⟩
  set N := N₀ + 1 + ⌈|B|⌉₊ + ⌈|L| * c⌉₊
  have hN : 1 ≤ (N : ℝ) ∧ N₀ ≤ (N : ℝ) ∧ |B| ≤ N ∧ |L| * c ≤ N := by
    have e1 := Nat.le_ceil |B|
    have e2 := Nat.le_ceil (|L| * c)
    simp only [N]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hr1 : 1 ≤ r := hN.1.trans hr
  have hrN : r ^ N₀ ≤ r ^ N := pow_le_pow_right₀ hr1 (by omega)
  have hrN' : r ≤ r ^ N := le_self_pow₀ hr1 (by omega)
  set p : ℂ → Fin (m + 1) → ℂ := fun b i => fibreSum d w A i b
  have hp : ContDiffOn ℝ ∞ p D := contDiffOn_pi.2 fun i => (hC i hD h).1
  have h1 (b : ℂ) (hb : b ∈ D) := h0 (hN.2.1.trans hr) hη
    ((mul_le_mul_of_nonneg_left hrN hη.le).trans hηr) (h.isDiscSection hD hb)
  refine ⟨fun b => monicOfFn (E (p b)), fun j => ?_, fun b hb => ⟨monic_monicOfFn _,
    natDegree_monicOfFn _, fun j => ?_, fun z hz => ?_, fun z s hs hzs hw => ?_⟩,
      fun b hb b' hb' φ H j => ?_⟩
  · by_cases hj : j < m
    · simp only [coeff_monicOfFn, dif_pos hj]
      exact ((contDiff_apply ℝ ℂ (⟨j, hj⟩ : Fin m)).comp_contDiffOn
        ((hE.restrict_scalars ℝ).comp_contDiffOn hp)).of_le (by simp)
    · simp only [coeff_monicOfFn, dif_neg hj]
      exact contDiffOn_const
  · by_cases hj : j < m
    · simp only [coeff_monicOfFn, dif_pos hj]
      refine ⟨(norm_le_pi_norm _ _).trans ((hB _ (h1 b hb).1).trans
        ((le_abs_self B).trans hN.2.2.1)), ?_⟩
      rw [wirtingerBar_comp_pi (hE.differentiable (by simp) _)
        ((hp.contDiffAt (hD.mem_nhds hb)).differentiableAt (by simp))]
      have h2 : ‖fun i => wirtingerBar (fun b => p b i) b‖ ≤ c * η := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((hC i hD h).2 b hb).trans ?_
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
          (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))) hη.le
      refine (norm_le_pi_norm _ _).trans ((ContinuousLinearMap.le_of_opNorm_le_of_le _
        ((hL _ (h1 b hb).1).trans (le_abs_self L)) h2).trans ?_)
      rw [← mul_assoc, mul_comm η]
      exact mul_le_mul_of_nonneg_right ((hN.2.2.2.trans hr).trans hrN') hη.le
    · simp only [coeff_monicOfFn, dif_neg hj]
      refine ⟨?_, by simpa [wirtingerBar] using by positivity⟩
      split_ifs <;> simp [hN.1]
  · refine ((h1 b hb).2.1 z hz).trans (mul_le_mul hrN ?_ (by positivity) (by positivity))
    exact add_le_add_right (mul_le_mul_of_nonneg_left hrN hη.le) _
  · exact (h1 b hb).2.2 z s hs hzs fun x hx => (mul_le_mul_of_nonneg_left hrN hη.le).trans (hw x hx)
  · have h2 : p b = fun i : Fin (m + 1) => (Circle.exp φ : ℂ) ^ (i : ℕ) * p b' i := funext fun i =>
      fibreSum_eq_pow_mul hd ((h.isDiscSection hD hb).contDiffOn.differentiableOn (by simp))
        (Circle.exp φ) (by simpa only [Circle.coe_exp] using H) i
    have h3 (k : ℕ) : exp (k * φ * I) = (Circle.exp φ : ℂ) ^ k := by
      rw [Circle.coe_exp, ← exp_nat_mul, mul_assoc]
    rw [coeff_monicOfFn, coeff_monicOfFn, h3, h3]
    split_ifs with hj hj
    · rw [h2, hE2, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.le, mul_comm]
    · rw [hj, mul_comm]
    · simp

end SeibergWitten.VortexPosition
