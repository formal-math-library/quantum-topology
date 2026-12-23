/-
The logarithmic expansion of radial integrals.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Borel
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Edge
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Flat

/-!
# Integrating out the ratio of two scales

Let `f` be a smooth function of a parameter and two scales, supported in a square of the scales.
The integral of `f` times powers of the logarithms of the scales over the pairs with product `r`
is, for positive `r`, a finite sum of powers of `log r` times functions smooth up to `r = 0`.  So
integrating a point out of a configuration keeps logarithmic corners.

## Main results

* `QuantisationTheory.BVBFV.hasLogExpansion_radialIntegral`: one power.
* `QuantisationTheory.BVBFV.hasLogExpansion_integral_log_pow_mul`: a power of each logarithm.
-/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff Nat

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [FiniteDimensional ℝ P] in
/-- Splitting off the values on the axes. -/
theorem exists_axes_decomposition {R : ℝ} (hR : 2 ≤ R) {f : P × ℝ × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (hsup : VanishesOffSquare R f) :
    ∃ h : P × ℝ × ℝ → W, ContDiff ℝ ∞ h ∧ VanishesOffSquare R h ∧
      ∀ z a b, f (z, a, b) = scaleCutoff b • f (z, a, 0) + scaleCutoff a • f (z, 0, b) -
        (scaleCutoff a * scaleCutoff b) • f (z, 0, 0) + (a * b) • h (z, a, b) := by
  have hχ : ∀ {x : ℝ}, R < |x| → scaleCutoff x = 0 := fun h =>
    scaleCutoff_eq_zero (hR.trans h.le)
  have h1 : (scaleCutoff : ℝ → ℝ) 0 = 1 := scaleCutoff_eq_one (by simp)
  have hc : ContDiff ℝ ∞ (scaleCutoff : ℝ → ℝ) := scaleCutoff.contDiff
  obtain ⟨h, hh, hhs, he⟩ := exists_eq_mul_smul_of_zero_on_axes
    (f := fun x : P × ℝ × ℝ => f x - (scaleCutoff x.2.2 • f (x.1, x.2.1, 0) +
      scaleCutoff x.2.1 • f (x.1, 0, x.2.2) -
      (scaleCutoff x.2.1 * scaleCutoff x.2.2) • f (x.1, 0, 0))) (R := R)
    (hf.sub ((((hc.comp (by fun_prop)).smul (hf.comp (by fun_prop))).add
      ((hc.comp (by fun_prop)).smul (hf.comp (by fun_prop)))).sub
      (((hc.comp (by fun_prop)).mul (hc.comp (by fun_prop))).smul (hf.comp (by fun_prop)))))
    (fun z a b hab => by
      rcases hab with h | h
      · simp [hsup z a b (Or.inl h), hsup z a 0 (Or.inl h), hχ h]
      · simp [hsup z a b (Or.inr h), hsup z 0 b (Or.inr h), hχ h])
    (fun z b => by simp [h1]) (fun z a => by simp [h1])
  exact ⟨h, hh, hhs, fun z a b => by rw [← sub_eq_iff_eq_add'.1 (he z a b)]⟩

/-- One step: the values on the axes give an expansion and the rest one more power of `r`. -/
theorem exists_radialIntegral_eq_add (q : ℕ) {R : ℝ} (hR : 2 ≤ R) {f : P × ℝ × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (hsup : VanishesOffSquare R f) :
    ∃ (h : P × ℝ × ℝ → W) (E : P × ℝ → W), ContDiff ℝ ∞ h ∧ VanishesOffSquare R h ∧
      HasLogExpansion (q + 2) E ∧
      ∀ z r, 0 < r → radialIntegral q f (z, r) = E (z, r) + r • radialIntegral q h (z, r) := by
  obtain ⟨h, hh, hhs, he⟩ := exists_axes_decomposition hR hf hsup
  have hA : ContDiff ℝ ∞ fun y : P × ℝ => f (y.1, y.2, 0) := hf.comp (by fun_prop)
  have hB : ContDiff ℝ ∞ fun y : P × ℝ => f (y.1, 0, y.2) := hf.comp (by fun_prop)
  have h00 : ContDiff ℝ ∞ fun y : P × ℝ => -f (y.1, 0, 0) := (hf.comp (by fun_prop)).neg
  refine ⟨h, _, hh, hhs, ((hasLogExpansion_radialIntegral_fst q hR hA
      fun z a ha => hsup z a 0 (Or.inl ha)).add
    (hasLogExpansion_radialIntegral_snd q hR hB fun z b hb => hsup z 0 b (Or.inr hb))).add
      ((hasLogExpansion_radialIntegral_cutoff q).smul_vector h00), fun z r hr => ?_⟩
  have hR0 : 0 < R := two_pos.trans_le hR
  let f₁ : P × ℝ × ℝ → W := fun x => scaleCutoff x.2.2 • f (x.1, x.2.1, 0)
  let f₂ : P × ℝ × ℝ → W := fun x => scaleCutoff x.2.1 • f (x.1, 0, x.2.2)
  let f₃ : P × ℝ × ℝ → W := fun x => (scaleCutoff x.2.1 * scaleCutoff x.2.2) • -f (x.1, 0, 0)
  have hsχ : ∀ {x : ℝ}, R < |x| → scaleCutoff x = 0 := fun h =>
    scaleCutoff_eq_zero (hR.trans h.le)
  have s₁ : VanishesOffSquare R f₁ := fun z a b hab => by
    rcases hab with h | h
    · simp [f₁, hsup z a 0 (Or.inl h)]
    · simp [f₁, hsχ h]
  have s₂ : VanishesOffSquare R f₂ := fun z a b hab => by
    rcases hab with h | h
    · simp [f₂, hsχ h]
    · simp [f₂, hsup z 0 b (Or.inr h)]
  have s₃ : VanishesOffSquare R f₃ := fun z a b hab => by
    rcases hab with h | h <;> simp [f₃, hsχ h]
  have hχc : Continuous (scaleCutoff : ℝ → ℝ) := scaleCutoff.continuous
  have i₁ := integrable_radialIntegrand q hR0 (f := f₁)
    ((hχc.comp (by fun_prop)).smul (hA.continuous.comp (by fun_prop : Continuous
      fun x : P × ℝ × ℝ => (x.1, x.2.1)))) s₁ (y := (z, r)) hr
  have i₂ := integrable_radialIntegrand q hR0 (f := f₂)
    ((hχc.comp (by fun_prop)).smul (hB.continuous.comp (by fun_prop : Continuous
      fun x : P × ℝ × ℝ => (x.1, x.2.2)))) s₂ (y := (z, r)) hr
  have i₃ := integrable_radialIntegrand q hR0 (f := f₃)
    (((hχc.comp (by fun_prop)).mul (hχc.comp (by fun_prop))).smul
      (h00.continuous.comp (by fun_prop : Continuous fun x : P × ℝ × ℝ => (x.1, (0 : ℝ)))))
    s₃ (y := (z, r)) hr
  have i₄ := (integrable_radialIntegrand q hR0 hh.continuous hhs (y := (z, r)) hr).smul r
  simp only [Pi.add_apply, radialIntegral]
  rw [← integral_smul_const, ← integral_smul, ← integral_add i₁ i₂, ← integral_add,
    ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have e : exp u * (r * exp (-u)) = r := by rw [mul_left_comm, ← exp_add]; simp
    dsimp only
    rw [he z (exp u) (r * exp (-u))]
    simp only [e, f₁, f₂, smul_eq_mul]
    module
  · exact (i₁.add i₂).add (i₃.congr (Eventually.of_forall fun u => by simp [f₃, smul_smul]))
  · exact i₄
  · exact i₁.add i₂
  · exact i₃.congr (Eventually.of_forall fun u => by simp [f₃, smul_smul])

omit [FiniteDimensional ℝ P] in
/-- A smooth function of the parameter and `r` is, for every `n`, its first Taylor terms plus
`r ^ n` times a smooth function. -/
theorem exists_taylor {Φ : P × ℝ → W} (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ Φ' : ℕ → P × ℝ → W, (∀ n, ContDiff ℝ ∞ (Φ' n)) ∧
      (∀ n y, Φ y = (∑ j ∈ Finset.range n, y.2 ^ j • Φ' j (y.1, 0)) + y.2 ^ n • Φ' n y) ∧
      ∀ n z, iteratedDeriv n (fun r => Φ (z, r)) 0 = (n ! : ℝ) • Φ' n (z, 0) := by
  have step : ∀ G : {G : P × ℝ → W // ContDiff ℝ ∞ G}, ∃ H : {G : P × ℝ → W // ContDiff ℝ ∞ G},
      ∀ y, G.1 y = G.1 (y.1, 0) + y.2 • H.1 y := by
    rintro ⟨G, hG⟩
    obtain ⟨H, hH, he, -⟩ := exists_eq_smul_of_zero_at_zero
      (F := fun y : P × ℝ => G y - G (y.1, 0)) (hG.sub (hG.comp (by fun_prop))) (by simp)
    exact ⟨⟨H, hH⟩, fun y => (sub_eq_iff_eq_add'.1 (he y))⟩
  choose next hnext using step
  let Φ' : ℕ → {G : P × ℝ → W // ContDiff ℝ ∞ G} := fun n => next^[n] ⟨Φ, hΦ⟩
  have hsum : ∀ n y, Φ y = (∑ j ∈ Finset.range n, y.2 ^ j • (Φ' j).1 (y.1, 0)) +
      y.2 ^ n • (Φ' n).1 y := by
    intro n y
    induction n with
    | zero => simp [Φ']
    | succ n ih =>
      rw [ih, hnext (Φ' n) y, Finset.sum_range_succ, smul_add, smul_smul, ← pow_succ, ← add_assoc,
        show next (Φ' n) = Φ' (n + 1) from (Function.iterate_succ_apply' next n _).symm]
  refine ⟨fun n => (Φ' n).1, fun n => (Φ' n).2, hsum, fun n z => ?_⟩
  have hd : ∀ (k m : ℕ) (g : ℝ → W), ContDiff ℝ ∞ g → k < m →
      iteratedDeriv k (fun r : ℝ => r ^ m • g r) 0 = 0 := by
    intro k
    induction k with
    | zero => intro m g _ hm; simp [zero_pow (by omega : m ≠ 0)]
    | succ k ih =>
      intro m g hg hm
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
      have e : deriv (fun r : ℝ => r ^ (l + 1) • g r) =
          fun r : ℝ => r ^ l • (((l + 1 : ℕ) : ℝ) • g r + r • deriv g r) := funext fun r => by
        rw [((hasDerivAt_pow (l + 1) r).fun_smul (hg1 r).hasDerivAt).deriv, Nat.add_sub_cancel,
          pow_succ]
        module
      rw [iteratedDeriv_succ', e]
      exact ih l _ ((hg.const_smul _).add (contDiff_id.smul (contDiff_infty_iff_deriv.1 hg).2))
        (by omega)
  have hfun : (fun r => Φ (z, r)) = fun r : ℝ =>
      (∑ j ∈ Finset.range (n + 1), r ^ j • (Φ' j).1 (z, 0)) +
        r ^ (n + 1) • (Φ' (n + 1)).1 (z, r) := funext fun r => hsum (n + 1) (z, r)
  have hs : ∀ j, ContDiffAt ℝ n (fun r : ℝ => r ^ j • (Φ' j).1 (z, 0)) 0 := fun j =>
    ((contDiff_id.pow j).smul contDiff_const).contDiffAt
  have hrest : ContDiff ℝ ∞ fun r => (Φ' (n + 1)).1 (z, r) :=
    (Φ' (n + 1)).2.comp (contDiff_prodMk_right z)
  have hrest' : ContDiffAt ℝ n (fun r : ℝ => r ^ (n + 1) • (Φ' (n + 1)).1 (z, r)) 0 :=
    (((contDiff_id.pow (n + 1)).smul hrest).of_le (by exact_mod_cast le_top)).contDiffAt
  rw [hfun, iteratedDeriv_fun_add (ContDiffAt.sum fun j _ => hs j) hrest',
    hd n _ _ hrest (Nat.lt_succ_self n), add_zero, iteratedDeriv_fun_sum fun j _ => hs j]
  have hterm : ∀ j, iteratedDeriv n (fun r : ℝ => r ^ j • (Φ' j).1 (z, 0)) 0 =
      (if n = j then (j ! : ℝ) else 0) • (Φ' j).1 (z, 0) := fun j => by
    rw [iteratedDeriv_smul_const (f := fun r : ℝ => r ^ j)
      (contDiff_id.pow j).contDiffAt, iteratedDeriv_fun_pow_zero]
    norm_cast
  simp only [hterm]
  rw [Finset.sum_eq_single n (fun j _ hj => by rw [if_neg hj.symm, zero_smul])
    (fun h => absurd (Finset.self_mem_range_succ n) h), if_pos rfl]

/-- Smooth functions with prescribed Taylor coefficients in `r`. -/
theorem exists_contDiff_taylor_eq (c : ℕ → P → W) (hc : ∀ n, ContDiff ℝ ∞ (c n)) :
    ∃ Φ : P × ℝ → W, ContDiff ℝ ∞ Φ ∧ ∀ N, ∃ ρ : P × ℝ → W, ContDiff ℝ ∞ ρ ∧
      ∀ y, Φ y = (∑ n ∈ Finset.range N, y.2 ^ n • c n y.1) + y.2 ^ N • ρ y := by
  obtain ⟨Φ, hΦ, hd⟩ := Gauge.AxelrodSinger.Parametrix.exists_smooth_iteratedDeriv_eq
    (V := (univ : Set P)) isOpen_univ c fun n => (hc n).contDiffOn
  have hΦ' : ContDiff ℝ ∞ fun y : P × ℝ => Φ y.1 y.2 := by
    rw [← contDiffOn_univ, ← univ_prod_univ]; exact hΦ
  obtain ⟨Φ', hΦs, he, hder⟩ := exists_taylor hΦ'
  refine ⟨_, hΦ', fun N => ⟨Φ' N, hΦs N, fun y => ?_⟩⟩
  have hco : ∀ n, c n y.1 = Φ' n (y.1, 0) := fun n =>
    smul_right_injective W (Nat.cast_ne_zero.2 n.factorial_ne_zero : (n ! : ℝ) ≠ 0)
      ((hd y.1 (mem_univ _) n).symm.trans (hder n y.1))
  simp only [hco]
  exact he N y

/-- **Radial integrals have logarithmic expansions.** -/
theorem hasLogExpansion_radialIntegral (q : ℕ) {R : ℝ} {f : P × ℝ × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (hsup : VanishesOffSquare R f) :
    HasLogExpansion (q + 2) (radialIntegral q f) := by
  set R' := max R 2
  have hR : 2 ≤ R' := le_max_right _ _
  have hR0 : 0 < R' := two_pos.trans_le hR
  let T := {f : P × ℝ × ℝ → W // ContDiff ℝ ∞ f ∧ VanishesOffSquare R' f}
  have step : ∀ f : T, ∃ h : T, ∃ e : ℕ → P × ℝ → W, (∀ i, ContDiff ℝ ∞ (e i)) ∧
      ∀ z r, 0 < r → radialIntegral q f.1 (z, r) =
        (∑ i ∈ Finset.range (q + 2), log r ^ i • e i (z, r)) +
          r • radialIntegral q h.1 (z, r) := by
    rintro ⟨f, hf, hs⟩
    obtain ⟨h, E, hh, hhs, ⟨e, he, hE⟩, heq⟩ := exists_radialIntegral_eq_add q hR hf hs
    exact ⟨⟨h, hh, hhs⟩, e, he, fun z r hr => by rw [heq z r hr, hE z r hr]⟩
  choose next e he heq using step
  let fs : ℕ → T := fun n => next^[n] ⟨f, hf, hsup.mono (le_max_left _ _)⟩
  have hiter : ∀ N z r, 0 < r → radialIntegral q f (z, r) =
      (∑ i ∈ Finset.range (q + 2), log r ^ i •
          ∑ n ∈ Finset.range N, r ^ n • e (fs n) i (z, r)) +
        r ^ N • radialIntegral q (fs N).1 (z, r) := by
    intro N z r hr
    induction N with
    | zero => simp [fs]
    | succ N ih =>
      rw [ih, heq (fs N) z r hr,
        show next (fs N) = fs (N + 1) from (Function.iterate_succ_apply' next N _).symm]
      simp only [Finset.sum_range_succ _ N, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
        smul_comm (r ^ N) (log r ^ _), smul_smul, ← pow_succ]
      abel
  -- the coefficients of the formal series of the smooth parts
  have hρ : ∀ i, ∃ (c : ℕ → P → W) (ρ : ℕ → P × ℝ → W), (∀ n, ContDiff ℝ ∞ (c n)) ∧
      (∀ n, ContDiff ℝ ∞ (ρ n)) ∧ ∀ N y, ∑ n ∈ Finset.range N, y.2 ^ n • e (fs n) i y =
        (∑ n ∈ Finset.range N, y.2 ^ n • c n y.1) + y.2 ^ N • ρ N y := by
    intro i
    have div : ∀ G : {G : P × ℝ → W // ContDiff ℝ ∞ G}, ∃ H : {G : P × ℝ → W // ContDiff ℝ ∞ G},
        ∀ y, G.1 y = G.1 (y.1, 0) + y.2 • H.1 y := by
      rintro ⟨G, hG⟩
      obtain ⟨H, hH, he, -⟩ := exists_eq_smul_of_zero_at_zero
        (F := fun y : P × ℝ => G y - G (y.1, 0)) (hG.sub (hG.comp (by fun_prop))) (by simp)
      exact ⟨⟨H, hH⟩, fun y => (sub_eq_iff_eq_add'.1 (he y))⟩
    choose quot hquot using div
    let ρ : ℕ → {G : P × ℝ → W // ContDiff ℝ ∞ G} := fun n =>
      Nat.rec ⟨0, contDiff_const⟩ (fun n G => quot ⟨G.1 + e (fs n) i, G.2.add (he _ i)⟩) n
    refine ⟨fun n z => ((ρ n).1 + e (fs n) i) (z, 0), fun n => (ρ n).1,
      fun n => ((ρ n).2.add (he _ i)).comp (by fun_prop), fun n => (ρ n).2, fun N y => ?_⟩
    induction N with
    | zero => simp [ρ]
    | succ N ih =>
      have h := hquot ⟨(ρ N).1 + e (fs N) i, (ρ N).2.add (he _ i)⟩ y
      simp only [Pi.add_apply] at h ⊢
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc, ← smul_add, h, smul_add,
        smul_smul, ← pow_succ, ← add_assoc]
      rfl
  choose c ρ hc hρs hρe using hρ
  choose Φ hΦ hΦe using fun i => exists_contDiff_taylor_eq (c i) (hc i)
  let rem : P × ℝ → W := fun y => if 0 < y.2 then
    radialIntegral q f y - ∑ i ∈ Finset.range (q + 2), log y.2 ^ i • Φ i y else 0
  have hrem : ContDiff ℝ ∞ rem := contDiff_infty.2 fun k => by
    choose σ hσ hσe using fun i => hΦe i (k + 2)
    have key : rem = (∑ i ∈ Finset.range (q + 2), flatTerm (k + 2) i (ρ i (k + 2) - σ i)) +
        flatTerm (k + 2) 0 (radialIntegral q (fs (k + 2)).1) := by
      funext y
      by_cases hy : 0 < y.2
      · simp only [rem, hy, if_true, Pi.add_apply, Finset.sum_apply, flatTerm, Pi.sub_apply,
          hiter (k + 2) y.1 y.2 hy, pow_zero, mul_one]
        rw [show ((y.1, y.2) : P × ℝ) = y from rfl]
        simp only [hρe, hσe, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          mul_smul, smul_comm (y.2 ^ (k + 2)) (log y.2 ^ _)]
        abel
      · simp [rem, flatTerm, hy]
    rw [key]
    exact ((IsFlatTerm.sum (M := k + 2) _ fun i _ =>
      IsFlatTerm.smooth le_rfl ((hρs i _).sub (hσ i))).add
        (.radial le_rfl hR0 (fs (k + 2)).2.1 (fs (k + 2)).2.2)).contDiff le_rfl
  refine ⟨fun i => if i = 0 then Φ 0 + rem else Φ i, fun i => ?_, fun z r hr => ?_⟩
  · by_cases hi : i = 0 <;> simp only [hi, if_true, if_false]
    exacts [(hΦ 0).add hrem, hΦ i]
  · simp only
    rw [Finset.sum_range_succ' _ (q + 1)]
    simp only [Nat.add_one_ne_zero, if_false, if_true, pow_zero, one_smul, Pi.add_apply, rem, hr]
    rw [Finset.sum_range_succ' _ (q + 1)]
    simp only [pow_zero, one_smul]
    abel

/-- **Both logarithms**: the integral over `u` of `u ^ p (log r - u) ^ q` times `f` at the scales
`exp u`, `r exp (-u)` has an expansion. -/
theorem hasLogExpansion_integral_log_pow_mul (p q : ℕ) {R : ℝ} {f : P × ℝ × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (hsup : VanishesOffSquare R f) :
    HasLogExpansion (p + q + 2) fun y : P × ℝ =>
      ∫ u : ℝ, (u ^ p * (log y.2 - u) ^ q) • f (y.1, exp u, y.2 * exp (-u)) := by
  refine (HasLogExpansion.sum (d := p + q + 2) (Finset.range (q + 1)) fun j hj =>
    (((hasLogExpansion_radialIntegral (p + (q - j)) hf hsup).log_pow_smul j).mono
      (by simp at hj; omega)).smul_contDiff
      (c := fun _ => (q.choose j : ℝ) * (-1) ^ (q - j)) contDiff_const).congr fun z r hr => ?_
  have hR : 0 < max R 1 := one_pos.trans_le (le_max_right _ _)
  have hI := fun j => integrable_radialIntegrand j hR hf.continuous (hsup.mono (le_max_left R 1))
    (y := (z, r)) hr
  have hg : ∀ j, Integrable fun u : ℝ => (-u) ^ j • (u ^ p • f (z, exp u, r * exp (-u))) :=
    fun j => ((hI (p + j)).smul ((-1 : ℝ) ^ j)).congr (Eventually.of_forall fun u => by
      simp only [Pi.smul_apply, smul_smul, neg_pow u j, pow_add]; ring_nf)
  have e : ∀ u : ℝ, (u ^ p * (log r - u) ^ q) • f (z, exp u, r * exp (-u)) =
      (log r + -u) ^ q • (u ^ p • f (z, exp u, r * exp (-u))) := fun u => by
    rw [smul_smul, mul_comm, sub_eq_add_neg]
  simp only [e, Finset.sum_apply, radialIntegral]
  rw [integral_add_pow_smul (log r) q (w := fun u => -u) hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_smul, neg_pow u, pow_add]
  ring_nf

end QuantisationTheory.BVBFV

end
