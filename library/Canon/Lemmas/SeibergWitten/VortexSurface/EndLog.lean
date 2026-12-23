/-
Logarithms of sections of the spinor line bundle at the ends of a current.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.EndSection
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionLog
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionNormalForm

/-!
# Logarithms of sections at the ends

At the ends of a current its sections are given by polynomials in the tubes about closed orbits,
times exponentials of functions with bounded derivatives.

## Main results

* `SeibergWitten.VortexSurface.exists_log_endPolynomial`: the polynomials that are cut off.
* `SeibergWitten.VortexSurface.exists_log_end`: the sections.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

/-- The lower terms of a polynomial are small far from zero. -/
theorem norm_lowerTerms_le {m : ℕ} {R : ℝ} (hR : 0 < R) (c : Fin m → ℂ) {z : ℂ} (hz : R ≤ ‖z‖) :
    ‖∑ j, c j * z ^ (j : ℕ)‖ ≤ ‖c‖ * (∑ j : Fin m, R ^ (j : ℕ) / R ^ m) * ‖z‖ ^ m := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul, norm_pow, mul_assoc]
  refine mul_le_mul (norm_le_pi_norm c j) ?_ (by positivity) (norm_nonneg c)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le j.2.le
  have h (r : ℝ) : r ^ m = r ^ (j : ℕ) * r ^ l := by rw [← pow_add, ← hl]
  rw [h R, h ‖z‖, mul_left_comm]
  gcongr

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The logarithm of the quotient** of a polynomial end and its polynomial. -/
theorem exists_log_endPolynomial
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (T : LinearTube e) {m : ℕ}
    {c : Fin m → ℝ × ℝ → ℂ} (hc : ∀ j, ∃ δ > 0, EmbeddedContact.Ends.HasDecay δ (c j)) {S₁ : ℝ}
    (hp : ∀ j s t, S₁ < s → c j (s, t + T.period) = c j (s, t)) :
    ∃ (f : ℝ → Y → ℂ) (S₀ : ℝ), HasBoundedDerivs e f ∧
      ∀ s (p : ℝ × ℂ), S₀ ≤ s → ‖p.2‖ ≤ 3 / 4 * T.radius → endPolynomial T c s p =
        exp (f s (T p)) * (p.2 ^ m + ∑ j, c j (s, p.1) * p.2 ^ (j : ℕ)) ∧
        (T.radius / 8 ≤ ‖p.2‖ → ‖p.2‖ ^ m ≤ 2 * ‖endPolynomial T c s p‖) := by
  have hR := T.radius_pos
  choose δ hδ hcδ using hc
  -- functions on the product with the values of the coefficients and the coordinate
  have hc' (j : Fin m) :
      EmbeddedContact.Ends.HasDecay (δ j) fun x => if S₁ < x.1 then c j x else 0 := by
    refine (hcδ j).congr ?_
    filter_upwards [tendsto_comap.eventually_gt_atTop S₁] with x hx using if_pos hx
  choose γ S hγ hγc using fun j => exists_hasBoundedDerivs_of_hasDecay he T (r := 3 / 4 * T.radius)
    (by positivity) (by linarith) (hδ j).le (hc' j) fun s t => by
      by_cases h : S₁ < s
      · simp only [if_pos h, hp j s t h]
      · simp only [if_neg h]
  set ψ : ContDiffBump (0 : ℂ) := ⟨3 / 4 * T.radius, 7 / 8 * T.radius, by positivity, by linarith⟩
  have hζ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (T.extend fun p => ψ p.2 • p.2) :=
    T.contMDiff_extend he (d := 7 / 8 * T.radius) ((ψ.contDiff.comp contDiff_snd).smul contDiff_snd)
      (fun t z => rfl) (by linarith) fun p hp => by
        rw [ψ.zero_of_le_dist (by simpa using hp), zero_smul]
  -- the coefficients are small
  set M : ℝ := ∑ j : Fin m, (T.radius / 8) ^ (j : ℕ) / (T.radius / 8) ^ m
  have hM : 0 ≤ M := by positivity
  set δ₀ : ℝ := 1 / (2 * (M + 1))
  have hδ₀ : 0 < δ₀ := by positivity
  set w : ℂ × (Fin m → ℂ) → ℂ := fun q => (∑ j, q.2 j * q.1 ^ (j : ℕ)) / q.1 ^ m
  have hw (q : ℂ × (Fin m → ℂ)) (h : T.radius / 8 ≤ ‖q.1‖) (h' : ‖q.2‖ < δ₀) : ‖w q‖ ≤ 1 / 2 := by
    have h1 : 0 < ‖q.1‖ := lt_of_lt_of_le (by positivity) h
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    refine (norm_lowerTerms_le (by positivity) q.2 h).trans (mul_le_mul_of_nonneg_right ?_
      (by positivity))
    calc ‖q.2‖ * M ≤ δ₀ * (M + 1) := mul_le_mul h'.le (by linarith) hM hδ₀.le
      _ = 1 / 2 := by simp only [δ₀]; field_simp
  set b : ContDiffBump (0 : Fin m → ℂ) := ⟨δ₀ / 3, δ₀ / 2, by positivity, by linarith⟩
  set Φ : ℂ × (Fin m → ℂ) → ℂ := fun q =>
    b q.2 • (log (1 + T.cutoff (2 * q.1) • w q) - log (1 + w q))
  have hΦ1 (q : ℂ × (Fin m → ℂ)) (h : ‖q.1‖ ≤ T.radius / 6) : Φ q = 0 := by
    simp only [Φ]
    rw [T.cutoff_eq_one (by rw [norm_mul, Complex.norm_two]; linarith), one_smul, sub_self,
      smul_zero]
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun q => by
    by_cases h : ‖q.2‖ < δ₀
    · by_cases h' : ‖q.1‖ < T.radius / 6
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_fst.norm.eventually_lt_const h'] with q hq using hΦ1 q hq.le
      · have h1 : q.1 ≠ 0 := norm_pos_iff.1 (by linarith)
        have h2 := hw q (by linarith) h
        have h3 : ContDiffAt ℝ ∞ w q := by
          simp only [w, div_eq_mul_inv]
          exact (ContDiffAt.sum fun j _ => (contDiffAt_pi.1 contDiffAt_snd j).mul
            (contDiffAt_fst.pow _)).mul ((contDiffAt_fst.pow m).inv (pow_ne_zero m h1))
        have h4 {f : ℂ × (Fin m → ℂ) → ℂ} (hf : ContDiffAt ℝ ∞ f q) (hf' : ‖f q‖ < 1) :
            ContDiffAt ℝ ∞ (fun q => log (1 + f q)) q :=
          ContDiffAt.comp q (g := log) (f := fun q => 1 + f q)
            ((contDiffAt_log (mem_slitPlane_of_norm_lt_one hf')).restrict_scalars ℝ)
              (contDiffAt_const.add hf)
        refine (b.contDiff.comp contDiff_snd).contDiffAt.smul ((h4 ?_ ?_).sub (h4 h3 (by linarith)))
        · exact (T.contDiff_cutoff.comp (contDiff_const.mul contDiff_fst)).contDiffAt.smul h3
        · have h5 := T.cutoff_mem_Icc (2 * q.1)
          rw [norm_smul, Real.norm_of_nonneg h5.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) h5.2).trans_lt (by linarith)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.norm.eventually_const_lt
        (show δ₀ / 2 < ‖q.2‖ by linarith)] with q hq
      simp only [Φ]
      rw [b.zero_of_le_dist (by simpa using hq.le), zero_smul]
  have hcS : ∀ᶠ s in atTop, ∀ t, ‖fun j => c j (s, t)‖ < δ₀ / 3 := by
    have h1 := eventually_all.2 fun j => ((hcδ j).tendsto (hδ j)).norm.eventually_lt_const
      (by simpa using hδ₀ : ‖(0 : ℂ)‖ < δ₀ / 3)
    filter_upwards [eventually_comap.1 h1] with s hs t
    exact (pi_norm_lt_iff (by positivity)).2 (hs (s, t) rfl)
  obtain ⟨S', hS'⟩ := eventually_atTop.1 hcS
  refine ⟨fun s y => Φ (T.extend (fun p => ψ p.2 • p.2) y, fun j => γ j s y),
    max (S₁ + 1) (max S' (∑ j, |S j|)),
    ((hasBoundedDerivs_const he hζ).prodMk he (.pi he hγ)).comp he hΦ, fun s p hs hp => ?_⟩
  obtain ⟨hs1, hs⟩ := max_le_iff.1 hs
  have h1 : (fun j => γ j s (T p)) = fun j => c j (s, p.1) := funext fun j => (hγc j s p
    ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |S j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans hs))) hp).trans
        (if_pos (by linarith : S₁ < s))
  have h2 := hS' s ((le_max_left _ _).trans hs) p.1
  have h3 : T.extend (fun p => ψ p.2 • p.2) (T p) = p.2 := by
    rw [T.extend_apply (fun t z => rfl) (by linarith), ψ.one_of_mem_closedBall (by simpa using hp),
      one_smul]
  simp only [h1, h3]
  set c₀ : Fin m → ℂ := fun j => c j (s, p.1)
  change p.2 ^ m + T.cutoff (2 * p.2) • ∑ j, c₀ j * p.2 ^ (j : ℕ) = exp (Φ (p.2, c₀)) *
    (p.2 ^ m + ∑ j, c₀ j * p.2 ^ (j : ℕ)) ∧ (T.radius / 8 ≤ ‖p.2‖ →
      ‖p.2‖ ^ m ≤ 2 * ‖p.2 ^ m + T.cutoff (2 * p.2) • ∑ j, c₀ j * p.2 ^ (j : ℕ)‖)
  rcases lt_or_ge ‖p.2‖ (T.radius / 8) with h4 | h4
  · refine ⟨?_, fun h5 => absurd h4 (not_lt.2 h5)⟩
    rw [hΦ1 (p.2, c₀) (show ‖p.2‖ ≤ _ by linarith), exp_zero, one_mul, T.cutoff_eq_one, one_smul]
    rw [norm_mul, Complex.norm_two]
    linarith
  have h5 := hw (p.2, c₀) h4 (h2.trans (by linarith))
  have h6 : p.2 ^ m ≠ 0 := pow_ne_zero m (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h4))
  have h7 : ∑ j, c₀ j * p.2 ^ (j : ℕ) = p.2 ^ m * w (p.2, c₀) := (mul_div_cancel₀ _ h6).symm
  set χ := T.cutoff (2 * p.2)
  have h8 : ‖χ • w (p.2, c₀)‖ ≤ 1 / 2 := by
    have h8 := T.cutoff_mem_Icc (2 * p.2)
    rw [norm_smul, Real.norm_of_nonneg h8.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h8.2).trans h5
  have h9 (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) : 1 + x ≠ 0 :=
    slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (by linarith))
  have h10 : p.2 ^ m + χ • ∑ j, c₀ j * p.2 ^ (j : ℕ) = p.2 ^ m * (1 + χ • w (p.2, c₀)) := by
    rw [h7, mul_add, mul_one, mul_smul_comm]
  rw [h10]
  refine ⟨?_, fun _ => ?_⟩
  · simp only [Φ]
    rw [b.one_of_mem_closedBall (by simpa using h2.le), one_smul, exp_sub, exp_log (h9 _ h8),
      exp_log (h9 _ h5), h7]
    have h11 := h9 _ h5
    field_simp
  · rw [norm_mul, norm_pow]
    have h11 := norm_sub_norm_le (1 : ℂ) (-(χ • w (p.2, c₀)))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h11
    nlinarith [pow_nonneg (norm_nonneg p.2) m]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- The polynomials at an end are periodic. -/
private theorem apply_add_period_of_end {T : LinearTube e} {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ} {d : ℤ}
    {σ : ℝ → Y → ℍ[ℝ]} {s : ℝ} (h : ∀ p, ‖p.2‖ < T.radius / 2 → σ s (T p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / T.period) * endPolynomial T c s p))
    (j : Fin m) (t : ℝ) : c j (s, t + T.period) = c j (s, t) := by
  have hR := T.radius_pos
  have h1 (z : ℂ) (hz : ‖z‖ ≤ T.radius / 6) :
      ∑ j, (c j (s, t + T.period) - c j (s, t)) * z ^ (j : ℕ) = 0 := by
    have h1 := h (t + T.period, z) (show ‖z‖ < _ by linarith)
    have h2 : T (t + T.period, z) = T (t, z) := by
      simpa using T.apply_add_int_mul (p := (t, z)) 1 (by linarith : ‖z‖ < T.radius)
    have h3 : T.cutoff (2 * z) = 1 := T.cutoff_eq_one (by
      rw [norm_mul, Complex.norm_two]
      linarith)
    rw [h2, h (t, z) (show ‖z‖ < _ by linarith), phase_add _ _ T.period_pos.ne'] at h1
    replace h1 := congrArg firstValue h1
    rw [firstValue_orbitSpinor, firstValue_orbitSpinor] at h1
    have h4 := mul_left_cancel₀ (exp_ne_zero _) h1
    simp only [endPolynomial, h3, one_smul] at h4
    simp only [sub_mul, Finset.sum_sub_distrib]
    linear_combination -h4
  have h2 := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (f := fun i : Fin m => ((i / m * (T.radius / 6) : ℝ) : ℂ))
    (v := fun j => c j (s, t + T.period) - c j (s, t)) (fun i i' h => ?_) fun i => h1 _ ?_
  · exact sub_eq_zero.1 (congrFun h2 j)
  · have h3 := mul_right_cancel₀ (by positivity) (ofReal_injective h)
    exact Fin.ext (Nat.cast_injective ((div_left_inj' (Nat.cast_ne_zero.2 i.pos.ne')).1 h3))
  · rw [norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity)
      (div_le_one_of_le₀ (Nat.cast_le.2 i.2.le) (Nat.cast_nonneg m))

/-- **Logarithms at an end** of a section. -/
theorem exists_log_end (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (T : LinearTube e) {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ}
    (hc : ∀ j, ∃ δ > 0, EmbeddedContact.Ends.HasDecay δ (c j)) {d : ℤ} {x : Y → ℍ[ℝ]}
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ) (hx : HasEnd e x σ)
    (hσT : ∀ s p, ‖p.2‖ < T.radius → imQ ![1, 0, 0] * σ s (T p) = σ s (T p) * imQ ![-1, 0, 0])
    (hx0 : ∀ p, T.radius / 2 ≤ ‖p.2‖ → ‖p.2‖ < T.radius → x (T p) ≠ 0) {S : ℝ}
    (h : ∀ s p, S < s → ‖p.2‖ < T.radius / 2 → σ s (T p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / T.period) * endPolynomial T c s p)) :
    ∃ (n : ℤ) (f : ℝ → Y → ℂ) (S₀ ε : ℝ), 0 < ε ∧ HasBoundedDerivs e f ∧
      ∀ s (p : ℝ × ℂ), S₀ ≤ s → ‖p.2‖ ≤ 3 / 4 * T.radius → σ s (T p) = orbitSpinor
        (exp (f s (T p)) * (exp (2 * Real.pi * I * n * p.1 / T.period) *
          (p.2 ^ m + ∑ j, c j (s, p.1) * p.2 ^ (j : ℕ)))) ∧
        (T.radius / 8 ≤ ‖p.2‖ → ε ≤ ‖σ s (T p)‖) := by
  have hR := T.radius_pos
  have hx1 := hx.contMDiff (he := he) hσ.contMDiff
  -- the limit
  have h1 (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : orbitSpinor (firstValue (x (T p))) = x (T p) :=
    orbitSpinor_firstValue (tendsto_nhds_unique ((hx.tendsto (T p)).const_mul _)
      (((hx.tendsto (T p)).mul_const _).congr fun s => (hσT s p hp).symm))
  have h2 (s : ℝ) (p : ℝ × ℂ) (hs : S < s) (hp : T.radius / 3 ≤ ‖p.2‖)
      (hp' : ‖p.2‖ < T.radius / 2) :
      σ s (T p) = orbitSpinor (exp (2 * Real.pi * I * d * p.1 / T.period) * p.2 ^ m) := by
    rw [h s p hs hp', endPolynomial_eq_pow _ _ _ hp]
  have h3 (p : ℝ × ℂ) (hp : T.radius / 3 ≤ ‖p.2‖) (hp' : ‖p.2‖ < T.radius / 2) :
      x (T p) = orbitSpinor (exp (2 * Real.pi * I * d * p.1 / T.period) * p.2 ^ m) := by
    refine tendsto_nhds_unique (hx.tendsto (T p)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop S] with s hs using (h2 s p hs hp hp').symm
  -- the function at the end, up to the polynomial
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℂ → ℂ, g = fun p => if ‖p.2‖ < T.radius / 2 then
    exp (2 * Real.pi * I * d * p.1 / T.period) else firstValue (T.pull x p) / p.2 ^ m := ⟨_, rfl⟩
  have hg1 (p : ℝ × ℂ) (hp : T.radius / 3 ≤ ‖p.2‖) (hp' : ‖p.2‖ < T.radius) :
      firstValue (x (T p)) = g p * p.2 ^ m := by
    by_cases h : ‖p.2‖ < T.radius / 2
    · rw [h3 p hp h, firstValue_orbitSpinor, hg]
      simp only [if_pos h]
    · rw [hg]
      simp only [if_neg h, T.pull_apply hp']
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.1 (by linarith)))]
  have hgs (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : ContDiffAt ℝ ∞ g p := by
    by_cases h : ‖p.2‖ < T.radius / 2
    · refine ((contDiff_phase d T.period).comp contDiff_fst).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.norm.eventually_lt_const h] with q hq
      rw [hg]
      exact if_pos hq
    · have h4 : p.2 ≠ 0 := norm_pos_iff.1 (by linarith)
      have h5 : ContDiffAt ℝ ∞ (fun q => x (T q)) p := contMDiffAt_iff_contDiffAt.1
        (hx1.contMDiffAt.comp p (LinearTube.contMDiffAt hp))
      refine ((firstValue.contDiff.contDiffAt.comp p h5).mul
        ((contDiff_snd.pow m).contDiffAt.inv (pow_ne_zero _ h4))).congr_of_eventuallyEq ?_
      filter_upwards [LinearTube.eventually_lt hp, continuousAt_snd.eventually_ne h4,
        continuousAt_snd.norm.eventually_const_lt (show T.radius / 3 < ‖p.2‖ by linarith)]
        with q h6 h7 h8
      rw [Function.comp_apply, hg1 q h8.le h6]
      exact (mul_inv_cancel_right₀ (pow_ne_zero _ h7) _).symm
  have hg0 (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : g p ≠ 0 := by
    by_cases h : ‖p.2‖ < T.radius / 2
    · rw [hg]
      simp only [if_pos h]
      exact exp_ne_zero _
    · intro h5
      refine hx0 p (le_of_not_gt h) hp ?_
      rw [← h1 p hp, hg1 p (by linarith) hp, h5, zero_mul, ← norm_eq_zero, norm_orbitSpinor,
        norm_zero]
  obtain ⟨n, f, hf, hfg⟩ := exists_log_path he T (a := 2) (a' := 1) (R := T.radius)
    (R' := 7 / 8 * T.radius) (by norm_num) ⟨by positivity, by linarith⟩ le_rfl
    (g := fun x => g x.2) (fun x hx => ((hgs x.2 hx.2).comp x contDiffAt_snd).contDiffWithinAt)
    (fun x _ hx => hg0 x.2 hx) fun s t z => by
      simp only [hg, T.pull_add_period, phase_add _ _ T.period_pos.ne']
  obtain ⟨f', S₂, hf', hfS₂⟩ := exists_log_endPolynomial he T hc fun j s t hs =>
    apply_add_period_of_end (fun p => h s p hs) j t
  have hf0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (f 0) :=
    hf.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- the quotient of the section and its limit far from the core
  set β₁ : ContDiffBump (0 : ℂ) := ⟨T.radius / 3, T.radius / 2, by positivity, by linarith⟩
  set β₂ : ContDiffBump (0 : ℂ) := ⟨3 / 4 * T.radius, 7 / 8 * T.radius, by positivity, by linarith⟩
  set Λ : ℝ × ℂ → ℂ := fun p => ((1 - β₁ p.2) * β₂ p.2) •
    (exp (2 * Real.pi * I * n * p.1 / T.period) * p.2 ^ m)⁻¹ with hΛ
  have hΛ1 : ContDiff ℝ ∞ Λ := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : ‖p.2‖ < T.radius / 3
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.norm.eventually_lt_const hp] with q hq
      rw [hΛ]
      simp only [β₁.one_of_mem_closedBall (by simpa using hq.le), sub_self, zero_mul, zero_smul]
    · have h5 : p.2 ≠ 0 := norm_pos_iff.1 (by linarith)
      exact ((contDiff_const.sub (β₁.contDiff.comp contDiff_snd)).mul
        (β₂.contDiff.comp contDiff_snd)).contDiffAt.smul
          ((((contDiff_phase n T.period).comp contDiff_fst).mul (contDiff_snd.pow m)).contDiffAt.inv
            (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ h5)))
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => exp (-f 0 y) * T.extend Λ y :=
    (contDiff_fst.neg.cexp.mul contDiff_snd).comp_contMDiff (hf0.prodMk_space (T.contMDiff_extend he
      (d := 7 / 8 * T.radius) hΛ1 (fun t z => by simp only [hΛ, phase_add _ _ T.period_pos.ne'])
        (by linarith) fun p hp => by
          simp only [hΛ, β₂.zero_of_le_dist (by simpa using hp), mul_zero, zero_smul]))
  obtain ⟨r, hr⟩ : ∃ r : ℝ → Y → ℂ, r = fun s y =>
    firstValue (σ s y - x y) * (exp (-f 0 y) * T.extend Λ y) := ⟨_, rfl⟩
  have hr1 : HasBoundedDerivs e r := by
    rw [hr]
    exact (hσ.prodMk he ((hasBoundedDerivs_const he hx1).prodMk he
      (hasBoundedDerivs_const he hk))).comp he (Φ := fun q => firstValue (q.1 - q.2.1) * q.2.2)
        ((firstValue.contDiff.comp (contDiff_fst.sub contDiff_snd.fst)).mul contDiff_snd.snd)
  have hr2 : ∀ᶠ s in atTop, ∀ y, ‖r s y‖ ≤ 1 / 4 := by
    obtain ⟨δ, hδ, hxδ⟩ := hx
    obtain ⟨C, hC⟩ := hxδ []
    obtain ⟨K, hK⟩ := (hasBoundedDerivs_const he hk).exists_norm_le []
    have h5 : Tendsto (fun t => ‖firstValue‖ * (C * Real.exp (-(δ * t))) * K) atTop
        (𝓝 (‖firstValue‖ * (C * 0) * K)) :=
      (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul C).const_mul _).mul_const K
    filter_upwards [h5.eventually_le_const (by norm_num : _ < (1 / 4 : ℝ)),
      eventually_ge_atTop 0] with s hs hs0 y
    rw [hr, norm_mul]
    refine (mul_le_mul ((firstValue.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC s hs0 y)
      (norm_nonneg _))) (hK 0 y) (norm_nonneg _) ?_).trans hs
    exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC s hs0 y))
  set β : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hβ (z : ℂ) : 1 / 2 ≤ (1 + β z • z).re := by
    have h5 : ‖β z • z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg β.nonneg]
      rcases le_or_gt (1 / 2) ‖z‖ with hz | hz
      · rw [β.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul]
        norm_num
      · exact (mul_le_of_le_one_left (norm_nonneg z) β.le_one).trans hz.le
    have h6 := (abs_le.1 ((abs_re_le_norm (β z • z)).trans h5)).1
    rw [add_re, one_re]
    linarith
  have hq := hasBoundedDerivs_log he (hr1.comp he (Φ := fun z => 1 + β z • z)
    (contDiff_const.add (β.contDiff.smul contDiff_id))) (d := 1 / 2) (by norm_num)
      fun t y => hβ (r t y)
  -- the section in the tube
  have h5 (s : ℝ) (p : ℝ × ℂ) (hs : S < s) (hp : ‖p.2‖ ≤ 3 / 4 * T.radius) :
      σ s (T p) = orbitSpinor ((1 + r s (T p)) * (g p * endPolynomial T c s p)) := by
    have hp' : ‖p.2‖ < T.radius := by linarith
    have h5 : T.extend Λ (T p) = Λ p :=
      T.extend_apply (fun t z => by simp only [hΛ, phase_add _ _ T.period_pos.ne']) hp'
    by_cases h6 : ‖p.2‖ < T.radius / 2
    · have h7 : r s (T p) = 0 := by
        rw [hr]
        beta_reduce
        rcases le_or_gt ‖p.2‖ (T.radius / 3) with h7 | h7
        · rw [h5, hΛ]
          simp only [β₁.one_of_mem_closedBall (by simpa using h7), sub_self, zero_mul, zero_smul,
            mul_zero]
        · rw [h2 s p hs h7.le h6, h3 p h7.le h6, sub_self, map_zero, zero_mul]
      rw [h s p hs h6, h7, add_zero, one_mul, hg]
      simp only [if_pos h6]
    · have h7 : firstValue (x (T p)) ≠ 0 := fun h7 => hx0 p (le_of_not_gt h6) hp' (by
        rw [← h1 p hp', h7, ← norm_eq_zero, norm_orbitSpinor, norm_zero])
      have h8 : exp (-f 0 (T p)) * T.extend Λ (T p) = (firstValue (x (T p)))⁻¹ := by
        rw [h5, hg1 p (by linarith) hp', hfg 0 p (by simp) (by linarith), hΛ, exp_neg]
        simp only [β₁.zero_of_le_dist (by simpa using le_of_not_gt h6),
          β₂.one_of_mem_closedBall (by simpa using hp), sub_zero, one_mul, one_smul]
        rw [mul_assoc (exp (f 0 (T p)))]
        exact (mul_inv _ _).symm
      rw [endPolynomial_eq_pow _ _ _ (by linarith), ← hg1 p (by linarith) hp', hr]
      simp only [h8, map_sub]
      rw [one_add_mul, mul_assoc, inv_mul_cancel₀ h7, mul_one, add_sub_cancel,
        orbitSpinor_firstValue (hσT s p hp')]
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.1 hr2
  obtain ⟨C, hC⟩ := hf.exists_norm_le []
  refine ⟨n, fun s y => f 0 y + f' s y + log (1 + β (r s y) • r s y), max (S + 1) (max S₂ S₃),
    1 / 2 * (Real.exp (-C) * ((T.radius / 8) ^ m / 2)), by positivity,
    (((hasBoundedDerivs_const he hf0).prodMk he hf').prodMk he hq).comp he
      (Φ := fun q => q.1.1 + q.1.2 + q.2) (by fun_prop), fun s p hs hp => ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := (max_le_iff.1 hs).imp_right max_le_iff.1
  have h6 := hfS₂ s p hs2 hp
  have h7 := hfg 0 p (by simp) (by linarith)
  have h8 := h5 s p (by linarith) hp
  have h9 := hβ (r s (T p))
  have h10 := β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hS₃ s hs3 (T p)))
  rw [h10, one_smul] at h9
  refine ⟨?_, fun h11 => ?_⟩
  · have h11 : 1 + r s (T p) ≠ 0 := fun h11 => by
      rw [h11, zero_re] at h9
      norm_num at h9
    beta_reduce
    rw [h8, h7, h6.1, h10, one_smul, exp_add, exp_add, exp_log h11]
    congr 1
    ring
  · rw [h8, norm_orbitSpinor, norm_mul, norm_mul, h7, norm_mul, norm_phase, mul_one, norm_exp]
    have h12 : |(f 0 (T p)).re| ≤ C := (abs_re_le_norm _).trans (hC 0 (T p))
    refine mul_le_mul (h9.trans (re_le_norm _)) (mul_le_mul (Real.exp_le_exp.2 (abs_le.1 h12).1) ?_
      (by positivity) (Real.exp_pos _).le) (by positivity) (norm_nonneg _)
    linarith [h6.2 h11, pow_le_pow_left₀ (by positivity) h11 m]

end SeibergWitten.VortexSurface
