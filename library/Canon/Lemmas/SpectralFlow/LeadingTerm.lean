/-
The leading term of the solutions of a flow equation on a half-line.
-/
import Canon.Lemmas.Analysis.DecayInequality
import Canon.Lemmas.SpectralFlow.GapDecay
import Canon.Lemmas.SpectralFlow.RegularScale.Solve
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The leading term of a solution on a half-line

Let `T` be a symmetric operator, and let `w` solve `w' = T w + η` on a half-line, where `η` is an
exponentially small multiple of `w`.  The quotient `⟪T w, w⟫ / ‖w‖²` increases up to a small error.
So `w` vanishes nowhere or from some time on, and the quotient has a limit `μ` if `w` is bounded.
After division by `exp (μ s)` the solution is bounded, its part in the kernel of `T - μ` converges,
and the rest decays by the gap of a regular operator around its eigenvalue.

## Main results

* `SpectralFlow.monotoneOn_quotient`: the quotient increases.
* `SpectralFlow.ne_zero_of_le`: unique continuation.
* `SpectralFlow.exists_tendsto_quotient`: the exponent.
* `SpectralFlow.RegularOperator.exists_leading_term`: the leading term.
-/

open Filter Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {w η : ℝ → S} {D : Set ℝ} {C δ : ℝ}

/-- **The quotient `⟪T w, w⟫ / ‖w‖²`** increases along a solution up to a small error. -/
theorem exists_hasDerivWithinAt_quotient (hT : T.IsSymmetric) {y : S} {s ε : ℝ}
    (hw : HasDerivWithinAt w (T (w s) + y) D s)
    (hc : ContinuousWithinAt (fun s => T (w s)) D s) (h0 : w s ≠ 0) (hy : ‖y‖ ≤ ε * ‖w s‖) :
    ∃ l, -ε ^ 2 ≤ l ∧ HasDerivWithinAt (fun s => ⟪T (w s), w s⟫ / ‖w s‖ ^ 2) l D s := by
  have hn : 0 < ‖w s‖ ^ 2 := by positivity
  refine ⟨_, ?_, (hasDerivWithinAt_inner_apply hT hw hc).fun_div hw.norm_sq hn.ne'⟩
  set Λ := ⟪T (w s), w s⟫ / ‖w s‖ ^ 2 with hΛ
  have h1 : ⟪T (w s), w s⟫ = Λ * ‖w s‖ ^ 2 := (div_mul_cancel₀ _ hn.ne').symm
  have h2 : ⟪T (w s) - Λ • w s, w s⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h1, sub_self]
  have h3 : ⟪T (w s) - Λ • w s, T (w s) + y⟫ =
      ‖T (w s) - Λ • w s‖ ^ 2 + ⟪T (w s) - Λ • w s, y⟫ := by
    nth_rewrite 2 [← sub_add_cancel (T (w s)) (Λ • w s)]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, h2, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have h4 : 2 * ⟪T (w s), T (w s) + y⟫ * ‖w s‖ ^ 2 - ⟪T (w s), w s⟫ * (2 * ⟪w s, T (w s) + y⟫) =
      2 * (‖T (w s) - Λ • w s‖ ^ 2 + ⟪T (w s) - Λ • w s, y⟫) * ‖w s‖ ^ 2 := by
    rw [← h3, h1, inner_sub_left, real_inner_smul_left]
    ring
  rw [le_div_iff₀ (by positivity), h4, sq (‖w s‖ ^ 2), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hn.le
  have h5 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  rw [mul_pow] at h5
  linarith [neg_le_of_abs_le (abs_real_inner_le_norm (T (w s) - Λ • w s) y), sq_nonneg ‖y‖,
    sq_nonneg (‖T (w s) - Λ • w s‖ - ‖y‖ / 2)]

/-- The quotient increases after the subtraction of a small function. -/
theorem monotoneOn_quotient (hT : T.IsSymmetric) (hδ : 0 < δ) (hD : Convex ℝ D)
    (hw : ∀ s ∈ D, HasDerivWithinAt w (T (w s) + η s) D s) (hc : ContinuousOn (fun s => T (w s)) D)
    (h0 : ∀ s ∈ D, w s ≠ 0) (hη : ∀ s ∈ D, ‖η s‖ ≤ C * Real.exp (-δ * s) * ‖w s‖) :
    MonotoneOn (fun s => ⟪T (w s), w s⟫ / ‖w s‖ ^ 2 -
      C ^ 2 / (2 * δ) * Real.exp (-δ * s) ^ 2) D := by
  have h1 (s) (hs : s ∈ D) :=
    exists_hasDerivWithinAt_quotient hT (hw s hs) (hc s hs) (h0 s hs) (hη s hs)
  choose! l hl using h1
  have h2 (s) (hs : s ∈ D) := (hl s hs).2.fun_sub
    ((((hasDerivAt_const_mul (-δ)).exp.fun_pow 2).const_mul (C ^ 2 / (2 * δ))).hasDerivWithinAt
      (s := D) (x := s))
  refine monotoneOn_of_hasDerivWithinAt_nonneg hD (fun s hs => (h2 s hs).continuousWithinAt)
    (fun s hs => (h2 s (interior_subset hs)).mono interior_subset) fun s hs => ?_
  have h3 := (hl s (interior_subset hs)).1
  have h4 : C ^ 2 / (2 * δ) * (((2 : ℕ) : ℝ) * Real.exp (-δ * s) ^ (2 - 1) *
      (Real.exp (-δ * s) * -δ)) = -(C * Real.exp (-δ * s)) ^ 2 := by
    field_simp
    norm_num
  rw [h4]
  linarith

/-- The derivative of `‖w‖²` along a solution is twice the quotient times `‖w‖²`, up to a small
error. -/
theorem abs_two_mul_inner_sub_le {v y : S} {ε : ℝ} (hv : v ≠ 0) (hy : ‖y‖ ≤ ε * ‖v‖) :
    |2 * ⟪v, T v + y⟫ - 2 * (⟪T v, v⟫ / ‖v‖ ^ 2) * ‖v‖ ^ 2| ≤ 2 * ε * ‖v‖ ^ 2 := by
  have h1 : 2 * ⟪v, T v + y⟫ - 2 * (⟪T v, v⟫ / ‖v‖ ^ 2) * ‖v‖ ^ 2 = 2 * ⟪v, y⟫ := by
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity), inner_add_right, real_inner_comm v (T v)]
    ring
  rw [h1, abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm v y).trans ?_) two_pos.le
  linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg v)]

section Solution

variable {s₁ : ℝ} (hw : ∀ s ∈ Ici s₁, HasDerivWithinAt w (T (w s) + η s) (Ici s₁) s)
  (hc : ContinuousOn (fun s => T (w s)) (Ici s₁))
  (hη : ∀ s ∈ Ici s₁, ‖η s‖ ≤ C * Real.exp (-δ * s) * ‖w s‖)
include hw hc hη

/-- **Unique continuation.**  A solution that does not vanish at one time vanishes at no later
time. -/
theorem ne_zero_of_le (hT : T.IsSymmetric) (hδ : 0 < δ) (h0 : w s₁ ≠ 0) {s : ℝ} (hs : s₁ ≤ s) :
    w s ≠ 0 := by
  intro hws
  have hcw : ContinuousOn w (Ici s₁) := fun t ht => (hw t ht).continuousWithinAt
  set Z := Ici s₁ ∩ w ⁻¹' {0}
  have hZ : sInf Z ∈ Z := (hcw.preimage_isClosed_of_isClosed isClosed_Ici
    isClosed_singleton).csInf_mem ⟨s, hs, hws⟩ ⟨s₁, fun t ht => ht.1⟩
  set s₂ := sInf Z
  have hne {t} (ht : t ∈ Ico s₁ s₂) : w t ≠ 0 := fun h =>
    notMem_of_lt_csInf ht.2 ⟨s₁, fun t ht => ht.1⟩ ⟨ht.1, h⟩
  have hlt : s₁ < s₂ := lt_of_le_of_ne hZ.1 fun h => h0 (h ▸ hZ.2)
  have hsub : Ico s₁ s₂ ⊆ Ici s₁ := fun t ht => ht.1
  have hmono := monotoneOn_quotient hT hδ (convex_Ico s₁ s₂)
    (fun t ht => (hw t (hsub ht)).mono hsub) (hc.mono hsub) (fun t ht => hne ht)
    fun t ht => hη t (hsub ht)
  set l := ⟪T (w s₁), w s₁⟫ / ‖w s₁‖ ^ 2 - C ^ 2 / (2 * δ) * Real.exp (-δ * s₁) ^ 2 with hl
  set c := 2 * (|C| * Real.exp (-δ * s₁)) - 2 * l with hc'
  have h1 := monotoneOn_exp_mul (convex_Icc s₁ s₂) (f := fun t => ‖w t‖ ^ 2) (p := fun t => c * t)
    (fun t ht => ((hw t ht.1).mono Icc_subset_Ici_self).norm_sq)
    (fun t _ => (hasDerivAt_const_mul c).hasDerivWithinAt) (fun t ht => ?_)
    (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le
  · have h2 : w s₂ = 0 := hZ.2
    simp only [h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      at h1
    have : 0 < Real.exp (c * s₁) * ‖w s₁‖ ^ 2 := by positivity
    linarith
  · rcases eq_or_ne (w t) 0 with h | h
    · simp [h]
    have ht' : t ∈ Ico s₁ s₂ := ⟨ht.1, lt_of_le_of_ne ht.2 fun h' => h (h' ▸ hZ.2)⟩
    have h3 : l ≤ ⟪T (w t), w t⟫ / ‖w t‖ ^ 2 :=
      (hmono (left_mem_Ico.2 hlt) ht' ht'.1).trans (sub_le_self _ (by positivity))
    have h4 : C * Real.exp (-δ * t) ≤ |C| * Real.exp (-δ * s₁) := by
      gcongr ?_ * Real.exp ?_
      · exact le_abs_self C
      · exact mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.2 hδ.le)
    have h5 := neg_le_of_abs_le (abs_two_mul_inner_sub_le (T := T) h (hη t ht.1))
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖w t‖),
      mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖w t‖)]

omit hw hc hη in
/-- Exponential errors are small at late times. -/
theorem tendsto_mul_exp (hδ : 0 < δ) (C : ℝ) :
    Tendsto (fun s => C * Real.exp (-δ * s)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C

/-- **The exponent.**  The quotient along a bounded solution has a limit, which is not positive. -/
theorem exists_tendsto_quotient (hT : T.IsSymmetric) (hδ : 0 < δ) (h0 : ∀ s ∈ Ici s₁, w s ≠ 0)
    {B : ℝ} (hb : ∀ s ∈ Ici s₁, ‖w s‖ ≤ B) :
    ∃ μ ≤ 0, Tendsto (fun s => ⟪T (w s), w s⟫ / ‖w s‖ ^ 2) atTop (𝓝 μ) := by
  have hmono := monotoneOn_quotient hT hδ (convex_Ici s₁) hw hc h0 hη
  set L := fun s => ⟪T (w s), w s⟫ / ‖w s‖ ^ 2 - C ^ 2 / (2 * δ) * Real.exp (-δ * s) ^ 2 with hL
  have hL0 {t} (ht : s₁ ≤ t) : L t ≤ 0 := by
    by_contra! ha
    set a := L t
    obtain ⟨t', htt', hC⟩ := ((eventually_ge_atTop t).and
      ((tendsto_mul_exp hδ |C|).eventually_le_const (half_pos ha))).exists
    have hsub : Ici t' ⊆ Ici s₁ := Ici_subset_Ici.2 (ht.trans htt')
    have hm := monotoneOn_exp_mul (convex_Ici t') (f := fun t => ‖w t‖ ^ 2)
      (p := fun t => -a * t) (fun t ht => ((hw t (hsub ht)).mono hsub).norm_sq)
      (fun t _ => (hasDerivAt_const_mul (-a)).hasDerivWithinAt) fun s hs => ?_
    · have hn : 0 < ‖w t'‖ ^ 2 := by have := h0 t' (hsub self_mem_Ici); positivity
      set s := t' + B ^ 2 / (a * ‖w t'‖ ^ 2)
      have hts : t' ≤ s := le_add_of_nonneg_right (by positivity)
      have h1 := hm self_mem_Ici hts hts
      have h2 : Real.exp (-a * t') = Real.exp (-a * s) * Real.exp (B ^ 2 / ‖w t'‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        simp only [s]
        field_simp
        ring
      simp only [h2, mul_assoc] at h1
      have h3 := (le_of_mul_le_mul_left h1 (Real.exp_pos _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hb s (hsub hts)) 2)
      have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (B ^ 2 / ‖w t'‖ ^ 2)) hn.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hn.ne'] at h4
      linarith
    · have h3 : a ≤ ⟪T (w s), w s⟫ / ‖w s‖ ^ 2 :=
        (hmono ht (hsub hs) (htt'.trans hs)).trans (sub_le_self _ (by positivity))
      have h4 : C * Real.exp (-δ * s) ≤ a / 2 := by
        refine le_trans ?_ hC
        gcongr ?_ * Real.exp ?_
        · exact le_abs_self C
        · exact mul_le_mul_of_nonpos_left hs (neg_nonpos.2 hδ.le)
      have h5 := neg_le_of_abs_le (abs_two_mul_inner_sub_le (T := T) (h0 s (hsub hs))
        (hη s (hsub hs)))
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖w s‖),
        mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖w s‖)]
  have hmono' : Monotone fun s => L (max s₁ s) := fun s t hst =>
    hmono (le_max_left s₁ s) (le_max_left s₁ t) (max_le_max_left _ hst)
  have hbdd : BddAbove (range fun s => L (max s₁ s)) :=
    ⟨0, forall_mem_range.2 fun s => hL0 (le_max_left _ _)⟩
  refine ⟨⨆ s, L (max s₁ s), ciSup_le fun s => hL0 (le_max_left _ _), ?_⟩
  have h1 := (tendsto_atTop_ciSup hmono' hbdd).add
    (((tendsto_mul_exp hδ 1).pow 2).const_mul (C ^ 2 / (2 * δ)))
  simp only [one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    at h1
  refine h1.congr' ((eventually_ge_atTop s₁).mono fun s hs => ?_)
  simp only [max_eq_right hs, hL, sub_add_cancel]

/-- A solution with exponent zero is bounded. -/
theorem exists_norm_le_of_tendsto (hT : T.IsSymmetric) (hδ : 0 < δ) (h0 : ∀ s ∈ Ici s₁, w s ≠ 0)
    (h : Tendsto (fun s => ⟪T (w s), w s⟫ / ‖w s‖ ^ 2) atTop (𝓝 0)) :
    ∃ K, ∀ s ∈ Ici s₁, ‖w s‖ ≤ K := by
  have hmono := monotoneOn_quotient hT hδ (convex_Ici s₁) hw hc h0 hη
  have h1 := h.sub (((tendsto_mul_exp hδ 1).pow 2).const_mul (C ^ 2 / (2 * δ)))
  simp only [one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    at h1
  have hq {s} (hs : s₁ ≤ s) : ⟪T (w s), w s⟫ / ‖w s‖ ^ 2 ≤
      C ^ 2 / (2 * δ) * Real.exp (-δ * s) ^ 2 := sub_nonpos.1 (ge_of_tendsto h1
    ((eventually_ge_atTop s).mono fun t ht => hmono hs (hs.trans ht) ht))
  set p := fun s => C ^ 2 / (2 * δ ^ 2) * Real.exp (-δ * s) ^ 2 + 2 * |C| / δ * Real.exp (-δ * s)
  have hp (s : ℝ) : HasDerivAt p
      (-(C ^ 2 / δ * Real.exp (-δ * s) ^ 2 + 2 * |C| * Real.exp (-δ * s))) s := by
    have h2 := (hasDerivAt_const_mul (x := s) (-δ)).exp
    refine (((h2.fun_pow 2).const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
    field_simp
    norm_num
    ring
  refine ⟨√(Real.exp (p s₁) * ‖w s₁‖ ^ 2), fun s hs => Real.le_sqrt_of_sq_le ?_⟩
  have hm := monotoneOn_exp_mul (convex_Ici s₁) (f := fun t => -‖w t‖ ^ 2) (p := p)
    (fun t ht => (hw t ht).norm_sq.fun_neg) (fun t _ => (hp t).hasDerivWithinAt)
    (fun t ht => ?_) self_mem_Ici hs hs
  · simp only [mul_neg, neg_le_neg_iff] at hm
    refine le_trans ?_ hm
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by positivity))
  · have h5 := le_of_abs_le (abs_two_mul_inner_sub_le (T := T) (h0 t ht) (hη t ht))
    have h6 : C * Real.exp (-δ * t) ≤ |C| * Real.exp (-δ * t) := by
      gcongr
      exact le_abs_self C
    have h7 : C ^ 2 / δ * Real.exp (-δ * t) ^ 2 =
      2 * (C ^ 2 / (2 * δ) * Real.exp (-δ * t) ^ 2) := by ring
    rw [h7]
    nlinarith [mul_le_mul_of_nonneg_right (hq ht) (sq_nonneg ‖w t‖),
      mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖w t‖)]

omit hc in
/-- A solution with exponent zero decays more slowly than any exponential. -/
theorem exists_mul_exp_le_sq_norm (hδ : 0 < δ) (h0 : ∀ s ∈ Ici s₁, w s ≠ 0)
    (h : Tendsto (fun s => ⟪T (w s), w s⟫ / ‖w s‖ ^ 2) atTop (𝓝 0)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c > 0, ∀ᶠ s in atTop, c * Real.exp (-κ * s) ≤ ‖w s‖ ^ 2 := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 (((h.eventually_const_le (neg_lt_zero.2 (by positivity :
    0 < κ / 4))).and ((tendsto_mul_exp hδ C).eventually_le_const (by positivity :
      0 < κ / 4))).and (eventually_ge_atTop s₁))
  have hsub : Ici t ⊆ Ici s₁ := fun s hs => (ht s hs).2
  refine ⟨Real.exp (κ * t) * ‖w t‖ ^ 2, by have := h0 t (hsub self_mem_Ici); positivity,
    (eventually_ge_atTop t).mono fun s hs => ?_⟩
  have hm := monotoneOn_exp_mul (convex_Ici t) (f := fun t => ‖w t‖ ^ 2) (p := fun s => κ * s)
    (fun s hs => ((hw s (hsub hs)).mono hsub).norm_sq)
    (fun s _ => (hasDerivAt_const_mul κ).hasDerivWithinAt) (fun s hs => ?_) self_mem_Ici hs hs
  · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀' (Real.exp_pos _)]
    exact hm
  · have h5 := neg_le_of_abs_le (abs_two_mul_inner_sub_le (T := T) (h0 s (hsub hs))
      (hη s (hsub hs)))
    nlinarith [mul_le_mul_of_nonneg_right (ht s hs).1.1 (sq_nonneg ‖w s‖),
      mul_le_mul_of_nonneg_right (ht s hs).1.2 (sq_nonneg ‖w s‖)]

/-- **Convergence.**  A solution with exponent zero tends exponentially to a vector that `T`
kills. -/
theorem exists_norm_sub_le_exp (hT : T.IsSymmetric) [FiniteDimensional ℝ (LinearMap.ker T)] {m : ℝ}
    (hm : 0 < m) (hgap : ∀ v ∈ (LinearMap.ker T)ᗮ, m * ‖v‖ ≤ ‖T v‖) (hδ : 0 < δ)
    (h0 : ∀ s ∈ Ici s₁, w s ≠ 0)
    (h : Tendsto (fun s => ⟪T (w s), w s⟫ / ‖w s‖ ^ 2) atTop (𝓝 0)) :
    ∃ (e : S) (ρ A : ℝ), e ≠ 0 ∧ T e = 0 ∧ 0 < ρ ∧
      ∀ s ∈ Ici s₁, ‖w s - e‖ ≤ A * Real.exp (-ρ * s) := by
  have : CompleteSpace (LinearMap.ker T) := FiniteDimensional.complete ℝ _
  obtain ⟨K, hK⟩ := exists_norm_le_of_tendsto hw hc hη hT hδ h0 h
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK s₁ self_mem_Ici)
  set P := (LinearMap.ker T).orthogonalProjectionOnto with hP
  have hTP (v : S) : P (T v) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.2
    ((Submodule.mem_orthogonal' _ _).2 fun u hu => by
      rw [hT, LinearMap.mem_ker.1 hu, inner_zero_right])
  have hηK {s} (hs : s ∈ Ici s₁) : ‖η s‖ ≤ |C| * K * Real.exp (-δ * s) := by
    refine (hη s hs).trans ?_
    rw [mul_right_comm]
    gcongr
    · exact le_abs_self C
    · exact hK s hs
  -- the part in the kernel
  have hE (s) (hs : s ∈ Ici s₁) : HasDerivWithinAt (fun s => P (w s)) (P (η s)) (Ici s₁) s := by
    have h1 := P.hasFDerivAt.comp_hasDerivWithinAt s (hw s hs)
    rwa [map_add, hTP, zero_add] at h1
  obtain ⟨e, -, he⟩ := DecayInequality.exists_limit_of_deriv_exp_bound hδ
    (fun t ht => (hE t ht).mono (Ici_subset_Ici.2 ht)) (fun t ht => (hE t ht).continuousWithinAt)
    fun t ht => (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans (hηK ht)
  -- the rest
  set R := fun s => w s - P (w s)
  have hTR (s : ℝ) : T (R s) = T (w s) := by
    rw [map_sub, LinearMap.mem_ker.1 (P (w s)).2, sub_zero]
  have hqR (s : ℝ) : ⟪T (R s), R s⟫ = ⟪T (w s), w s⟫ := by
    rw [hTR, inner_sub_right, hT _ (P (w s) : S), LinearMap.mem_ker.1 (P (w s)).2,
      inner_zero_right, sub_zero]
  have hR (s) (hs : s ∈ Ici s₁) : HasDerivWithinAt R (T (R s) + (η s - P (η s))) (Ici s₁) s := by
    have h1 := (hw s hs).sub
      ((LinearMap.ker T).subtypeL.hasFDerivAt.comp_hasDerivWithinAt s (hE s hs))
    rw [hTR, ← add_sub_assoc]
    exact h1
  set δ' := min δ (m / 8)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨C', hC'⟩ := exists_norm_le_exp_of_abs_inner_le S hδ'
    (by linarith [min_le_right δ (m / 8)] : 4 * δ' < m)
  set M := 2 * (|C| * K * Real.exp (-δ * s₁)) + (√|⟪T (w s₁), w s₁⟫| + K)
  have hM : 0 ≤ M := by positivity
  have hRs (s) (hs : s ∈ Ici s₁) : ‖R s‖ ≤ C' * M * Real.exp (-δ' * (s - s₁)) := by
    have h1 : ∀ᶠ b in atTop,
        ‖R s‖ ≤ C' * M * (Real.exp (-δ' * (s - s₁)) + Real.exp (-δ' * (b - s))) := by
      filter_upwards [eventually_ge_atTop (s + 1), h.abs.eventually_le_const
        (by simp : |(0 : ℝ)| < 1)] with b hb hb1
      have hsub : Icc s₁ b ⊆ Ici s₁ := Icc_subset_Ici_self
      have hb0 : b ∈ Ici s₁ := mem_Ici.2 (by linarith [mem_Ici.1 hs])
      refine hC' T hT s₁ b M R _ hM
        (fun t _ => hgap _ (Submodule.sub_starProjection_mem_orthogonal _))
        (fun t ht => (hR t (hsub ht)).mono hsub) ((hc.mono hsub).congr fun t _ => hTR t)
        (fun t ht => ?_) ?_ ?_ s hs (by linarith)
      · have h2 : ‖η t - P (η t)‖ ≤ 2 * (|C| * K * Real.exp (-δ * s₁)) *
            Real.exp (-δ' * (t - s₁)) := by
          refine (norm_sub_le _ _).trans ?_
          have h3 : |C| * K * Real.exp (-δ * t) ≤
              |C| * K * Real.exp (-δ * s₁) * Real.exp (-δ' * (t - s₁)) := by
            rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
            gcongr
            nlinarith [min_le_left δ (m / 8), ht.1]
          have h4 : ‖(P (η t) : S)‖ ≤ ‖η t‖ := Submodule.norm_orthogonalProjectionOnto_apply_le _ _
          linarith [hηK (hsub ht)]
        refine h2.trans (le_add_of_nonneg_of_le (by positivity) ?_)
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_right (by positivity)
      · rw [hqR, ← Real.sq_sqrt (abs_nonneg ⟪T (w s₁), w s₁⟫)]
        gcongr
        exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right hK0)
      · rw [hqR, ← div_mul_cancel₀ ⟪T (w b), w b⟫ (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 b hb0))),
          abs_mul, abs_of_nonneg (sq_nonneg ‖w b‖)]
        refine (mul_le_of_le_one_left (sq_nonneg _) hb1).trans ?_
        gcongr
        exact (hK b hb0).trans (le_add_of_nonneg_of_le (by positivity)
          (le_add_of_nonneg_left (by positivity)))
    have h2 : Tendsto (fun b => C' * M * (Real.exp (-δ' * (s - s₁)) + Real.exp (-δ' * (b - s))))
        atTop (𝓝 (C' * M * (Real.exp (-δ' * (s - s₁)) + 0))) := by
      refine ((tendsto_mul_exp hδ' (Real.exp (δ' * s))).congr fun b => ?_).const_add _
        |>.const_mul _
      rw [← Real.exp_add]
      ring_nf
    simpa using ge_of_tendsto h2 h1
  set A := C' * M * Real.exp (δ' * s₁) + |C| * K / δ * Real.exp (-(δ - δ') * s₁)
  have hA (s) (hs : s ∈ Ici s₁) : ‖w s - e‖ ≤ A * Real.exp (-δ' * s) := by
    have h1 : w s - e = R s + ((P (w s) - e : LinearMap.ker T) : S) := by simp [R]
    have h2 : Real.exp (-δ * s) ≤ Real.exp (-(δ - δ') * s₁) * Real.exp (-δ' * s) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [min_le_left δ (m / 8), mem_Ici.1 hs]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |C| * K / δ)
    have h4 : Real.exp (-δ' * (s - s₁)) = Real.exp (δ' * s₁) * Real.exp (-δ' * s) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h1, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hRs s hs).trans_eq (by rw [h4]; ring))
      ((he s hs).trans (h3.trans_eq (by ring))))
  refine ⟨e, δ', A, fun he0 => ?_, e.2, hδ', hA⟩
  obtain ⟨c, hc0, hcw⟩ := exists_mul_exp_le_sq_norm hw hη hδ h0 h hδ'
  refine hc0.not_ge (ge_of_tendsto (tendsto_mul_exp hδ' (A ^ 2)) ?_)
  filter_upwards [hcw, eventually_ge_atTop s₁] with s hs hs1
  have h1 := hA s hs1
  rw [he0, sub_zero] at h1
  have h2 := hs.trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  rw [mul_pow, sq (Real.exp _), ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 (Real.exp_pos _)

end Solution

/-- **The leading term.**  Let `T` be a regular operator.  A bounded solution of the flow equation
on a half-line, up to an exponentially small multiple of the solution, vanishes or is the product of
an exponential and an eigenvector, up to a smaller exponential. -/
theorem RegularOperator.exists_leading_term {T : Module.End ℝ S} (hT : RegularOperator T)
    {w η : ℝ → S} {s₀ B C δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ s ∈ Ici s₀, HasDerivWithinAt w (T (w s) + η s) (Ici s₀) s)
    (hc : ContinuousOn (fun s => T (w s)) (Ici s₀))
    (hη : ∀ s ∈ Ici s₀, ‖η s‖ ≤ C * Real.exp (-δ * s) * ‖w s‖) (hb : ∀ s ∈ Ici s₀, ‖w s‖ ≤ B) :
    (∀ s ∈ Ici s₀, w s = 0) ∨ ∃ (μ : ℝ) (e : S) (ρ A : ℝ), μ ≤ 0 ∧ e ≠ 0 ∧ T e = μ • e ∧ 0 < ρ ∧
      ∀ s ∈ Ici s₀, ‖w s - Real.exp (μ * s) • e‖ ≤ A * Real.exp ((μ - ρ) * s) := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  push Not at hne
  obtain ⟨s₁, hs₁, hws₁⟩ := hne
  have hsub : Ici s₁ ⊆ Ici s₀ := Ici_subset_Ici.2 hs₁
  have hw1 (s) (hs : s ∈ Ici s₁) := (hw s (hsub hs)).mono hsub
  have hη1 (s) (hs : s ∈ Ici s₁) := hη s (hsub hs)
  have h0 (s) (hs : s ∈ Ici s₁) : w s ≠ 0 :=
    ne_zero_of_le hw1 (hc.mono hsub) hη1 hT.isSymmetric hδ hws₁ hs
  obtain ⟨μ, hμ, hlim⟩ := exists_tendsto_quotient hw1 (hc.mono hsub) hη1 hT.isSymmetric hδ h0
    fun s hs => hb s (hsub hs)
  -- the solution divided by the exponential
  set T' : Module.End ℝ S := T - μ • LinearMap.id with hT'
  have hT'v (v : S) : T' v = T v - μ • v := rfl
  set W := fun s => Real.exp (-μ * s) • w s with hW
  have hT'W (s : ℝ) : T' (W s) = Real.exp (-μ * s) • (T (w s) - μ • w s) := by
    rw [hW, map_smul, hT'v]
  have := hT.finiteDimensional_ker_sub μ
  obtain ⟨m, hm, hgap⟩ := hT.exists_pos_le_norm_sub_orthogonal μ
  have hcw : ContinuousOn w (Ici s₁) := fun s hs => (hw1 s hs).continuousWithinAt
  have hW1 (s) (hs : s ∈ Ici s₁) :
      HasDerivWithinAt W (T' (W s) + Real.exp (-μ * s) • η s) (Ici s₁) s := by
    refine ((hasDerivAt_const_mul (-μ)).exp.hasDerivWithinAt.smul (hw1 s hs)).congr_deriv ?_
    rw [hT'W, mul_smul, ← smul_add, ← smul_add, neg_smul]
    congr 1
    abel
  have hWc : ContinuousOn (fun s => T' (W s)) (Ici s₁) := by
    simp only [hT'W]
    exact (by fun_prop : ContinuousOn (fun s => Real.exp (-μ * s)) (Ici s₁)).smul
      ((hc.mono hsub).sub (hcw.const_smul μ))
  have hWη (s) (hs : s ∈ Ici s₁) :
      ‖Real.exp (-μ * s) • η s‖ ≤ C * Real.exp (-δ * s) * ‖W s‖ := by
    rw [norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hη1 s hs) (norm_nonneg _)
  have hWlim : Tendsto (fun s => ⟪T' (W s), W s⟫ / ‖W s‖ ^ 2) atTop (𝓝 0) := by
    rw [← sub_self μ]
    refine (hlim.sub_const μ).congr' ((eventually_ge_atTop s₁).mono fun s hs => ?_)
    have h1 := h0 s hs
    beta_reduce
    rw [hT'W, real_inner_smul_left, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    field_simp
  obtain ⟨e, ρ, A, he, hTe, hρ, hA⟩ := exists_norm_sub_le_exp hW1 hWc hWη
    (hT.isSymmetric.sub ((LinearMap.IsSymmetric.id (𝕜 := ℝ)).smul (c := μ) RCLike.conj_to_real))
    hm hgap hδ (fun s hs => smul_ne_zero (Real.exp_ne_zero _) (h0 s hs)) hWlim
  have hw2 (s) (hs : s ∈ Ici s₁) :
      ‖w s - Real.exp (μ * s) • e‖ ≤ A * Real.exp ((μ - ρ) * s) := by
    have h1 : w s - Real.exp (μ * s) • e = Real.exp (μ * s) • (W s - e) := by
      rw [smul_sub, hW, smul_smul, ← Real.exp_add]
      simp
    have h2 : Real.exp ((μ - ρ) * s) = Real.exp (μ * s) * Real.exp (-ρ * s) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h1, h2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA s hs) (Real.exp_pos _).le
  -- the bound at the earlier times
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb s₁ hs₁)
  set B' := (B + Real.exp (μ * s₀) * ‖e‖) * Real.exp (-(μ - ρ) * s₁)
  refine ⟨μ, e, ρ, max A B', hμ, he, sub_eq_zero.1 hTe, hρ, fun s hs => ?_⟩
  rcases le_total s₁ s with h | h
  · exact (hw2 s h).trans (by gcongr; exact le_max_left _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right A B') (Real.exp_pos _).le)
    have h1 : ‖w s - Real.exp (μ * s) • e‖ ≤ B + Real.exp (μ * s₀) * ‖e‖ := by
      refine (norm_sub_le _ _).trans (add_le_add (hb s hs) ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr ?_ * _
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hs hμ)
    refine h1.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by nlinarith))

end SpectralFlow
