import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Phase
import Canon.Lemmas.SixJ.Crossing

/-!
# The slope of the phase along vertical lines

At a zero of the slope, above a point with at most one lower mark to its right and none of the
upper marks to its left (or the mirror condition), the vertical derivative is negative: the slope
changes its sign at most once.  Its limits at both ends are computed.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.SixJAsymptotic

/-- The angle is continuous down to the real axis away from the zeros of the sine. -/
theorem continuousAt_sineAngle_zero {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Tendsto (fun b => sineAngle a b) (𝓝[>] 0) (𝓝 0) := by
  have hs : 0 < Real.sin (Real.pi * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc : ContinuousAt (fun b : ℝ =>
      Complex.arg (Complex.sin ((Real.pi : ℂ) * a + Real.pi * b * Complex.I))) 0 := by
    refine (Complex.continuousAt_arg (Or.inl ?_)).comp (by fun_prop)
    rw [sin_re]
    exact mul_pos hs (Real.cosh_pos _)
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e : Complex.arg (Complex.sin ((Real.pi : ℂ) * a + Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = 0 :=
    Complex.arg_eq_zero_iff.2 ⟨by rw [sin_re]; exact (mul_pos hs (Real.cosh_pos _)).le,
      by rw [sin_im]; simp⟩
  rw [e] at h
  exact h

/-- High up the angle tends to `π/2 - π a`. -/
theorem tendsto_sineAngle_atTop {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    Tendsto (fun b => sineAngle a b) atTop (𝓝 (Real.pi / 2 - Real.pi * a)) := by
  have ht : Tendsto (fun b => Real.tanh (Real.pi * b)) atTop (𝓝 1) := by
    have h : Tendsto (fun b : ℝ => Real.exp (-(2 * (Real.pi * b)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id.const_mul_atTop Real.pi_pos).const_mul_atTop two_pos)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add h) (by norm_num)
    rw [sub_zero, add_zero, div_one] at h2
    refine h2.congr fun b => ?_
    simp only [Pi.div_apply]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, show -(2 * (Real.pi * b)) =
      -(Real.pi * b) + -(Real.pi * b) by ring, Real.exp_add, Real.exp_neg]
    have := (Real.exp_pos (Real.pi * b)).ne'
    field_simp
  have he : ∀ b : ℝ, sineAngle a b = Complex.arg ((Real.sin (Real.pi * a) : ℂ) +
      (Real.cos (Real.pi * a) * Real.tanh (Real.pi * b) : ℝ) * Complex.I) := fun b => by
    rw [← Complex.arg_real_mul _ (Real.cosh_pos (Real.pi * b)), sineAngle]
    congr 1
    apply Complex.ext
    · rw [sin_re]
      simp only [Complex.mul_re, Complex.add_im, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, mul_zero, mul_one, zero_mul,
        add_zero, zero_add, sub_zero]
      ring
    · rw [sin_im]
      simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero,
        zero_add, sub_zero, Complex.mul_re]
      rw [Real.tanh_eq_sinh_div_cosh]
      have := (Real.cosh_pos (Real.pi * b)).ne'
      field_simp
  set L : ℂ := (Real.sin (Real.pi * a) : ℂ) + (Real.cos (Real.pi * a) : ℂ) * Complex.I with hL
  have hLarg : Complex.arg L = Real.pi / 2 - Real.pi * a := by
    have hθ : Real.pi / 2 - Real.pi * a ∈ Set.Ioc (-Real.pi) Real.pi := by
      constructor <;> nlinarith [Real.pi_pos]
    rw [← Complex.arg_cos_add_sin_mul_I hθ, hL, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hslit : L ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, fun h => ?_⟩
    · rw [hLarg]; nlinarith [Real.pi_pos]
    · have h2 := Complex.ext_iff.1 h
      simp only [hL, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
        Complex.zero_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at h2
      have := Real.sin_sq_add_cos_sq (Real.pi * a)
      rw [h2.1, h2.2] at this
      norm_num at this
  simp only [he, ← hLarg]
  refine (Complex.continuousAt_arg hslit).tendsto.comp ?_
  have hcont : Continuous fun t : ℝ => (Real.sin (Real.pi * a) : ℂ) +
      (Real.cos (Real.pi * a) * t : ℝ) * Complex.I := by fun_prop
  exact (hcont.tendsto' 1 L (by simp only [hL, mul_one])).comp ht

namespace MarkConfig

variable {C : MarkConfig} {x y : ℝ}

/-- The mirror configuration, with the roles of lower and upper marks exchanged. -/
def neg (C : MarkConfig) : MarkConfig where
  τ a := -C.κ a
  κ a := -C.τ a
  sum_eq := by rw [sum_neg_distrib, sum_neg_distrib, C.sum_eq]; ring
  lt a b := neg_lt_neg (C.lt b a)
  lt_add_one a b := by linarith [C.lt_add_one b a]

theorem mem_domain_neg (hx : (x : ℂ) + y * Complex.I ∈ C.domain) :
    ((-x : ℝ) : ℂ) + y * Complex.I ∈ C.neg.domain := by
  intro a
  obtain ⟨h1, h2⟩ := hx a
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, neg] at h1 h2 ⊢
  exact ⟨by rwa [show -x - -C.κ a = C.κ a - x by ring],
    by rwa [show -C.τ a - -x = x - C.τ a by ring]⟩

/-- The mirror has the mirrored slope. -/
theorem slope_neg (hx : (x : ℂ) + y * Complex.I ∈ C.domain) (hy : 0 < y) :
    C.neg.slope (-x) y = C.slope x y := by
  rw [slope_eq hx hy, slope_eq (mem_domain_neg hx) hy]
  simp only [neg]
  rw [sub_sub, sub_sub, add_comm (∑ a, offsetAngle (x - C.τ a) y)]
  congr 2 <;> refine sum_congr rfl fun a _ => ?_ <;> congr 1 <;> ring

/-- The mirror has the mirrored second derivative. -/
theorem phaseDeriv2_re_neg (hx : (x : ℂ) + y * Complex.I ∈ C.domain) (hy : 0 < y) :
    (C.neg.phaseDeriv2 (((-x : ℝ) : ℂ) + y * Complex.I)).re =
      (C.phaseDeriv2 ((x : ℂ) + y * Complex.I)).re := by
  rw [phaseDeriv2_re_eq hx hy, phaseDeriv2_re_eq (mem_domain_neg hx) hy]
  simp only [neg]
  rw [add_comm (∑ a, Real.sin (2 * offsetAngle (x - C.τ a) y))]
  congr 3 <;> refine sum_congr rfl fun a _ => ?_ <;> congr 3 <;> ring

/-- The mirror has the mirrored rate. -/
theorem rate_neg (hx : (x : ℂ) + y * Complex.I ∈ C.domain) :
    C.neg.rate (-x) y = C.rate x y := by
  rw [rate_eq, rate_eq]
  simp only [neg]
  have h1 : ∀ a, sinRate (((-x : ℝ) : ℂ) + y * Complex.I - ((-C.κ a : ℝ) : ℂ)) =
      sinRate ((C.κ a : ℂ) - (x + y * Complex.I)) := fun a => by
    rw [← sinRate_conj (show ((-x : ℝ) : ℂ) + y * Complex.I - ((-C.κ a : ℝ) : ℂ) ∈ unitStrip by
      show |(((-x : ℝ) : ℂ) + y * Complex.I - ((-C.κ a : ℝ) : ℂ)).re| < 1
      have h := (hx a).2
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
        add_zero] at h ⊢
      rwa [show -x - -C.κ a = C.κ a - x by ring])]
    congr 1
    simp; ring
  have h2 : ∀ a, sinRate (((-C.τ a : ℝ) : ℂ) - (((-x : ℝ) : ℂ) + y * Complex.I)) =
      sinRate ((x : ℂ) + y * Complex.I - C.τ a) := fun a => by
    rw [← sinRate_conj (show (x : ℂ) + y * Complex.I - C.τ a ∈ unitStrip by
      show |((x : ℂ) + y * Complex.I - C.τ a).re| < 1
      simpa using (hx a).1)]
    congr 1
    simp; ring
  simp only [h1, h2]
  ring

/-- All offsets non-negative: at a zero of the slope its derivative is negative. -/
theorem phaseDeriv2_re_neg_of_between (hτ : ∀ a, C.τ a ≤ x) (hκ : ∀ b, x ≤ C.κ b) (hy : 0 < y)
    (h : C.slope x y = 0) : (C.phaseDeriv2 (x + y * Complex.I)).re < 0 := by
  have hx : (x : ℂ) + y * Complex.I ∈ C.domain := mem_domain_of_between ⟨0, hτ 0⟩ ⟨0, hκ 0⟩
  set w : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (fun a => x - C.τ a) fun a => C.κ a - x
  have hlt : ∀ i, w i < 1 := by
    rintro (a | a)
    · exact (abs_lt.1 (show |x - C.τ a| < 1 by simpa using (hx a).1)).2
    · exact (abs_lt.1 (show |C.κ a - x| < 1 by simpa using (hx a).2)).2
  have hnn : ∀ i, 0 ≤ w i := by
    rintro (a | a)
    · exact sub_nonneg.2 (hτ a)
    · exact sub_nonneg.2 (hκ a)
  have hsum : ∑ i, w i = 1 := by
    simp [w, Fintype.sum_sum_type, sum_sub_distrib, C.sum_eq]
  have hang : ∀ i, offsetAngle (w i) y = sineAngle (w i) y := fun i =>
    offsetAngle_of_nonneg (hnn i) (hlt i) hy
  have hE : ∑ i, sineAngle (w i) y = Real.pi := by
    simp only [← hang]
    rw [slope_eq hx hy] at h
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    linarith
  have hpos := sum_sin_two_mul_sineAngle_pos (by simp) hnn hsum hlt hy hE
  simp only [← hang] at hpos
  simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hpos
  rw [phaseDeriv2_re_eq hx hy, neg_lt_zero]
  exact mul_pos (div_pos Real.pi_pos (Real.sinh_pos_iff.2 (by positivity))) hpos

/-- The six offsets left when the reversed lower mark and the upper mark `0` are set aside. -/
theorem six_offsets {a₀ : Fin 4} (h₀ : x < C.τ a₀) (hne : ∀ a, a ≠ a₀ → C.τ a < x) (hy : 0 < y) :
    ∃ (w : Fin 3 ⊕ Fin 3 → ℝ) (X m : ℝ), (∀ i, 0 < w i) ∧ 0 < X ∧ 0 < m ∧ X + m < 1 ∧
      (∑ i, w i = X + m) ∧ X = 1 - (C.κ 0 - x) ∧ m = C.τ a₀ - x ∧
      (∀ a, a ≠ a₀ → ∃ i, w i = x - C.τ a) ∧
      C.slope x y = sineAngle X y + sineAngle m y - ∑ i, sineAngle (w i) y ∧
      (C.phaseDeriv2 (x + y * Complex.I)).re = -(Real.pi / Real.sinh (2 * (Real.pi * y)) *
        (∑ i, Real.sin (2 * sineAngle (w i) y) - Real.sin (2 * sineAngle X y) -
          Real.sin (2 * sineAngle m y))) := by
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ ≠ a₀ := exists_ne a₀
  have hκ : ∀ b, x < C.κ b := fun b => h₀.trans (C.lt a₀ b)
  have hx : (x : ℂ) + y * Complex.I ∈ C.domain :=
    mem_domain_of_between ⟨a₁, (hne a₁ ha₁).le⟩ ⟨0, (hκ 0).le⟩
  set w : Fin 3 ⊕ Fin 3 → ℝ :=
    Sum.elim (fun i => x - C.τ (a₀.succAbove i)) fun i => C.κ ((0 : Fin 4).succAbove i) - x
  have hw : ∀ i, 0 < w i := by
    rintro (i | i)
    · exact sub_pos.2 (hne _ (Fin.succAbove_ne a₀ i))
    · exact sub_pos.2 (hκ _)
  have hlt : ∀ i, w i < 1 := by
    rintro (i | i)
    · exact (abs_lt.1 (show |x - C.τ (a₀.succAbove i)| < 1 by simpa using (hx (a₀.succAbove i)).1)).2
    · exact (abs_lt.1 (show |C.κ ((0 : Fin 4).succAbove i) - x| < 1 by simpa using (hx ((0 : Fin 4).succAbove i)).2)).2
  set X := 1 - (C.κ 0 - x) with hX
  set m := C.τ a₀ - x with hm
  have hX0 : 0 < X := by
    have := (abs_lt.1 (show |C.κ 0 - x| < 1 by simpa using (hx 0).2)).2
    linarith
  have hm0 : 0 < m := sub_pos.2 h₀
  have hS : X + m < 1 := by linarith [C.lt a₀ 0]
  have hsum : ∑ i, w i = X + m := by
    have e1 := Fin.sum_univ_succAbove C.τ a₀
    have e2 := Fin.sum_univ_succAbove C.κ 0
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_sub_distrib]
    linarith [C.sum_eq]
  have hX1 : X < 1 := by linarith
  have hm1 : m < 1 := by linarith
  have hsa : ∀ i, offsetAngle (w i) y = sineAngle (w i) y := fun i =>
    offsetAngle_of_nonneg (hw i).le (hlt i) hy
  have hm' : offsetAngle (x - C.τ a₀) y = Real.pi - sineAngle m y := by
    rw [show x - C.τ a₀ = -m by ring,
      offsetAngle_neg (abs_lt.2 ⟨by linarith, hm1⟩) hy, offsetAngle_of_nonneg hm0.le hm1 hy]
  have hk' : offsetAngle (C.κ 0 - x) y = -sineAngle X y := by
    rw [offsetAngle_of_nonneg (sub_pos.2 (hκ 0)).le (by linarith) hy,
      ← sineAngle_one_sub (b := y) (a := X) ⟨hX0.le, hX1⟩ hX0]
    congr 1; ring
  refine ⟨w, X, m, hw, hX0, hm0, hS, hsum, rfl, rfl, fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ha
    exact ⟨Sum.inl i, by simp [w, hi]⟩
  · rw [slope_eq hx hy, Fin.sum_univ_succAbove _ a₀,
      Fin.sum_univ_succAbove (fun a => offsetAngle (C.κ a - x) y) 0, hm', hk', ← sum_congr rfl
        fun i _ => hsa i]
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring
  · rw [phaseDeriv2_re_eq hx hy, Fin.sum_univ_succAbove _ a₀,
      Fin.sum_univ_succAbove (fun a => Real.sin (2 * offsetAngle (C.κ a - x) y)) 0, hm', hk',
      show 2 * (Real.pi - sineAngle m y) = 2 * Real.pi - 2 * sineAngle m y by ring,
      Real.sin_two_pi_sub, show 2 * -sineAngle X y = -(2 * sineAngle X y) by ring, Real.sin_neg,
      ← sum_congr rfl fun i _ => congrArg (fun t => Real.sin (2 * t)) (hsa i)]
    simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring

/-- One lower mark to the right: at a zero of the slope its derivative is negative. -/
theorem phaseDeriv2_re_neg_of_reversed {a₀ : Fin 4} (h₀ : x < C.τ a₀)
    (hne : ∀ a, a ≠ a₀ → C.τ a < x) (hy : 0 < y) (h : C.slope x y = 0) :
    (C.phaseDeriv2 (x + y * Complex.I)).re < 0 := by
  obtain ⟨w, X, m, hw, hX, hm, hS, hsum, -, -, -, hslope, hd⟩ := six_offsets h₀ hne hy
  rw [hd, neg_lt_zero]
  refine mul_pos (div_pos Real.pi_pos (Real.sinh_pos_iff.2 (by positivity))) ?_
  rw [hslope] at h
  rcases le_total X m with hle | hle
  · linarith [sin_two_mul_sineAngle_add_lt (by simp) hw hX hle hS hsum hy (by linarith)]
  · linarith [sin_two_mul_sineAngle_add_lt (by simp) hw hm hle (by linarith) (by linarith) hy
      (by linarith)]

/-- Just to the right of another lower mark the slope is negative everywhere. -/
theorem slope_neg_of_near {a₀ a₁ : Fin 4} (h₀ : x < C.τ a₀) (hne : ∀ a, a ≠ a₀ → C.τ a < x)
    (ha₁ : a₁ ≠ a₀) (h₁ : x - C.τ a₁ < C.τ a₀ - x) (hy : 0 < y) : C.slope x y < 0 := by
  obtain ⟨w, X, m, hw, -, -, hS, hsum, hX, hm, hex, hslope, -⟩ := six_offsets h₀ hne hy
  obtain ⟨i, hi⟩ := hex a₁ ha₁
  have := sineAngle_pair_lt_of_lt_min (by simp) hw hS hsum hy (i := i)
    (by linarith [C.lt_add_one a₁ 0]) (by linarith)
  linarith

/-- At a double largest lower mark the slope is negative everywhere. -/
theorem slope_neg_of_double {a₀ a₁ : Fin 4} (hne : a₀ ≠ a₁) (h₀ : C.τ a₀ = x) (h₁ : C.τ a₁ = x)
    (hτ : ∀ a, C.τ a ≤ x) (hy : 0 < y) : C.slope x y < 0 := by
  have hκ : ∀ b, x < C.κ b := fun b => h₀ ▸ C.lt a₀ b
  have hx : (x : ℂ) + y * Complex.I ∈ C.domain :=
    mem_domain_of_between ⟨a₀, h₀.le⟩ ⟨0, (hκ 0).le⟩
  set w : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (fun a => x - C.τ a) fun a => C.κ a - x
  have hlt : ∀ i, w i < 1 := by
    rintro (a | a)
    · exact (abs_lt.1 (show |x - C.τ a| < 1 by simpa using (hx a).1)).2
    · exact (abs_lt.1 (show |C.κ a - x| < 1 by simpa using (hx a).2)).2
  have hnn : ∀ i, 0 ≤ w i := by
    rintro (a | a)
    · exact sub_nonneg.2 (hτ a)
    · exact sub_nonneg.2 (hκ a).le
  have hmem : ∀ i, w i ∈ Set.Ico (0 : ℝ) 1 := fun i => ⟨hnn i, hlt i⟩
  have hsum : ∑ i, w i = 1 := by simp [w, Fintype.sum_sum_type, sum_sub_distrib, C.sum_eq]
  have hanti := sineAngle_strictAntiOn hy
  set s : Finset (Fin 4 ⊕ Fin 4) := (univ.erase (Sum.inl a₀)).erase (Sum.inl a₁) with hs
  have hmem₁ : Sum.inl a₁ ∈ univ.erase (Sum.inl a₀ : Fin 4 ⊕ Fin 4) :=
    mem_erase.2 ⟨by simp [hne.symm], mem_univ _⟩
  have hsplit : ∀ f : Fin 4 ⊕ Fin 4 → ℝ,
      ∑ i, f i = f (Sum.inl a₀) + f (Sum.inl a₁) + ∑ i ∈ s, f i := fun f => by
    rw [hs, add_assoc, add_sum_erase _ f hmem₁, add_sum_erase _ f (mem_univ _)]
  have hs1 : ∑ i ∈ s, w i = 1 := by
    rw [← hsum, hsplit w]
    simp [w, h₀, h₁]
  have hpos : 0 < ∑ i ∈ s, sineAngle (w i) y := by
    by_cases hall : ∀ i ∈ s, w i ≤ 1 / 2
    · by_contra hle
      push Not at hle
      have hnn' : ∀ i ∈ s, 0 ≤ sineAngle (w i) y := fun i hi =>
        sineAngle_nonneg hy ⟨hnn i, hall i hi⟩
      have h0 : ∀ i ∈ s, sineAngle (w i) y = 0 :=
        (sum_eq_zero_iff_of_nonneg hnn').1 (le_antisymm hle (sum_nonneg hnn'))
      have hhalf : ∀ i ∈ s, w i = 1 / 2 := fun i hi => by
        by_contra hne'
        have := hanti (hmem i) (show (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num)
          (lt_of_le_of_ne (hall i hi) hne')
        simp only [sineAngle_half, h0 i hi] at this
        exact lt_irrefl _ this
      rw [sum_congr rfl hhalf] at hs1
      have hcard : s.card = 6 := by
        rw [hs, card_erase_of_mem hmem₁, card_erase_of_mem (mem_univ _)]; simp
      simp [hcard] at hs1
      norm_num at hs1
    · push Not at hall
      obtain ⟨k, hk, hk2⟩ := hall
      have hek := add_sum_erase s w hk
      have hr : ∀ i ∈ s.erase k, w i ≤ 1 - w k := fun i hi => by
        have := single_le_sum (f := w) (fun j _ => hnn j) hi
        linarith
      have hk' : 1 - w k ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hlt k], by linarith⟩
      have h5 := card_nsmul_le_sum (s.erase k) (fun i => sineAngle (w i) y)
        (sineAngle (1 - w k) y) fun i hi => hanti.antitoneOn (hmem i) hk' (hr i hi)
      have hcard : (s.erase k).card = 5 := by
        rw [card_erase_of_mem hk, hs, card_erase_of_mem hmem₁, card_erase_of_mem (mem_univ _)]
        simp
      rw [hcard, nsmul_eq_mul] at h5
      have hneg : sineAngle (w k) y = -sineAngle (1 - w k) y := by
        have := sineAngle_one_sub (b := y) hk' (by linarith [hlt k])
        rwa [sub_sub_cancel] at this
      have hp : 0 < sineAngle (1 - w k) y := by
        have := hanti hk' (show (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by norm_num)
          (show 1 - w k < 1 / 2 by linarith)
        simp only [sineAngle_half] at this
        exact this
      rw [← add_sum_erase s _ hk]
      norm_num at h5
      linarith
  have hE : ∑ i, offsetAngle (w i) y = Real.pi + ∑ i ∈ s, sineAngle (w i) y := by
    rw [hsplit, sum_congr rfl fun i _ => offsetAngle_of_nonneg (hnn i) (hlt i) hy]
    simp [w, h₀, h₁, offsetAngle_of_nonneg le_rfl zero_lt_one hy, sineAngle_zero hy]
  rw [slope_eq hx hy]
  simp only [w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hE
  simp only [w] at hpos
  linarith

/-- The limit of an angle high up. -/
theorem tendsto_offsetAngle_atTop {a : ℝ} (ha : |a| < 1) :
    Tendsto (fun b => offsetAngle a b) atTop (𝓝 (Real.pi / 2 - Real.pi * a)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  rcases le_or_gt 0 a with h | h
  · exact (tendsto_sineAngle_atTop h h2).congr'
      ((eventually_gt_atTop 0).mono fun b hb => (offsetAngle_of_nonneg h h2 hb).symm)
  · have := (tendsto_sineAngle_atTop (a := -a) (by linarith) (by linarith)).const_sub Real.pi
    rw [show Real.pi - (Real.pi / 2 - Real.pi * -a) = Real.pi / 2 - Real.pi * a by ring] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun b hb => ?_)
    have e := offsetAngle_neg (a := -a) (by rwa [abs_neg]) hb
    rw [neg_neg, offsetAngle_of_nonneg (a := -a) (by linarith) (by linarith) hb] at e
    exact e.symm

/-- High up the slope tends to `-2 π`. -/
theorem tendsto_slope_atTop (hx : (x : ℂ) + (1 : ℝ) * Complex.I ∈ C.domain) :
    Tendsto (fun t => C.slope x t) atTop (𝓝 (-2 * Real.pi)) := by
  have hd : ∀ t : ℝ, (x : ℂ) + t * Complex.I ∈ C.domain := fun t a => by simpa using hx a
  have hlim := ((tendsto_finsetSum univ fun a _ => tendsto_offsetAngle_atTop
      (show |x - C.τ a| < 1 by simpa using (hx a).1)).const_sub Real.pi).sub
    (tendsto_finsetSum univ fun a _ => tendsto_offsetAngle_atTop
      (show |C.κ a - x| < 1 by simpa using (hx a).2))
  have e : Real.pi - ∑ a, (Real.pi / 2 - Real.pi * (x - C.τ a)) -
      ∑ a, (Real.pi / 2 - Real.pi * (C.κ a - x)) = -2 * Real.pi := by
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      C.sum_eq]
    push_cast
    ring
  rw [e] at hlim
  exact hlim.congr' ((eventually_gt_atTop 0).mono fun t ht => (slope_eq (hd t) ht).symm)

/-- Between the marks, with at most one mark at the point, the slope is positive near the axis. -/
theorem exists_slope_pos {a₀ : Fin 4} (hτ : ∀ a, C.τ a ≤ x) (hne : ∀ a, a ≠ a₀ → C.τ a < x)
    (hκ : ∀ b, x < C.κ b) : ∃ y, 0 < y ∧ 0 < C.slope x y := by
  have hd : ∀ t : ℝ, (x : ℂ) + t * Complex.I ∈ C.domain := fun t =>
    mem_domain_of_between ⟨0, hτ 0⟩ ⟨0, (hκ 0).le⟩
  have hzero : ∀ a : ℝ, 0 < a → a < 1 → Tendsto (fun b => offsetAngle a b) (𝓝[>] 0) (𝓝 0) :=
    fun a h0 h1 => (continuousAt_sineAngle_zero h0 h1).congr'
      (eventually_nhdsWithin_of_forall fun b hb => (offsetAngle_of_nonneg h0.le h1 hb).symm)
  have hτ0 : ∀ a, Tendsto (fun b => offsetAngle (x - C.τ a) b) (𝓝[>] 0)
      (𝓝 (if x = C.τ a then Real.pi / 2 else 0)) := fun a => by
    have h1 : x - C.τ a < 1 := (abs_lt.1 (show |x - C.τ a| < 1 by simpa using (hd 0 a).1)).2
    by_cases h : x = C.τ a
    · rw [if_pos h, h, sub_self]
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun b hb => by
        simp only
        rw [offsetAngle_of_nonneg le_rfl zero_lt_one hb, sineAngle_zero hb])
    · rw [if_neg h]
      exact hzero _ (sub_pos.2 (lt_of_le_of_ne (hτ a) (Ne.symm h))) h1
  have hκ0 : ∀ a, Tendsto (fun b => offsetAngle (C.κ a - x) b) (𝓝[>] 0) (𝓝 0) := fun a =>
    hzero _ (sub_pos.2 (hκ a)) (abs_lt.1 (show |C.κ a - x| < 1 by simpa using (hd 0 a).2)).2
  have hlim := ((tendsto_finsetSum univ fun a _ => hτ0 a).const_sub Real.pi).sub
    (tendsto_finsetSum univ fun a _ => hκ0 a)
  have hle : (∑ a, if x = C.τ a then Real.pi / 2 else 0) ≤ Real.pi / 2 := by
    rw [Fin.sum_univ_succAbove _ a₀, sum_eq_zero fun i _ => if_neg (hne _ (Fin.succAbove_ne a₀ i)).ne',
      add_zero]
    split_ifs
    · exact le_rfl
    · positivity
  have hev := hlim.eventually (eventually_gt_nhds
    (show (0 : ℝ) < (Real.pi - ∑ a, if x = C.τ a then Real.pi / 2 else 0) - ∑ _a : Fin 4, (0 : ℝ) by
      simp; linarith [Real.pi_pos]))
  obtain ⟨y, hy, hy'⟩ := (hev.and (eventually_nhdsWithin_of_forall fun b (hb : b ∈ Set.Ioi 0) => hb)
    ).exists
  exact ⟨y, hy', by rw [slope_eq (hd y) hy']; exact hy⟩

end MarkConfig

end QuantumGroup.SixJAsymptotic
