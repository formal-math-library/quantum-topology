import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ClusterPt

/-!
# A hyperbolic translation of the unit disc, and closures of orbits inside the unit ball

Facts on the Möbius map `z ↦ (3z + 1) / (z + 3)` of the unit disc of `ℂ` and on sequences inside
the open unit ball of a normed group, stated without any hyperbolic vocabulary. They feed the tests
of the limit set of a group of hyperbolic isometries.
-/

open Filter Topology

namespace PoincareBall

/-- A point outside a set is an accumulation point of the set exactly when it lies in its
closure. -/
theorem accPt_principal_iff_mem_closure {X : Type*} [TopologicalSpace X] {p : X} {C : Set X}
    (hp : p ∉ C) : AccPt p (𝓟 C) ↔ p ∈ closure C := by
  rw [accPt_principal_iff_nhdsWithin, mem_closure_iff_nhdsWithin_neBot,
    Set.sdiff_singleton_eq_self hp]

/-- Two families `a`, `b` of points of the open unit ball with
`‖a i - b i‖² = C (1 - ‖a i‖²)(1 - ‖b i‖²)` for a constant `C` have the same closure points on the
unit sphere. -/
theorem mem_closure_range_of_norm_sub_sq_eq {ι E : Type*} [NormedAddCommGroup E] {a b : ι → E}
    {C : ℝ} (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ i, ‖b i‖ < 1)
    (h : ∀ i, ‖a i - b i‖ ^ 2 = C * ((1 - ‖a i‖ ^ 2) * (1 - ‖b i‖ ^ 2)))
    {p : E} (hp : ‖p‖ = 1) (hpa : p ∈ closure (Set.range a)) : p ∈ closure (Set.range b) := by
  rw [Metric.mem_closure_range_iff] at hpa ⊢
  intro ε hε
  obtain ⟨i₀, -⟩ := hpa 1 one_pos
  have hpos : ∀ i, 0 < (1 - ‖a i‖ ^ 2) * (1 - ‖b i‖ ^ 2) := fun i =>
    mul_pos (by nlinarith [norm_nonneg (a i), ha i]) (by nlinarith [norm_nonneg (b i), hb i])
  have hC : 0 ≤ C := by
    by_contra hC
    have := h i₀
    nlinarith [sq_nonneg ‖a i₀ - b i₀‖, hpos i₀]
  set η : ℝ := min (ε / 2) (ε ^ 2 / (8 * C + 8)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨i, hi⟩ := hpa η hη0
  refine ⟨i, ?_⟩
  have h1 : 1 - ‖a i‖ ≤ dist p (a i) := by
    rw [dist_eq_norm, ← hp]
    exact (norm_sub_norm_le p (a i))
  have h2 : ‖a i - b i‖ ^ 2 ≤ 2 * C * η := by
    rw [h i]
    have hb1 : 1 - ‖b i‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖b i‖]
    have hb0 : 0 < 1 - ‖b i‖ ^ 2 := by nlinarith [norm_nonneg (b i), hb i]
    have ha1 : 1 - ‖a i‖ ^ 2 ≤ 2 * η := by nlinarith [norm_nonneg (a i), ha i]
    have ha0 : 0 < 1 - ‖a i‖ ^ 2 := by nlinarith [norm_nonneg (a i), ha i]
    calc C * ((1 - ‖a i‖ ^ 2) * (1 - ‖b i‖ ^ 2)) ≤ C * ((1 - ‖a i‖ ^ 2) * 1) := by gcongr
      _ ≤ C * (2 * η * 1) := by gcongr
      _ = 2 * C * η := by ring
  have h3 : 2 * C * η < (ε / 2) ^ 2 := by
    have : η ≤ ε ^ 2 / (8 * C + 8) := min_le_right _ _
    have h8 : 0 < 8 * C + 8 := by positivity
    calc 2 * C * η ≤ 2 * C * (ε ^ 2 / (8 * C + 8)) := by gcongr
      _ = ε ^ 2 * (2 * C / (8 * C + 8)) := by ring
      _ < ε ^ 2 * (1 / 4) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        rw [div_lt_iff₀ h8]
        linarith
      _ = (ε / 2) ^ 2 := by ring
  have h4 : ‖a i - b i‖ < ε / 2 := by
    have := lt_of_le_of_lt h2 h3
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  calc dist p (b i) ≤ dist p (a i) + dist (a i) (b i) := dist_triangle _ _ _
    _ < η + ε / 2 := by rw [dist_eq_norm (a i)]; exact add_lt_add hi h4
    _ ≤ ε / 2 + ε / 2 := by gcongr; exact min_le_left _ _
    _ = ε := by ring

/-- The Möbius map `z ↦ (3z + 1) / (z + 3)` of the unit disc. -/
noncomputable def discTranslation (z : ℂ) : ℂ := (3 * z + 1) / (z + 3)

/-- The Möbius map `z ↦ (3z - 1) / (3 - z)`, inverse to `discTranslation` on the unit disc. -/
noncomputable def discTranslationInv (z : ℂ) : ℂ := (3 * z - 1) / (3 - z)

/-- For `z` in the open unit disc the number `z + 3` is not zero. -/
theorem add_three_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : z + 3 ≠ 0 := by
  intro h
  have : z = -3 := eq_neg_of_add_eq_zero_left h
  rw [this] at hz
  norm_num at hz

/-- For `z` in the open unit disc the number `3 - z` is not zero. -/
theorem three_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 3 - z ≠ 0 := by
  intro h
  have : z = 3 := (sub_eq_zero.1 h).symm
  rw [this] at hz
  norm_num at hz

/-- For `z` in the open unit disc, `1 - ‖discTranslation z‖ ^ 2 = 8 (1 - ‖z‖ ^ 2) / ‖z + 3‖ ^ 2`. -/
theorem one_sub_norm_sq_discTranslation {z : ℂ} (hz : ‖z‖ < 1) :
    1 - ‖discTranslation z‖ ^ 2 = 8 * (1 - ‖z‖ ^ 2) / ‖z + 3‖ ^ 2 := by
  have h3 : ‖z + 3‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (add_three_ne_zero hz))
  rw [discTranslation, norm_div, div_pow, eq_div_iff h3, sub_mul, one_mul, div_mul_cancel₀ _ h3]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im]
  ring

/-- For `z` in the open unit disc, `1 - ‖discTranslationInv z‖ ^ 2 = 8 (1 - ‖z‖ ^ 2) / ‖3 - z‖ ^ 2`.
-/
theorem one_sub_norm_sq_discTranslationInv {z : ℂ} (hz : ‖z‖ < 1) :
    1 - ‖discTranslationInv z‖ ^ 2 = 8 * (1 - ‖z‖ ^ 2) / ‖3 - z‖ ^ 2 := by
  have h3 : ‖3 - z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (three_sub_ne_zero hz))
  rw [discTranslationInv, norm_div, div_pow, eq_div_iff h3, sub_mul, one_mul, div_mul_cancel₀ _ h3]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.sub_im, Complex.mul_im, Complex.one_re, Complex.one_im]
  ring

/-- `discTranslation` maps the open unit disc into itself. -/
theorem norm_discTranslation_lt_one {z : ℂ} (hz : ‖z‖ < 1) : ‖discTranslation z‖ < 1 := by
  have h := one_sub_norm_sq_discTranslation hz
  have h3 : 0 < ‖z + 3‖ ^ 2 := by
    have := norm_pos_iff.2 (add_three_ne_zero hz)
    positivity
  have hpos : 0 < 8 * (1 - ‖z‖ ^ 2) / ‖z + 3‖ ^ 2 :=
    div_pos (by nlinarith [norm_nonneg z]) h3
  nlinarith [norm_nonneg (discTranslation z)]

/-- `discTranslationInv` maps the open unit disc into itself. -/
theorem norm_discTranslationInv_lt_one {z : ℂ} (hz : ‖z‖ < 1) : ‖discTranslationInv z‖ < 1 := by
  have h := one_sub_norm_sq_discTranslationInv hz
  have h3 : 0 < ‖3 - z‖ ^ 2 := by
    have := norm_pos_iff.2 (three_sub_ne_zero hz)
    positivity
  have hpos : 0 < 8 * (1 - ‖z‖ ^ 2) / ‖3 - z‖ ^ 2 :=
    div_pos (by nlinarith [norm_nonneg z]) h3
  nlinarith [norm_nonneg (discTranslationInv z)]

/-- On the open unit disc `discTranslationInv` undoes `discTranslation`. -/
theorem discTranslationInv_discTranslation {z : ℂ} (hz : ‖z‖ < 1) :
    discTranslationInv (discTranslation z) = z := by
  have h := add_three_ne_zero hz
  have h' := three_sub_ne_zero (norm_discTranslation_lt_one hz)
  rw [discTranslation] at h' ⊢
  rw [discTranslationInv, div_eq_iff h']
  field_simp
  ring

/-- On the open unit disc `discTranslation` undoes `discTranslationInv`. -/
theorem discTranslation_discTranslationInv {z : ℂ} (hz : ‖z‖ < 1) :
    discTranslation (discTranslationInv z) = z := by
  have h := three_sub_ne_zero hz
  have h' := add_three_ne_zero (norm_discTranslationInv_lt_one hz)
  rw [discTranslationInv] at h' ⊢
  rw [discTranslation, div_eq_iff h']
  field_simp
  ring

/-- `discTranslation` preserves the quantity `‖z - w‖² / ((1 - ‖z‖²)(1 - ‖w‖²))` on the open unit
disc. -/
theorem norm_sub_sq_div_discTranslation {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖discTranslation z - discTranslation w‖ ^ 2 /
        ((1 - ‖discTranslation z‖ ^ 2) * (1 - ‖discTranslation w‖ ^ 2)) =
      ‖z - w‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  have hz3 := add_three_ne_zero hz
  have hw3 := add_three_ne_zero hw
  have hsub : discTranslation z - discTranslation w = 8 * (z - w) / ((z + 3) * (w + 3)) := by
    rw [discTranslation, discTranslation]
    field_simp
    ring
  have hz0 : (1 - ‖z‖ ^ 2) ≠ 0 := by nlinarith [norm_nonneg z]
  have hw0 : (1 - ‖w‖ ^ 2) ≠ 0 := by nlinarith [norm_nonneg w]
  have nz3 : ‖z + 3‖ ≠ 0 := norm_ne_zero_iff.2 hz3
  have nw3 : ‖w + 3‖ ≠ 0 := norm_ne_zero_iff.2 hw3
  rw [one_sub_norm_sq_discTranslation hz, one_sub_norm_sq_discTranslation hw, hsub, norm_div,
    norm_mul, norm_mul, Complex.norm_ofNat]
  field_simp

/-- For `t + 1 ≠ 0` the map `discTranslation` sends `(t - 1) / (t + 1)` to `(2 t - 1) / (2 t + 1)`.
-/
theorem discTranslation_sub_one_div {t : ℂ} (h : t + 1 ≠ 0) :
    discTranslation ((t - 1) / (t + 1)) = (2 * t - 1) / (2 * t + 1) := by
  have h3 : (t - 1) / (t + 1) + 3 = 2 * (2 * t + 1) / (t + 1) := by field_simp; ring
  have h4 : 3 * ((t - 1) / (t + 1)) + 1 = 2 * (2 * t - 1) / (t + 1) := by field_simp; ring
  rw [discTranslation, h3, h4, div_div_div_cancel_right₀ h, mul_div_mul_left _ _ two_ne_zero]

/-- For `t + 1 ≠ 0` the map `discTranslationInv` sends `-((t - 1) / (t + 1))` to `-((2 t - 1) / (2 t
+ 1))`. -/
theorem discTranslationInv_neg_sub_one_div {t : ℂ} (h : t + 1 ≠ 0) :
    discTranslationInv (-((t - 1) / (t + 1))) = -((2 * t - 1) / (2 * t + 1)) := by
  have h3 : 3 - (-((t - 1) / (t + 1))) = 2 * (2 * t + 1) / (t + 1) := by field_simp; ring
  have h4 : 3 * (-((t - 1) / (t + 1))) - 1 = 2 * (-(2 * t - 1)) / (t + 1) := by
    field_simp; ring
  rw [discTranslationInv, h3, h4, div_div_div_cancel_right₀ h, mul_div_mul_left _ _ two_ne_zero,
    neg_div]

/-- The complex number `2 ^ k + 1` is not zero. -/
theorem two_pow_add_one_ne_zero (k : ℕ) : (2 : ℂ) ^ k + 1 ≠ 0 := by
  have : ((2 : ℂ) ^ k + 1) = (((2 : ℝ) ^ k + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_ne_zero]
  positivity

/-- The orbit of `0` under the iterates of `discTranslation`. -/
theorem iterate_discTranslation_zero (k : ℕ) :
    discTranslation^[k] 0 = (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k + 1) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast
    rw [discTranslation_sub_one_div (two_pow_add_one_ne_zero k), pow_succ, mul_comm]

/-- The orbit of `0` under the iterates of `discTranslationInv`. -/
theorem iterate_discTranslationInv_zero (k : ℕ) :
    discTranslationInv^[k] 0 = ((-(((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k + 1)) : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast
    rw [discTranslationInv_neg_sub_one_div (two_pow_add_one_ne_zero k), pow_succ, mul_comm]

/-- The `k`-th iterate of `discTranslation` at `0` has norm `(2 ^ k - 1) / (2 ^ k + 1)`. -/
theorem norm_iterate_discTranslation_zero (k : ℕ) :
    ‖discTranslation^[k] 0‖ = ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k + 1) := by
  rw [iterate_discTranslation_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (by positivity)

/-- The `k`-th iterate of `discTranslationInv` at `0` has norm `(2 ^ k - 1) / (2 ^ k + 1)`. -/
theorem norm_iterate_discTranslationInv_zero (k : ℕ) :
    ‖discTranslationInv^[k] 0‖ = ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k + 1) := by
  rw [iterate_discTranslationInv_zero, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg]
  exact div_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (by positivity)

/-- Given `r < 1`, the numbers `(2 ^ k - 1) / (2 ^ k + 1)` exceed `r` from some `k` on. -/
theorem exists_forall_lt_two_pow_sub_div {r : ℝ} (hr : r < 1) :
    ∃ N : ℕ, ∀ k, N ≤ k → r < ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k + 1) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((1 + r) / (1 - r)) one_lt_two
  refine ⟨N, fun k hk => ?_⟩
  have h2 : (2 : ℝ) ^ N ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
  have h1 : 0 < 1 - r := by linarith
  rw [div_lt_iff₀ h1] at hN
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- The sequence `(2 ^ k - 1) / (2 ^ k + 1)` tends to `1`. -/
theorem tendsto_two_pow_sub_div :
    Tendsto (fun k : ℕ => ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k + 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (1 : ℝ) - 2 / ((2 : ℝ) ^ k + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
  rw [sub_zero] at h
  refine h.congr fun k => ?_
  have : (2 : ℝ) ^ k + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The iterates of `discTranslation` at `0` tend to `1`. -/
theorem tendsto_iterate_discTranslation_zero :
    Tendsto (fun k : ℕ => discTranslation^[k] 0) atTop (𝓝 1) := by
  simp_rw [iterate_discTranslation_zero]
  exact_mod_cast (Complex.continuous_ofReal.tendsto 1).comp tendsto_two_pow_sub_div

/-- The iterates of `discTranslationInv` at `0` tend to `-1`. -/
theorem tendsto_iterate_discTranslationInv_zero :
    Tendsto (fun k : ℕ => discTranslationInv^[k] 0) atTop (𝓝 (-1)) := by
  simp_rw [iterate_discTranslationInv_zero]
  have := (Complex.continuous_ofReal.tendsto (-1)).comp tendsto_two_pow_sub_div.neg
  exact_mod_cast this

/-- A complex number of norm `1` with vanishing imaginary part is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_im_eq_zero {p : ℂ} (hp : ‖p‖ = 1) (him : p.im = 0) :
    p = 1 ∨ p = -1 := by
  have h : p.re ^ 2 = 1 := by
    have := Complex.sq_norm p
    rw [hp, Complex.normSq_apply, him] at this
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (one_pow 2).symm) with h | h
  · exact Or.inl (Complex.ext (by simp [h]) (by simp [him]))
  · exact Or.inr (Complex.ext (by simp [h]) (by simp [him]))

end PoincareBall
