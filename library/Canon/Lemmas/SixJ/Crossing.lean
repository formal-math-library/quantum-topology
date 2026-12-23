/-
A one-variable sum of arctangents that changes its sign at most once.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# The slope of the exponent of Racah's sum along vertical lines

For seven offsets `P` with `∑ P = x > 0`, at most one of them negative, the function
`y ↦ -2π + ∑ arctan (P / y) - arctan (x / y)` changes its sign at most once on `(0, ∞)`, from
positive to negative.  This rests on the concavity of the sine.
-/

noncomputable section

open Real Set Filter Topology

namespace SixJ

/-- The slope of the exponent of Racah's sum at height `y`, for the offsets `P` and position `x`. -/
def verticalSlope (P : Fin 7 → ℝ) (x y : ℝ) : ℝ :=
  -2 * π + ∑ i, arctan (P i / y) - arctan (x / y)

theorem div_one_add_sq_eq (q : ℝ) : q / (1 + q ^ 2) = sin (2 * arctan q) / 2 := by
  have h : (0 : ℝ) ≤ 1 + q ^ 2 := by positivity
  rw [sin_two_mul, sin_arctan, cos_arctan]
  field_simp
  rw [sq_sqrt h]

/-- Six angles in `[a, π/2]` with sum `a + b` have a larger sum of `sin 2φ` than `a` and `b`. -/
theorem sin_two_mul_add_lt_sum {φ : Fin 6 → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b ≤ π / 2)
    (hφ : ∀ i, a ≤ φ i) (hsum : ∑ i, φ i = a + b) :
    sin (2 * a) + sin (2 * b) < ∑ i, sin (2 * φ i) := by
  set T := b - 5 * a with hT
  have hT' : ∑ i, (φ i - a) = T := by
    simp [Finset.sum_sub_distrib, hsum, hT]
    ring
  have hT0 : 0 ≤ T := hT' ▸ Finset.sum_nonneg fun i _ => sub_nonneg.2 (hφ i)
  have hle : ∀ i, φ i - a ≤ T := fun i =>
    hT' ▸ Finset.single_le_sum (f := fun i => φ i - a) (fun j _ => sub_nonneg.2 (hφ j))
      (Finset.mem_univ i)
  have hsa : 0 < sin (2 * a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have step : 5 * sin (2 * a) + sin (2 * (a + T)) ≤ ∑ i, sin (2 * φ i) := by
    rcases hT0.eq_or_lt with h | h
    · have : ∀ i, φ i = a := fun i => by linarith [hφ i, hle i]
      simp [this, ← h]
      linarith
    · have hc : ∀ i, (1 - (φ i - a) / T) * sin (2 * a) + (φ i - a) / T * sin (2 * (a + T)) ≤
          sin (2 * φ i) := fun i => by
        have w0 : 0 ≤ (φ i - a) / T := div_nonneg (sub_nonneg.2 (hφ i)) h.le
        have w1 : 0 ≤ 1 - (φ i - a) / T := sub_nonneg.2 ((div_le_one h).2 (hle i))
        have := strictConcaveOn_sin_Icc.concaveOn.2 (x := 2 * a) ⟨by linarith, by linarith⟩
          (y := 2 * (a + T)) ⟨by linarith, by linarith⟩ w1 w0 (by ring)
        simp only [smul_eq_mul] at this
        refine this.trans_eq (congrArg sin ?_)
        field_simp
        ring
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun i _ => hc i)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
        ← Finset.sum_div, hT', div_self h.ne']
      norm_num
  have h8 : |sin (8 * a)| < 4 * sin (2 * a) := by
    have e : sin (8 * a) = 4 * sin (2 * a) * cos (2 * a) * cos (4 * a) := by
      rw [show 8 * a = 2 * (4 * a) by ring, sin_two_mul, show 4 * a = 2 * (2 * a) by ring,
        sin_two_mul]
      ring
    have hc : |cos (2 * a)| < 1 := by
      rw [abs_lt]
      constructor
      · have := cos_nonneg_of_mem_Icc (x := 2 * a) ⟨by linarith, by linarith⟩
        linarith
      · simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : 2 * a ≤ π) (by linarith)
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_pos hsa, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc 4 * sin (2 * a) * |cos (2 * a)| * |cos (4 * a)| ≤ 4 * sin (2 * a) * |cos (2 * a)| * 1 := by
          gcongr
          exact abs_cos_le_one _
      _ < 4 * sin (2 * a) * 1 * 1 := by gcongr
      _ = 4 * sin (2 * a) := by ring
  have hb' : sin (2 * b) ≤ sin (2 * (a + T)) + |sin (8 * a)| := by
    have hY : 0 ≤ sin (2 * (a + T)) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [show 2 * b = 2 * (a + T) + 8 * a by rw [hT]; ring, sin_add]
    refine add_le_add (mul_le_of_le_one_right hY (cos_le_one _)) ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  linarith

/-- The six-offset case: one offset is negative. -/
theorem crossing_six {p : Fin 6 → ℝ} {X M : ℝ} (hp : ∀ i, 0 ≤ p i) (hX : 0 < X) (hM : 0 < M)
    (hsum : ∑ i, p i = X + M) (hz : ∑ i, arctan (p i) = 2 * π + arctan X + arctan M) :
    X / (1 + X ^ 2) + M / (1 + M ^ 2) < ∑ i, p i / (1 + p i ^ 2) := by
  wlog hMX : M ≤ X generalizing X M
  · have := this hM hX (by linarith) (by linarith) (le_of_not_ge hMX)
    linarith
  have hle : ∀ i, p i ≤ X := fun i => by
    by_contra h
    have hrest : ∑ j ∈ Finset.univ.erase i, p j < M := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum]
      linarith
    have hj : ∀ j ∈ Finset.univ.erase i, arctan (p j) ≤ arctan M := fun j hj =>
      arctan_mono ((Finset.single_le_sum (fun k _ => hp k) hj).trans hrest.le)
    have := Finset.sum_le_sum hj
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hz, Finset.sum_const] at this
    simp at this
    linarith [arctan_lt_pi_div_two (p i), arctan_lt_pi_div_two M, arctan_mono hMX]
  have key := sin_two_mul_add_lt_sum (φ := fun i => π / 2 - arctan (p i))
    (a := π / 2 - arctan X) (b := π / 2 - arctan M) (by linarith [arctan_lt_pi_div_two X])
    (by linarith [arctan_pos.2 hM]) (fun i => by linarith [arctan_mono (hle i)])
    (by rw [Finset.sum_sub_distrib, hz]; simp; ring)
  have e : ∀ t, sin (2 * (π / 2 - t)) = sin (2 * t) := fun t => by
    rw [show 2 * (π / 2 - t) = π - 2 * t by ring, sin_pi_sub]
  simp only [e] at key
  simp only [div_one_add_sq_eq, ← Finset.sum_div]
  rw [← add_div]
  gcongr

/-- At a zero of the slope the sum of `P / (1 + P²)` exceeds `X / (1 + X²)`. -/
theorem crossing_seven {P : Fin 7 → ℝ} {X : ℝ} (hX : 0 < X) (hsum : ∑ i, P i = X)
    (hneg : ∃ i, ∀ j, j ≠ i → 0 ≤ P j) (hz : ∑ i, arctan (P i) = 2 * π + arctan X) :
    X / (1 + X ^ 2) < ∑ i, P i / (1 + P i ^ 2) := by
  obtain ⟨i, hi⟩ := hneg
  rcases lt_or_ge (P i) 0 with h | h
  · rw [Fin.sum_univ_succAbove _ i] at hsum hz ⊢
    rw [show arctan (P i) = -arctan (-P i) by simp] at hz
    have := crossing_six (fun j => hi _ (i.succAbove_ne j)) hX (neg_pos.2 h) (by linarith)
      (by linarith)
    rw [neg_sq, neg_div] at this
    linarith
  · have hall : ∀ j, 0 ≤ P j := fun j => (eq_or_ne j i).elim (fun e => e ▸ h) (hi j)
    have hle : ∀ j, P j ≤ X := fun j =>
      hsum ▸ Finset.single_le_sum (fun k _ => hall k) (Finset.mem_univ j)
    have hge : ∀ j, P j / (1 + X ^ 2) ≤ P j / (1 + P j ^ 2) := fun j => by
      exact div_le_div_of_nonneg_left (hall j) (by positivity)
        (by linarith [pow_le_pow_left₀ (hall j) (hle j) 2])
    obtain ⟨j, hj, hj'⟩ : ∃ j, 0 < P j ∧ P j < X := by
      by_contra hc
      push Not at hc
      obtain ⟨j, hj⟩ : ∃ j, 0 < P j := by
        by_contra hc'
        push Not at hc'
        linarith [hsum, Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hc' k]
      have hzero : ∀ k, k ≠ j → P k = 0 := fun k hk => by
        have := Finset.add_le_sum (fun k _ => hall k) (Finset.mem_univ j)
            (Finset.mem_univ k) hk.symm
        linarith [hc j hj, hall k, hsum]
      rw [Fintype.sum_eq_single j fun k hk => by rw [hzero k hk, arctan_zero]] at hz
      linarith [arctan_lt_pi_div_two (P j), arctan_pos.2 hX, pi_pos]
    calc X / (1 + X ^ 2) = ∑ k, P k / (1 + X ^ 2) := by rw [← Finset.sum_div, hsum]
      _ < ∑ k, P k / (1 + P k ^ 2) := by
        refine Finset.sum_lt_sum (fun k _ => hge k) ⟨j, Finset.mem_univ j, ?_⟩
        gcongr

variable {P : Fin 7 → ℝ} {x : ℝ}

/-- The derivative of the slope in the height. -/
theorem hasDerivAt_verticalSlope (P : Fin 7 → ℝ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (verticalSlope P x)
      ((∑ i, -((P i / y) / (1 + (P i / y) ^ 2)) + (x / y) / (1 + (x / y) ^ 2)) / y) y := by
  have h : ∀ q : ℝ, HasDerivAt (fun t => arctan (q / t))
      (-((q / y) / (1 + (q / y) ^ 2)) / y) y := fun q => by
    have := ((hasDerivAt_inv hy).const_mul q).arctan
    simp only [← div_eq_mul_inv] at this
    refine this.congr_deriv ?_
    field_simp
  refine (((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h (P i)).const_add (-2 * π)).sub
    (h x)).congr_deriv ?_
  rw [← Finset.sum_div, neg_div, sub_neg_eq_add, ← add_div]

theorem continuousOn_verticalSlope (P : Fin 7 → ℝ) (x : ℝ) :
    ContinuousOn (verticalSlope P x) (Ioi 0) := fun _ hy =>
  (hasDerivAt_verticalSlope P x (ne_of_gt hy)).continuousAt.continuousWithinAt

/-- At a zero the slope decreases. -/
theorem deriv_verticalSlope_neg (hx : 0 < x) (hsum : ∑ i, P i = x)
    (hneg : ∃ i, ∀ j, j ≠ i → 0 ≤ P j) {y : ℝ} (hy : 0 < y) (hz : verticalSlope P x y = 0) :
    deriv (verticalSlope P x) y < 0 := by
  rw [(hasDerivAt_verticalSlope P x hy.ne').deriv]
  refine div_neg_of_neg_of_pos ?_ hy
  have hz' : ∑ i, arctan (P i / y) = 2 * π + arctan (x / y) := by
    rw [verticalSlope] at hz
    linarith
  obtain ⟨i, hi⟩ := hneg
  have := crossing_seven (P := fun i => P i / y) (div_pos hx hy)
    (by rw [← Finset.sum_div, hsum]) ⟨i, fun j hj => div_nonneg (hi j hj) hy.le⟩ hz'
  rw [Finset.sum_neg_distrib]
  linarith

/-- A differentiable function on a half line that decreases at each of its zeros is negative
beyond a zero and positive before it. -/
theorem sign_of_deriv_neg_at_zero {u : ℝ → ℝ} (hd : ∀ y, 0 < y → DifferentiableAt ℝ u y)
    (hz : ∀ y, 0 < y → u y = 0 → deriv u y < 0) {a : ℝ} (ha : 0 < a) (ha0 : u a = 0) :
    (∀ y, a < y → u y < 0) ∧ ∀ y, 0 < y → y < a → 0 < u y := by
  have hloc : ∀ t, 0 < t → u t = 0 → ∀ᶠ y in 𝓝 t, (t < y → u y < 0) ∧ (y < t → 0 < u y) :=
    fun t ht h0 => by
      have hl := hasDerivAt_iff_tendsto_slope.1 (hd t ht).hasDerivAt
      have he := hl.eventually (gt_mem_nhds (hz t ht h0))
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with y hy
      constructor <;> intro hlt
      · have := hy hlt.ne'
        rw [slope_def_field, h0, sub_zero, div_neg_iff] at this
        rcases this with ⟨_, h⟩ | ⟨h, _⟩
        · linarith
        · exact h
      · have := hy hlt.ne
        rw [slope_def_field, h0, sub_zero, div_neg_iff] at this
        rcases this with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · linarith
  have hc : ∀ y, 0 < y → ContinuousAt u y := fun y hy => (hd y hy).continuousAt
  constructor <;> intro y hy
  · by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hloc a ha ha0)
    set b := min (a + δ / 2) y with hb
    have hab : a < b := lt_min (by linarith) hy
    have hub : u b < 0 := (hδ' (y := b) (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left (a + δ / 2) y])).1 hab
    set S := {t ∈ Icc b y | 0 ≤ u t}
    have hu : ContinuousOn u (Icc b y) :=
      fun t ht => (hc t (by linarith [ht.1])).continuousWithinAt
    have hS : IsClosed S := hu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hne : S.Nonempty := ⟨y, ⟨min_le_right _ _, le_rfl⟩, hcon⟩
    have hbd : BddBelow S := ⟨b, fun t ht => ht.1.1⟩
    have hmem := hS.csInf_mem hne hbd
    set t := sInf S
    have hbt : b < t := lt_of_le_of_ne hmem.1.1 fun e => by linarith [hmem.2, e ▸ hub]
    have hleft : ∀ᶠ v in 𝓝[<] t, u v < 0 := by
      filter_upwards [Ioo_mem_nhdsLT hbt] with v hv
      by_contra h
      linarith [hv.2, csInf_le hbd (⟨⟨hv.1.le, hv.2.le.trans hmem.1.2⟩, not_lt.1 h⟩ : v ∈ S)]
    have ht0 : u t = 0 := le_antisymm (le_of_tendsto ((hc t (by linarith)).tendsto.mono_left
      nhdsWithin_le_nhds) (hleft.mono fun _ h => h.le)) hmem.2
    obtain ⟨v, hv1, hv2, hv3⟩ := (hleft.and (((hloc t (by linarith) ht0).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    linarith [hv2.2 hv3]
  · intro hya
    by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hloc a ha ha0)
    set b := max (a - δ / 2) y with hb
    have hab : b < a := max_lt (by linarith) hya
    have hub : 0 < u b := (hδ' (y := b) (by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith [le_max_left (a - δ / 2) y])).2 hab
    set S := {t ∈ Icc y b | u t ≤ 0}
    have hu : ContinuousOn u (Icc y b) :=
      fun t ht => (hc t (by linarith [ht.1])).continuousWithinAt
    have hS : IsClosed S := hu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hne : S.Nonempty := ⟨y, ⟨le_rfl, le_max_right _ _⟩, hcon⟩
    have hbd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
    have hmem := hS.csSup_mem hne hbd
    set t := sSup S
    have hbt : t < b := lt_of_le_of_ne hmem.1.2 fun e => by linarith [hmem.2, e ▸ hub]
    have htpos : 0 < t := hy.trans_le hmem.1.1
    have hright : ∀ᶠ v in 𝓝[>] t, 0 < u v := by
      filter_upwards [Ioo_mem_nhdsGT hbt] with v hv
      by_contra h
      linarith [hv.1, le_csSup hbd (⟨⟨hmem.1.1.trans hv.1.le, hv.2.le⟩, not_lt.1 h⟩ : v ∈ S)]
    have ht0 : u t = 0 := le_antisymm hmem.2 (ge_of_tendsto ((hc t htpos).tendsto.mono_left
      nhdsWithin_le_nhds) (hright.mono fun _ h => h.le))
    obtain ⟨v, hv1, hv2, hv3⟩ := (hright.and (((hloc t htpos ht0).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    linarith [hv2.1 hv3]

/-- The slope changes its sign at most once, from positive to negative. -/
theorem verticalSlope_sign (hx : 0 < x) (hsum : ∑ i, P i = x)
    (hneg : ∃ i, ∀ j, j ≠ i → 0 ≤ P j) {a : ℝ} (ha : 0 < a) (hz : verticalSlope P x a = 0) :
    (∀ y, a < y → verticalSlope P x y < 0) ∧ ∀ y, 0 < y → y < a → 0 < verticalSlope P x y :=
  sign_of_deriv_neg_at_zero
    (fun _ hy => (hasDerivAt_verticalSlope P x hy.ne').differentiableAt)
    (fun _ hy h => deriv_verticalSlope_neg hx hsum hneg hy h) ha hz

/-- If one offset vanishes and another is not positive, the slope is negative everywhere. -/
theorem verticalSlope_neg_of_two (hx : 0 < x) (hsum : ∑ i, P i = x) {i₀ i₁ : Fin 7} (hne : i₀ ≠ i₁)
    (h₀ : P i₀ = 0) (h₁ : P i₁ ≤ 0) {y : ℝ} (hy : 0 < y) :
    verticalSlope P x y < 0 := by
  by_contra hcon
  push Not at hcon
  rw [verticalSlope] at hcon
  have hge : ∀ j, j ≠ i₀ → j ≠ i₁ → x ≤ P j ∧ -P i₁ ≤ P j := by
    intro j hj0 hj1
    have hcard : (((Finset.univ.erase i₀).erase i₁).erase j).card = 4 := by
      simp [Finset.card_erase_of_mem, hne.symm, hj0, hj1]
    have hmax := Finset.sum_le_card_nsmul (((Finset.univ.erase i₀).erase i₁).erase j)
      (fun k => arctan (P k / y)) (π / 2) fun k _ => (arctan_lt_pi_div_two _).le
    rw [hcard, Finset.sum_erase_eq_sub (by simp [hj0, hj1]),
      Finset.sum_erase_eq_sub (by simp [hne.symm]), Finset.sum_erase_eq_sub (Finset.mem_univ _),
      h₀, zero_div, arctan_zero] at hmax
    simp at hmax
    have hX : 0 ≤ arctan (x / y) := arctan_nonneg.2 (div_nonneg hx.le hy.le)
    have hM : arctan (P i₁ / y) ≤ 0 := by
      simpa using arctan_mono (div_nonpos_of_nonpos_of_nonneg h₁ hy.le)
    constructor
    · exact (div_le_div_iff_of_pos_right hy).1 (arctan_le_arctan_iff.1 (by linarith))
    · refine (div_le_div_iff_of_pos_right hy).1 (arctan_le_arctan_iff.1 ?_)
      rw [neg_div, arctan_neg]
      linarith
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin 7), s = (Finset.univ.erase i₀).erase i₁ := ⟨_, rfl⟩
  have hscard : s.card = 5 := by simp [hs, Finset.card_erase_of_mem, hne.symm]
  have hlow := Finset.card_nsmul_le_sum s P (max x (-P i₁)) fun k hk => by
    rw [hs] at hk
    simp at hk
    exact max_le (hge k hk.2 hk.1).1 (hge k hk.2 hk.1).2
  rw [hscard, hs, Finset.sum_erase_eq_sub (by simp [hne.symm]),
    Finset.sum_erase_eq_sub (Finset.mem_univ _), hsum, h₀] at hlow
  simp at hlow
  linarith [le_max_left x (-P i₁), le_max_right x (-P i₁)]

end SixJ
