/-
The signed count of the zeros and poles of a continuous function on a rectangle.
-/
import Canon.Lemmas.Topology.RectangleWinding

/-!
# The argument principle on a rectangle for continuous functions

A continuous function without zeros on a rectangle less finitely many inner points has at each of
these an index `m`: the integer such that the function divided by `(z - p) ^ m` is, up to a
constant, in the slit plane near `p`.  A logarithm continued along the boundary of the rectangle
grows by `2πi` times the sum of the indices.

## Main results

* `Complex.exists_norm_sub_one_le_of_hasFDerivAt`: an orientation preserving derivative gives
  index one.
* `Complex.boundaryIncrement_mul_zpow`: the growth is additive.
* `Complex.boundaryIncrement_sub`: it is `2πi` for `z - p` with `p` inside.
* `Complex.boundaryIncrement_eq_sum_index`: the argument principle.
-/

noncomputable section

open Set Filter Topology

namespace Complex

/-- The growth of a logarithm of a product with a power is the sum of the growths. -/
theorem logIncrement_mul_zpow {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ x ∈ Icc a b, f x ≠ 0)
    (hg : ContinuousOn g (Icc a b)) (hg0 : ∀ x ∈ Icc a b, g x ≠ 0) (m : ℤ) :
    logIncrement (fun x => f x * g x ^ m) a b =
      logIncrement f a b + m * logIncrement g a b := by
  obtain ⟨L, hL, he⟩ := exists_log_Icc hab hf hf0
  obtain ⟨K, hK, hk⟩ := exists_log_Icc hab hg hg0
  rw [logIncrement_eq hab hL he, logIncrement_eq hab hK hk,
    logIncrement_eq (L := fun x => L x + m * K x) hab (hL.add (continuousOn_const.mul hK))
      fun x hx => by rw [exp_add, exp_int_mul, he x hx, hk x hx]]
  ring

/-- The growth of a logarithm depends only on the values on the interval. -/
theorem logIncrement_congr' {f g : ℝ → ℂ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x) :
    logIncrement f a b = logIncrement g a b := by
  have hiff : ∀ L : ℝ → ℂ, (ContinuousOn L (Icc a b) ∧ ∀ x ∈ Icc a b, exp (L x) = f x) =
      (ContinuousOn L (Icc a b) ∧ ∀ x ∈ Icc a b, exp (L x) = g x) := fun L =>
    propext (and_congr_right fun _ => forall₂_congr fun x hx => by rw [h x hx])
  classical
  have key : ∀ P Q : (ℝ → ℂ) → Prop, P = Q →
      (if h : ∃ L, P L then h.choose b - h.choose a else 0) =
        (if h : ∃ L, Q L then h.choose b - h.choose a else 0) := by
    rintro P Q rfl
    rfl
  exact key _ _ (funext hiff)

variable {a b c d : ℝ}

/-- The growth along the boundary of a product with a power is the sum of the growths. -/
theorem boundaryIncrement_mul_zpow {h g : ℝ × ℝ → ℂ} (hab : a ≤ b) (hcd : c ≤ d)
    (hh : ContinuousOn h (rectBoundary a b c d)) (hh0 : ∀ p ∈ rectBoundary a b c d, h p ≠ 0)
    (hg : ContinuousOn g (rectBoundary a b c d)) (hg0 : ∀ p ∈ rectBoundary a b c d, g p ≠ 0)
    (m : ℤ) :
    boundaryIncrement (fun p => h p * g p ^ m) a b c d =
      boundaryIncrement h a b c d + m * boundaryIncrement g a b c d := by
  have hb : MapsTo (fun x => (x, c)) (Icc a b) (rectBoundary a b c d) := fun x hx =>
    ⟨⟨hx, left_mem_Icc.2 hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  have ht : MapsTo (fun x => (x, d)) (Icc a b) (rectBoundary a b c d) := fun x hx =>
    ⟨⟨hx, right_mem_Icc.2 hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  have hl : MapsTo (fun t => (a, t)) (Icc c d) (rectBoundary a b c d) := fun t ht =>
    ⟨⟨left_mem_Icc.2 hab, ht⟩, Or.inl rfl⟩
  have hr : MapsTo (fun t => (b, t)) (Icc c d) (rectBoundary a b c d) := fun t ht =>
    ⟨⟨right_mem_Icc.2 hab, ht⟩, Or.inr (Or.inl rfl)⟩
  have side : ∀ {p q : ℝ} (γ : ℝ → ℝ × ℝ), p ≤ q → Continuous γ →
      MapsTo γ (Icc p q) (rectBoundary a b c d) →
      logIncrement (fun x => h (γ x) * g (γ x) ^ m) p q =
        logIncrement (fun x => h (γ x)) p q + m * logIncrement (fun x => g (γ x)) p q :=
    fun γ hpq hγ hm => logIncrement_mul_zpow hpq (hh.comp hγ.continuousOn hm)
      (fun x hx => hh0 _ (hm hx)) (hg.comp hγ.continuousOn hm) (fun x hx => hg0 _ (hm hx)) m
  simp only [boundaryIncrement]
  rw [side (fun x => (x, c)) hab (by fun_prop) hb, side (fun x => (x, d)) hab (by fun_prop) ht,
    side (fun t => (a, t)) hcd (by fun_prop) hl, side (fun t => (b, t)) hcd (by fun_prop) hr]
  ring

/-- The growth along the boundary depends only on the values there. -/
theorem boundaryIncrement_congr {h g : ℝ × ℝ → ℂ} (hab : a ≤ b) (hcd : c ≤ d)
    (heq : ∀ p ∈ rectBoundary a b c d, h p = g p) :
    boundaryIncrement h a b c d = boundaryIncrement g a b c d := by
  have side : ∀ {p q : ℝ} (γ : ℝ → ℝ × ℝ), MapsTo γ (Icc p q) (rectBoundary a b c d) →
      logIncrement (fun x => h (γ x)) p q = logIncrement (fun x => g (γ x)) p q :=
    fun γ hm => logIncrement_congr' fun x hx => heq _ (hm hx)
  simp only [boundaryIncrement]
  rw [side (fun x => (x, c)) fun x hx =>
      ⟨⟨hx, left_mem_Icc.2 hcd⟩, Or.inr (Or.inr (Or.inl rfl))⟩,
    side (fun x => (x, d)) fun x hx => ⟨⟨hx, right_mem_Icc.2 hcd⟩, Or.inr (Or.inr (Or.inr rfl))⟩,
    side (fun t => (a, t)) fun t ht => ⟨⟨left_mem_Icc.2 hab, ht⟩, Or.inl rfl⟩,
    side (fun t => (b, t)) fun t ht => ⟨⟨right_mem_Icc.2 hab, ht⟩, Or.inr (Or.inl rfl)⟩]

/-- The point of the plane with given coordinates. -/
abbrev ofPair (q : ℝ × ℝ) : ℂ := q.1 + q.2 * I

/-- A point of the boundary of a rectangle is no inner point. -/
theorem ofPair_ne_of_mem_rectBoundary {p : ℂ} (hre : p.re ∈ Ioo a b) (him : p.im ∈ Ioo c d)
    {q : ℝ × ℝ} (hq : q ∈ rectBoundary a b c d) : ofPair q ≠ p := by
  rintro rfl
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hre him
  rcases hq.2 with h | h | h | h <;> linarith [hre.1, hre.2, him.1, him.2]

/-- Around an inner point a logarithm of `z - p` grows by `2πi`. -/
theorem boundaryIncrement_sub {p : ℂ} (hre : p.re ∈ Ioo a b) (him : p.im ∈ Ioo c d) :
    boundaryIncrement (fun q => ofPair q - p) a b c d = 2 * Real.pi * I := by
  have hab : a ≤ b := (hre.1.trans hre.2).le
  have hcd : c ≤ d := (him.1.trans him.2).le
  have hc : ∀ y : ℝ, Continuous fun x : ℝ => (x : ℂ) + y * I - p := fun y => by fun_prop
  have hc' : ∀ x : ℝ, Continuous fun y : ℝ => (x : ℂ) + y * I - p := fun x => by fun_prop
  have hs : ∀ x : ℝ, ((x : ℂ) + c * I - p) ∈ slitPlane ∧ ((x : ℂ) + d * I - p) ∈ slitPlane :=
    fun x => by
      constructor <;> refine mem_slitPlane_iff.2 (Or.inr ?_) <;> simp only [sub_im, add_im,
        ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
      exacts [(sub_neg.2 him.1).ne, (sub_pos.2 him.2).ne']
  have hr : ∀ y : ℝ, ((b : ℂ) + y * I - p) ∈ slitPlane ∧ -((a : ℂ) + y * I - p) ∈ slitPlane :=
    fun y => by
      constructor <;> refine mem_slitPlane_iff.2 (Or.inl ?_) <;> simp
      exacts [hre.2, hre.1]
  rw [boundaryIncrement,
    logIncrement_eq (L := fun x => log ((x : ℂ) + c * I - p)) hab
      ((hc c).continuousOn.clog fun x _ => (hs x).1)
      fun x _ => exp_log (slitPlane_ne_zero (hs x).1),
    logIncrement_eq (L := fun y => log ((b : ℂ) + y * I - p)) hcd
      ((hc' b).continuousOn.clog fun y _ => (hr y).1)
      fun y _ => exp_log (slitPlane_ne_zero (hr y).1),
    logIncrement_eq (L := fun x => log ((x : ℂ) + d * I - p)) hab
      ((hc d).continuousOn.clog fun x _ => (hs x).2)
      fun x _ => exp_log (slitPlane_ne_zero (hs x).2),
    logIncrement_eq (L := fun y => log (-((a : ℂ) + y * I - p)) + Real.pi * I) hcd
      ((((hc' a).neg.continuousOn.clog fun y _ => (hr y).2)).add continuousOn_const)
      fun y _ => by rw [exp_add, exp_log (slitPlane_ne_zero (hr y).2), exp_pi_mul_I]; simp]
  have h1 : log (-((a : ℂ) + d * I - p)) = log ((a : ℂ) + d * I - p) - Real.pi * I := by
    have hi : 0 < ((a : ℂ) + d * I - p).im := by simpa using him.2
    rw [log, log, arg_neg_eq_arg_sub_pi_of_im_pos hi, norm_neg]
    push_cast; ring
  have h2 : log (-((a : ℂ) + c * I - p)) = log ((a : ℂ) + c * I - p) + Real.pi * I := by
    have hi : ((a : ℂ) + c * I - p).im < 0 := by simpa using him.1
    rw [log, log, arg_neg_eq_arg_add_pi_of_im_neg hi, norm_neg]
    push_cast; ring
  simp only [h1, h2]
  ring

/-- A function without zeros on a punctured neighbourhood which is there in the slit plane up to
a constant extends, after a change in any given neighbourhood, over the point without zeros. -/
theorem exists_extension_of_mem_slitPlane {G : ℂ → ℂ} {p κ : ℂ} (hκ : κ ≠ 0)
    {U : Set ℂ} (hU : U ∈ 𝓝 p) (hG : ContinuousOn G (U \ {p}))
    (hs : ∀ z ∈ U \ {p}, κ * G z ∈ slitPlane) :
    ∃ G' : ℂ → ℂ, (∀ z ∉ U, G' z = G z) ∧ (∀ᶠ z in 𝓝 p, G' z = κ⁻¹) ∧
      ∀ s : Set ℂ, ContinuousOn G (s \ {p}) → (∀ z ∈ s \ {p}, G z ≠ 0) →
        ContinuousOn G' s ∧ ∀ z ∈ s, G' z ≠ 0 := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  set χ : ℂ → ℝ := fun z => max 0 (min 1 (2 * ‖z - p‖ / ε - 1)) with hχ
  have hχc : Continuous χ := by fun_prop
  have hχ0 : ∀ z, ‖z - p‖ ≤ ε / 2 → χ z = 0 := fun z hz => by
    have : 2 * ‖z - p‖ / ε ≤ 1 := by rw [div_le_one hε]; linarith
    simp only [hχ]
    rw [max_eq_left]
    exact min_le_of_right_le (by linarith)
  have hχ1 : ∀ z, ε ≤ ‖z - p‖ → χ z = 1 := fun z hz => by
    have : 2 ≤ 2 * ‖z - p‖ / ε := by rw [le_div_iff₀ hε]; linarith
    simp only [hχ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  set G' : ℂ → ℂ := fun z =>
    if ‖z - p‖ ≤ ε / 2 then κ⁻¹ else
      if ‖z - p‖ ≤ ε then κ⁻¹ * exp ((χ z : ℂ) * log (κ * G z)) else G z with hG'
  refine ⟨G', fun z hz => ?_, ?_, fun s hsG hs0 => ⟨?_, fun z hz => ?_⟩⟩
  · have hgt : ε < ‖z - p‖ := lt_of_not_ge fun h => hz (hball (by simpa [dist_eq_norm] using h))
    simp [hG', not_le.2 hgt, not_le.2 ((half_lt_self hε).trans hgt)]
  · filter_upwards [Metric.closedBall_mem_nhds p (half_pos hε)] with z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    simp [hG', hz]
  · -- inside the disc, and off the smaller disc
    set K : Set ℂ := {z | ‖z - p‖ ≤ ε / 2}
    set M : Set ℂ := {z | ε / 2 ≤ ‖z - p‖ ∧ ‖z - p‖ ≤ ε}
    set N : Set ℂ := {z | ε ≤ ‖z - p‖}
    have hK : IsClosed K := isClosed_le (by fun_prop) continuous_const
    have hd : Continuous fun z : ℂ => ‖z - p‖ := by fun_prop
    have hM : IsClosed M := (isClosed_le continuous_const hd).inter
      (isClosed_le hd continuous_const)
    have hN : IsClosed N := isClosed_le continuous_const (by fun_prop)
    have hMp : ∀ z ∈ M, z ≠ p := fun z hz e => by
      have := hz.1
      simp [e] at this
      linarith
    have hMU : ∀ z ∈ M, z ∈ U \ {p} := fun z hz =>
      ⟨hball (by simpa [dist_eq_norm] using hz.2), hMp z hz⟩
    have hexp : ∀ z ∈ M, G' z = κ⁻¹ * exp ((χ z : ℂ) * log (κ * G z)) := fun z hz => by
      by_cases h : ‖z - p‖ ≤ ε / 2
      · simp [hG', h, hχ0 z h]
      · simp [hG', h, hz.2]
    have hout : ∀ z ∈ N, G' z = G z := fun z hz => by
      have hne : ¬ ‖z - p‖ ≤ ε / 2 := fun h => by
        have : ε ≤ ‖z - p‖ := hz
        linarith
      by_cases h : ‖z - p‖ ≤ ε
      · have hzM : z ∈ M := ⟨(not_le.1 hne).le, h⟩
        rw [hexp z hzM, hχ1 z hz, ofReal_one, one_mul,
          exp_log (slitPlane_ne_zero (hs z (hMU z hzM))), inv_mul_cancel_left₀ hκ]
      · simp [hG', hne, h]
    have hcK : ContinuousOn G' K :=
      (continuousOn_const (c := κ⁻¹)).congr fun z hz => by simp [hG', show ‖z - p‖ ≤ ε / 2 from hz]
    have hcM : ContinuousOn G' M := by
      refine ((continuousOn_const (c := κ⁻¹)).mul (continuous_exp.comp_continuousOn
        ((continuous_ofReal.comp hχc).continuousOn.mul
          ((continuousOn_const.mul (hG.mono hMU)).clog fun z hz => hs z (hMU z hz))))).congr ?_
      exact fun z hz => hexp z hz
    have hcKM : ContinuousOn G' (K ∪ M) := hcK.union_of_isClosed hcM hK hM
    have hcN : ContinuousOn G' (N ∩ s) :=
      (hsG.mono fun z hz => ⟨hz.2, fun e => by
        have h := hz.1
        simp [N, show z = p from e] at h
        linarith⟩).congr fun z hz => hout z hz.1
    intro z hz
    rcases lt_or_ge ‖z - p‖ ε with h | h
    · refine ((hcKM z ?_).mono_of_mem_nhdsWithin ?_)
      · by_cases h' : ‖z - p‖ ≤ ε / 2
        exacts [Or.inl h', Or.inr ⟨(not_le.1 h').le, h.le⟩]
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt (f := fun w : ℂ => ‖w - p‖) (by fun_prop)
          continuous_const).mem_nhds h)] with w hw
        by_cases h' : ‖w - p‖ ≤ ε / 2
        exacts [Or.inl h', Or.inr ⟨(not_le.1 h').le, hw.le⟩]
    · rcases h.lt_or_eq with h | h
      · refine (hcN z ⟨h.le, hz⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const
          (show Continuous fun w : ℂ => ‖w - p‖ by fun_prop)).mem_nhds h),
          self_mem_nhdsWithin] with w hw hws using ⟨le_of_lt hw, hws⟩
      · have h1 := hcKM z (Or.inr ⟨by linarith, h.ge⟩)
        have h2 := hcN z ⟨h.le, hz⟩
        refine (h1.union h2).mono fun w hw => ?_
        rcases le_total ε ‖w - p‖ with h' | h'
        · exact Or.inr ⟨h', hw⟩
        · refine Or.inl ?_
          by_cases h'' : ‖w - p‖ ≤ ε / 2
          exacts [Or.inl h'', Or.inr ⟨(not_le.1 h'').le, h'⟩]
  · by_cases h1 : ‖z - p‖ ≤ ε / 2
    · simp [hG', h1, hκ]
    · by_cases h2 : ‖z - p‖ ≤ ε
      · simp [hG', h1, h2, hκ]
      · simp only [hG', h1, h2, if_false]
        exact hs0 z ⟨hz, fun e => h1 (by simp [show z = p from e]; linarith)⟩

/-- Nearness to one up to a constant survives a factor with a limit other than zero. -/
theorem exists_norm_sub_one_le_mul {α : Type*} {l : Filter α} {X f : α → ℂ} {κ y : ℂ} {θ : ℝ}
    (hθ : θ < 1) (hX : ∀ᶠ z in l, ‖κ * X z - 1‖ ≤ θ) (hy : y ≠ 0) (hf : Tendsto f l (𝓝 y)) :
    ∃ κ' : ℂ, ∃ θ' < (1 : ℝ), ∀ᶠ z in l, ‖κ' * (X z * f z) - 1‖ ≤ θ' := by
  refine ⟨κ * y⁻¹, (θ + 1) / 2, by linarith, ?_⟩
  have h1 : Tendsto (fun z => y⁻¹ * f z) l (𝓝 1) := by
    simpa [inv_mul_cancel₀ hy] using hf.const_mul y⁻¹
  filter_upwards [hX, Metric.tendsto_nhds.1 h1 ((1 - θ) / (2 * (|θ| + 1)))
    (div_pos (by linarith) (by positivity))] with z hz hzf
  rw [dist_eq_norm] at hzf
  have hA : ‖κ * X z‖ ≤ |θ| + 1 := by
    calc ‖κ * X z‖ = ‖(κ * X z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖κ * X z - 1‖ + 1 := (norm_add_le _ _).trans (by simp)
      _ ≤ |θ| + 1 := by linarith [le_abs_self θ]
  rw [show κ * y⁻¹ * (X z * f z) - 1 = κ * X z * (y⁻¹ * f z - 1) + (κ * X z - 1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h2 : ‖κ * X z‖ * ‖y⁻¹ * f z - 1‖ ≤ (|θ| + 1) * ((1 - θ) / (2 * (|θ| + 1))) :=
    mul_le_mul hA hzf.le (norm_nonneg _) (by positivity)
  have h3 : (|θ| + 1) * ((1 - θ) / (2 * (|θ| + 1))) = (1 - θ) / 2 := by field_simp
  linarith

/-- Nearness to one up to a constant survives inversion. -/
theorem exists_norm_sub_one_le_inv {α : Type*} {l : Filter α} {X : α → ℂ} {κ : ℂ} {θ : ℝ}
    (hθ : θ < 1) (hX : ∀ᶠ z in l, ‖κ * X z - 1‖ ≤ θ) :
    ∃ κ' : ℂ, ∀ᶠ z in l, ‖κ' * (X z)⁻¹ - 1‖ ≤ θ := by
  refine ⟨(1 - θ ^ 2 : ℝ) * κ⁻¹, hX.mono fun z hz => ?_⟩
  set A := κ * X z with hA
  have hA0 : A ≠ 0 := fun e => by
    rw [e] at hz
    simp at hz
    linarith
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hz
  rw [show ((1 - θ ^ 2 : ℝ) : ℂ) * κ⁻¹ * (X z)⁻¹ - 1 = (((1 - θ ^ 2 : ℝ) : ℂ) - A) / A by
    rw [sub_div, div_self hA0, div_eq_mul_inv, hA, mul_inv]; ring,
    norm_div, div_le_iff₀ (norm_pos_iff.2 hA0),
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hθ0 (norm_nonneg _)), mul_pow,
    Complex.sq_norm, Complex.sq_norm]
  have h2 : normSq (A - 1) ≤ θ ^ 2 := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h3 : 0 ≤ 1 - θ ^ 2 := by nlinarith
  simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im] at h2 ⊢
  nlinarith [mul_nonneg h3 (sub_nonneg.2 h2)]

/-- An orientation preserving derivative gives index one. -/
theorem exists_norm_sub_one_le_of_hasFDerivAt {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z₀ : ℂ}
    (hf : HasFDerivAt f L z₀) (hpos : 0 < ((starRingEnd ℂ) (L 1) * L I).im) :
    ∃ κ : ℂ, ∃ θ < (1 : ℝ), ∀ᶠ z in 𝓝[≠] z₀, ‖κ * ((f z - f z₀) * (z - z₀)⁻¹) - 1‖ ≤ θ := by
  set A : ℂ := (L 1 - I * L I) / 2 with hA
  set B : ℂ := (L 1 + I * L I) / 2 with hB
  have hL : ∀ w, L w = A * w + B * (starRingEnd ℂ) w := fun w => by
    have hw : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.real_smul, Complex.re_add_im]
    have hc : (starRingEnd ℂ) w = w.re - w.im * I := Complex.ext (by simp) (by simp)
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
    rw [hc, hA, hB, Complex.real_smul, Complex.real_smul]
    linear_combination ((L 1 - I * L I) / 2) * Complex.re_add_im w + (w.im : ℂ) * L I * I_sq
  have hlt : ‖B‖ < ‖A‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [hA, hB, Complex.normSq_apply, div_ofNat_re, div_ofNat_im, sub_re, sub_im, add_re,
      add_im, mul_re, mul_im, I_re, I_im]
    simp only [mul_im, conj_re, conj_im] at hpos
    nlinarith
  have hA0 : 0 < ‖A‖ := (norm_nonneg _).trans_lt hlt
  have hr : ‖B‖ / ‖A‖ < 1 := (div_lt_one hA0).2 hlt
  refine ⟨A⁻¹, (‖B‖ / ‖A‖ + 1) / 2, by linarith, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hf.isLittleO.def
    (show (0 : ℝ) < (‖A‖ - ‖B‖) / 2 by linarith)), self_mem_nhdsWithin] with z hz hne
  have hd : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hA0' : A ≠ 0 := norm_pos_iff.1 hA0
  have hne' : z - z₀ ≠ 0 := sub_ne_zero.2 hne
  rw [show A⁻¹ * ((f z - f z₀) * (z - z₀)⁻¹) - 1 =
      ((f z - f z₀ - L (z - z₀)) + B * (starRingEnd ℂ) (z - z₀)) / (A * (z - z₀)) by
    rw [hL (z - z₀)]; field_simp; ring, norm_div, norm_mul, div_le_iff₀ (mul_pos hA0 hd)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_conj]
  calc _ ≤ (‖A‖ - ‖B‖) / 2 * ‖z - z₀‖ + ‖B‖ * ‖z - z₀‖ := add_le_add hz le_rfl
    _ = (‖B‖ / ‖A‖ + 1) / 2 * (‖A‖ * ‖z - z₀‖) := by field_simp; ring

/-- **The argument principle on a rectangle.** -/
theorem boundaryIncrement_eq_sum_index (hab : a ≤ b) (hcd : c ≤ d) (S : Finset ℂ) (m : ℂ → ℤ)
    {F : ℂ → ℂ} (hS : ∀ p ∈ S, p.re ∈ Ioo a b ∧ p.im ∈ Ioo c d)
    (hF : ContinuousOn F ((Icc a b ×ℂ Icc c d) \ S))
    (h0 : ∀ z ∈ (Icc a b ×ℂ Icc c d) \ S, F z ≠ 0)
    (hlog : ∀ p ∈ S, ∃ κ : ℂ, ∃ θ < (1 : ℝ),
      ∀ᶠ z in 𝓝[≠] p, ‖κ * (F z * ((z - p) ^ m p)⁻¹) - 1‖ ≤ θ) :
    boundaryIncrement (fun q => F (ofPair q)) a b c d = (∑ p ∈ S, m p : ℤ) * (2 * Real.pi * I) := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.coe_empty, sdiff_empty] at hF h0
    have hm : MapsTo ofPair (Icc a b ×ˢ Icc c d) (Icc a b ×ℂ Icc c d) := fun q hq =>
      mem_reProdIm.2 ⟨by simpa using hq.1, by simpa using hq.2⟩
    rw [boundaryIncrement_eq_zero (h := fun q => F (ofPair q)) hab hcd
      (hF.comp (by fun_prop : Continuous ofPair).continuousOn hm) fun q hq => h0 _ (hm hq)]
    simp
  | insert p S hp ih =>
    obtain ⟨hpre, hpim⟩ := hS p (Finset.mem_insert_self p S)
    obtain ⟨κ, θ, hθ, hev⟩ := hlog p (Finset.mem_insert_self p S)
    set R : Set ℂ := Icc a b ×ℂ Icc c d
    have hopen : IsOpen ((S : Set ℂ)ᶜ ∩ (re ⁻¹' Ioo a b ∩ im ⁻¹' Ioo c d)) :=
      S.finite_toSet.isClosed.isOpen_compl.inter ((isOpen_Ioo.preimage continuous_re).inter
        (isOpen_Ioo.preimage continuous_im))
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
      (hopen.mem_nhds ⟨hp, hpre, hpim⟩) (eventually_nhdsWithin_iff.1 hev))
    set U := Metric.closedBall p ε
    set G : ℂ → ℂ := fun z => F z * ((z - p) ^ m p)⁻¹ with hG
    have hne : ∀ z, z ≠ p → (z - p) ^ m p ≠ 0 := fun z hz => zpow_ne_zero _ (sub_ne_zero.2 hz)
    have hcz : ContinuousOn (fun z : ℂ => ((z - p) ^ m p)⁻¹) {p}ᶜ :=
      ((continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz =>
        Or.inl (sub_ne_zero.2 hz)).inv₀ fun z hz => hne z hz
    have hGc : ∀ t ⊆ R \ (insert p (S : Set ℂ)), ContinuousOn G t := fun t ht =>
      (hF.mono fun z hz => by simpa using ht hz).mul (hcz.mono fun z hz h =>
        (ht hz).2 (Or.inl h))
    have hsub : U \ {p} ⊆ R \ (insert p (S : Set ℂ)) := fun z hz => by
      have h1 := (hball hz.1).1
      exact ⟨mem_reProdIm.2 ⟨Ioo_subset_Icc_self h1.2.1, Ioo_subset_Icc_self h1.2.2⟩,
        fun h => h.elim hz.2 h1.1⟩
    have hslit : ∀ z ∈ U \ {p}, κ * G z ∈ slitPlane := fun z hz =>
      ball_one_subset_slitPlane (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact ((hball hz.1).2 hz.2).trans_lt hθ)
    have hκ : κ ≠ 0 := fun e => by
      obtain ⟨z, hz, hzp⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (Metric.closedBall_mem_nhds p hε)).and (self_mem_nhdsWithin (s := {p}ᶜ) (a := p))).exists
      exact zero_notMem_slitPlane (by simpa [e] using hslit z ⟨hz, hzp⟩)
    obtain ⟨G', hout, hnear, hmain⟩ := exists_extension_of_mem_slitPlane hκ
      (Metric.closedBall_mem_nhds p hε) (hGc _ hsub) hslit
    have hset : (R \ (S : Set ℂ)) \ {p} ⊆ R \ (insert p (S : Set ℂ)) :=
      fun z hz => ⟨hz.1.1, fun h => h.elim hz.2 hz.1.2⟩
    obtain ⟨hG'c, hG'0⟩ := hmain (R \ (S : Set ℂ)) (hGc _ hset) fun z hz =>
      mul_ne_zero (h0 z (by simpa using hset hz)) (inv_ne_zero (hne z hz.2))
    have hlog' : ∀ p' ∈ S, ∃ κ' : ℂ, ∃ θ' < (1 : ℝ),
        ∀ᶠ z in 𝓝[≠] p', ‖κ' * (G' z * ((z - p') ^ m p')⁻¹) - 1‖ ≤ θ' := fun p' hp' => by
      obtain ⟨κ', θ', hθ', hev'⟩ := hlog p' (Finset.mem_insert_of_mem hp')
      have hp'U : p' ∉ U := fun h => (hball h).1.1 hp'
      have hpp' : p' ≠ p := fun e => hp (e ▸ hp')
      set f : ℂ → ℂ := fun z => ((z - p) ^ m p)⁻¹ with hf
      have hf1 : Tendsto f (𝓝[≠] p') (𝓝 (f p')) :=
        ((hcz.continuousAt (isOpen_compl_singleton.mem_nhds hpp')).mono_left nhdsWithin_le_nhds)
      obtain ⟨κ'', θ'', hθ'', h''⟩ :=
        exists_norm_sub_one_le_mul hθ' hev' (inv_ne_zero (hne _ hpp')) hf1
      refine ⟨κ'', θ'', hθ'', ?_⟩
      filter_upwards [h'', nhdsWithin_le_nhds
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp'U)] with z hz hzU
      rw [hout z hzU]
      convert hz using 4
      simp only [hG, hf]
      ring
    have hih := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) hG'c hG'0 hlog'
    have hbd : ∀ q ∈ rectBoundary a b c d,
        ofPair q ∈ R \ (S : Set ℂ) ∧ ofPair q ∉ U ∧ ofPair q ≠ p := fun q hq => by
      refine ⟨⟨mem_reProdIm.2 ⟨by simpa using hq.1.1, by simpa using hq.1.2⟩, fun h => ?_⟩,
        fun h => ?_, ofPair_ne_of_mem_rectBoundary hpre hpim hq⟩
      · exact ofPair_ne_of_mem_rectBoundary (hS _ (Finset.mem_insert_of_mem h)).1
          (hS _ (Finset.mem_insert_of_mem h)).2 hq rfl
      · exact ofPair_ne_of_mem_rectBoundary (hball h).1.2.1 (hball h).1.2.2 hq rfl
    have key := boundaryIncrement_mul_zpow (h := fun q => G' (ofPair q))
      (g := fun q => ofPair q - p) hab hcd
      (hG'c.comp (by fun_prop : Continuous ofPair).continuousOn fun q hq => (hbd q hq).1)
      (fun q hq => hG'0 _ (hbd q hq).1) (by fun_prop)
      (fun q hq => sub_ne_zero.2 (hbd q hq).2.2) (m p)
    have hcongr : ∀ q ∈ rectBoundary a b c d,
        G' (ofPair q) * (ofPair q - p) ^ m p = F (ofPair q) := fun q hq => by
      rw [hout _ (hbd q hq).2.1, hG]
      exact inv_mul_cancel_right₀ (hne _ (hbd q hq).2.2) _
    rw [boundaryIncrement_congr hab hcd hcongr] at key
    rw [key, hih, boundaryIncrement_sub hpre hpim, Finset.sum_insert hp]
    push_cast
    ring

end Complex
