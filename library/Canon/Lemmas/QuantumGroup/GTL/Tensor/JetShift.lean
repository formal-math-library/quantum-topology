/-
Moving a commuting family of operators past the partial fractions of a current.
-/
import Canon.Lemmas.QuantumGroup.GTL.Exchange

/-!
# Moving past partial fractions by the Taylor coefficients of a function

`Moves ι x K p u F` says that `u` moves past the coefficients `x l` of the powers of `(u - p)⁻¹` of
a current by multiplication with the Taylor coefficients at `p` of `F`.  Products and limits of
such operators move likewise, and the exponential of an operator whose commutators are given by
the coefficients of `h` moves by those of `exp h`.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {B : Type*} [NormedCommRing B]
  [NormedAlgebra ℂ B] {ι : B →ₐ[ℂ] A} {x : ℕ → A} {K : ℕ} {p : ℂ}

/-- `u x_l = ∑_n x_(l+n) F_n u`, where `F_n` are the Taylor coefficients of `F` at `p`. -/
def Moves (ι : B →ₐ[ℂ] A) (x : ℕ → A) (K : ℕ) (p : ℂ) (u : B) (F : ℂ → B) : Prop :=
  ∀ l, ι u * x l = ∑ n ∈ range K, x (l + n) * ι (jet F p n * u)

/-- The coefficients of a product, under vanishing beyond the order. -/
theorem sum_mul_jet_mul (hx : ∀ l, K ≤ l → x l = 0) {F G : ℂ → B} (hF : AnalyticAt ℂ F p)
    (hG : AnalyticAt ℂ G p) (b : B) (l : ℕ) :
    ∑ n ∈ range K, ∑ m ∈ range K, x (l + n + m) * ι (jet F p m * (jet G p n * b)) =
      ∑ n ∈ range K, x (l + n) * ι (jet (fun z => F z * G z) p n * b) := by
  rw [sum_comm]
  calc ∑ m ∈ range K, ∑ n ∈ range K, x (l + n + m) * ι (jet F p m * (jet G p n * b))
      = ∑ m ∈ range K, ∑ n ∈ range (K - m), x (l + n + m) * ι (jet F p m * (jet G p n * b)) :=
        sum_congr rfl fun m _ => (sum_subset (range_mono (Nat.sub_le K m)) fun n _ hn => by
          rw [hx _ (by simp only [mem_range, not_lt] at hn; omega), zero_mul]).symm
    _ = _ := by
        rw [← sum_range_diag_flip K
          (fun m n => x (l + n + m) * ι (jet F p m * (jet G p n * b)))]
        refine sum_congr rfl fun N _ => ?_
        rw [jet_mul hF hG, sum_mul, map_sum, mul_sum]
        refine sum_congr rfl fun m hm => ?_
        rw [mul_assoc, show l + (N - m) + m = l + N by simp only [mem_range] at hm; omega]

/-- The unit moves by the constant `1`. -/
theorem Moves.one (hx : ∀ l, K ≤ l → x l = 0) : Moves ι x K p 1 fun _ => 1 := by
  intro l
  rw [map_one, one_mul]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [hx l l.zero_le]
  rw [sum_eq_single_of_mem 0 (mem_range.2 hK) fun n _ hn => by simp [jet_const, hn]]
  simp

/-- **A product moves by the product.** -/
theorem Moves.mul (hx : ∀ l, K ≤ l → x l = 0) {u v : B} {F G : ℂ → B} (hu : Moves ι x K p u F)
    (hv : Moves ι x K p v G) (hF : AnalyticAt ℂ F p) (hG : AnalyticAt ℂ G p) :
    Moves ι x K p (u * v) fun z => F z * G z := by
  intro l
  rw [← sum_mul_jet_mul hx hF hG, map_mul, mul_assoc, hv, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_assoc, hu, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_assoc, ← map_mul]
  congr 2
  ring

/-- A function with the same germ moves likewise. -/
theorem Moves.congr {u : B} {F G : ℂ → B} (hu : Moves ι x K p u F) (h : F =ᶠ[𝓝 p] G) :
    Moves ι x K p u G :=
  fun l => (hu l).trans (sum_congr rfl fun n _ => by rw [jet_congr h n])

variable [FiniteDimensional ℂ B]

/-- **A limit moves by the limit.** -/
theorem Moves.tendsto {u : ℕ → B} {F : ℕ → ℂ → B} {v : B} {G : ℂ → B}
    (h : ∀ᶠ N in atTop, Moves ι x K p (u N) (F N)) (hu : Tendsto u atTop (𝓝 v))
    (hF : ∀ n < K, Tendsto (fun N => jet (F N) p n) atTop (𝓝 (jet G p n))) :
    Moves ι x K p v G := by
  intro l
  have hι : Continuous ι := ι.toLinearMap.continuous_of_finiteDimensional
  refine tendsto_nhds_unique (((hι.tendsto _).comp hu).mul_const (x l)) ?_
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun n hn =>
    ((hι.tendsto _).comp ((hF n (mem_range.1 hn)).mul hu)).const_mul (x (l + n)))
  filter_upwards [h] with N hN using (hN l).symm

/-- **The exponential moves by the exponential** of the function whose coefficients give the
commutators. -/
theorem Moves.exp [CompleteSpace B] (hx : ∀ l, K ≤ l → x l = 0) {Λ : B} {h : ℂ → B} {U : Set ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hh : ∀ z ∈ U, AnalyticAt ℂ h z)
    (hc : ∀ l, ι Λ * x l = x l * ι Λ + ∑ n ∈ range K, x (l + n) * ι (jet h p n)) :
    Moves ι x K p (NormedSpace.exp Λ) fun z => NormedSpace.exp (h z) := by
  have hG : ∀ z ∈ U, AnalyticAt ℂ (fun z => Λ + h z) z := fun z hz =>
    analyticAt_const.add (hh z hz)
  have hpow : ∀ N l, ι (Λ ^ N) * x l =
      ∑ n ∈ range K, x (l + n) * ι (jet (fun z => (Λ + h z) ^ N) p n) := by
    intro N
    induction N with
    | zero =>
      intro l
      have := Moves.one (ι := ι) (p := p) hx l
      simpa using this
    | succ N ih =>
      intro l
      have hP : AnalyticAt ℂ (fun z => (Λ + h z) ^ N) p := (hG p hp).fun_pow N
      rw [pow_succ', map_mul, mul_assoc, ih, mul_sum]
      simp only [pow_succ']
      rw [sum_congr rfl fun n _ => by rw [← mul_assoc, hc, add_mul, sum_mul], sum_add_distrib]
      calc ∑ n ∈ range K, x (l + n) * ι Λ * ι (jet (fun z => (Λ + h z) ^ N) p n) +
            ∑ n ∈ range K, ∑ m ∈ range K,
              x (l + n + m) * ι (jet h p m) * ι (jet (fun z => (Λ + h z) ^ N) p n)
          = ∑ n ∈ range K, x (l + n) * ι (jet (fun z => Λ * (Λ + h z) ^ N) p n) +
            ∑ n ∈ range K, x (l + n) *
              ι (jet (fun z => h z * (Λ + h z) ^ N) p n * 1) := by
            rw [← sum_mul_jet_mul hx (hh p hp) hP 1 l]
            congr 1
            · refine sum_congr rfl fun n _ => ?_
              rw [show (fun z => Λ * (Λ + h z) ^ N) = fun z =>
                  ContinuousLinearMap.mul ℂ B Λ ((Λ + h z) ^ N) from rfl, jet_clm _ hP,
                mul_assoc, ← map_mul]
              rfl
            · simp only [mul_assoc, ← map_mul, mul_one]
        _ = _ := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun n _ => ?_
            rw [mul_one, ← mul_add, ← map_add,
              ← jet_add (f := fun z => Λ * (Λ + h z) ^ N) (g := fun z => h z * (Λ + h z) ^ N)
                (analyticAt_const.mul hP) ((hh p hp).mul hP)]
            congr 3
            funext z
            ring
  set S : ℕ → ℂ → B := fun N z => ∑ k ∈ range N, (k.factorial : ℂ)⁻¹ • (Λ + h z) ^ k with hS
  have hSa : ∀ N, ∀ z ∈ U, AnalyticAt ℂ (S N) z := fun N z hz =>
    Finset.analyticAt_fun_sum _ fun k _ => ((hG z hz).fun_pow k).fun_const_smul
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p hp
  obtain ⟨M, hM⟩ := (isCompact_closedBall p (r / 2)).exists_bound_of_continuousOn
    (f := fun z => Λ + h z) fun z hz =>
      (hG z (hrU (Metric.closedBall_subset_ball (half_lt_self hr) hz))).continuousAt.continuousWithinAt
  have hunif : TendstoUniformlyOn S (fun z => NormedSpace.exp (Λ + h z)) atTop
      (Metric.ball p (r / 2)) := by
    have he : (fun z => NormedSpace.exp (Λ + h z)) =
        fun z => ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (Λ + h z) ^ k := by
      funext z
      rw [NormedSpace.exp_eq_tsum ℂ]
    rw [he]
    refine tendstoUniformlyOn_tsum_nat
      (u := fun k => (k.factorial : ℝ)⁻¹ * (max 1 ‖(1 : B)‖ * max M 0 ^ k)) ?_ fun k z hz => ?_
    · exact ((Real.summable_pow_div_factorial (max M 0)).mul_left (max 1 ‖(1 : B)‖)).congr
        fun k => by ring
    · rw [norm_smul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (norm_pow_le' _ hk).trans ((pow_le_pow_left₀ (norm_nonneg _)
          ((hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)) k).trans
          (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
  have hjet : ∀ n, Tendsto (fun N => jet (S N) p n) atTop
      (𝓝 (jet (fun z => NormedSpace.exp (Λ + h z)) p n)) := fun n =>
    tendsto_jet Metric.isOpen_ball hunif.tendstoLocallyUniformlyOn
      (fun N z hz => hSa N z (hrU (Metric.ball_subset_ball (half_le_self hr.le) hz)))
      (Metric.mem_ball_self (half_pos hr)) n
  intro l
  have hι : Continuous ι := ι.toLinearMap.continuous_of_finiteDimensional
  have h1 : Tendsto (fun N => ι (∑ k ∈ range N, (k.factorial : ℂ)⁻¹ • Λ ^ k) * x l) atTop
      (𝓝 (ι (NormedSpace.exp Λ) * x l)) :=
    (((hι.tendsto _).comp
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Λ).tendsto_sum_nat)).mul_const _
  have h2 : Tendsto (fun N => ∑ n ∈ range K, x (l + n) * ι (jet (S N) p n)) atTop
      (𝓝 (∑ n ∈ range K, x (l + n) * ι (jet (fun z => NormedSpace.exp (Λ + h z)) p n))) :=
    tendsto_finsetSum _ fun n _ => ((hι.tendsto _).comp (hjet n)).const_mul _
  rw [tendsto_nhds_unique h1 (h2.congr fun N => ?_)]
  · refine sum_congr rfl fun n _ => ?_
    let := NormedAlgebra.restrictScalars ℚ ℂ B
    rw [show (fun z => NormedSpace.exp (Λ + h z)) = fun z =>
        ContinuousLinearMap.mul ℂ B (NormedSpace.exp Λ) (NormedSpace.exp (h z)) from
      funext fun z => NormedSpace.exp_add,
      jet_clm (f := fun z => NormedSpace.exp (h z)) _
        ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (hh p hp)),
      ContinuousLinearMap.mul_apply', mul_comm]
  · simp only [hS, map_sum, map_smul, sum_mul, smul_mul_assoc, hpow, smul_sum, ← mul_smul_comm]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum]
    congr 1
    rw [jet_sum _ fun k _ => ((hG p hp).fun_pow k).fun_const_smul, map_sum]
    exact sum_congr rfl fun k _ => by rw [jet_smul ((hG p hp).fun_pow k), map_smul]

end QuantumGroup.GTL
