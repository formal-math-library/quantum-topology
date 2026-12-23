/-
The modes of a curve from its bidifferential and the shape of `dx`.
-/
import Canon.Lemmas.TopologicalRecursion.Local.LoopEquation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# The modes of a curve with one ramification point

Let `κ / dx` be `α / (z - a) + β + γ (z - a)` near the ramification point `a`, so that it is
rational with the pole `a` alone and of order at most one at infinity, and let the even Taylor
coefficients of the bidifferential with one point at `a` be the coefficients of `R`.  The
differential of the functional `d + 1` is minus the derivative of that of `d` times `κ / dx`, so
all have the expansions of the modes moved by `R`.  The exponential of an odd series is unitary.

## Main results

* `TopologicalRecursion.Local.IsLocalFrame.hasModes`: the expansions.
* `TopologicalRecursion.Local.IsExpSeries.isUnitarySeries`: unitarity.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Filter
open scoped Topology

/-- The exponential of an odd series times its reflection is `1`. -/
theorem IsExpSeries.isUnitarySeries {a r : ℕ → ℂ} (h : IsExpSeries a r) : IsUnitarySeries r := by
  classical
  set f : PowerSeries ℂ := PowerSeries.mk r with hf
  set g : PowerSeries ℂ := PowerSeries.mk fun m => (-1) ^ m * r m with hg
  set A : PowerSeries ℂ := PowerSeries.mk fun L => ((L : ℂ) + 1) * a (L + 1) with hA
  have h1 : PowerSeries.derivative ℂ f = A * f := by
    ext m
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
        PowerSeries.coeff i A * PowerSeries.coeff j f]
    simp only [hf, hA, PowerSeries.coeff_mk]
    rw [mul_comm, h.succ m]
  have h2 : PowerSeries.derivative ℂ g = -(A * g) := by
    ext m
    rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
        PowerSeries.coeff i A * PowerSeries.coeff j g]
    simp only [hg, hA, PowerSeries.coeff_mk]
    rw [mul_comm, mul_left_comm, h.succ m, pow_succ, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun L hL => ?_
    rcases Nat.even_or_odd (L + 1) with he | ho
    · simp [h.even _ he]
    · have hLe : Even L := by
        rcases Nat.even_or_odd L with h' | h'
        · exact h'
        · exact absurd h'.add_one (Nat.not_even_iff_odd.2 ho)
      have hsign : ((-1 : ℂ) ^ m) = (-1) ^ (m - L) := by
        rw [show m = m - L + L by have := Finset.mem_range.1 hL; omega, pow_add, hLe.neg_one_pow,
          mul_one, Nat.add_sub_cancel]
      rw [hsign]
      ring
  have hfg : f * g = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, Derivation.map_one_eq_zero]
      ring
    · simp [hf, hg, h.zero]
  intro M
  have hM := congrArg (PowerSeries.coeff M) hfg
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
      PowerSeries.coeff i f * PowerSeries.coeff j g, ← Finset.sum_range_reflect] at hM
  rw [← hM]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := Finset.mem_range.1 hm
  simp only [hf, hg, PowerSeries.coeff_mk, show M + 1 - 1 - m = M - m by omega,
    show M - (M - m) = m by omega]
  ring

/-- The recursion of the numbers of the modes. -/
theorem modeNum_succ (i : ℤ) : modeNum (i + 1) = (2 * (i : ℂ) + 3) * modeNum i := by
  rcases lt_trichotomy i (-1) with hi | rfl | hi
  · obtain ⟨J, rfl⟩ : ∃ J : ℕ, i = -2 - J := ⟨(-2 - i).toNat, by omega⟩
    rw [modeNum, modeNum, if_neg (by omega), if_neg (by omega),
      show (-1 - (-2 - (J : ℤ) + 1)).toNat = J by omega,
      show (-1 - (-2 - (J : ℤ))).toNat = J + 1 by omega, Finset.prod_range_succ, pow_succ]
    have hne : ∏ p ∈ Finset.range J, (2 * (p : ℂ) + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p _ => by exact_mod_cast Nat.succ_ne_zero (2 * p)
    have hJ : (2 * (J : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * J)
    push_cast
    field_simp
    ring
  · rw [show (-1 : ℤ) + 1 = 0 from rfl, modeNum_zero, modeNum_neg_one]
    norm_num
  · obtain ⟨J, rfl⟩ : ∃ J : ℕ, i = J := ⟨i.toNat, by omega⟩
    rw [modeNum, modeNum, if_pos (by omega), if_pos (by omega), Int.toNat_natCast,
      show ((J : ℤ) + 1).toNat = J + 1 by omega, Finset.prod_range_succ _ (J + 1)]
    push_cast
    ring

/-- An equality of punctured germs is one of germs at nearby points. -/
theorem eventually_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝[≠] (0 : ℂ)] g) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), f =ᶠ[𝓝 ζ] g := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 h).eventually_nhds,
    self_mem_nhdsWithin] with ζ h1 (hζ : ζ ≠ 0)
  filter_upwards [h1, isOpen_ne.mem_nhds hζ] with x h2 h3 using h2 h3

/-- The derivative of a mode over `ζ`. -/
theorem hasDerivAt_modePoly_div (r : ℕ → ℂ) (Λ : ℕ) (i : ℤ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun x => modePoly r Λ i x / x) (-modePoly r Λ (i + 1) ζ) ζ := by
  have h : HasDerivAt (fun x => ∑ m ∈ Finset.range Λ,
      r m * modeNum (i - m) * x ^ (2 * ((m : ℤ) - i) - 3)) (-modePoly r Λ (i + 1) ζ) ζ := by
    rw [modePoly, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun m _ => ?_
    refine ((hasDerivAt_zpow (2 * ((m : ℤ) - i) - 3) ζ (Or.inl hζ)).const_mul
      (r m * modeNum (i - m))).congr_deriv ?_
    rw [show i + 1 - (m : ℤ) = i - m + 1 by ring, modeNum_succ,
      show 2 * ((m : ℤ) - (i + 1)) - 2 = 2 * ((m : ℤ) - i) - 3 - 1 by ring]
    push_cast
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hζ] with x (hx : x ≠ 0)
  rw [modePoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_div_assoc, show 2 * ((m : ℤ) - i) - 3 = 2 * ((m : ℤ) - i) - 2 - 1 by ring,
    zpow_sub_one₀ hx, div_eq_mul_inv]

/-- The expansion of the next mode. -/
theorem IsExpanded.deriv_div {L : ℕ} {η P P' F : ℂ → ℂ} (h : IsExpanded (L + 2) η P)
    (hP : ∀ ζ ≠ 0, HasDerivAt (fun x => P x / x) (-P' ζ) ζ)
    (hF : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F ζ ∧ F ζ = η ζ / ζ) :
    IsExpanded L (fun ζ => -deriv F ζ) P' := by
  obtain ⟨o, ho, ho0, hoe⟩ := h.exists_odd
  obtain ⟨k, hk, hke⟩ := h.1
  have hFn := tendsto_neg_nhdsNE.eventually hF
  have hneg : ∀ {ζ : ℂ}, DifferentiableAt ℂ F (-ζ) →
      HasDerivAt (fun x => F (-x)) (-deriv F (-ζ)) ζ := fun hd => by
    simpa [Function.comp_def] using hd.hasDerivAt.scomp _ (hasDerivAt_neg _)
  refine ⟨⟨fun ζ => -(((L : ℂ) + 1) * k ζ + ζ * deriv k ζ),
    ((analyticAt_const.fun_mul hk).fun_add (analyticAt_id.fun_mul hk.deriv)).fun_neg, ?_⟩,
    fun ζ => -deriv (dslope o 0) ζ, (analyticAt_dslope_self ho).deriv.fun_neg, ?_⟩
  · have he : (fun ζ => (F ζ - F (-ζ)) / 2) =ᶠ[𝓝[≠] 0] fun ζ => P ζ / ζ + ζ ^ (L + 1) * k ζ := by
      filter_upwards [hF, hFn, hke, self_mem_nhdsWithin] with ζ h1 h2 h3 (hζ : ζ ≠ 0)
      rw [h1.2, h2.2]
      simp only [evenPart] at h3
      field_simp
      linear_combination 2 * h3
    filter_upwards [eventually_eventuallyEq he, hF, hFn, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hk.eventually_analyticAt] with ζ h1 h2 h3 (hζ : ζ ≠ 0) h4
    have hl := (h2.1.hasDerivAt.fun_sub (hneg h3.1)).div_const 2
    have hr := (hP ζ hζ).fun_add
      (((hasDerivAt_id ζ).fun_pow (L + 1)).fun_mul h4.differentiableAt.hasDerivAt)
    have e := hl.unique (hr.congr_of_eventuallyEq h1)
    simp only [evenPart]
    push_cast [Nat.add_sub_cancel, pow_succ, id_eq] at e
    linear_combination -e
  · have he : (fun ζ => F ζ + F (-ζ)) =ᶠ[𝓝[≠] 0] dslope o 0 := by
      filter_upwards [hF, hFn, hoe, self_mem_nhdsWithin] with ζ h1 h2 h3 (hζ : ζ ≠ 0)
      rw [dslope_of_ne _ hζ, slope_def_field, ho0, h1.2, h2.2, sub_zero, sub_zero, div_neg,
        ← h3, sub_div]
      ring
    filter_upwards [eventually_eventuallyEq he, hF, hFn,
      mem_nhdsWithin_of_mem_nhds (analyticAt_dslope_self ho).eventually_analyticAt]
      with ζ h1 h2 h3 h4
    have e := (h2.1.hasDerivAt.fun_add (hneg h3.1)).unique
      (h4.differentiableAt.hasDerivAt.congr_of_eventuallyEq h1)
    linear_combination -e

namespace IsLocalFrame

variable {dx dy σ : ℂ → ℂ} {a κ : ℂ} {ρ τ : ℂ → ℂ} {r : ℕ → ℂ}
  (hF : IsLocalFrame dx dy σ a ρ τ κ)
include hF

/-- The differential of the functional `0`. -/
theorem movedTest_zero_pointTest (hr0 : r 0 = 1) {p : ℂ} (hp : p ≠ a) :
    movedTest r τ 0 (pointTest p) = deriv τ 0 * ((p - a) ^ 2)⁻¹ := by
  have h1 : AnalyticAt ℂ (pointTest p) (τ 0) := by
    rw [hF.inv_zero]
    exact analyticAt_pointTest hp
  simp [movedTest, modeTest, modeNum, taylorCoeff, hr0, deriv_comp 0 h1.differentiableAt
    hF.analyticAt_inv.differentiableAt, deriv_pointTest, hF.inv_zero]
  ring

/-- **The differentials of the moved functionals have the expansions of the moved modes** when
`κ / dx` is rational with one pole and the bidifferential has the coefficients of `R`. -/
theorem hasModes (hr0 : r 0 = 1) {α β γ : ℂ}
    (hdx : ∀ᶠ z in 𝓝[≠] a, κ / dx z = α / (z - a) + β + γ * (z - a))
    (hprop : ∀ m : ℕ, taylorCoeff 0 (2 * m) (fun ζ => deriv τ 0 * deriv τ ζ / dslope τ 0 ζ ^ 2) =
      r m * modeNum (-m)) : HasModes r τ := by
  classical
  suffices h : ∀ d : ℕ, (∃ Q : Polynomial ℂ, ∀ p ≠ a,
      movedTest r τ d (pointTest p) = (p - a)⁻¹ * Q.eval (p - a)⁻¹) ∧
      ∀ L Λ : ℕ, L + 2 * d + 2 ≤ 2 * Λ →
        IsExpanded L (pull τ fun p => movedTest r τ d (pointTest p)) (modePoly r Λ d) from
    ⟨fun d => ((h d).2 0 (d + 1) (by omega)).2, fun d L Λ hL => ((h d).2 L Λ hL).1⟩
  intro d
  induction d with
  | zero =>
    refine ⟨⟨Polynomial.C (deriv τ 0) * Polynomial.X, fun p hp => ?_⟩, fun L Λ hL => ?_⟩
    · rw [hF.movedTest_zero_pointTest hr0 hp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, ← inv_pow]
      ring
    set h : ℂ → ℂ := fun ζ => deriv τ 0 * deriv τ ζ / dslope τ 0 ζ ^ 2 with hh
    have hne : dslope τ 0 0 ≠ 0 := by simpa [dslope_same] using hF.deriv_inv_ne
    have han : AnalyticAt ℂ h 0 :=
      (analyticAt_const.fun_mul hF.analyticAt_inv.deriv).fun_div
        ((analyticAt_dslope_self hF.analyticAt_inv).fun_pow 2) (pow_ne_zero 2 hne)
    have hu : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
        pull τ (fun p => movedTest r τ 0 (pointTest p)) ζ = h ζ / ζ ^ 2 := by
      filter_upwards [hF.tendsto_inv_ne self_mem_nhdsWithin, self_mem_nhdsWithin]
        with ζ (hζa : τ ζ ≠ a) (hζ : ζ ≠ 0)
      simp only [pull, hF.movedTest_zero_pointTest hr0 hζa, hh, dslope_of_ne _ hζ,
        slope_def_field, hF.inv_zero, sub_zero]
      have := sub_ne_zero.2 hζa
      field_simp
    obtain ⟨A, -, t, ht, ht0, hte⟩ := hF.vanishesAt_diagonal
    refine ⟨?_, fun ζ => t ζ - t (-ζ), ht.fun_sub (AnalyticAt.fun_comp (by rwa [neg_zero])
      analyticAt_id.neg), ?_⟩
    · obtain ⟨k, hk, hke⟩ := exists_evenPart_eq_sum han Λ
      refine ⟨fun ζ => ζ ^ (2 * Λ - 2 - L) * k ζ, (analyticAt_id.pow _).fun_mul hk, ?_⟩
      filter_upwards [hu, tendsto_neg_nhdsNE.eventually hu, self_mem_nhdsWithin]
        with ζ h1 h2 (hζ : ζ ≠ 0)
      have hsum : modePoly r Λ 0 ζ * ζ ^ 2 =
          ∑ J ∈ Finset.range Λ, taylorCoeff 0 (2 * J) h * ζ ^ (2 * J) := by
        rw [modePoly, Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [hprop J, mul_assoc, ← zpow_natCast ζ 2, ← zpow_add₀ hζ, ← zpow_natCast ζ (2 * J)]
        simp
      have hk' := hke ζ
      rw [← hsum, show 2 * Λ = 2 + L + (2 * Λ - 2 - L) by omega, pow_add, pow_add] at hk'
      simp only [evenPart, h1, h2, neg_sq] at hk' ⊢
      rw [Nat.cast_zero]
      field_simp
      linear_combination 2 * hk'
    · filter_upwards [hte, tendsto_neg_nhdsNE.eventually hte, hu,
        tendsto_neg_nhdsNE.eventually hu, hF.tendsto_inv_ne self_mem_nhdsWithin,
        (hF.tendsto_inv_ne.comp tendsto_neg_nhdsNE) self_mem_nhdsWithin]
        with ζ h1 h2 _ _ (h5 : τ ζ ≠ a) (h6 : τ (-ζ) ≠ a)
      simp only [pull, hF.movedTest_zero_pointTest hr0 h5, hF.movedTest_zero_pointTest hr0 h6,
        ← h1, ← h2, neg_sq]
      ring
  | succ d ih =>
    obtain ⟨⟨Q, hQ⟩, hexp⟩ := ih
    set S : Polynomial ℂ :=
      (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ) * Q
      with hS
    set Q' : Polynomial ℂ := Polynomial.X * Polynomial.derivative S with hQ'
    set w : ℂ → ℂ := fun p => (p - a)⁻¹ * Q'.eval (p - a)⁻¹ with hw
    set F : ℂ → ℂ := fun ζ => S.eval (τ ζ - a)⁻¹ with hFdef
    have hτd : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasDerivAt F (-pull τ w ζ) ζ := by
      filter_upwards [hF.tendsto_inv_ne self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds hF.analyticAt_inv.eventually_analyticAt]
        with ζ (hζ : τ ζ ≠ a) hd
      have h1 := (hd.differentiableAt.hasDerivAt.sub_const a).fun_inv (sub_ne_zero.2 hζ)
      have h2 := (S.hasDerivAt (τ ζ - a)⁻¹).comp ζ h1
      refine h2.congr_deriv ?_
      simp only [pull, hw, hQ', Polynomial.eval_mul, Polynomial.eval_X]
      field_simp
    have hFη : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F ζ ∧
        F ζ = pull τ (fun p => movedTest r τ d (pointTest p)) ζ / ζ := by
      filter_upwards [hτd, hF.tendsto_inv_ne self_mem_nhdsWithin,
        hF.tendsto_inv_ne.eventually hdx, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds hF.coord_inv,
        mem_nhdsWithin_of_mem_nhds (hF.tendsto_inv.eventually hF.dx_eq),
        mem_nhdsWithin_of_mem_nhds hF.eventually_deriv_mul]
        with ζ h1 (h2 : τ ζ ≠ a) h3 (hζ : ζ ≠ 0) h5 h6 h7
      refine ⟨h1.differentiableAt, ?_⟩
      have hne := sub_ne_zero.2 h2
      have hd' : deriv ρ (τ ζ) ≠ 0 := left_ne_zero_of_mul (h7.trans_ne one_ne_zero)
      have hκ := hF.scale_ne
      have hfac : deriv τ ζ / ζ = α / (τ ζ - a) + β + γ * (τ ζ - a) := by
        rw [← h3, h6, h5, eq_div_iff (mul_ne_zero (mul_ne_zero hκ hζ) hd')]
        field_simp
        linear_combination h7
      rw [pull, hQ _ h2, mul_div_assoc, hfac]
      simp only [hFdef, hS, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      field_simp
    have hpull : (fun ζ => -deriv F ζ) =ᶠ[𝓝[≠] 0] pull τ w := by
      filter_upwards [hτd] with ζ h1
      rw [h1.deriv, neg_neg]
    have hwx : ∀ L Λ : ℕ, L + 2 * (d + 1) + 2 ≤ 2 * Λ →
        IsExpanded L (pull τ w) (modePoly r Λ ((d : ℤ) + 1)) := fun L Λ hL =>
      ((hexp (L + 2) Λ (by omega)).deriv_div
        (fun ζ hζ => hasDerivAt_modePoly_div r Λ d hζ) hFη).congr hpull
    have hwm : MeromorphicAt w a := by
      have h1 : MeromorphicAt (fun p : ℂ => (p - a)⁻¹) a :=
        ((MeromorphicAt.id a).fun_sub (MeromorphicAt.const a a)).fun_inv
      simp only [hw, Polynomial.eval_eq_sum_range]
      exact h1.fun_mul (MeromorphicAt.fun_sum fun i _ =>
        (MeromorphicAt.const _ a).fun_mul (h1.fun_pow i))
    have hwan : ∀ p ∉ ({a} : Finset ℂ), AnalyticAt ℂ w p := fun p hp => by
      have h1 : AnalyticAt ℂ (fun p : ℂ => (p - a)⁻¹) p :=
        (analyticAt_id.fun_sub analyticAt_const).fun_inv
          (sub_ne_zero.2 (by simpa using hp))
      simp only [hw, Polynomial.eval_eq_sum_range]
      exact h1.fun_mul (Finset.analyticAt_fun_sum _ fun i _ =>
        analyticAt_const.fun_mul (h1.fun_pow i))
    have hw0 : Tendsto w (cocompact ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun p : ℂ => (p - a)⁻¹) (cocompact ℂ) (𝓝 0) := by
        have h2 : Tendsto (fun p : ℂ => p - a) (cocompact ℂ) (cocompact ℂ) :=
          (Homeomorph.addRight (-a)).toCocompactMap.cocompact_tendsto'.congr fun p =>
            (sub_eq_add_neg p a).symm
        exact (tendsto_inv₀_cobounded.mono_left
          (by rw [Metric.cobounded_eq_cocompact])).comp h2
      simpa [hw] using h1.mul ((Q'.continuous.tendsto 0).comp h1)
    have hval : ∀ p ≠ a, w p = movedTest r τ (d + 1) (pointTest p) := by
      intro p hp
      have h := eq_sum_residue_div_sub hwan (fun b hb => by rwa [Finset.mem_singleton.1 hb]) hw0
        (p := p) (by simpa using hp)
      rw [h, Finset.sum_singleton, show (fun z => w z / (p - z)) = fun z => pointTest p z * w z
        from funext fun z => by rw [pointTest, div_eq_inv_mul]]
      refine hF.residue_mul_of_mode (analyticAt_pointTest hp) hwm
        (hwx 0 (d + 1 + 1) (by omega)).2 ?_
      simpa using (hwx 0 (d + 1 + 1) (by omega)).1
    refine ⟨⟨Q', fun p hp => (hval p hp).symm⟩, fun L Λ hL => ?_⟩
    have := (hwx L Λ hL).congr (f' := pull τ fun p => movedTest r τ (d + 1) (pointTest p)) (by
      filter_upwards [hF.tendsto_inv_ne self_mem_nhdsWithin] with ζ (hζ : τ ζ ≠ a)
      simp only [pull, hval _ hζ])
    exact_mod_cast this

end IsLocalFrame

end TopologicalRecursion.Local
