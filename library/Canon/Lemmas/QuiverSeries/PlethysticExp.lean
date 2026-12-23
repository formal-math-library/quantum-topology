/-
Plethystic exponentials: logarithmic derivative, existence, uniqueness and integrality.
-/
import Canon.KnotsQuivers.PlethysticExponential
import Canon.Lemmas.QuiverSeries.Plethystic
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Plethystic exponentials and substitution of multiples of one variable

The logarithmic derivative of `exp G` is `euler G`; hence in characteristic zero a series with
constant term one is the plethystic exponential of exactly one family vanishing at zero, and for
a motivic series this family consists of integer Laurent polynomials. The substitution
`x_i ↦ c_i x` commutes with the exponential.
-/

noncomputable section

namespace QuiverSeries

open Finset KnotsQuivers

variable {σ K : Type*}

section Exp

open MvPowerSeries

/-- Modulo a tail ideal a substitution in a series of one variable is a finite sum of powers. -/
theorem subst_sub_sum_mem_tail {A : Type*} [CommRing A] {G : MvPowerSeries σ A}
    (hG : constantCoeff G = 0) (f : PowerSeries A) (n : ℕ) :
    f.subst G - ∑ k ∈ range n, C (PowerSeries.coeff k f) * G ^ k ∈ tail n := by
  intro e he
  rw [map_sub, sub_eq_zero, map_sum,
    PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset _ (s := range n)]
  · exact sum_congr rfl fun k _ => by rw [coeff_C_mul, smul_eq_mul]
  · intro k hk
    contrapose! hk
    simp only [coe_range, Set.mem_Iio, not_lt] at hk
    simp [pow_mem_tail hG k e (by omega)]

/-- The chain rule of the Euler operator. -/
theorem euler_subst {A : Type*} [CommRing A] {G : MvPowerSeries σ A}
    (hG : constantCoeff G = 0) (f : PowerSeries A) :
    euler (f.subst G) = (PowerSeries.derivative A f).subst G * euler G := by
  refine eq_of_forall_sub_mem_tail fun n => ?_
  have h₁ := euler_mem_tail (subst_sub_sum_mem_tail hG f (n + 1))
  have h₂ := Ideal.mul_mem_right (euler G) (tail n)
    (subst_sub_sum_mem_tail hG (PowerSeries.derivative A f) n)
  rw [map_sub] at h₁
  have h₁' : euler (f.subst G) - euler (∑ k ∈ range (n + 1), C (PowerSeries.coeff k f) * G ^ k) ∈
      tail n := fun d hd => h₁ d (hd.trans_le n.le_succ)
  have e : euler (∑ k ∈ range (n + 1), C (PowerSeries.coeff k f) * G ^ k) =
      (∑ k ∈ range n, C (PowerSeries.coeff k (PowerSeries.derivative A f)) * G ^ k) * euler G := by
    rw [map_sum, sum_range_succ', sum_mul]
    simp only [euler_mul, euler_C, zero_mul, zero_add, pow_zero, euler_one, mul_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [euler_pow, PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one]
    push_cast
    ring
  rw [e] at h₁'
  convert Ideal.sub_mem _ h₁' h₂ using 1
  ring

variable [Field K] [CharZero K]

/-- The exponential of a series without constant term has constant term one. -/
theorem constantCoeff_exp_subst {G : MvPowerSeries σ K} (hG : constantCoeff G = 0) :
    constantCoeff ((PowerSeries.exp K).subst G) = 1 := by
  have h := subst_sub_sum_mem_tail hG (PowerSeries.exp K) 1
  rw [mem_tail_one, map_sub, sum_range_one, pow_zero, mul_one, constantCoeff_C,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, sub_eq_zero] at h
  exact h

/-- The logarithmic derivative of an exponential. -/
theorem logDeriv_exp_subst {G : MvPowerSeries σ K} (hG : constantCoeff G = 0) :
    logDeriv ((PowerSeries.exp K).subst G) = euler G :=
  logDeriv_eq_of_mul (constantCoeff_exp_subst hG)
    (by rw [euler_subst hG, PowerSeries.derivative_exp, mul_comm])

/-- In characteristic zero only constants are killed by the Euler operator. -/
theorem eq_C_of_euler_eq_zero {F : MvPowerSeries σ K} (h : euler F = 0) :
    F = C (constantCoeff F) := by
  classical
  ext d
  rw [coeff_C]
  split_ifs with hd
  · subst hd; rw [coeff_zero_eq_constantCoeff_apply]
  · have := congrArg (coeff d) h
    rw [coeff_euler, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left
      (Nat.cast_ne_zero.mpr fun h0 => hd ((Finsupp.degree_eq_zero_iff d).mp h0))

/-- Two series with constant term one and the same logarithmic derivative are equal. -/
theorem eq_of_logDeriv_eq {F F' : MvPowerSeries σ K} (hF : constantCoeff F = 1)
    (hF' : constantCoeff F' = 1) (h : logDeriv F = logDeriv F') : F = F' := by
  have hi : constantCoeff (inv1 F') = 1 := by simp [inv1]
  have e : logDeriv (F * inv1 F') = 0 := by
    rw [logDeriv_mul hF hi, h, ← logDeriv_mul hF' hi, mul_inv1 hF', logDeriv_one]
  have e' := eq_C_of_euler_eq_zero (F := F * inv1 F')
    (by rw [← logDeriv_mul_self (show constantCoeff (F * inv1 F') = 1 by simp [hF, hi]), e,
      zero_mul])
  rw [show constantCoeff (F * inv1 F') = 1 by simp [hF, hi], map_one] at e'
  calc F = F * (F' * inv1 F') := by rw [mul_inv1 hF', mul_one]
    _ = F * inv1 F' * F' := by ring
    _ = F' := by rw [e', one_mul]

/-- The exponential of series without constant term is injective. -/
theorem exp_subst_injective {G G' : MvPowerSeries σ K} (hG : constantCoeff G = 0)
    (hG' : constantCoeff G' = 0)
    (h : (PowerSeries.exp K).subst G = (PowerSeries.exp K).subst G') : G = G' := by
  have e := congrArg logDeriv h
  rw [logDeriv_exp_subst hG, logDeriv_exp_subst hG', ← sub_eq_zero, ← map_sub] at e
  rw [← sub_eq_zero, eq_C_of_euler_eq_zero e, map_sub, hG, hG', sub_zero, map_zero]

/-- Every series with constant term one is an exponential. -/
theorem exists_exp_subst_eq {F : MvPowerSeries σ K} (hF : constantCoeff F = 1) :
    ∃ G : MvPowerSeries σ K, constantCoeff G = 0 ∧ (PowerSeries.exp K).subst G = F := by
  let G : MvPowerSeries σ K := fun d => coeff d (logDeriv F) / (d.degree : K)
  have hc : ∀ d, coeff d G = coeff d (logDeriv F) / (d.degree : K) := fun d => rfl
  have hG : constantCoeff G = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]; simp
  refine ⟨G, hG, eq_of_logDeriv_eq (constantCoeff_exp_subst hG) hF ?_⟩
  rw [logDeriv_exp_subst hG]
  ext d
  rw [coeff_euler, hc]
  rcases eq_or_ne d 0 with rfl | hd
  · simp [logDeriv, constantCoeff_euler]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr fun h0 => hd ((Finsupp.degree_eq_zero_iff d).mp h0))]

end Exp

section Plethysm

variable [Field K] {ψ : ℕ → K →+* K} {q : K}

/-- The plethystic sum of a family has no constant term. -/
theorem constantCoeff_plethysticSum (f : (σ →₀ ℕ) → K) :
    MvPowerSeries.constantCoeff (plethysticSum ψ q f) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change plethysticSum ψ q f 0 = 0
  simp [plethysticSum]

open scoped Classical in
/-- The plethystic sum splits into the term `s = 1` and the rest. -/
theorem coeff_plethysticSum (hψ1 : ∀ x, ψ 1 x = x) (f : (σ →₀ ℕ) → K) {n : σ →₀ ℕ} (hn : n ≠ 0) :
    MvPowerSeries.coeff n (plethysticSum ψ q f) = f n / (q⁻¹ - q) +
      ∑ s ∈ Icc 2 n.degree with ∀ i, s ∣ n i,
        (s : K)⁻¹ * ψ s (f (n.mapRange (· / s) (Nat.zero_div s))) / ((q ^ s)⁻¹ - q ^ s) := by
  have h1 : 1 ≤ n.degree :=
    Nat.one_le_iff_ne_zero.mpr fun h0 => hn ((Finsupp.degree_eq_zero_iff n).mp h0)
  change plethysticSum ψ q f n = _
  have hI : Icc 1 n.degree = insert 1 (Icc 2 n.degree) := by ext; simp; omega
  rw [plethysticSum, sum_filter, hI, sum_insert (by simp), sum_filter]
  simp [hψ1, show n.mapRange (fun x => x) (rfl : (0 : ℕ) = 0) = n from Finsupp.mapRange_id n]

/-- Division of a nonzero exponent by a common divisor greater than one lowers its degree. -/
theorem degree_mapRange_div_lt {n : σ →₀ ℕ} (hn : n ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (hdvd : ∀ i, s ∣ n i) :
    (n.mapRange (· / s) (Nat.zero_div s)).degree < n.degree := by
  have e : s • n.mapRange (· / s) (Nat.zero_div s) = n :=
    Finsupp.ext fun i => by simp [Nat.mul_div_cancel' (hdvd i)]
  have h : s * (n.mapRange (· / s) (Nat.zero_div s)).degree = n.degree := by
    rw [← smul_eq_mul, ← map_nsmul, e]
  have h0 : n.degree ≠ 0 := fun h0 => hn ((Finsupp.degree_eq_zero_iff n).mp h0)
  rcases Nat.eq_zero_or_pos (n.mapRange (· / s) (Nat.zero_div s)).degree with h' | h'
  · rw [h', mul_zero] at h; exact absurd h.symm h0
  · rw [← h]; exact lt_mul_of_one_lt_left h' hs

/-- A plethystic sum determines its family away from zero. -/
theorem plethysticSum_injective (hψ1 : ∀ x, ψ 1 x = x) (hq : q⁻¹ - q ≠ 0)
    {f f' : (σ →₀ ℕ) → K} (h0 : f 0 = f' 0)
    (h : plethysticSum ψ q f = plethysticSum ψ q f') : f = f' := by
  classical
  funext n
  generalize hm : n.degree = m
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · exact h0
  have e := congrArg (MvPowerSeries.coeff n) h
  rw [coeff_plethysticSum hψ1 f hn, coeff_plethysticSum hψ1 f' hn] at e
  have hrest : ∀ s ∈ (Icc 2 n.degree).filter (fun s => ∀ i, s ∣ n i),
      (s : K)⁻¹ * ψ s (f (n.mapRange (· / s) (Nat.zero_div s))) / ((q ^ s)⁻¹ - q ^ s) =
      (s : K)⁻¹ * ψ s (f' (n.mapRange (· / s) (Nat.zero_div s))) / ((q ^ s)⁻¹ - q ^ s) := by
    intro s hs
    simp only [mem_filter, mem_Icc] at hs
    rw [ih _ (hm ▸ degree_mapRange_div_lt hn hs.1.1 hs.2) _ rfl]
  rw [sum_congr rfl hrest, add_left_inj, div_left_inj' hq] at e
  exact e

/-- Every series without constant term is a plethystic sum. -/
theorem exists_plethysticSum_eq (hψ1 : ∀ x, ψ 1 x = x) (hq : q⁻¹ - q ≠ 0)
    {G : MvPowerSeries σ K} (hG : MvPowerSeries.constantCoeff G = 0) :
    ∃ f : (σ →₀ ℕ) → K, f 0 = 0 ∧ plethysticSum ψ q f = G := by
  classical
  let f : (σ →₀ ℕ) → K := (InvImage.wf Finsupp.degree wellFounded_lt).fix fun n rec =>
    if hn : n = 0 then 0 else (q⁻¹ - q) * (MvPowerSeries.coeff n G -
      ∑ s ∈ ((Icc 2 n.degree).filter (fun s => ∀ i, s ∣ n i)).attach,
        (s.1 : K)⁻¹ * ψ s.1 (rec (n.mapRange (· / s.1) (Nat.zero_div s.1))
          (degree_mapRange_div_lt hn (mem_Icc.mp (mem_filter.mp s.2).1).1 (mem_filter.mp s.2).2)) /
          ((q ^ s.1)⁻¹ - q ^ s.1))
  have hf : ∀ n, f n = if n = 0 then 0 else (q⁻¹ - q) * (MvPowerSeries.coeff n G -
      ∑ s ∈ Icc 2 n.degree with ∀ i, s ∣ n i,
        (s : K)⁻¹ * ψ s (f (n.mapRange (· / s) (Nat.zero_div s))) / ((q ^ s)⁻¹ - q ^ s)) := by
    intro n
    conv_lhs => rw [show f = WellFounded.fix _ _ from rfl, WellFounded.fix_eq]
    split_ifs with hn
    · rfl
    · rw [← sum_attach ((Icc 2 n.degree).filter fun s => ∀ i, s ∣ n i)]
  refine ⟨f, by rw [hf, if_pos rfl], ?_⟩
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_plethysticSum, hG]
  · rw [coeff_plethysticSum hψ1 f hn, hf n, if_neg hn, mul_div_cancel_left₀ _ hq]
    ring

/-- A series with constant term one is the plethystic exponential of exactly one family that
vanishes at zero. -/
theorem existsUnique_plethysticExp [CharZero K] (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s)
    (hψ1 : ∀ x, ψ 1 x = x) (hq : q⁻¹ - q ≠ 0)
    {P : MvPowerSeries σ K} (hP : MvPowerSeries.constantCoeff P = 1) :
    ∃! f : (σ →₀ ℕ) → K, f 0 = 0 ∧ P = plethysticExp ψ q hψq f := by
  obtain ⟨G, hG, hGP⟩ := exists_exp_subst_eq hP
  obtain ⟨f, hf0, hf⟩ := exists_plethysticSum_eq hψ1 hq hG
  refine ⟨f, ⟨hf0, by rw [plethysticExp, hf, hGP]⟩, fun g hg => ?_⟩
  refine plethysticSum_injective hψ1 hq (hg.1.trans hf0.symm)
    (exp_subst_injective (constantCoeff_plethysticSum _) (constantCoeff_plethysticSum _) ?_)
  have h := hg.2
  rw [plethysticExp] at h
  rw [← h, hf, hGP]

/-- The multiples of a primitive exponent: common divisors are divisors of the multiple. -/
theorem mem_Icc_and_dvd_iff [Fintype σ] {g : ℕ} (hg : g ≠ 0) {d₀ : σ →₀ ℕ} {v : σ → ℤ}
    (hv : pairing v d₀ = 1) (s : ℕ) :
    (s ∈ Icc 1 (g • d₀).degree ∧ ∀ i, s ∣ (g • d₀) i) ↔ s ∈ g.divisors := by
  have he : d₀.degree ≠ 0 := fun h0 => by
    rw [(Finsupp.degree_eq_zero_iff d₀).mp h0] at hv; simp [pairing] at hv
  rw [mem_Icc, Nat.mem_divisors]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨?_, hg⟩
    rw [← Int.natCast_dvd_natCast, ← mul_one (g : ℤ), ← hv, pairing, mul_sum]
    refine dvd_sum fun i _ => ?_
    rw [mul_left_comm]
    exact Dvd.dvd.mul_left (by exact_mod_cast h i) _
  · rintro ⟨h, -⟩
    refine ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hg), ?_⟩, fun i => h.mul_right _⟩
    rw [map_nsmul, smul_eq_mul]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) h).trans
      (Nat.le_mul_of_pos_right g (Nat.pos_of_ne_zero he))

/-- Efimov's theorem: a motivic series is the plethystic exponential of integer Laurent
polynomials. -/
theorem IsMotivic.laurentPolynomial_of_plethysticExp [Fintype σ] [DecidableEq σ] [CharZero K]
    {u : Kˣ} {C : σ → σ → ℤ} {P : MvPowerSeries σ K} (h : IsMotivic u C P)
    (hinj : Function.Injective (evalAt u))
    (hψ : ∀ s t x, s ≠ 0 → t ≠ 0 → ψ s (ψ t x) = ψ (s * t) x) (hψ1 : ∀ x, ψ 1 x = x)
    (hψq : ∀ s, s ≠ 0 → ψ s u = (u : K) ^ s) {f : (σ →₀ ℕ) → K}
    (hP : P = plethysticExp ψ (u : K) hψq f) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    ∃ Ω : LaurentPolynomial ℤ, f d = evalAt u Ω := by
  classical
  have hne : ((u : K)⁻¹ - u) ≠ 0 := by
    rw [sub_ne_zero]
    intro h0
    apply pow_ne_one_of_injective hinj two_ne_zero
    rw [sq]; nth_rw 1 [← h0]; exact inv_mul_cancel₀ u.ne_zero
  refine (h.exists_laurentPolynomial_of_plethystic hinj ψ hψ hψ1 hψq
    (fun d => f d / ((u : K)⁻¹ - u)) (fun g d₀ hg hv => ?_) hd).imp
      fun Ω hΩ => by rw [← hΩ, mul_div_cancel₀ _ hne]
  obtain ⟨v, hv⟩ := hv
  rw [hP, plethysticExp, logDeriv_exp_subst (constantCoeff_plethysticSum f), coeff_euler]
  change ((g • d₀).degree : K) * plethysticSum ψ (u : K) f (g • d₀) = _
  rw [plethysticSum, mul_sum]
  refine sum_congr (Finset.ext fun s => by rw [@mem_filter]; exact mem_Icc_and_dvd_iff hg hv s)
    fun s hs => ?_
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mem_divisors hs
  have hs0 : s ≠ 0 := fun h0 => hg (by simp [h0])
  rw [show ((s * c) • d₀).mapRange (· / s) (Nat.zero_div s) = c • d₀ from
      Finsupp.ext fun i => by simp [mul_assoc, Nat.pos_of_ne_zero hs0],
    Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hs0), map_mul, map_div₀, map_sub, map_inv₀,
    hψq s hs0, map_natCast, mul_smul, map_nsmul _ s, smul_eq_mul, Nat.cast_mul]
  field_simp

/-- Rescaling every variable by `c`, whose `ψ_s` is `c ^ s`, twists the family by `c ^ |d|`. -/
theorem rescale_plethysticExp [CharZero K] (hψq : ∀ s, s ≠ 0 → ψ s q = q ^ s) {c : K}
    (hc : ∀ s, s ≠ 0 → ψ s c = c ^ s) (f : (σ →₀ ℕ) → K) :
    MvPowerSeries.rescale (fun _ => c) (plethysticExp ψ q hψq f) =
      plethysticExp ψ q hψq fun d => c ^ d.degree * f d := by
  classical
  have hsum : MvPowerSeries.rescale (fun _ => c) (plethysticSum ψ q f) =
      plethysticSum ψ q fun d => c ^ d.degree * f d := by
    refine MvPowerSeries.ext fun n => ?_
    rw [MvPowerSeries.coeff_rescale, Finsupp.prod, prod_pow_eq_pow_sum]
    simp only [MvPowerSeries.coeff_apply, plethysticSum, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    simp only [mem_filter, mem_Icc] at hs
    have hn : n = s • n.mapRange (· / s) (Nat.zero_div s) :=
      Finsupp.ext fun i => by simp [Nat.mul_div_cancel' (hs.2 i)]
    have hd : ∑ i ∈ n.support, n i = (n.mapRange (· / s) (Nat.zero_div s)).degree * s := by
      change n.degree = _
      conv_lhs => rw [hn]
      rw [map_nsmul, smul_eq_mul, mul_comm]
    rw [map_mul (ψ s), map_pow, hc s (by omega), ← pow_mul, hd, mul_comm _ s]
    ring
  rw [plethysticExp, plethysticExp, ← hsum, MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.rescale_eq_subst]
  exact MvPowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.const (PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_plethysticSum f))) (MvPowerSeries.HasSubst.smul_X _) (PowerSeries.exp K)

end Plethysm

section Specialize

variable [Fintype σ] [Field K] {L : Type*} [Field L]

/-- The substitution `x_i ↦ c_i x` is defined. -/
theorem hasSubst_C_mul_X (c : σ → L) :
    MvPowerSeries.HasSubst (S := L) fun i : σ => PowerSeries.C (c i) * PowerSeries.X :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    rw [map_mul]; exact mul_eq_zero_of_right _ (MvPowerSeries.constantCoeff_X ())

/-- The coefficients after the substitution `x_i ↦ c_i x`. -/
theorem coeff_specialize [DecidableEq σ] (h : K →+* L) (c : σ → L) (F : MvPowerSeries σ K) (e : Unit →₀ ℕ) :
    MvPowerSeries.coeff e
        (MvPowerSeries.subst (fun i : σ => PowerSeries.C (c i) * PowerSeries.X) (F.map h)) =
      ∑ d ∈ (univ : Finset σ).finsuppAntidiag (e ()),
        (∏ i, c i ^ d i) * h (MvPowerSeries.coeff d F) := by
  set r := e () with hr
  have he : e = Finsupp.single () r := Finsupp.unique_single e
  have key : ∀ d : σ →₀ ℕ,
      MvPowerSeries.coeff e (d.prod fun i k => (PowerSeries.C (c i) * PowerSeries.X) ^ k) =
        if r = ∑ i, d i then ∏ i, c i ^ d i else 0 := by
    intro d
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, prod_pow_eq_pow_sum, he]
    exact PowerSeries.coeff_C_mul_X_pow (R := L) _ _ _
  rw [MvPowerSeries.coeff_subst (hasSubst_C_mul_X c),
    finsum_eq_sum_of_support_subset _ (s := (univ : Finset σ).finsuppAntidiag r)]
  · refine sum_congr rfl fun d hd => ?_
    rw [key, if_pos (mem_finsuppAntidiag.mp hd).1.symm, MvPowerSeries.coeff_map, smul_eq_mul,
      mul_comm]
  · intro d hd
    contrapose! hd
    simp only [mem_coe, mem_finsuppAntidiag, subset_univ, and_true] at hd
    rw [Function.notMem_support, key, if_neg (Ne.symm hd), smul_zero]

/-- The substitution `x_i ↦ c_i x` keeps the constant term. -/
theorem constantCoeff_specialize (h : K →+* L) (c : σ → L) (F : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff
        (MvPowerSeries.subst (fun i : σ => PowerSeries.C (c i) * PowerSeries.X) (F.map h)) =
      h (MvPowerSeries.constantCoeff F) := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_specialize, Finsupp.zero_apply,
    finsuppAntidiag_zero, sum_singleton]
  simp

/-- The substitution `x_i ↦ c_i x` commutes with the Euler operator. -/
theorem euler_specialize (h : K →+* L) (c : σ → L) (F : MvPowerSeries σ K) :
    euler (MvPowerSeries.subst (fun i : σ => PowerSeries.C (c i) * PowerSeries.X) (F.map h)) =
      MvPowerSeries.subst (fun i : σ => PowerSeries.C (c i) * PowerSeries.X)
        ((euler F).map h) := by
  classical
  refine MvPowerSeries.ext fun e => ?_
  rw [coeff_euler, coeff_specialize, coeff_specialize, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [coeff_euler, map_mul, map_natCast, mul_left_comm, Finsupp.degree_eq_sum e,
    Finsupp.degree_eq_sum d, (mem_finsuppAntidiag.mp hd).1]
  simp

/-- The substitution `x_i ↦ c_i x` commutes with the exponential. -/
theorem specialize_exp_subst [CharZero K] [CharZero L] (h : K →+* L) (c : σ → L)
    {G : MvPowerSeries σ K} (hG : MvPowerSeries.constantCoeff G = 0) :
    MvPowerSeries.subst (fun i : σ => PowerSeries.C (c i) * PowerSeries.X)
        (MvPowerSeries.map h ((PowerSeries.exp K).subst G)) =
      (PowerSeries.exp L).subst
        (MvPowerSeries.subst (fun i : σ => PowerSeries.C (c i) * PowerSeries.X) (G.map h)) := by
  have hE := constantCoeff_exp_subst hG
  have hG' : MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (fun i : σ => PowerSeries.C (c i) * PowerSeries.X) (G.map h)) = 0 := by
    rw [constantCoeff_specialize, hG, map_zero]
  have hF : MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (fun i : σ => PowerSeries.C (c i) * PowerSeries.X)
      (MvPowerSeries.map h ((PowerSeries.exp K).subst G))) = 1 := by
    rw [constantCoeff_specialize, hE, map_one]
  refine eq_of_logDeriv_eq hF (constantCoeff_exp_subst hG') (logDeriv_eq_of_mul hF ?_)
  rw [logDeriv_exp_subst hG', euler_specialize, euler_specialize,
    ← MvPowerSeries.subst_mul (hasSubst_C_mul_X c), ← map_mul, ← logDeriv_mul_self hE,
    logDeriv_exp_subst hG]

/-- The substitution `x_i ↦ c_i x` takes a plethystic sum to that of the collected family. -/
theorem specialize_plethysticSum [DecidableEq σ] {ψ : ℕ → K →+* K} {φ : ℕ → L →+* L} {q : K} (h : K →+* L)
    (hφ : ∀ s x, s ≠ 0 → φ s (h x) = h (ψ s x)) (c : σ → L)
    (hc : ∀ s i, s ≠ 0 → φ s (c i) = c i ^ s) (f : (σ →₀ ℕ) → K) :
    MvPowerSeries.subst (fun i : σ => PowerSeries.C (c i) * PowerSeries.X)
        ((plethysticSum ψ q f).map h) =
      plethysticSum φ (h q) fun e : Unit →₀ ℕ =>
        ∑ d ∈ (univ : Finset σ).finsuppAntidiag (e ()), (∏ i, c i ^ d i) * h (f d) := by
  refine MvPowerSeries.ext fun e => ?_
  rw [coeff_specialize]
  simp only [MvPowerSeries.coeff_apply, plethysticSum, map_sum, mul_sum]
  have he : e.degree = e () := by simp [Finsupp.degree_eq_sum]
  rw [sum_comm' (t' := (Icc 1 e.degree).filter fun s => ∀ i, s ∣ e i)
    (s' := fun s => ((univ : Finset σ).finsuppAntidiag (e ())).filter fun d => ∀ i, s ∣ d i)]
  · refine sum_congr (by ext; simp) fun s hs => ?_
    simp only [mem_filter, mem_Icc, he] at hs
    obtain ⟨⟨hs1, -⟩, hdvd⟩ := hs
    have hs0 : s ≠ 0 := Nat.one_le_iff_ne_zero.mp hs1
    rw [Finsupp.mapRange_apply, sum_div]
    refine sum_bij' (fun d _ => d.mapRange (· / s) (Nat.zero_div s)) (fun d _ => s • d)
      ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_finsuppAntidiag, subset_univ, and_true] at hd ⊢
      change ∑ i, d i / s = _
      rw [← hd.1, Nat.sum_div fun i _ => hd.2 i]
    · intro d hd
      simp only [mem_filter, mem_finsuppAntidiag, subset_univ, and_true] at hd ⊢
      refine ⟨?_, fun i => by simp⟩
      change ∑ i, s * d i = _
      rw [← mul_sum]; erw [hd]
      exact Nat.mul_div_cancel' (hdvd ())
    · intro d hd
      simp only [mem_filter] at hd
      ext i; simp [Nat.mul_div_cancel' (hd.2 i)]
    · intro d _
      ext i; simp [Nat.pos_of_ne_zero hs0]
    · intro d hd
      simp only [mem_filter] at hd
      rw [map_mul, map_prod, hφ s _ hs0, map_div₀, map_mul, map_sub, map_inv₀, map_inv₀,
        map_pow, map_natCast]
      have : ∏ i, φ s (c i ^ (d.mapRange (· / s) (Nat.zero_div s)) i) = ∏ i, c i ^ d i :=
        prod_congr rfl fun i _ => by
          rw [map_pow, hc s i hs0, ← pow_mul, Finsupp.mapRange_apply,
            Nat.mul_div_cancel' (hd.2 i)]
      rw [this]
      ring
  · intro d s
    simp only [mem_finsuppAntidiag, mem_filter, mem_Icc, subset_univ, and_true, he]
    rw [Finsupp.degree_eq_sum]
    constructor
    · rintro ⟨hsum, ⟨h1, hle⟩, hdvd⟩
      exact ⟨⟨hsum, hdvd⟩, ⟨h1, hsum ▸ hle⟩, fun _ => hsum ▸ dvd_sum fun i _ => hdvd i⟩
    · rintro ⟨⟨hsum, hdvd⟩, ⟨h1, hle⟩, -⟩
      exact ⟨hsum, ⟨h1, hsum ▸ hle⟩, hdvd⟩

end Specialize

end QuiverSeries
