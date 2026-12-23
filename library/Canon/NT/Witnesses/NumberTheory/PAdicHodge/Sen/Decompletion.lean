import Canon.NumberTheory.PAdicHodge.Sen.Decompletion
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.Sen.Decompletion

open HahnSeries Complex

/-- The field of Hahn series `ℂ((t^ℚ))`, which contains all Puiseux series. -/
abbrev HS := HahnSeries ℚ ℂ

open scoped Classical in
/-- The `t`-adic absolute value `|x| = exp (-ord x)`. -/
def ordAbv : AbsoluteValue HS ℝ where
  toFun x := if x = 0 then 0 else Real.exp (-(x.order : ℝ))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx, hy, order_mul hx hy, ← Real.exp_add, add_comm]
  nonneg' x := by split_ifs <;> positivity
  eq_zero' x := by split_ifs with h <;> simp [h, Real.exp_ne_zero]
  add_le' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x + y = 0
    · simp only [hxy, if_true, hx, hy, if_false]; positivity
    simp only [hx, hy, hxy, if_false]
    have h := min_order_le_order_add hxy
    rcases min_cases x.order y.order with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at h
    · have : Real.exp (-((x + y).order : ℝ)) ≤ Real.exp (-(x.order : ℝ)) :=
        Real.exp_le_exp.2 (by simpa using (Rat.cast_le (K := ℝ)).2 h)
      linarith [Real.exp_pos (-(y.order : ℝ))]
    · have : Real.exp (-((x + y).order : ℝ)) ≤ Real.exp (-(y.order : ℝ)) :=
        Real.exp_le_exp.2 (by simpa using (Rat.cast_le (K := ℝ)).2 h)
      linarith [Real.exp_pos (-(x.order : ℝ))]

instance : NormedField HS := ordAbv.toNormedField

open scoped Classical in
lemma norm_def (x : HS) : ‖x‖ = if x = 0 then 0 else Real.exp (-(x.order : ℝ)) := rfl

lemma coeff_eq_zero_of_norm_le_one {x : HS} (hx : ‖x‖ ≤ 1) {q : ℚ} (hq : q < 0) :
    x.coeff q = 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [norm_def, if_neg h0, ← Real.exp_zero, Real.exp_le_exp, neg_nonpos] at hx
  exact coeff_eq_zero_of_lt_order (hq.trans_le (by exact_mod_cast hx))

lemma norm_lt_one_of_coeff {x : HS} (hx : ∀ q ≤ 0, x.coeff q = 0) : ‖x‖ < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [norm_def, if_neg h0, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero, Rat.cast_pos]
  by_contra h
  exact h0 (coeff_order_eq_zero.1 (hx _ (not_lt.1 h)))

/-- Coefficientwise twist `∑ a_q t^q ↦ ∑ exp (c q) a_q t^q`. -/
def twistFun (c : ℂ) (x : HS) : HS where
  coeff q := exp (c * q) * x.coeff q
  isPWO_support' := x.isPWO_support.mono fun q hq => by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, exp_ne_zero, false_or] at hq ⊢
    exact hq

@[simp] lemma twistFun_coeff (c : ℂ) (x : HS) (q : ℚ) :
    (twistFun c x).coeff q = exp (c * q) * x.coeff q := rfl

lemma support_twistFun (c : ℂ) (x : HS) : (twistFun c x).support ⊆ x.support := by
  intro q hq
  simp only [HahnSeries.mem_support, ne_eq, twistFun_coeff, mul_eq_zero, exp_ne_zero,
    false_or] at hq ⊢
  exact hq

lemma support_twistFun_eq (c : ℂ) (x : HS) : (twistFun c x).support = x.support := by
  ext q
  simp only [HahnSeries.mem_support, ne_eq, twistFun_coeff, mul_eq_zero, exp_ne_zero, false_or]

/-- The twist as a ring endomorphism. -/
def twistHom (c : ℂ) : HS →+* HS where
  toFun := twistFun c
  map_one' := by
    ext q
    by_cases hq : q = 0 <;> simp [hq, HahnSeries.coeff_one]
  map_mul' x y := by
    ext a
    rw [coeff_mul_left' x.isPWO_support (support_twistFun c x), twistFun_coeff, coeff_mul,
      Finset.mul_sum]
    have key : ∀ (t : Set ℚ) (ht : t.IsPWO), t = y.support →
        ∑ ij ∈ Finset.antidiagonal x.isPWO_support ht a,
          (twistFun c x).coeff ij.1 * (twistFun c y).coeff ij.2 =
        ∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support a,
          (twistFun c x).coeff ij.1 * (twistFun c y).coeff ij.2 := by
      rintro _ _ rfl; rfl
    rw [key _ _ (support_twistFun_eq c y)]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    simp only [twistFun_coeff, ← hij.2.2]
    push_cast
    rw [mul_add, exp_add]
    ring
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

@[simp] lemma twistHom_coeff (c : ℂ) (x : HS) (q : ℚ) :
    (twistHom c x).coeff q = exp (c * q) * x.coeff q := rfl

lemma twistHom_twistHom (c d : ℂ) (x : HS) : twistHom c (twistHom d x) = twistHom (c + d) x := by
  ext q; simp only [twistHom_coeff, add_mul, exp_add]; ring

lemma twistHom_zero (x : HS) : twistHom 0 x = x := by ext q; simp

/-- The twist as a ring automorphism. -/
def twistEquiv (c : ℂ) : HS ≃+* HS :=
  RingEquiv.ofRingHom (twistHom c) (twistHom (-c))
    (by ext x : 1; simp [twistHom_twistHom, twistHom_zero])
    (by ext x : 1; simp [twistHom_twistHom, twistHom_zero])

/-- Laurent series `ℂ((t)) = HahnSeries ℤ ℂ` embedded into `HS`. -/
def intEmb : HahnSeries ℤ ℂ →+* HS :=
  embDomainRingHom (Int.castAddHom ℚ) (fun _ _ h => Int.cast_injective h)
    (fun _ _ => Int.cast_le)

/-- The base field `K = ℂ((t))`, as a subfield of `HS`. -/
def Kf : Subfield HS := intEmb.fieldRange

lemma coeff_eq_zero_of_mem_Kf {x : HS} (hx : x ∈ Kf) {q : ℚ}
    (hq : q ∉ Set.range (Int.cast : ℤ → ℚ)) : x.coeff q = 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact embDomain_of_notMem_range hq

lemma C_mem_Kf (z : ℂ) : C z ∈ Kf := ⟨C z, embDomainRingHom_C⟩

/-- The uniformiser `t` of `K`. -/
def tee : HS := single 1 1

lemma intEmb_single (a : ℤ) (r : ℂ) : intEmb (single a r) = single (a : ℚ) r :=
  embDomain_single

lemma tee_mem_Kf : tee ∈ Kf := ⟨single 1 1, by rw [intEmb_single]; simp [tee]⟩

instance : CharZero HS := charZero_of_injective_algebraMap (R := ℂ) C_injective

instance : CharZero Kf := (algebraMap Kf HS).charZero

lemma tee_ne_zero : tee ≠ 0 := by simp [tee]

/-- The additive character giving the twist by `ζ^j`. -/
def chi (j : ℕ) : ℂ := 2 * Real.pi * I * j

lemma twistHom_of_mem_Kf (j : ℕ) {x : HS} (hx : x ∈ Kf) : twistHom (chi j) x = x := by
  ext q
  rw [twistHom_coeff]
  by_cases hq : q ∈ Set.range (Int.cast : ℤ → ℚ)
  · obtain ⟨k, rfl⟩ := hq
    have : exp (chi j * ((k : ℚ) : ℂ)) = 1 := by
      rw [show chi j * ((k : ℚ) : ℂ) = ((j * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        simp only [chi]; push_cast; ring]
      exact exp_int_mul_two_pi_mul_I _
    rw [this, one_mul]
  · simp [coeff_eq_zero_of_mem_Kf hx hq]

variable (p : ℕ) [hp : Fact p.Prime]

/-- `τ_n = t^{1/p^n}`. -/
def tau (n : ℕ) : HS := single ((p : ℚ) ^ n)⁻¹ 1

omit hp in
lemma tau_ne_zero (n : ℕ) : tau p n ≠ 0 := by simp [tau]

lemma tau_pow_add (m d : ℕ) : tau p (m + d) ^ (p ^ d) = tau p m := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  simp only [tau, single_pow, one_pow, nsmul_eq_mul, Nat.cast_pow, pow_add]
  congr 1
  field_simp

lemma tau_pow (n : ℕ) : tau p n ^ (p ^ n) = tee := by
  have := tau_pow_add p 0 n
  simp only [zero_add] at this
  rw [this]
  simp [tau, tee]

/-- The primitive `p^n`-th root of unity `ζ_n = exp (2πi / p^n)`. -/
def zeta (n : ℕ) : ℂ := exp (2 * Real.pi * I / ((p ^ n : ℕ) : ℂ))

lemma zeta_prim (n : ℕ) : IsPrimitiveRoot (zeta p n) (p ^ n) :=
  isPrimitiveRoot_exp _ (pow_ne_zero _ hp.out.ne_zero)

lemma C_zeta_prim (n : ℕ) : IsPrimitiveRoot (C (zeta p n) : HS) (p ^ n) :=
  (zeta_prim p n).map_of_injective C_injective

lemma zeta_succ_pow (n : ℕ) : zeta p (n + 1) ^ p = zeta p n := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [zeta, zeta, ← exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

lemma twistHom_tau (j n : ℕ) : twistHom (chi j) (tau p n) = C (zeta p n) ^ j * tau p n := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← map_pow, tau, C_apply, single_mul_single, zero_add, mul_one]
  ext q
  rw [twistHom_coeff]
  by_cases hq : q = ((p : ℚ) ^ n)⁻¹
  · subst hq
    rw [coeff_single_same, coeff_single_same, mul_one, zeta, ← exp_nat_mul, chi]
    congr 1
    push_cast
    field_simp
  · simp [coeff_single_of_ne hq]

/-- The tower `L = K(t^{1/p^n} : n ∈ ℕ)`, as an intermediate field of `HS / K`. -/
def Lf : IntermediateField Kf HS := IntermediateField.adjoin Kf (Set.range (tau p))

/-- `τ_n` as an element of `L`. -/
def tauL (n : ℕ) : Lf p := ⟨tau p n, IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩⟩

/-- `t` as an element of `K`. -/
def teeK : Kf := ⟨tee, tee_mem_Kf⟩

/-- `ζ_n` as an element of `K`. -/
def zetaK (n : ℕ) : Kf := ⟨C (zeta p n), C_mem_Kf _⟩

lemma isIntegral_tau (n : ℕ) : IsIntegral Kf (tau p n) := by
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C teeK,
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, tau_pow]
  exact sub_eq_zero.2 rfl

lemma isAlgebraic_Lf : Algebra.IsAlgebraic Kf (Lf p) :=
  IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨n, rfl⟩; exact isIntegral_tau p n)

lemma X_pow_sub_C_splits (n : ℕ) : ((Polynomial.X ^ (p ^ n) - Polynomial.C teeK).map
    (algebraMap Kf (Lf p))).Splits := by
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hζ : IsPrimitiveRoot (algebraMap Kf (Lf p) (zetaK p n)) (p ^ n) :=
    (C_zeta_prim p n).of_map_of_injective (f := (Lf p).val) Subtype.val_injective
  refine X_pow_sub_C_splits_of_isPrimitiveRoot hζ (α := tauL p n) ?_
  exact Subtype.ext (by simp [tauL, tau_pow, teeK]; rfl)

instance normal_Lf : Normal Kf (Lf p) := by
  have key : ∀ x ∈ Set.range (tau p), IsIntegral Kf x ∧
      ((minpoly Kf x).map (algebraMap Kf (Lf p))).Splits := by
    rintro _ ⟨n, rfl⟩
    refine ⟨isIntegral_tau p n, (X_pow_sub_C_splits p n).of_dvd ?_
      (Polynomial.map_dvd _ (minpoly.dvd _ _ ?_))⟩
    · exact (Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero
        (pow_pos hp.out.pos _) _))
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, tau_pow]
      exact sub_eq_zero.2 rfl
  have := isAlgebraic_Lf p
  refine ⟨fun x => ?_⟩
  rw [IntermediateField.minpoly_eq]
  exact IntermediateField.splits_of_mem_adjoin Kf HS key x.2

instance isGalois_Lf : IsGalois Kf (Lf p) := by
  have := isAlgebraic_Lf p
  have : Algebra.IsSeparable Kf (Lf p) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨⟩

instance normedAlgebra_Lf : NormedAlgebra Kf (Lf p) where
  norm_smul_le c x := by
    show ‖((c • x : Lf p) : HS)‖ ≤ ‖((c : Kf) : HS)‖ * ‖((x : Lf p) : HS)‖
    rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]
    rfl

variable {p}

lemma tauL_pow (n : ℕ) : tauL p n ^ (p ^ n) = algebraMap Kf (Lf p) teeK :=
  Subtype.ext (by simp [tauL, tau_pow, teeK]; rfl)

lemma exists_expo (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    ∃ i < p ^ n, (σ (tauL p n) : HS) = C (zeta p n) ^ i * tau p n := by
  have h1 : (σ (tauL p n) : HS) ^ (p ^ n) = tee := by
    rw [← IntermediateField.coe_pow, ← map_pow, tauL_pow, σ.commutes]
    rfl
  have h2 : ((σ (tauL p n) : HS) / tau p n) ^ (p ^ n) = 1 := by
    rw [div_pow, h1, tau_pow, div_self tee_ne_zero]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i, hi, h⟩ := (C_zeta_prim p n).eq_pow_of_pow_eq_one h2
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ (tau_ne_zero p n)]⟩

/-- The exponent `e_n(σ)` with `σ(τ_n) = ζ_n^{e_n(σ)} τ_n`. -/
def expo (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) : ℕ := (exists_expo σ n).choose

lemma expo_spec (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    (σ (tauL p n) : HS) = C (zeta p n) ^ expo σ n * tau p n :=
  (exists_expo σ n).choose_spec.2

lemma dvd_of_eq {n i j : ℕ} (h : C (zeta p n) ^ i * tau p n = C (zeta p n) ^ j * tau p n) :
    (p : ℤ) ^ n ∣ (i : ℤ) - j := by
  have h' := mul_right_cancel₀ (tau_ne_zero p n) h
  have hne : (C (zeta p n) : HS) ≠ 0 :=
    (C_zeta_prim p n).ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have := (C_zeta_prim p n).zpow_eq_one_iff_dvd ((i : ℤ) - j)
  push_cast at this
  rw [← this, zpow_sub₀ hne, zpow_natCast, zpow_natCast, h', div_self (pow_ne_zero _ hne)]

lemma expo_mul (σ τ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    (p : ℤ) ^ n ∣ (expo (σ * τ) n : ℤ) - (expo σ n + expo τ n : ℕ) := by
  have h : τ (tauL p n) = algebraMap Kf (Lf p) (zetaK p n ^ expo τ n) * tauL p n :=
    Subtype.ext (by rw [expo_spec]; rfl)
  apply dvd_of_eq
  rw [← expo_spec, AlgEquiv.mul_apply, h, map_mul, σ.commutes, IntermediateField.coe_mul,
    expo_spec, pow_add]
  change C (zeta p n) ^ expo τ n * _ = _
  ring

lemma expo_succ (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    (p : ℤ) ^ n ∣ (expo σ (n + 1) : ℤ) - expo σ n := by
  have h : tauL p n = tauL p (n + 1) ^ p :=
    Subtype.ext (by simpa [tauL] using (tau_pow_add p n 1).symm)
  apply dvd_of_eq
  rw [← expo_spec, h, map_pow, IntermediateField.coe_pow, expo_spec, mul_pow, ← pow_mul,
    mul_comm (expo σ (n + 1)) p, pow_mul, ← map_pow (C : ℂ →+* HS) (zeta p (n + 1)) p,
    zeta_succ_pow]
  congr 1
  simpa using (tau_pow_add p n 1).symm

/-- The twist by `ζ^j` as a `K`-algebra automorphism of `HS`. -/
def twistAlgEquiv (j : ℕ) : HS ≃ₐ[Kf] HS :=
  AlgEquiv.ofRingEquiv (f := twistEquiv (chi j)) (fun c => twistHom_of_mem_Kf j c.2)

lemma twistAlgEquiv_apply (j : ℕ) (x : HS) : twistAlgEquiv j x = twistHom (chi j) x := rfl

variable (p) in
lemma tau_mem_adjoin {m N : ℕ} (h : m ≤ N) :
    tau p m ∈ IntermediateField.adjoin Kf {tau p N} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← tau_pow_add p m d]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

omit hp in
variable (p) in
lemma adjoin_tau_le_Lf (n : ℕ) : IntermediateField.adjoin Kf {tau p n} ≤ Lf p :=
  IntermediateField.adjoin_simple_le_iff.2 (tauL p n).2

lemma exists_mem_adjoin_tau (x : Lf p) : ∃ n, (x : HS) ∈ IntermediateField.adjoin Kf {tau p n} := by
  classical
  obtain ⟨T, hT, hx⟩ := IntermediateField.exists_finset_of_mem_adjoin x.2
  suffices ∃ N, (T : Set HS) ⊆ IntermediateField.adjoin Kf {tau p N} by
    obtain ⟨N, hN⟩ := this
    exact ⟨N, IntermediateField.adjoin_le_iff.2 hN hx⟩
  clear hx
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a T _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hT
    obtain ⟨⟨m, rfl⟩, hT⟩ := hT
    obtain ⟨N, hN⟩ := ih hT
    refine ⟨max m N, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨tau_mem_adjoin p (le_max_left _ _), hN.trans ?_⟩
    exact IntermediateField.adjoin_simple_le_iff.2 (tau_mem_adjoin p (le_max_right _ _))

lemma apply_eq_twist (σ : Lf p ≃ₐ[Kf] Lf p) {n : ℕ} (x : Lf p)
    (hx : (x : HS) ∈ IntermediateField.adjoin Kf {tau p n}) :
    (σ x : HS) = twistHom (chi (expo σ n)) x := by
  set E := IntermediateField.adjoin Kf {tau p n}
  let φ₁ : E →ₐ[Kf] HS :=
    (Lf p).val.comp (σ.toAlgHom.comp (IntermediateField.inclusion (adjoin_tau_le_Lf p n)))
  let φ₂ : E →ₐ[Kf] HS := (twistAlgEquiv (expo σ n)).toAlgHom.comp E.val
  have h : φ₁ = φ₂ := by
    refine IntermediateField.adjoin_algHom_ext Kf fun y hy => ?_
    rw [Set.mem_singleton_iff] at hy
    subst hy
    change (σ (tauL p n) : HS) = twistHom (chi (expo σ n)) (tau p n)
    rw [expo_spec, twistHom_tau]
  exact congrArg (fun φ => φ ⟨x, hx⟩) h

lemma totallyRamified (σ : Lf p ≃ₐ[Kf] Lf p) (x : Lf p) (hx : ‖x‖ ≤ 1) : ‖σ x - x‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_mem_adjoin_tau x
  have hx' : ‖(x : HS)‖ ≤ 1 := hx
  show ‖((σ x - x : Lf p) : HS)‖ < 1
  rw [show ((σ x - x : Lf p) : HS) = (σ x : HS) - x from rfl, apply_eq_twist σ x hn]
  refine norm_lt_one_of_coeff fun q hq => ?_
  rw [coeff_sub, twistHom_coeff]
  rcases hq.lt_or_eq with hq | rfl
  · simp [coeff_eq_zero_of_norm_le_one hx' hq]
  · simp

/-- `σ ↦ lim e_n(σ) ∈ ℤ_p`. -/
def galToZp (σ : Lf p ≃ₐ[Kf] Lf p) : ℤ_[p] :=
  PadicInt.ofIntSeq _
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (expo σ n : ℤ)) p (expo_succ σ))

lemma toZModPow_galToZp (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) :
    PadicInt.toZModPow n (galToZp σ) = ((expo σ n : ℤ) : ZMod (p ^ n)) :=
  PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (expo_succ σ) n

lemma toZModPow_galToZp_eq_iff (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) (a : ℤ_[p]) (k : ℤ)
    (ha : PadicInt.toZModPow n a = (k : ZMod (p ^ n))) :
    PadicInt.toZModPow n (galToZp σ) = PadicInt.toZModPow n a ↔
      (p : ℤ) ^ n ∣ (expo σ n : ℤ) - k := by
  rw [toZModPow_galToZp, ha, ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]
  push_cast
  rfl

variable (p) in
/-- The continuous homomorphism `Gal(L/K) → ℤ_p`. -/
def galHom : (Lf p ≃ₐ[Kf] Lf p) →* Multiplicative ℤ_[p] where
  toFun σ := Multiplicative.ofAdd (galToZp σ)
  map_one' := by
    rw [ofAdd_eq_one]
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [toZModPow_galToZp_eq_iff 1 n 0 0 (by simp)]
    apply dvd_of_eq
    rw [← expo_spec, pow_zero, one_mul]
    rfl
  map_mul' σ τ := by
    rw [← ofAdd_add]
    congr 1
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [toZModPow_galToZp_eq_iff _ n _ ((expo σ n + expo τ n : ℕ) : ℤ)]
    · exact expo_mul σ τ n
    · simp [toZModPow_galToZp]

lemma galHom_apply (σ : Lf p ≃ₐ[Kf] Lf p) :
    galHom p σ = Multiplicative.ofAdd (galToZp σ) := rfl

/-- `K(τ_n)` as an intermediate field of `L / K`. -/
def layerL (n : ℕ) : IntermediateField Kf (Lf p) := IntermediateField.adjoin Kf {tauL p n}

instance (n : ℕ) : FiniteDimensional Kf (layerL (p := p) n) := by
  have := isAlgebraic_Lf p
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

lemma dvd_expo_of_fix (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) (h : σ (tauL p n) = tauL p n) :
    (p : ℤ) ^ n ∣ (expo σ n : ℤ) := by
  have := dvd_of_eq (p := p) (n := n) (i := expo σ n) (j := 0)
    (by rw [← expo_spec, h, pow_zero, one_mul]; rfl)
  simpa using this

lemma fix_of_dvd_expo (σ : Lf p ≃ₐ[Kf] Lf p) (n : ℕ) (h : (p : ℤ) ^ n ∣ (expo σ n : ℤ)) :
    σ (tauL p n) = tauL p n := by
  apply Subtype.ext
  rw [expo_spec, ((C_zeta_prim p n).pow_eq_one_iff_dvd _).2 (by exact_mod_cast h), one_mul]
  rfl

lemma galHom_continuous : Continuous (galHom p) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  change Filter.Tendsto (fun σ => galToZp σ) (nhds 1) (nhds (0 : ℤ_[p]))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [(IntermediateField.fixingSubgroup_isOpen (layerL (p := p) n)).mem_nhds
    (one_mem _)] with σ hσ
  have hfix : σ (tauL p n) = tauL p n :=
    hσ ⟨tauL p n, IntermediateField.mem_adjoin_simple_self _ _⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hn
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    toZModPow_galToZp, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast dvd_expo_of_fix σ n hfix

lemma galHom_injective : Function.Injective (galHom p) := by
  refine (injective_iff_map_eq_one (galHom p)).2 fun σ hσ => ?_
  rw [galHom_apply, ofAdd_eq_one] at hσ
  have hfix : ∀ n, σ (tauL p n) = tauL p n := fun n => by
    apply fix_of_dvd_expo
    have := congrArg (PadicInt.toZModPow n) hσ
    rw [toZModPow_galToZp, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact_mod_cast this
  have h : (Lf p).val.comp σ.toAlgHom = (Lf p).val := by
    refine IntermediateField.adjoin_algHom_ext Kf fun y hy => ?_
    obtain ⟨n, rfl⟩ := hy
    exact congrArg Subtype.val (hfix n)
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  exact congrArg (fun φ => φ x) h

variable (p) in
/-- The topological generator `γ`: the twist by `ζ_n` on every `τ_n`. -/
def gamma : Lf p ≃ₐ[Kf] Lf p := (twistAlgEquiv 1).restrictNormal (Lf p)

lemma galToZp_gamma : galToZp (gamma p) = 1 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [toZModPow_galToZp_eq_iff _ n 1 1 (by simp)]
  apply dvd_of_eq
  rw [← expo_spec, ← twistHom_tau, gamma]
  exact AlgEquiv.restrictNormal_commutes (twistAlgEquiv 1) (Lf p) (tauL p n)

lemma galHom_surjective : Function.Surjective (galHom p) := by
  have hcont : Continuous (galToZp (p := p)) := continuous_toAdd.comp (galHom_continuous (p := p))
  have hclosed : IsClosed (Set.range (galToZp (p := p))) := (isCompact_range hcont).isClosed
  have hint : ∀ k : ℤ, (k : ℤ_[p]) ∈ Set.range (galToZp (p := p)) := fun k => by
    refine ⟨gamma p ^ k, ?_⟩
    have := map_zpow (galHom p) (gamma p) k
    rw [galHom_apply, galHom_apply, galToZp_gamma] at this
    rw [← toAdd_ofAdd (galToZp _), this]
    simp
  intro a
  have : a.toAdd ∈ Set.range (galToZp (p := p)) :=
    PadicInt.denseRange_intCast.induction_on a.toAdd hclosed hint
  obtain ⟨σ, hσ⟩ := this
  exact ⟨σ, by rw [galHom_apply, hσ]; rfl⟩

variable (p) in
/-- `Gal(L/K) ≃ₜ* ℤ_p`: a continuous bijection from a compact group onto a Hausdorff one. -/
def galEquiv : (Lf p ≃ₐ[Kf] Lf p) ≃ₜ* Multiplicative ℤ_[p] :=
  let e := MulEquiv.ofBijective (galHom p) ⟨galHom_injective, galHom_surjective⟩
  { e with
    continuous_toFun := galHom_continuous
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) galHom_continuous).symm.continuous }

/-- `HS` is a normed `K`-algebra (the norm of `K` is the restriction of that of `HS`). -/
instance normedAlgebra_HS : NormedAlgebra Kf HS where
  norm_smul_le c x := by
    rw [Algebra.smul_def, norm_mul]
    rfl

/-- Every nonzero element of `K = ℂ((t))` has integral order. -/
lemma order_mem_range_of_mem_Kf {x : HS} (hx : x ∈ Kf) (h0 : x ≠ 0) :
    x.order ∈ Set.range (Int.cast : ℤ → ℚ) := by
  by_contra h
  exact h0 (coeff_order_eq_zero.1 (coeff_eq_zero_of_mem_Kf hx h))

/-- Ramification: `‖t^{1/p}‖ = exp (-1/p)` is not the norm of any element of `K`. -/
lemma norm_tau_one_ne (y : Kf) : ‖tau p 1‖ ≠ ‖algebraMap Kf HS y‖ := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hτ : ‖tau p 1‖ = Real.exp (-((((p : ℚ) ^ 1)⁻¹ : ℚ) : ℝ)) := by
    rw [norm_def, if_neg (tau_ne_zero p 1), tau, order_single one_ne_zero]
  intro h
  change ‖tau p 1‖ = ‖(y : HS)‖ at h
  by_cases hy : (y : HS) = 0
  · rw [hy, norm_zero] at h
    exact (norm_ne_zero_iff.2 (tau_ne_zero p 1)) h
  rw [hτ, norm_def, if_neg hy, Real.exp_eq_exp, neg_inj, Rat.cast_inj] at h
  obtain ⟨k, hk⟩ := order_mem_range_of_mem_Kf y.2 hy
  rw [← hk, pow_one] at h
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp2
  have h0 : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.2 (by linarith)
  have h1 : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpq
  rw [h] at h0 h1
  have : (0 : ℤ) < k := by exact_mod_cast h0
  have : k < 1 := by exact_mod_cast h1
  omega

variable (p) in
/-- The ramified `ℤ_p`-extension `K_∞ = ℂ((t))(t^{1/p^∞}) ⊆ ℂ((t^ℚ))` of `K = ℂ((t))`. -/
def puiseuxRamifiedZpExtension : RamifiedZpExtension p Kf HS where
  toIntermediateField := Lf p
  isGalois := inferInstance
  galEquiv := galEquiv p
  ramified := ⟨tauL p 1, norm_tau_one_ne⟩

/-- The inhabitant (at `p = 3`): `K_∞ = ℂ((t))(t^{1/3^∞})` inside `K̄ = ℂ((t^ℚ))`, over
`K = ℂ((t))`, with `Gal(K_∞/K) ≃ₜ* ℤ_3` and `‖t^{1/3}‖ = e^{-1/3} ∉ ‖K‖`. This is the
equal-characteristic-zero analogue of the source's ramified `ℤ_p`-extension of a `p`-adic
field (Fontaine–Ouyang §3.2, p. 44). -/
def inhabitant_RamifiedZpExtension : RamifiedZpExtension 3 Kf HS :=
  puiseuxRamifiedZpExtension 3

end NT.Witnesses.NumberTheory.PAdicHodge.Sen.Decompletion
