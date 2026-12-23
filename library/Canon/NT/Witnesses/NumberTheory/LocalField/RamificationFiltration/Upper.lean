import Canon.NumberTheory.LocalField.RamificationFiltration.Upper
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension

noncomputable section

namespace NT.Witnesses.NumberTheory.LocalField.RamificationFiltration.Upper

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
def chi (j : ℤ) : ℂ := 2 * Real.pi * I * j

lemma twistHom_of_mem_Kf (j : ℤ) {x : HS} (hx : x ∈ Kf) : twistHom (chi j) x = x := by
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

lemma twistHom_tau (j n : ℕ) : twistHom (chi (j : ℤ)) (tau p n) = C (zeta p n) ^ j * tau p n := by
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

/-- The layer `K_n = K(τ_n)`, an intermediate field of `HS / K`. -/
def lay (n : ℕ) : IntermediateField Kf HS := IntermediateField.adjoin Kf {tau p n}

/-- `t` as an element of `K`. -/
def teeK : Kf := ⟨tee, tee_mem_Kf⟩

lemma isIntegral_tau (n : ℕ) : IsIntegral Kf (tau p n) := by
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C teeK,
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, tau_pow]
  exact sub_eq_zero.2 rfl

lemma tau_mem_lay {m N : ℕ} (h : m ≤ N) : tau p m ∈ lay p N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← tau_pow_add p m d]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

lemma lay_mono : Monotone (lay p) := fun _ _ h =>
  IntermediateField.adjoin_simple_le_iff.2 (tau_mem_lay p h)

instance (n : ℕ) : FiniteDimensional Kf (lay p n) :=
  IntermediateField.adjoin.finiteDimensional (isIntegral_tau p n)

instance normal_lay (n : ℕ) : Normal Kf (lay p n) := by
  have split : ((Polynomial.X ^ (p ^ n) - Polynomial.C teeK).map
      (algebraMap Kf (lay p n))).Splits := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hζ : IsPrimitiveRoot (algebraMap Kf (lay p n) ⟨C (zeta p n), C_mem_Kf _⟩) (p ^ n) :=
      (C_zeta_prim p n).of_map_of_injective (f := (lay p n).val) Subtype.val_injective
    refine X_pow_sub_C_splits_of_isPrimitiveRoot hζ
      (α := ⟨tau p n, IntermediateField.mem_adjoin_simple_self _ _⟩) ?_
    exact Subtype.ext (by simp [tau_pow, teeK]; rfl)
  have key : ∀ x ∈ ({tau p n} : Set HS), IsIntegral Kf x ∧
      ((minpoly Kf x).map (algebraMap Kf (lay p n))).Splits := by
    rintro _ rfl
    refine ⟨isIntegral_tau p n, split.of_dvd ?_
      (Polynomial.map_dvd _ (minpoly.dvd _ _ ?_))⟩
    · exact (Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero
        (pow_pos hp.out.pos _) _))
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, tau_pow]
      exact sub_eq_zero.2 rfl
  refine ⟨fun x => ?_⟩
  rw [IntermediateField.minpoly_eq]
  exact IntermediateField.splits_of_mem_adjoin Kf HS key x.2

instance isGalois_lay (n : ℕ) : IsGalois Kf (lay p n) := by
  have : Algebra.IsSeparable Kf (lay p n) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨⟩

omit hp in
lemma mem_Kf_of_mem_lay_zero {x : HS} (hx : x ∈ lay p 0) : x ∈ Kf := by
  have h : lay p 0 = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.2
    (IntermediateField.mem_bot.2 ⟨teeK, by simp [teeK, tau, tee]; rfl⟩)
  rw [h, IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.2

omit hp in
lemma tee_mem_lay_zero : tee ∈ lay p 0 :=
  IntermediateField.algebraMap_mem (lay p 0) teeK

omit hp in
lemma C_mem_lay (z : ℂ) (n : ℕ) : C z ∈ lay p n :=
  IntermediateField.algebraMap_mem (lay p n) (⟨C z, C_mem_Kf z⟩ : Kf)

omit hp in
lemma twistHom_tau' (c : ℂ) (n : ℕ) :
    twistHom c (tau p n) = C (exp (c * ((((p : ℚ) ^ n)⁻¹ : ℚ) : ℂ))) * tau p n := by
  rw [tau, C_apply, single_mul_single, zero_add, mul_one]
  ext q
  rw [twistHom_coeff]
  by_cases hq : q = ((p : ℚ) ^ n)⁻¹
  · subst hq
    rw [coeff_single_same, coeff_single_same, mul_one]
  · simp [coeff_single_of_ne hq]

/-- The twist by `j`, as a `K`-algebra endomorphism of `HS`. -/
def twistAlgHom (j : ℤ) : HS →ₐ[Kf] HS :=
  { twistHom (chi j) with commutes' := fun c => twistHom_of_mem_Kf j c.2 }

omit hp in
lemma twistHom_mem_lay (j : ℤ) (n : ℕ) {x : HS} (hx : x ∈ lay p n) :
    twistHom (chi j) x ∈ lay p n := by
  have hmap : (lay p n).map (twistAlgHom j) ≤ lay p n := by
    rw [lay, IntermediateField.adjoin_map, Set.image_singleton,
      IntermediateField.adjoin_simple_le_iff]
    change twistHom (chi j) (tau p n) ∈ lay p n
    rw [twistHom_tau']
    exact mul_mem (C_mem_lay p _ n) (IntermediateField.mem_adjoin_simple_self _ _)
  exact hmap ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

lemma chi_add_neg (j : ℤ) : chi j + chi (-j) = 0 := by
  simp only [chi]; push_cast; ring

/-- `K_n` as an intermediate field of `HS / K_0`. -/
abbrev Ext (n : ℕ) : IntermediateField (lay p 0) HS :=
  IntermediateField.extendScalars (lay_mono p (Nat.zero_le n))

/-- The twist by `j`, as a `K_0`-algebra automorphism of `HS`. -/
def twistAlgEquiv (j : ℤ) : HS ≃ₐ[lay p 0] HS :=
  AlgEquiv.ofRingEquiv (f := twistEquiv (chi j))
    (fun c => twistHom_of_mem_Kf j (mem_Kf_of_mem_lay_zero p c.2))

lemma map_twist_Ext (j : ℤ) (n : ℕ) :
    (Ext p n).map (twistAlgEquiv p j).toAlgHom = Ext p n := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact twistHom_mem_lay p j n hx
  · intro x hx
    refine (IntermediateField.mem_map _).2 ⟨twistHom (chi (-j)) x, twistHom_mem_lay p (-j) n hx, ?_⟩
    change twistHom (chi j) (twistHom (chi (-j)) x) = x
    rw [twistHom_twistHom, chi_add_neg, twistHom_zero]

/-- The twist by `j`, restricted to an element of `Gal(K_n/K_0)`. -/
def twistGal (j : ℤ) (n : ℕ) : Ext p n ≃ₐ[lay p 0] Ext p n :=
  ((Ext p n).equivMap (twistAlgEquiv p j).toAlgHom).trans
    (IntermediateField.equivOfEq (map_twist_Ext p j n))

lemma twistGal_apply (j : ℤ) (n : ℕ) (x : Ext p n) :
    (twistGal p j n x : HS) = twistHom (chi j) x := rfl

/-- `τ_n` as an element of `K_n`. -/
def tauE (n : ℕ) : Ext p n :=
  ⟨tau p n, (IntermediateField.mem_extendScalars _).2
    (IntermediateField.mem_adjoin_simple_self Kf (tau p n))⟩

lemma Ext_eq_adjoin (n : ℕ) : Ext p n = IntermediateField.adjoin (lay p 0) {tau p n} := by
  apply le_antisymm
  · intro x hx
    have h : lay p n ≤ (IntermediateField.adjoin (lay p 0) {tau p n}).restrictScalars Kf :=
      IntermediateField.adjoin_simple_le_iff.2
        ((IntermediateField.mem_restrictScalars _).2
          (IntermediateField.mem_adjoin_simple_self (lay p 0) (tau p n)))
    exact (IntermediateField.mem_restrictScalars _).1
      (h ((IntermediateField.mem_extendScalars _).1 hx))
  · exact IntermediateField.adjoin_simple_le_iff.2 (tauE p n).2

lemma gal_ext_of_eq_adjoin {F : Type*} [Field F] [Algebra F HS] (E : IntermediateField F HS)
    {α : HS} (hE : E = IntermediateField.adjoin F {α}) (hα : α ∈ E) (σ σ' : E ≃ₐ[F] E)
    (h : σ ⟨α, hα⟩ = σ' ⟨α, hα⟩) : σ = σ' := by
  subst hE
  have key : σ.toAlgHom = σ'.toAlgHom := IntermediateField.adjoin_algHom_ext F fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  exact AlgEquiv.ext fun x => congrArg (fun φ => φ x) key

lemma gal_ext {n : ℕ} (σ σ' : Ext p n ≃ₐ[lay p 0] Ext p n)
    (h : (σ (tauE p n) : HS) = σ' (tauE p n)) : σ = σ' :=
  gal_ext_of_eq_adjoin (Ext p n) (Ext_eq_adjoin p n) (tauE p n).2 σ σ' (Subtype.ext h)

variable {p}

lemma exists_expo {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) :
    ∃ i < p ^ n, (σ (tauE p n) : HS) = C (zeta p n) ^ i * tau p n := by
  have hpow : tauE p n ^ (p ^ n) = algebraMap (lay p 0) (Ext p n) ⟨tee, tee_mem_lay_zero p⟩ :=
    Subtype.ext (by simp [tauE, tau_pow])
  have h1 : (σ (tauE p n) : HS) ^ (p ^ n) = tee := by
    rw [← IntermediateField.coe_pow, ← map_pow, hpow, σ.commutes]
    rfl
  have h2 : ((σ (tauE p n) : HS) / tau p n) ^ (p ^ n) = 1 := by
    rw [div_pow, h1, tau_pow, div_self tee_ne_zero]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i, hi, h⟩ := (C_zeta_prim p n).eq_pow_of_pow_eq_one h2
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ (tau_ne_zero p n)]⟩

/-- The exponent `e(σ)` with `σ(τ_n) = ζ_n^{e(σ)} τ_n`. -/
def expo {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) : ℕ := (exists_expo σ).choose

lemma expo_spec {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) :
    (σ (tauE p n) : HS) = C (zeta p n) ^ expo σ * tau p n :=
  (exists_expo σ).choose_spec.2

lemma dvd_of_eq {n i j : ℕ} (h : C (zeta p n) ^ i * tau p n = C (zeta p n) ^ j * tau p n) :
    (p : ℤ) ^ n ∣ (i : ℤ) - j := by
  have h' := mul_right_cancel₀ (tau_ne_zero p n) h
  have hne : (C (zeta p n) : HS) ≠ 0 :=
    (C_zeta_prim p n).ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have := (C_zeta_prim p n).zpow_eq_one_iff_dvd ((i : ℤ) - j)
  push_cast at this
  rw [← this, zpow_sub₀ hne, zpow_natCast, zpow_natCast, h', div_self (pow_ne_zero _ hne)]

lemma zmod_eq_of_eq {n i j : ℕ}
    (h : C (zeta p n) ^ i * tau p n = C (zeta p n) ^ j * tau p n) :
    ((i : ℤ) : ZMod (p ^ n)) = ((j : ℤ) : ZMod (p ^ n)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]
  exact_mod_cast dvd_of_eq h

lemma twistGal_eq {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) :
    σ = twistGal p (expo σ) n := by
  apply gal_ext
  rw [expo_spec, twistGal_apply]
  exact (twistHom_tau p (expo σ) n).symm

variable (p) in
/-- `σ ↦ e(σ) mod p^n`, a homomorphism `Gal(K_n/K_0) → ℤ/p^n`. -/
def galHom (n : ℕ) : (Ext p n ≃ₐ[lay p 0] Ext p n) →* Multiplicative (ZMod (p ^ n)) where
  toFun σ := Multiplicative.ofAdd ((expo σ : ℤ) : ZMod (p ^ n))
  map_one' := by
    rw [ofAdd_eq_one]
    have := zmod_eq_of_eq (p := p) (n := n) (i := expo (1 : Ext p n ≃ₐ[lay p 0] Ext p n))
      (j := 0) (by rw [← expo_spec, pow_zero, one_mul]; rfl)
    simpa using this
  map_mul' σ τ := by
    rw [← ofAdd_add]
    congr 1
    have h : τ (tauE p n) =
        algebraMap (lay p 0) (Ext p n) ⟨C (zeta p n) ^ expo τ, pow_mem (C_mem_lay p _ 0) _⟩ *
          tauE p n :=
      Subtype.ext (by rw [expo_spec]; rfl)
    have := zmod_eq_of_eq (p := p) (n := n) (i := expo (σ * τ)) (j := expo σ + expo τ) (by
      rw [← expo_spec, AlgEquiv.mul_apply, h, map_mul, σ.commutes, IntermediateField.coe_mul,
        expo_spec, pow_add]
      change C (zeta p n) ^ expo τ * _ = _
      ring)
    rw [this]
    push_cast
    rfl

lemma galHom_injective (n : ℕ) : Function.Injective (galHom p n) := by
  refine (injective_iff_map_eq_one (galHom p n)).2 fun σ hσ => ?_
  change Multiplicative.ofAdd _ = 1 at hσ
  rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hσ
  apply gal_ext
  rw [expo_spec, ((C_zeta_prim p n).pow_eq_one_iff_dvd _).2 (by exact_mod_cast hσ), one_mul]
  rfl

lemma galHom_surjective (n : ℕ) : Function.Surjective (galHom p n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  intro a
  refine ⟨twistGal p (a.toAdd.val : ℕ) n, ?_⟩
  change Multiplicative.ofAdd _ = a
  rw [zmod_eq_of_eq (j := a.toAdd.val)
    (by rw [← expo_spec, twistGal_apply]; exact twistHom_tau p _ n)]
  simp

variable (p) in
/-- `Gal(K_n/K_0) ≃* ℤ/p^n`. -/
def galEquiv (n : ℕ) : (Ext p n ≃ₐ[lay p 0] Ext p n) ≃* Multiplicative (ZMod (p ^ n)) :=
  MulEquiv.ofBijective (galHom p n) ⟨galHom_injective n, galHom_surjective n⟩

lemma totallyRamified {n : ℕ} (σ : Ext p n ≃ₐ[lay p 0] Ext p n) (x : Ext p n)
    (hx : ‖(x : HS)‖ ≤ 1) : ‖((σ x : Ext p n) : HS) - x‖ < 1 := by
  rw [twistGal_eq σ, twistGal_apply]
  refine norm_lt_one_of_coeff fun q hq => ?_
  rw [coeff_sub, twistHom_coeff]
  rcases hq.lt_or_eq with hq | rfl
  · simp [coeff_eq_zero_of_norm_le_one hx hq]
  · simp

/-- `HS` is a normed `K`-algebra (the norm of `K` is the restriction of that of `HS`). -/
instance normedAlgebra_HS : NormedAlgebra Kf HS where
  norm_smul_le c x := by
    rw [Algebra.smul_def, norm_mul]
    rfl

variable (p) in
/-- The totally ramified Kummer `ℤ_p`-tower `K_n = ℂ((t))(t^{1/p^n})` inside `ℂ((t^ℚ))`, with
`n₀ = 0` and `Gal(K_n/K_0) ≃* ℤ/p^n`. -/
def kummerZpTower : ZpTower p Kf HS where
  layer := lay p
  mono := lay_mono p
  finiteDimensional _ := inferInstance
  isGalois _ := inferInstance
  base := 0
  galEquiv n _ := ⟨galEquiv p n⟩
  totallyRamified _ _ σ x hx := totallyRamified σ x hx

/-- The inhabitant (at `p = 3`): the tower `K_n = ℂ((t))(t^{1/3^n})` inside `K̄ = ℂ((t^ℚ))` over
`K = ℂ((t))`, with `n₀ = 0`, `Gal(K_n/K_0) ≃* ℤ/3^n` via `σ(t^{1/3^n}) = ζ^{e(σ)} t^{1/3^n}`,
and every `σ` acting trivially mod `𝔪`. This is the equal-characteristic-zero analogue of the
source's totally ramified `ℤ_p`-tower of a `p`-adic field (Brinon–Conrad, CMI notes, p. 199). -/
def inhabitant_ZpTower : ZpTower 3 Kf HS :=
  kummerZpTower 3

end NT.Witnesses.NumberTheory.LocalField.RamificationFiltration.Upper
