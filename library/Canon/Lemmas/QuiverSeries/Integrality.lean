/-
Integrality of the Möbius-inverted logarithmic derivatives of a ratio system over `ℤ[q, q⁻¹]`.
-/
import Canon.Lemmas.QuiverSeries.RatioSystem
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Integrality for ratio systems

For a ratio system `R` over `ℤ[q, q⁻¹]` the coefficients `ρ` of `euler (R v) / R v` satisfy two
rules: at a point where `q ^ 2` has order `k` the coefficient at `k • d` is the one at `d` at
`q ^ k`, and modulo prime powers they satisfy congruences under `q ↦ q ^ p`. Together these show
that their Möbius sums are divisible by the degree and by `(q ^ (2 * g) - 1) / (q ^ 2 - 1)`, which
is the integrality of the Donaldson–Thomas invariants of a symmetric quiver.
-/

noncomputable section

namespace QuiverSeries

open LaurentPolynomial Finset
open scoped ArithmeticFunction.Moebius

/-- The indeterminate of `ℤ[q, q⁻¹]` as a unit. -/
def qUnit : (LaurentPolynomial ℤ)ˣ := (isUnit_T 1).unit

/-- The underlying element of `qUnit`. -/
theorem qUnit_val : (qUnit : LaurentPolynomial ℤ) = T 1 := rfl

/-- Evaluation of an integer Laurent polynomial at a unit. -/
def evalAt {A : Type*} [CommRing A] (x : Aˣ) : LaurentPolynomial ℤ →+* A :=
  LaurentPolynomial.eval₂ (Int.castRingHom A) x

/-- The evaluation of a power of the indeterminate. -/
theorem evalAt_T {A : Type*} [CommRing A] (x : Aˣ) (n : ℤ) : evalAt x (T n) = ((x ^ n : Aˣ) : A) :=
  LaurentPolynomial.eval₂_T _ _ _

/-- Ring maps out of integer Laurent polynomials agree if they agree at the indeterminate. -/
theorem ringHom_ext_T {A : Type*} [CommRing A] {f g : LaurentPolynomial ℤ →+* A}
    (h : f (T 1) = g (T 1)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ)) ?_
  refine Polynomial.ringHom_ext (fun a => by simp) ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
  exact h

/-- A nonzero natural number is nonzero as an integer Laurent polynomial. -/
theorem natCast_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : LaurentPolynomial ℤ) ≠ 0 := fun h =>
  hn (by simpa using congrArg (evalAt (1 : ℤˣ)) h)

/-- Constants embed. -/
theorem C_injective (A : Type*) [CommRing A] :
    Function.Injective (LaurentPolynomial.C : A →+* LaurentPolynomial A) := fun a b h => by
  simpa only [← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using
    congrArg (fun f => AddMonoidAlgebra.coeff f 0) h

/-- Evaluation at a unit sends the indeterminate to that unit. -/
theorem map_qUnit {A : Type*} [CommRing A] (x : Aˣ) :
    Units.map (evalAt x : LaurentPolynomial ℤ →* A) qUnit = x :=
  Units.ext (by simp [qUnit_val, evalAt_T])

/-- The evaluation of an integer power of the indeterminate. -/
theorem evalAt_qUnit_zpow {A : Type*} [CommRing A] (x : Aˣ) (n : ℤ) :
    evalAt x ((qUnit ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = ((x ^ n : Aˣ) : A) :=
  (congrArg Units.val (map_zpow (Units.map (evalAt x : LaurentPolynomial ℤ →* A)) qUnit n)).trans
    (by rw [map_qUnit])

/-- The substitution `q ↦ q ^ s` of Laurent polynomials. -/
def adams (s : ℕ) : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ := evalAt (qUnit ^ s)

/-- Evaluating after substituting a power of the indeterminate. -/
theorem evalAt_adams {A : Type*} [CommRing A] (x : Aˣ) (s : ℕ) (r : LaurentPolynomial ℤ) :
    evalAt x (adams s r) = evalAt (x ^ s) r := by
  refine DFunLike.congr_fun (f := (evalAt x).comp (adams s)) (ringHom_ext_T ?_) r
  simp [adams, evalAt_T, qUnit_val]

/-- Substitutions of powers compose by multiplying the exponents. -/
theorem adams_adams (s t : ℕ) (r : LaurentPolynomial ℤ) : adams s (adams t r) = adams (s * t) r := by
  rw [adams, evalAt_adams, ← pow_mul]; rfl

/-- The Frobenius congruence: `f ^ p = f(q ^ p)` modulo `p`. -/
theorem adams_eq_pow_mod (p : ℕ) [Fact p.Prime] (r : LaurentPolynomial ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) (adams p r) =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) r ^ p := by
  have hchar : CharP (LaurentPolynomial (ZMod p)) p :=
    charP_of_injective_ringHom (C_injective (ZMod p)) p
  have hexp : ExpChar (LaurentPolynomial (ZMod p)) p := ExpChar.prime Fact.out
  refine DFunLike.congr_fun
    (f := (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))).comp (adams p))
    (g := (frobenius (LaurentPolynomial (ZMod p)) p).comp
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)))) (ringHom_ext_T ?_) r
  simp [adams, evalAt_T, qUnit_val, frobenius_def]
  rw [← map_pow, T_pow, mul_one]

/-- The kernel of reduction modulo `p`. -/
theorem dvd_of_map_eq_zero (p : ℕ) (r : LaurentPolynomial ℤ)
    (h : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) r = 0) :
    (p : LaurentPolynomial ℤ) ∣ r := by
  classical
  have hc : ∀ n, (p : ℤ) ∣ r.coeff n := by
    intro n
    have := congrArg (fun f => AddMonoidAlgebra.coeff f n) h
    simpa [AddMonoidAlgebra.coeff_mapRingHom, ← ZMod.intCast_zmod_eq_zero_iff_dvd] using this
  rw [← LaurentPolynomial.ext_iff.mpr (fun a => rfl) |>.trans (AddMonoidAlgebra.sum_coeff_single r)]
  refine Finset.dvd_sum fun n _ => ?_
  obtain ⟨c, hc⟩ := hc n
  rw [hc]
  exact ⟨C c * T n, by rw [single_eq_C_mul_T, map_mul, map_natCast, mul_assoc]⟩

section Series

open MvPowerSeries

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {C : σ → σ → ℤ}
  {R : (σ → ℤ) → MvPowerSeries σ (LaurentPolynomial ℤ)}

/-- The coefficient of the logarithmic derivative of a ratio. -/
abbrev rho (R : (σ → ℤ) → MvPowerSeries σ (LaurentPolynomial ℤ)) (v : σ → ℤ) (d : σ →₀ ℕ) :
    LaurentPolynomial ℤ := MvPowerSeries.coeff d (logDeriv (R v))

/-- The logarithmic derivative of the ratio along a multiple of a vector. -/
theorem rho_smul (h : IsRatioSystem qUnit C R) (v : σ → ℤ) (d : σ →₀ ℕ) (k : ℕ) :
    rho R ((k : ℤ) • v) d =
      (∑ j ∈ range k, ((qUnit ^ (2 * ((j : ℤ) * pairing v d)) : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ)) * rho R v d := by
  induction k with
  | zero => simp [rho, h.zero, logDeriv_one]
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℤ) • v = (k : ℤ) • v + v := by push_cast; rw [add_smul, one_smul]
    have hc : MvPowerSeries.constantCoeff (shift qUnit ((k : ℤ) • v) (R v)) = 1 := by
      rw [shift, constantCoeff_rescale, h.constantCoeff]
    have hs : logDeriv (shift qUnit ((k : ℤ) • v) (R v)) =
        shift qUnit ((k : ℤ) • v) (logDeriv (R v)) := logDeriv_rescale _ (h.constantCoeff v)
    simp only [rho] at ih ⊢
    rw [e, h.add, logDeriv_mul (h.constantCoeff _) hc, map_add, hs, coeff_shift, ih, pairing_smul,
      sum_range_succ, add_mul]

/-- At a point where `q ^ 2` has order `k`, the coefficient at `k • d` is that at `d` at `q ^ k`. -/
theorem evalAt_rho_nsmul {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {x : Aˣ} {k : ℕ}
    (hk : 0 < k) (hx : IsPrimitiveRoot ((x : A) ^ 2) k) (h : IsRatioSystem qUnit C R) (v : σ → ℤ)
    (d : σ →₀ ℕ) : evalAt x (rho R v (k • d)) = evalAt (x ^ k) (rho R v d) := by
  have h1 := h.map (evalAt x)
  have h2 := h.map (evalAt (x ^ k))
  rw [map_qUnit] at h1 h2
  have e := congrArg (fun F => MvPowerSeries.coeff (k • d) (logDeriv F)) (h1.expand_eq hk hx h2 v)
  simp only [logDeriv_map _ (h.constantCoeff _)] at e
  rw [logDeriv_expand k hk.ne' (h2.constantCoeff v), logDeriv_map _ (h.constantCoeff _)] at e
  rw [← map_natCast (MvPowerSeries.C (σ := σ) (R := A)), MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_expand_smul, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at e
  change evalAt x (rho R ((k : ℤ) • v) (k • d)) = _ at e
  rw [rho_smul h, map_mul, map_sum] at e
  have hone : x ^ (2 * k) = 1 := Units.ext (by simpa [pow_mul] using hx.pow_eq_one)
  have : ∀ j ∈ range k, evalAt x ((qUnit ^ (2 * ((j : ℤ) * pairing v (k • d))) :
      (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 1 := by
    intro j _
    rw [evalAt_qUnit_zpow, pairing_nsmul,
      show (2 : ℤ) * ((j : ℤ) * ((k : ℤ) * pairing v d)) = ((2 * k : ℕ) : ℤ) * (j * pairing v d) by
        push_cast; ring, zpow_mul, zpow_natCast, hone, one_zpow, Units.val_one]
  rw [Finset.sum_congr rfl this] at e
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne') e

omit [Fintype σ] [DecidableEq σ] in
/-- Prime power divisibility of `p ^ n * Z ^ n * euler Z`. -/
theorem prime_pow_dvd_coeff {p : ℕ} (hp : p.Prime) {ν : ℕ}
    (Z : MvPowerSeries σ (LaurentPolynomial ℤ)) {d : σ →₀ ℕ} (hν : p ^ ν ∣ d.degree) (n : ℕ) :
    (p : LaurentPolynomial ℤ) ^ ν ∣ (p : LaurentPolynomial ℤ) ^ n *
      MvPowerSeries.coeff d (Z ^ n * euler Z) := by
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero n) p hp.ne_one
  have ha : a ≤ n := by
    have h1 : p ^ a ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) ⟨b, hab⟩
    have h2 : a < p ^ a := Nat.lt_pow_self hp.one_lt
    omega
  set y := MvPowerSeries.coeff d (Z ^ n * euler Z)
  have e : ((n + 1 : ℕ) : LaurentPolynomial ℤ) * y =
      (d.degree : LaurentPolynomial ℤ) * MvPowerSeries.coeff d (Z ^ (n + 1)) := by
    rw [← coeff_euler, euler_pow, ← map_natCast (MvPowerSeries.C (σ := σ)
      (R := LaurentPolynomial ℤ)), MvPowerSeries.coeff_C_mul]
  have hbp : IsCoprime ((p : LaurentPolynomial ℤ) ^ ν) (b : LaurentPolynomial ℤ) := by
    have : IsCoprime ((p : ℤ) ^ ν) (b : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb)).pow_left
    simpa using this.map (Int.castRingHom (LaurentPolynomial ℤ))
  refine hbp.dvd_of_dvd_mul_left ?_
  obtain ⟨c, hc⟩ := hν
  refine ⟨(c : LaurentPolynomial ℤ) * (p : LaurentPolynomial ℤ) ^ (n - a) *
    MvPowerSeries.coeff d (Z ^ (n + 1)), ?_⟩
  calc (b : LaurentPolynomial ℤ) * ((p : LaurentPolynomial ℤ) ^ n * y)
      = (p : LaurentPolynomial ℤ) ^ (n - a) *
          (((p : LaurentPolynomial ℤ) ^ a * (b : LaurentPolynomial ℤ)) * y) := by
        rw [show (p : LaurentPolynomial ℤ) ^ n =
          (p : LaurentPolynomial ℤ) ^ (n - a) * (p : LaurentPolynomial ℤ) ^ a by
            rw [← pow_add, Nat.sub_add_cancel ha]]
        ring
    _ = (p : LaurentPolynomial ℤ) ^ (n - a) * (((n + 1 : ℕ) : LaurentPolynomial ℤ) * y) := by
        rw [show ((n + 1 : ℕ) : LaurentPolynomial ℤ) =
          (p : LaurentPolynomial ℤ) ^ a * (b : LaurentPolynomial ℤ) by exact_mod_cast congrArg _ hab]
    _ = _ := by
        rw [e, hc, Nat.cast_mul, Nat.cast_pow]
        ring

omit [Fintype σ] [DecidableEq σ] in
/-- Dwork's congruence for the logarithmic derivative of a series. -/
theorem prime_pow_dvd_logDeriv {p : ℕ} (hp : p.Prime) {ν : ℕ}
    {F : MvPowerSeries σ (LaurentPolynomial ℤ)} (hF : MvPowerSeries.constantCoeff F = 1)
    {d : σ →₀ ℕ} (hν : p ^ ν ∣ d.degree) :
    (p : LaurentPolynomial ℤ) ^ ν ∣ MvPowerSeries.coeff d
      (logDeriv F - MvPowerSeries.expand p hp.ne_zero (MvPowerSeries.map (adams p) (logDeriv F))) := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  let π := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))
  have hchar : CharP (LaurentPolynomial (ZMod p)) p :=
    charP_of_injective_ringHom (C_injective (ZMod p)) p
  have hexp : ExpChar (LaurentPolynomial (ZMod p)) p := ExpChar.prime hp
  set D := MvPowerSeries.expand p hp.ne_zero (MvPowerSeries.map (adams p) F) with hD
  have hD1 : MvPowerSeries.constantCoeff D = 1 := by simp [hD, hF]
  have hDinv : MvPowerSeries.constantCoeff (inv1 D) = 1 := by simp [inv1]
  set V := F ^ p * inv1 D with hV
  have hV1 : MvPowerSeries.constantCoeff V = 1 := by simp [hV, hF, hDinv]
  have hmap : MvPowerSeries.map π V = 1 := by
    have : MvPowerSeries.map π (F ^ p) = MvPowerSeries.map π D := by
      rw [hD, map_pow, MvPowerSeries.map_expand,
        ← MvPowerSeries.map_frobenius_expand p hp.ne_zero (f := MvPowerSeries.map π F),
        MvPowerSeries.map_expand]
      refine congrArg (MvPowerSeries.expand p hp.ne_zero) (MvPowerSeries.ext fun e => ?_)
      simp only [MvPowerSeries.coeff_map]
      rw [frobenius_def, ← adams_eq_pow_mod]
    rw [hV, map_mul, this, ← map_mul, mul_inv1 hD1, map_one]
  have hdvd : ∀ e, (p : LaurentPolynomial ℤ) ∣ MvPowerSeries.coeff e (V - 1) := fun e =>
    dvd_of_map_eq_zero p _ (by rw [← MvPowerSeries.coeff_map, map_sub, hmap, map_one, sub_self,
      map_zero])
  choose z hz using hdvd
  let Z : MvPowerSeries σ (LaurentPolynomial ℤ) := z
  have hVZ : V = 1 + (p : MvPowerSeries σ (LaurentPolynomial ℤ)) * Z := by
    rw [← sub_eq_iff_eq_add']
    ext1 e
    rw [hz, ← map_natCast (MvPowerSeries.C (σ := σ) (R := LaurentPolynomial ℤ)),
      MvPowerSeries.coeff_C_mul]
    rfl
  have hp0 : (p : MvPowerSeries σ (LaurentPolynomial ℤ)) ≠ 0 := by
    intro h0
    have := congrArg MvPowerSeries.constantCoeff h0
    simp only [map_natCast, map_zero] at this
    exact natCast_ne_zero hp.ne_zero this
  set H := logDeriv F - MvPowerSeries.expand p hp.ne_zero (MvPowerSeries.map (adams p) (logDeriv F))
  have hH : H * (1 + (p : MvPowerSeries σ (LaurentPolynomial ℤ)) * Z) = euler Z := by
    have hmF : MvPowerSeries.constantCoeff (MvPowerSeries.map (adams p) F) = 1 := by simp [hF]
    have hlV : logDeriv V = (p : MvPowerSeries σ (LaurentPolynomial ℤ)) * H := by
      have hinv : logDeriv (inv1 D) = -logDeriv D := by
        rw [eq_neg_iff_add_eq_zero, ← logDeriv_mul hDinv hD1, mul_comm, mul_inv1 hD1, logDeriv_one]
      rw [hV, logDeriv_mul (by simp [hF]) hDinv, logDeriv_pow hF, hinv, hD,
        logDeriv_expand p hp.ne_zero hmF, logDeriv_map _ hF, nsmul_eq_mul]
      simp only [H]
      ring
    have := logDeriv_mul_self hV1
    rw [hlV, hVZ, map_add, euler_one, zero_add, euler_mul, ← map_natCast (MvPowerSeries.C (σ := σ)
      (R := LaurentPolynomial ℤ)), euler_C, zero_mul, zero_add, map_natCast, mul_assoc] at this
    exact mul_left_cancel₀ hp0 this
  have hZ0 : MvPowerSeries.constantCoeff Z = 0 := by
    have := congrArg MvPowerSeries.constantCoeff hVZ
    rw [hV1, map_add, map_one, map_mul, map_natCast, left_eq_add, mul_eq_zero] at this
    exact this.resolve_left (natCast_ne_zero hp.ne_zero)
  set N := d.degree + 1
  set y := -((p : MvPowerSeries σ (LaurentPolynomial ℤ)) * Z)
  have hsum : H = euler Z * ∑ n ∈ range N, y ^ n + H * y ^ N := by
    have := geom_sum_mul_neg y N
    rw [← hH]
    linear_combination (-H) * this
  have htail : H * y ^ N ∈ tail N :=
    Ideal.mul_mem_left _ _ (pow_mem_tail (by simp [y, hZ0]) N)
  rw [hsum, map_add, htail d (by omega), add_zero, mul_sum, map_sum]
  refine Finset.dvd_sum fun n _ => ?_
  rw [show euler Z * y ^ n = MvPowerSeries.C ((-1) ^ n * (p : LaurentPolynomial ℤ) ^ n) *
      (Z ^ n * euler Z) by
    simp only [y, map_mul, map_pow, map_neg, map_one, map_natCast, neg_pow ((p : MvPowerSeries σ
      (LaurentPolynomial ℤ)) * Z), mul_pow]
    ring, MvPowerSeries.coeff_C_mul, mul_assoc]
  exact dvd_mul_of_dvd_right (prime_pow_dvd_coeff hp Z hν n) _

end Series

/-- A sum against the Möbius function over the divisors of `p ^ a * g`, paired along `p`. -/
theorem sum_moebius_pair {M : Type*} [AddCommGroup M] {p a g : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hg : ¬ p ∣ g) (f : ℕ → M) :
    ∑ s ∈ (p ^ a * g).divisors, μ s • f s = ∑ j ∈ g.divisors, μ j • (f j - f (p * j)) := by
  have hcop : Nat.Coprime (p ^ a) g := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hg).pow_left a
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((p ^ a).divisors ×ˢ g.divisors : Finset _) := by
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy h
    simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors] at hx hy h
    have h1 : i = i' := Nat.dvd_antisymm
      (((hcop.coprime_dvd_left hx.1.1).coprime_dvd_right hy.2.1).dvd_of_dvd_mul_right
        (h ▸ dvd_mul_right i j))
      (((hcop.coprime_dvd_left hy.1.1).coprime_dvd_right hx.2.1).dvd_of_dvd_mul_right
        (h.symm ▸ dvd_mul_right i' j'))
    have hi : i ≠ 0 := fun h0 => hx.1.2 (Nat.eq_zero_of_zero_dvd (h0 ▸ hx.1.1))
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi) (h.trans (h1 ▸ rfl)))
  have himg : (p ^ a * g).divisors =
      ((p ^ a).divisors ×ˢ g.divisors).image fun x : ℕ × ℕ => x.1 * x.2 := by
    ext n
    have hne : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hg0 : g ≠ 0 := by rintro rfl; exact hg (dvd_zero p)
    simp [Nat.dvd_mul, hg0, hp.ne_zero, and_assoc]
  rw [himg, sum_image hinj, sum_product, Nat.sum_divisors_prime_pow hp,
    ← Finset.sum_subset (s₁ := range 2) (fun i hi => mem_range.mpr (by
      have := mem_range.mp hi; omega)) (fun i _ hi => ?_)]
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, one_mul,
      ← sum_add_distrib, smul_sub]
    refine sum_congr rfl fun j hj => ?_
    have hpj : Nat.Coprime p j := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
      hg (h.trans (Nat.dvd_of_mem_divisors hj))
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpj,
      ArithmeticFunction.moebius_apply_prime hp, neg_one_mul, neg_smul, sub_eq_add_neg]
  · refine sum_eq_zero fun j _ => ?_
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree, zero_smul]
    intro h
    have hi2 : 2 ≤ i := not_lt.mp fun h2 => hi (mem_range.mpr h2)
    exact hp.ne_one (Nat.isUnit_iff.mp (h p ((dvd_mul_right (p * p) _).trans (dvd_of_eq rfl) |>.trans
      (mul_dvd_mul_right (by rw [← pow_two]; exact pow_dvd_pow p hi2) j))))

/-- The Möbius sum `∑ μ s • r (g / s) (q ^ s)` over the divisors of `g`. -/
def moebiusSum (g : ℕ) (r : ℕ → LaurentPolynomial ℤ) : LaurentPolynomial ℤ :=
  ∑ s ∈ g.divisors, μ s • adams s (r (g / s))

/-- Congruences along every prime make the Möbius sum divisible by the degree. -/
theorem natCast_dvd_moebiusSum {g e : ℕ} (hg : g ≠ 0) (r : ℕ → LaurentPolynomial ℤ)
    (hcong : ∀ p ν m : ℕ, p.Prime → p ^ ν ∣ m * e →
      (p : LaurentPolynomial ℤ) ^ ν ∣ r m - if p ∣ m then adams p (r (m / p)) else 0) :
    ((g * e : ℕ) : LaurentPolynomial ℤ) ∣ moebiusSum g r := by
  have key : ∀ p ν : ℕ, p.Prime → p ^ ν ∣ g * e →
      (p : LaurentPolynomial ℤ) ^ ν ∣ moebiusSum g r := by
    intro p ν hp hν
    obtain ⟨a, g', hg', hga⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg p hp.ne_one
    rcases eq_or_ne a 0 with rfl | ha
    · rw [pow_zero, one_mul] at hga
      subst hga
      have hνe : p ^ ν ∣ e :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hg').pow_left ν |>.dvd_of_dvd_mul_left hν
      refine dvd_sum fun s hs => ?_
      have hm : ¬ p ∣ g / s := fun h =>
        hg' (h.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hs)))
      have := hcong p ν (g / s) hp (hνe.mul_left _)
      rw [if_neg hm, sub_zero] at this
      rw [zsmul_eq_mul]
      exact dvd_mul_of_dvd_right (by simpa using map_dvd (adams s) this) _
    · rw [moebiusSum, hga, sum_moebius_pair hp ha hg' (fun s => adams s (r (p ^ a * g' / s)))]
      refine dvd_sum fun j hj => ?_
      have hj' : j ∣ g' := Nat.dvd_of_mem_divisors hj
      have hdiv : p ^ a * g' / j = p ^ a * (g' / j) := Nat.mul_div_assoc _ hj'
      have hpm : p ∣ p ^ a * g' / j := by rw [hdiv]; exact (dvd_pow_self p ha).mul_right _
      have hνm : p ^ ν ∣ p ^ a * g' / j * e := by
        refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hg' (h.trans hj')).pow_left ν
          |>.dvd_of_dvd_mul_left (m := j) ?_
        rw [← mul_assoc, Nat.mul_div_cancel' (hj'.mul_left _), ← hga]
        exact hν
      have := map_dvd (adams j) (hcong p ν _ hp hνm)
      rw [if_pos hpm, map_sub, adams_adams, map_pow, map_natCast, Nat.div_div_eq_div_mul] at this
      rw [mul_comm p j, zsmul_eq_mul]
      exact dvd_mul_of_dvd_right this _
  generalize g * e = n at key
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p ν hp _ => simpa using key p ν hp dvd_rfl
  | zero =>
    have h2 := fun ν => key 2 ν Nat.prime_two (dvd_zero _)
    rw [Nat.cast_zero, zero_dvd_iff]
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, (moebiusSum g r).coeff i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (LaurentPolynomial.ext fun i => by simpa using hall i)
    obtain ⟨c, hc⟩ := h2 ((moebiusSum g r).coeff i).natAbs
    have : ((2 : ℤ) ^ ((moebiusSum g r).coeff i).natAbs) ∣ (moebiusSum g r).coeff i := by
      refine ⟨c.coeff i, ?_⟩
      conv_lhs => rw [hc]
      rw [← Nat.cast_pow, ← map_natCast LaurentPolynomial.C, ← smul_eq_C_mul,
        AddMonoidAlgebra.coeff_smul]
      simp
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natAbs_dvd_natAbs.mpr this)
    rw [Int.natAbs_pow] at this
    exact absurd this (not_le.mpr (Nat.lt_two_pow_self))
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [Nat.cast_mul]
    refine IsCoprime.mul_dvd ?_ (iha fun p ν hp h => key p ν hp (h.mul_right _))
      (ihb fun p ν hp h => key p ν hp (h.mul_left _))
    simpa using (Nat.isCoprime_iff_coprime.mpr hab).map (Int.castRingHom (LaurentPolynomial ℤ))

/-- The reduction at roots of unity makes the Möbius sum vanish there. -/
theorem evalAt_moebiusSum_eq_zero {A : Type*} [CommRing A] [IsDomain A] {g : ℕ} (hg : g ≠ 0)
    (r : ℕ → LaurentPolynomial ℤ)
    (hroot : ∀ (x : Aˣ) (k m : ℕ), 0 < k → IsPrimitiveRoot ((x : A) ^ 2) k →
      evalAt x (r (k * m)) = evalAt (x ^ k) (r m))
    {x : Aˣ} (hx : ((x : A) ^ 2) ^ g = 1) (hne : (x : A) ^ 2 ≠ 1) :
    evalAt x (moebiusSum g r) = 0 := by
  set k := orderOf ((x : A) ^ 2) with hk
  have hkg : k ∣ g := orderOf_dvd_of_pow_eq_one hx
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkg (Nat.pos_of_ne_zero hg)
  obtain ⟨p, hp, hpk⟩ : ∃ p, p.Prime ∧ p ∣ k :=
    Nat.exists_prime_and_dvd fun h1 => hne (orderOf_eq_one_iff.mp h1)
  obtain ⟨a, g', hg', hga⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg p hp.ne_one
  have ha : a ≠ 0 := by rintro rfl; exact hg' (by simpa [hga] using hpk.trans hkg)
  have hterm : ∀ s, s ∣ g →
      evalAt x (adams s (r (g / s))) = evalAt (x ^ Nat.lcm s k) (r (g / Nat.lcm s k)) := by
    intro s hs
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs (Nat.pos_of_ne_zero hg)
    obtain ⟨c, hc⟩ := Nat.dvd_lcm_left s k
    obtain ⟨m, hm⟩ : Nat.lcm s k ∣ g := Nat.lcm_dvd hs hkg
    have hL : 0 < Nat.lcm s k := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hs0.ne' hk0.ne')
    have hc0 : 0 < c := by rcases Nat.eq_zero_or_pos c with rfl | h <;> simp_all
    have hroot2 : IsPrimitiveRoot (((x ^ s : Aˣ) : A) ^ 2) c := by
      refine ⟨?_, fun l hl => ?_⟩
      · rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul,
          show s * (2 * c) = 2 * Nat.lcm s k by rw [hc]; ring, pow_mul]
        exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right s k)
      · rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul,
          show s * (2 * l) = 2 * (s * l) by ring, pow_mul] at hl
        have : Nat.lcm s k ∣ s * l :=
          Nat.lcm_dvd (dvd_mul_right _ _) (orderOf_dvd_of_pow_eq_one hl)
        rw [hc] at this
        exact Nat.dvd_of_mul_dvd_mul_left hs0 this
    have e1 : g / s = c * m := by
      rw [hm, hc, mul_assoc, Nat.mul_div_cancel_left _ hs0]
    have e2 : g / Nat.lcm s k = m := by rw [hm, Nat.mul_div_cancel_left _ hL]
    rw [evalAt_adams, e1, hroot _ c m hc0 hroot2, e2, ← pow_mul, ← hc]
  rw [moebiusSum, hga, sum_moebius_pair hp ha hg', map_sum]
  refine sum_eq_zero fun j hj => ?_
  rw [← hga, map_zsmul, map_sub, hterm j ?_, hterm (p * j) ?_]
  · have hj' : ¬ p ∣ j := fun h => hg' (h.trans (Nat.dvd_of_mem_divisors hj))
    have hlcm : Nat.lcm (p * j) k = Nat.lcm j k :=
      Nat.dvd_antisymm (Nat.lcm_dvd (((Nat.Prime.coprime_iff_not_dvd hp).mpr hj').mul_dvd_of_dvd_of_dvd
          (hpk.trans (Nat.dvd_lcm_right j k)) (Nat.dvd_lcm_left j k)) (Nat.dvd_lcm_right j k))
        (Nat.lcm_dvd ((dvd_mul_left j p).trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _))
    rw [hlcm, sub_self, smul_zero]
  · rw [hga]; exact mul_dvd_mul (dvd_pow_self p ha) (Nat.dvd_of_mem_divisors hj)
  · rw [hga]; exact (Nat.dvd_of_mem_divisors hj).mul_left _

/-- A Laurent polynomial vanishing at every `2 g`th root of unity other than `±1` is a multiple of
`∑ q ^ (2 j)`, `j < g`. -/
theorem geomSum_dvd {g : ℕ} (hg : g ≠ 0) (r : LaurentPolynomial ℤ)
    (h : ∀ x : ℂˣ, ((x : ℂ) ^ 2) ^ g = 1 → (x : ℂ) ^ 2 ≠ 1 → evalAt x r = 0) :
    (∑ j ∈ range g, (T 2 : LaurentPolynomial ℤ) ^ j) ∣ r := by
  obtain ⟨N, P, hP⟩ := exists_T_pow r
  let M : Polynomial ℤ := ∑ j ∈ range g, ((Polynomial.X : Polynomial ℤ) ^ 2) ^ j
  have hM : M.Monic :=
    (Polynomial.monic_X_pow 2).geom_sum (by simp) hg
  have hMdvd : M ∣ Polynomial.X ^ (2 * g) - 1 :=
    ⟨Polynomial.X ^ 2 - 1, by rw [geom_sum_mul, pow_mul]⟩
  have hdvd : M ∣ P := by
    refine (Polynomial.map_dvd_map (Int.castRingHom ℂ) Int.cast_injective hM).mp ?_
    set M' := M.map (Int.castRingHom ℂ)
    have hsep : M'.Separable := by
      refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd _ hMdvd)
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      exact Polynomial.separable_X_pow_sub_C 1 (by simp [hg]) one_ne_zero
    rw [(IsAlgClosed.splits M').eq_prod_roots_of_monic (hM.map _)]
    rcases eq_or_ne (P.map (Int.castRingHom ℂ)) 0 with h0 | h0
    · simp [h0]
    rw [Multiset.prod_X_sub_C_dvd_iff_le_roots h0]
    refine (Multiset.le_iff_subset (Polynomial.nodup_roots hsep)).mpr fun z hz => ?_
    rw [Polynomial.mem_roots (hM.map _).ne_zero] at hz
    rw [Polynomial.mem_roots h0]
    have hzsum : ∑ j ∈ range g, (z ^ 2) ^ j = 0 := by
      simpa [M', M, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X] using hz
    have hz1 : (z ^ 2) ^ g = 1 := by
      have := geom_sum_mul (z ^ 2) g
      rw [hzsum, zero_mul] at this
      exact sub_eq_zero.mp this.symm
    have hz2 : z ^ 2 ≠ 1 := fun e => by
      rw [e] at hzsum; simp [hg] at hzsum
    have hz0 : z ≠ 0 := by
      rintro rfl; simp [hg] at hz1
    have := h (Units.mk0 z hz0) hz1 hz2
    have e2 : evalAt (Units.mk0 z hz0) (Polynomial.toLaurent P) = 0 := by
      rw [hP, map_mul, this, zero_mul]
    rw [evalAt, eval₂_toLaurent] at e2
    simpa [Polynomial.IsRoot, Polynomial.eval_map] using e2
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨Polynomial.toLaurent Q * T (-(N : ℤ)), ?_⟩
  have e : Polynomial.toLaurent M = ∑ j ∈ range g, (T 2 : LaurentPolynomial ℤ) ^ j := by
    simp [M, T_pow]
  rw [← e, ← mul_assoc, ← map_mul, ← hQ, hP, mul_T_assoc, add_neg_cancel, T_zero, mul_one]

/-- Integrality: the Möbius sum times `q⁻¹ - q` is the degree times `q ^ (2 g) - 1` times a
Laurent polynomial with integer coefficients. -/
theorem exists_moebiusSum_eq {g e : ℕ} (hg : g ≠ 0) (he : e ≠ 0) (r : ℕ → LaurentPolynomial ℤ)
    (hcong : ∀ p ν m : ℕ, p.Prime → p ^ ν ∣ m * e →
      (p : LaurentPolynomial ℤ) ^ ν ∣ r m - if p ∣ m then adams p (r (m / p)) else 0)
    (hroot : ∀ (x : ℂˣ) (k m : ℕ), 0 < k → IsPrimitiveRoot ((x : ℂ) ^ 2) k →
      evalAt x (r (k * m)) = evalAt (x ^ k) (r m)) :
    ∃ W : LaurentPolynomial ℤ,
      (T (-1) - T 1) * moebiusSum g r =
        ((g * e : ℕ) : LaurentPolynomial ℤ) * (T 2 ^ g - 1) * W := by
  obtain ⟨S, hS⟩ := natCast_dvd_moebiusSum hg r hcong
  obtain ⟨Q, hQ⟩ := geomSum_dvd hg S fun x hx hne => by
    have := evalAt_moebiusSum_eq_zero hg r hroot hx hne
    rw [hS, map_mul, map_natCast] at this
    exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr (mul_ne_zero hg he))
  refine ⟨-T (-1) * Q, ?_⟩
  have hT : (T (-1) : LaurentPolynomial ℤ) * T 2 = T 1 := by rw [← T_add]; norm_num
  rw [hS, hQ, ← geom_sum_mul (T 2 : LaurentPolynomial ℤ) g]
  linear_combination (((g * e : ℕ) : LaurentPolynomial ℤ) *
    (∑ j ∈ range g, (T 2 : LaurentPolynomial ℤ) ^ j) * Q) * hT

end QuiverSeries
