import Canon.NumberTheory.ClassFieldTheory.RayClassGroup
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Basic

noncomputable section

open IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

namespace NumberField.RayClassGroupSanity

variable {K : Type*} [Field K] [NumberField K]

/-- The `v`-adic order `count K v` as a homomorphism on invertible fractional ideals. -/
def countHom (v : HeightOneSpectrum (𝓞 K)) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (count K v (I : FractionalIdeal (𝓞 K)⁰ K))
  map_one' := by simp [count_one]
  map_mul' I J := by
    rw [Units.val_mul, count_mul K v I.ne_zero J.ne_zero, ofAdd_add]

/-- The prime `v` as an invertible fractional ideal. -/
def primeUnit (v : HeightOneSpectrum (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

/-- A prime `p ∉ S` lies in `I^S`. -/
theorem primeUnit_mem_idealsAwayFrom {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : primeUnit v ∈ idealsAwayFrom K S :=
  Subgroup.subset_closure ⟨v, hv, rfl⟩

/-- Every element of `I^S` has `ord_p = 0` at each `p ∈ S`. -/
theorem count_eq_zero_of_mem_idealsAwayFrom {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hI : I ∈ idealsAwayFrom K S) : count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  have hle : idealsAwayFrom K S ≤ (countHom v).ker := by
    rw [idealsAwayFrom, Subgroup.closure_le]
    rintro J ⟨w, hw, hJ⟩
    have hwv : w ≠ v := by rintro rfl; exact hw hv
    simp [countHom, hJ, count_maximal_coprime K v hwv]
  simpa [countHom] using hle hI

/-- An invertible fractional ideal with `ord_p = 0` at every `p ∈ S` lies in `I^S`. -/
theorem mem_idealsAwayFrom_of_count {S : Set (HeightOneSpectrum (𝓞 K))}
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : ∀ v ∈ S, count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0) :
    I ∈ idealsAwayFrom K S := by
  let f : HeightOneSpectrum (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ := fun v =>
    primeUnit v ^ count K v (I : FractionalIdeal (𝓞 K)⁰ K)
  have hfin : Function.HasFiniteMulSupport f := by
    refine (Filter.eventually_cofinite.mp
      (finite_factors (I : FractionalIdeal (𝓞 K)⁰ K))).subset fun v hv => ?_
    intro hc
    exact hv (by simp only [f, hc, zpow_zero])
  have hI : I = ∏ᶠ v, f v := by
    apply Units.ext
    have := map_finprod (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)) hfin
    simp only [Units.coeHom_apply] at this
    rw [this]
    simp only [f, Units.val_zpow_eq_zpow_val, primeUnit, Units.val_mk0]
    exact (finprod_heightOneSpectrum_factorization' K I.ne_zero).symm
  rw [hI]
  refine finprod_induction (· ∈ idealsAwayFrom K S) (one_mem _) (fun _ _ => mul_mem) fun v => ?_
  by_cases hv : v ∈ S
  · simp only [f, h v hv, zpow_zero]; exact one_mem _
  · exact zpow_mem (primeUnit_mem_idealsAwayFrom hv) _

/-- In a finite flat extension of rank `1`, every prime above a prime `p` has `e = f = 1`. -/
theorem ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_finrank_eq_one {R S : Type*} [CommRing R]
    [IsDomain R] [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] (h : Module.finrank R S = 1) (q : Ideal S)
    (hq : q ∈ p.primesOver S) :
    q.ramificationIdx R = 1 ∧ q.inertiaDeg R = 1 := by
  classical
  have : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p S
  rw [h] at hsum
  have := hq.1
  have hle : q.ramificationIdx R * q.inertiaDeg R ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun r : p.primesOver S => r.1.ramificationIdx R * r.1.inertiaDeg R)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, hq⟩)
  have h1 : q.ramificationIdx R * q.inertiaDeg R = 1 :=
    le_antisymm hle (Nat.mul_pos (Ideal.ramificationIdx_pos q R) (Ideal.inertiaDeg_pos q R))
  exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩

omit [NumberField K] in
/-- Over `K / K`, every prime above a prime `v` of `K` has `e = f = 1`. -/
theorem primesOver_self (v : HeightOneSpectrum (𝓞 K)) (P : Ideal (𝓞 K))
    (hP : P ∈ v.asIdeal.primesOver (𝓞 K)) :
    P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1 :=
  have := v.isPrime
  ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_finrank_eq_one v.asIdeal
    (Module.finrank_self (𝓞 K)) P hP

/-- In `ℚ(ζ₄)` a primitive fourth root of unity squares to `-1`. -/
theorem exists_sq_eq_neg_one_cyclotomicFour : ∃ ζ : CyclotomicField 4 ℚ, ζ ^ 2 = -1 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have h2 : IsPrimitiveRoot ((IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)) ^ 2) 2 := by
    simpa using (IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).pow_of_dvd
      two_ne_zero (by norm_num : 2 ∣ 4)
  exact ⟨_, h2.eq_neg_one_of_two_right⟩

/-- `x² - 6y² = -1` has no rational solution: clearing denominators gives `a² + d² = 6b²` with
`d ≠ 0`, and `v₃(6b²)` is odd, so `6b²` is not a sum of two squares. -/
theorem rat_sq_sub_six_mul_sq_ne_neg_one (x y : ℚ) : x ^ 2 - 6 * y ^ 2 ≠ -1 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set A : ℤ := x.num * y.den
  set B : ℤ := y.num * x.den
  set D : ℕ := x.den * y.den
  have hD : (D : ℚ) ≠ 0 := by positivity
  have hx : x = A / D := by
    simp only [A, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_div_mul_right _ _ (by positivity), Rat.num_div_den]
  have hy : y = B / D := by
    simp only [B, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_comm (x.den : ℚ), mul_div_mul_right _ _ (by positivity), Rat.num_div_den]
  have hZ : A ^ 2 + (D : ℤ) ^ 2 = 6 * B ^ 2 := by
    rw [hx, hy] at h
    field_simp at h
    exact_mod_cast (by linear_combination h : (A : ℚ) ^ 2 + (D : ℚ) ^ 2 = 6 * (B : ℚ) ^ 2)
  have hN : 6 * B.natAbs ^ 2 = A.natAbs ^ 2 + D ^ 2 := by
    zify; simp only [sq_abs]; exact hZ.symm
  have hB : B.natAbs ≠ 0 := by
    intro h0
    rw [h0] at hN
    have : D = 0 := by nlinarith
    exact hD (by rw [this, Nat.cast_zero])
  have h3 := Nat.eq_sq_add_sq_iff.mp ⟨_, _, hN⟩ 3
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ⟨2 * B.natAbs ^ 2, by ring⟩, by positivity⟩)
    rfl
  rw [padicValNat.mul (by norm_num) (pow_ne_zero 2 hB), padicValNat.pow _ 2,
    show (6 : ℕ) = 3 * 2 from rfl, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)] at h3
  exact Nat.not_even_iff_odd.mpr ⟨padicValNat 3 B.natAbs, by ring⟩ h3

/-- In a quadratic field `F` containing `s` with `s² = 6`, write `w = x(w) + y(w) s` in the
`ℚ`-basis `(1, s)`. Then `N(w) = x(w)² - 6 y(w)²`, and for each real `r` with `r² = 6` there is a
real embedding `σ` with `σ(s) = r` and `σ(w) = x(w) + y(w) r`. -/
theorem exists_coords_sqrtSix {F : Type*} [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) {s : F} (hs : s ^ 2 = 6) :
    ∃ x y : F → ℚ, (∀ w, Algebra.norm ℚ w = x w ^ 2 - 6 * y w ^ 2) ∧
      ∀ r : ℝ, r ^ 2 = 6 →
        ∃ σ : F →+* ℝ, σ s = r ∧ ∀ w, σ w = x w + y w * r := by
  have hli : LinearIndependent ℚ ![1, s] := by
    refine LinearIndependent.pair_iff.mpr fun a c h => ?_
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
    by_cases hc : c = 0
    · subst hc
      simpa using h
    exfalso
    have hs' : s = algebraMap ℚ F (-a / c) := by
      have : algebraMap ℚ F c ≠ 0 := by simpa using hc
      rw [map_div₀, map_neg]
      field_simp
      linear_combination h
    have h6 : (-a / c) ^ 2 = 6 := by
      apply (algebraMap ℚ F).injective
      rw [map_pow, ← hs', hs, map_ofNat]
    have : IsSquare ((6 : ℕ) : ℚ) := ⟨-a / c, by rw [← sq, h6]; norm_num⟩
    obtain ⟨r, hr⟩ := Rat.isSquare_natCast_iff.mp this
    have : r ≤ 3 := by nlinarith
    interval_cases r <;> omega
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hF])
  have hB : ∀ i, B i = ![1, s] i := fun i => by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hrepr : ∀ a c : ℚ, B.repr (algebraMap ℚ F a + algebraMap ℚ F c * s) 0 = a ∧
      B.repr (algebraMap ℚ F a + algebraMap ℚ F c * s) 1 = c := by
    intro a c
    have : algebraMap ℚ F a + algebraMap ℚ F c * s = a • B 0 + c • B 1 := by
      rw [hB, hB, Algebra.smul_def, Algebra.smul_def]; simp
    rw [this]
    simp
  have hdec : ∀ w, w = algebraMap ℚ F (B.repr w 0) + algebraMap ℚ F (B.repr w 1) * s := by
    intro w
    conv_lhs => rw [← B.sum_repr w]
    rw [Fin.sum_univ_two, hB, hB, Algebra.smul_def, Algebra.smul_def]
    simp
  have hmul : ∀ w w', w * w' =
      algebraMap ℚ F (B.repr w 0 * B.repr w' 0 + 6 * (B.repr w 1 * B.repr w' 1)) +
        algebraMap ℚ F (B.repr w 0 * B.repr w' 1 + B.repr w 1 * B.repr w' 0) * s := by
    intro w w'
    conv_lhs => rw [hdec w, hdec w']
    simp only [map_add, map_mul, map_ofNat]
    linear_combination (algebraMap ℚ F (B.repr w 1) * algebraMap ℚ F (B.repr w' 1)) * hs
  refine ⟨fun w => B.repr w 0, fun w => B.repr w 1, fun w => ?_, fun r hr => ?_⟩
  · rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
    simp only [Algebra.leftMulMatrix_eq_repr_mul, hB]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have h1 := hrepr (6 * B.repr w 1) (B.repr w 0)
    rw [show algebraMap ℚ F (6 * B.repr w 1) + algebraMap ℚ F (B.repr w 0) * s = w * s by
      conv_rhs => rw [hdec w]
      simp only [map_mul, map_ofNat]
      linear_combination (-algebraMap ℚ F (B.repr w 1)) * hs] at h1
    rw [h1.1, h1.2]
    ring
  · have hs0 : B.repr s 0 = 0 ∧ B.repr s 1 = 1 := by
      simpa using hrepr 0 1
    refine ⟨{ toFun := fun w => B.repr w 0 + B.repr w 1 * r
              map_one' := ?_
              map_mul' := fun w w' => ?_
              map_zero' := by simp
              map_add' := fun w w' => by simp; ring }, ?_, fun w => rfl⟩
    · have := hrepr 1 0
      simp only [map_one, map_zero, zero_mul, add_zero] at this
      simp [this.1, this.2]
    · have := hrepr (B.repr w 0 * B.repr w' 0 + 6 * (B.repr w 1 * B.repr w' 1))
        (B.repr w 0 * B.repr w' 1 + B.repr w 1 * B.repr w' 0)
      rw [← hmul] at this
      simp only [this.1, this.2]
      push_cast
      linear_combination (↑(B.repr w 1) * ↑(B.repr w' 1) : ℝ) * hr.symm
    · show (B.repr s 0 : ℝ) + B.repr s 1 * r = r
      rw [hs0.1, hs0.2]; simp

/-- The prime `(5)` of `𝓞 ℚ`, transported from `(5) ⊆ ℤ` along `𝓞 ℚ ≃ ℤ`. -/
def primeFive : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.map Rat.ringOfIntegersEquiv.symm (Ideal.span {(5 : ℤ)})
  isPrime := by
    have : (Ideal.span {(5 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr
        (Int.prime_iff_natAbs_prime.mpr Nat.prime_five)
    exact Ideal.map_isPrime_of_equiv _
  ne_bot := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective Rat.ringOfIntegersEquiv.symm.injective,
      Ideal.span_singleton_eq_bot]
    norm_num

/-- The modulus `m = 5·∞` of `ℚ`: `m(5) = 1` and the real place divides `m`. -/
def modulusFiveInf : Modulus ℚ where
  finite := Finsupp.single primeFive 1
  infinite := {Rat.infinitePlace}
  isReal_of_mem w hw := by
    rw [Finset.mem_singleton.mp hw]
    exact Rat.isReal_infinitePlace

/-- Test (Milne, footnote 9): `-5` is totally positive in `ℚ(i) = ℚ(ζ₄)`, which has no real
embedding. Catalogue: nt-def-totally-positive. -/
theorem isTotallyPositive_neg_five_cyclotomicFour :
    IsTotallyPositive (-5 : CyclotomicField 4 ℚ) := fun σ => by
  obtain ⟨ζ, hζ⟩ := exists_sq_eq_neg_one_cyclotomicFour
  have h : σ ζ ^ 2 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  exfalso
  linarith [sq_nonneg (σ ζ)]

/-- Non-instance (Milne, footnote 9): `-5` is not totally positive in `ℚ`.
Catalogue: nt-def-totally-positive. -/
theorem not_isTotallyPositive_neg_five_rat : ¬IsTotallyPositive (-5 : ℚ) := fun h => by
  have := h (Rat.castHom ℝ)
  norm_num at this

/-- Non-instance: `0` is not totally positive (the inequality is strict).
Catalogue: nt-def-totally-positive. -/
theorem not_isTotallyPositive_zero_rat : ¬IsTotallyPositive (0 : ℚ) := fun h => by
  have := h (Rat.castHom ℝ)
  norm_num at this

/-- Test (Milne, Example 1.8(b)): the narrow class group of `ℚ` is trivial.
Catalogue: nt-def-narrow-class-group-2. -/
theorem subsingleton_narrowClassGroup_rat : Subsingleton (narrowClassGroup ℚ) := by
  have : IsPrincipalIdealRing (𝓞 ℚ) := classNumber_eq_one_iff.mp Rat.classNumber_eq
  suffices h : ∀ z : narrowClassGroup ℚ, z = 1 from ⟨fun x y => by rw [h x, h y]⟩
  intro z
  induction z using QuotientGroup.induction_on with
  | H I =>
    rw [QuotientGroup.eq_one_iff]
    obtain ⟨x, hx⟩ := (isPrincipal_iff (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)).mp inferInstance
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact I.ne_zero (by rw [hx, spanSingleton_zero])
    refine Subgroup.subset_closure ⟨Units.mk0 |x| (abs_ne_zero.mpr hx0), fun σ => ?_, ?_⟩
    · simpa [eq_ratCast] using hx0
    · rw [toPrincipalIdeal_eq_iff, hx, Units.val_mk0, spanSingleton_eq_spanSingleton]
      rcases abs_choice x with h | h
      · exact ⟨1, by rw [h, one_smul]⟩
      · exact ⟨-1, by rw [h, Units.neg_smul, one_smul, neg_neg]⟩

/-- Characterisation: the narrow class of a principal ideal `(a)` is trivial exactly when
`(a) = (b)` for a totally positive `b`. Catalogue: nt-def-narrow-class-group-2. -/
theorem narrowClass_toPrincipalIdeal_eq_one_iff (a : Kˣ) :
    (QuotientGroup.mk (toPrincipalIdeal (𝓞 K) K a) : narrowClassGroup K) = 1 ↔
      ∃ b : Kˣ, IsTotallyPositive (b : K) ∧
        toPrincipalIdeal (𝓞 K) K b = toPrincipalIdeal (𝓞 K) K a := by
  have key : ∀ x ∈ Subgroup.closure
      (toPrincipalIdeal (𝓞 K) K '' {b : Kˣ | IsTotallyPositive (b : K)}),
      ∃ b : Kˣ, IsTotallyPositive (b : K) ∧ toPrincipalIdeal (𝓞 K) K b = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, fun σ => by simp, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨c, hc, rfl⟩ := hy
      exact ⟨b * c, fun σ => by simpa using mul_pos (hb σ) (hc σ), map_mul _ _ _⟩
    | inv x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨b⁻¹, fun σ => by simpa using hb σ, map_inv _ _⟩
  rw [QuotientGroup.eq_one_iff]
  exact ⟨key _, fun ⟨b, hb, e⟩ => Subgroup.subset_closure ⟨b, hb, e⟩⟩

/-- Test, separating half (Milne, Example 0.6): in `F = ℚ(√6)`, the narrow class of `(√6)` is
not trivial, although `(√6)` is principal. A totally positive generator `√6 · u`, `u` a unit, has
`σ(u)` of opposite signs at the two real embeddings. Then `N(u) = -1`, i.e. `x² - 6y² = -1` over
`ℚ`, which has no solution. Catalogue: nt-def-narrow-class-group-2. -/
theorem narrowClass_toPrincipalIdeal_ne_one_of_sq_eq_six (F : Type*) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) (s : Fˣ) (hs : (s : F) ^ 2 = 6) :
    (QuotientGroup.mk (toPrincipalIdeal (𝓞 F) F s) : narrowClassGroup F) ≠ 1 := by
  obtain ⟨x, y, hN, hσ⟩ := exists_coords_sqrtSix hF hs
  rw [Ne, narrowClass_toPrincipalIdeal_eq_one_iff]
  rintro ⟨b, hb, e⟩
  rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal, spanSingleton_eq_spanSingleton] at e
  obtain ⟨u, hu⟩ := e
  rw [Units.smul_def, Algebra.smul_def] at hu
  set w : F := algebraMap (𝓞 F) F u
  have hr : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have h6 : (0 : ℝ) < √6 := by positivity
  obtain ⟨σ₁, hs₁, hσ₁⟩ := hσ √6 hr
  obtain ⟨σ₂, hs₂, hσ₂⟩ := hσ (-√6) (by rw [neg_sq, hr])
  have e₁ : σ₁ w * σ₁ b = √6 := by rw [← map_mul, hu, hs₁]
  have e₂ : σ₂ w * σ₂ b = -√6 := by rw [← map_mul, hu, hs₂]
  have w₁ : 0 < σ₁ w := pos_of_mul_pos_left (e₁ ▸ h6) (hb σ₁).le
  have w₂ : σ₂ w < 0 := neg_of_mul_neg_left (by rw [e₂]; linarith) (hb σ₂).le
  have hprod : σ₁ w * σ₂ w = ((x w ^ 2 - 6 * y w ^ 2 : ℚ) : ℝ) := by
    rw [hσ₁, hσ₂]; push_cast
    linear_combination (-(y w : ℝ) ^ 2) * hr
  have hneg : x w ^ 2 - 6 * y w ^ 2 < 0 := by
    have : ((x w ^ 2 - 6 * y w ^ 2 : ℚ) : ℝ) < 0 := hprod ▸ mul_neg_of_pos_of_neg w₁ w₂
    exact_mod_cast this
  have hunit : Algebra.norm ℤ (u : 𝓞 F) = 1 ∨ Algebra.norm ℤ (u : 𝓞 F) = -1 :=
    Int.isUnit_iff.mp (u.isUnit.map _)
  have hnorm := Algebra.coe_norm_int (u : 𝓞 F)
  rw [← hN w] at hneg
  rcases hunit with h1 | h1 <;> rw [h1] at hnorm
  · rw [← hnorm] at hneg; norm_num at hneg
  · exact rat_sq_sub_six_mul_sq_ne_neg_one (x w) (y w)
      (by rw [← hN w]; exact_mod_cast hnorm.symm)

omit [NumberField K] in
/-- Degenerate case: the modulus `1` has empty support.
Catalogue: nt-not-s-m-the-set-of-primes-dividing-a-modulus. -/
theorem support_one : (1 : Modulus K).support = ∅ := by
  ext p
  rcases p with v | w
  · show v ∈ ((0 : HeightOneSpectrum (𝓞 K) →₀ ℕ).support : Set _) ↔ False
    simp
  · show w ∈ (∅ : Finset (InfinitePlace K)) ↔ False
    simp

/-- `S(5·∞) = {(5), ∞}` over `ℚ`, the real place included.
Catalogue: nt-not-s-m-the-set-of-primes-dividing-a-modulus. -/
theorem support_modulusFiveInf :
    modulusFiveInf.support = {Sum.inl primeFive, Sum.inr Rat.infinitePlace} := by
  ext p
  rcases p with v | w
  · show v ∈ ((Finsupp.single primeFive 1).support : Set _) ↔ _
    rw [Finsupp.support_single _ one_ne_zero]
    simp
  · show w ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)) ↔ _
    simp

/-- Agreement: `I^{S(m)}` is the numerator `idealsAwayFrom K m.finiteSupport` of the ray class
group `C_m`. Catalogue: nt-con-the-group-of-fractional-ideals-prime-to-a-modulus. -/
theorem idealsPrimeTo_eq_idealsAwayFrom (m : Modulus K) :
    m.idealsPrimeTo = idealsAwayFrom K m.finiteSupport :=
  rfl

/-- Degenerate case: `I^{S(1)}` is the whole group `I` of fractional ideals.
Catalogue: nt-con-the-group-of-fractional-ideals-prime-to-a-modulus. -/
theorem idealsPrimeTo_one : (1 : Modulus K).idealsPrimeTo = ⊤ := by
  refine eq_top_iff.mpr fun I _ => mem_idealsAwayFrom_of_count I fun v hv => ?_
  exfalso
  change v ∈ ((0 : HeightOneSpectrum (𝓞 K) →₀ ℕ).support : Set _) at hv
  simp at hv

/-- Non-instance: a prime `p` with `m(p) > 0` is not in `I^{S(m)}`.
Catalogue: nt-con-the-group-of-fractional-ideals-prime-to-a-modulus. -/
theorem primeUnit_not_mem_idealsPrimeTo {m : Modulus K} {v : HeightOneSpectrum (𝓞 K)}
    (hv : 0 < m.finite v) : primeUnit v ∉ m.idealsPrimeTo := by
  intro h
  have hS : v ∈ {w | Sum.inl w ∈ m.support} := by
    show v ∈ (m.finite.support : Set _)
    simpa [Finsupp.mem_support_iff] using hv.ne'
  have := count_eq_zero_of_mem_idealsAwayFrom hS h
  rw [primeUnit, Units.val_mk0, count_self] at this
  exact one_ne_zero this

/-- The prime `(5)` is not in `I^{S(5·∞)}` over `ℚ`.
Catalogue: nt-con-the-group-of-fractional-ideals-prime-to-a-modulus. -/
theorem primeUnit_primeFive_not_mem_idealsPrimeTo :
    primeUnit primeFive ∉ modulusFiveInf.idealsPrimeTo :=
  primeUnit_not_mem_idealsPrimeTo (by simp [modulusFiveInf])

/-- Degenerate case: `K` is a class field over itself for `H = C_m` (every prime splits, nothing
ramifies). Catalogue: nt-def-class-field. -/
theorem isClassFieldFor_self_top (m : Modulus K) : m.IsClassFieldFor K ⊤ := by
  refine ⟨inferInstance, fun v _ => ?_,
    fun w _ => InfinitePlace.isUnramifiedIn (k := K) (K := K) w, fun v hv => ?_⟩
  · rintro ⟨P, hP, h1⟩
    exact h1.ne' (primesOver_self v P hP).1
  · exact iff_of_true (fun P hP => primesOver_self v P hP) (by simp)

/-- `ℚ` is a class field over itself for `C_{5·∞}`. Catalogue: nt-def-class-field. -/
theorem isClassFieldFor_modulusFiveInf_rat_top : modulusFiveInf.IsClassFieldFor ℚ ⊤ :=
  isClassFieldFor_self_top _

/-- Non-instance: `K` is not a class field over itself for `H = 1 ≤ C_m` when some prime `p ∉ S(m)`
has a nontrivial class in `C_m` (it splits in `K` but is not in `H~`).
Catalogue: nt-def-class-field. -/
theorem not_isClassFieldFor_self_bot (m : Modulus K) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finiteSupport)
    (hne : (QuotientGroup.mk' _ (⟨primeUnit v, Subgroup.subset_closure ⟨v, hv, rfl⟩⟩ :
      idealsAwayFrom K m.finiteSupport) : m.rayClassGroup) ≠ 1) :
    ¬m.IsClassFieldFor K ⊥ := by
  rintro ⟨-, -, -, h⟩
  exact hne (Subgroup.mem_bot.mp (Subgroup.mem_comap.mp
    ((h v hv).mp fun P hP => primesOver_self v P hP)))

/-- Degenerate case: the conductor of the trivial extension `K / K` is `1`.
Catalogue: nt-def-conductor-of-an-abelian-extension. -/
theorem isConductorOf_one_self : (1 : Modulus K).IsConductorOf K :=
  ⟨⟨⊤, isClassFieldFor_self_top 1⟩, fun m _ =>
    show (0 : HeightOneSpectrum (𝓞 K) →₀ ℕ) ≤ m.finite ∧ (∅ : Finset (InfinitePlace K)) ⊆ m.infinite
      from ⟨_root_.zero_le, Finset.empty_subset _⟩⟩

/-- Test (non-instance): `5·∞` is not the conductor of `ℚ / ℚ` (it does not divide `1`).
Catalogue: nt-def-conductor-of-an-abelian-extension. -/
theorem not_isConductorOf_modulusFiveInf : ¬modulusFiveInf.IsConductorOf ℚ := by
  rintro ⟨-, h⟩
  obtain ⟨-, h2⟩ := h 1 ⟨⊤, isClassFieldFor_self_top 1⟩
  exact absurd (h2 (Finset.mem_singleton_self Rat.infinitePlace)) (Finset.notMem_empty _)

/-- Characterisation: the conductor is unique (divisibility of moduli is antisymmetric).
Catalogue: nt-def-conductor-of-an-abelian-extension. -/
theorem isConductorOf_unique {L : Type*} [Field L] [NumberField L] [Algebra K L]
    {f f' : Modulus K} (hf : f.IsConductorOf L) (hf' : f'.IsConductorOf L) : f = f' := by
  obtain ⟨h1, h2⟩ := hf.2 f' hf'.1
  obtain ⟨h3, h4⟩ := hf'.2 f hf.1
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := f'
  have ha : a = a' := le_antisymm h1 h3
  have hb : b = b' := Finset.Subset.antisymm h2 h4
  subst ha hb
  rfl

end NumberField.RayClassGroupSanity

end
