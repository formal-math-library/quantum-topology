/-
The class group of an affine curve is divisible by every integer invertible in the constants.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.CurveField.ValuationRing
import Canon.Lemmas.FurtherProofs.CurveTorsor.FunctionFields
import Canon.Lemmas.StatementNotions.EtaleCohomology.CurveClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.UniqueFactorizationDomain.ClassGroup

/-!
# The class group of an affine curve

Let `R` be a Dedekind domain of finite type over an algebraically closed field `k`, and `l` an
integer invertible in `k`.  Then every ideal class of `R` is an `l`-th power: a point of the affine
curve differs from a point at infinity by a function and a multiple of `l`.

## Main results

* `CurveField.Divisible.count_spanSingleton`: multiplicities of a principal fractional ideal.
* `CurveField.Divisible.exists_pow_eq_classGroup`: ideal classes are `l`-th powers.
-/

open AlgebraicSet CurveField IsDedekindDomain WithZero
open scoped nonZeroDivisors

namespace StatementNotions.CurveField.Divisible

section Place

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The multiplicity of a prime in a principal fractional ideal is the order. -/
theorem count_spanSingleton (v : HeightOneSpectrum R) {f : K} (hf : f ≠ 0) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ f) = -log (v.valuation K f) := by
  have h1 : ∀ a : R, a ≠ 0 → FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰ (algebraMap R K a)) =
        -log (v.valuation K (algebraMap R K a)) := fun a ha => by
    classical
    rw [← FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.count_coe K v (by simpa using ha), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg v ha, log_exp, neg_neg]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h => hf (by rw [h, map_zero, zero_div])
  have hinj := IsFractionRing.injective R K
  have ha' : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ hinj).2 ha0
  have hb' : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ hinj).2 hb0
  rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_mul K v
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 ha')
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hb')), FractionalIdeal.count_inv,
    h1 a ha0, h1 b hb0, map_mul, map_inv₀, log_mul ((Valuation.ne_zero_iff _).2 ha')
      (inv_ne_zero ((Valuation.ne_zero_iff _).2 hb')), log_inv]
  ring

variable {k : Type*} [Field k] [IsAlgClosed k] [Algebra k R] [Algebra k K] [IsScalarTower k R K]
  [IsCurveField k K]

variable (k) in
/-- **The place of a prime** of an affine curve. -/
theorem exists_place_valuation_eq (v : HeightOneSpectrum R) :
    ∃ x : Place k K, valuation x = v.valuation K := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  obtain ⟨x, hx⟩ := exists_place_ring_eq (k := k) (v.valuation K).valuationSubring
    (fun c => by
      rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply k R K]
      exact v.valuation_le_one _) fun h => by
      have h1 : π⁻¹ ∈ (v.valuation K).valuationSubring := h ▸ ValuationSubring.mem_top _
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← exp_neg, neg_neg, ← exp_zero,
        exp_le_exp] at h1
      omega
  refine ⟨x, valuation_eq_of_le_one_iff (HeightOneSpectrum.valuation_exists_uniformizer _ _)
    ⟨π, hπ⟩ fun z => ?_⟩
  rw [valuation_le_one_iff, hx, Valuation.mem_valuationSubring_iff]

omit [IsAlgClosed k] [Algebra k R] [IsScalarTower k R K] [IsCurveField k K] in
/-- Primes with one valuation are equal. -/
theorem eq_of_valuation_eq {v w : HeightOneSpectrum R} (h : v.valuation K = w.valuation K) :
    v = w :=
  HeightOneSpectrum.ext (Ideal.ext fun r => by
    rw [← v.valuation_lt_one_iff_mem (K := K), h, w.valuation_lt_one_iff_mem])

variable (k K) in
/-- **A prime is a multiple of an `l`-th power.** -/
theorem exists_mul_pow_eq_spanSingleton {l : ℕ} (hl : (l : k) ≠ 0) (v : HeightOneSpectrum R) :
    ∃ (J : FractionalIdeal R⁰ K) (f : K), J ≠ 0 ∧ f ≠ 0 ∧
      (v.asIdeal : FractionalIdeal R⁰ K) * J ^ l = FractionalIdeal.spanSingleton R⁰ f := by
  classical
  have hl0 : (l : ℤ) ≠ 0 := fun h => hl (by rw [Int.natCast_eq_zero.1 h, Nat.cast_zero])
  choose x hx using exists_place_valuation_eq k (R := R) (K := K)
  -- a place at infinity
  obtain ⟨r, hrv, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  obtain ⟨x', hx'⟩ : ∃ x' : Place k K, algebraMap R K r ∉ x'.ring := by
    by_contra! h
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem h
    rw [IsScalarTower.algebraMap_apply k R K] at hc
    obtain rfl := IsFractionRing.injective R K hc
    have hc0 : c ≠ 0 := fun h0 => hr0 (by rw [h0, map_zero])
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hrv ((isUnit_iff_ne_zero.2 hc0).map _))
  have hxx' : ∀ w, x w ≠ x' := fun w h => hx' (by
    rw [← h, ← valuation_le_one_iff, hx]
    exact w.valuation_le_one r)
  obtain ⟨f, hf, hfe⟩ := exists_ord_eq hl (x v) x'
  choose e he using hfe
  have hcount : ∀ w, FractionalIdeal.count K w (FractionalIdeal.spanSingleton R⁰ f) =
      (if w = v then 1 else 0) + l * e (x w) := fun w => by
    have h1 : x w = x v ↔ w = v := ⟨fun h => eq_of_valuation_eq (K := K) (by rw [← hx, h, hx]),
      fun h => h ▸ rfl⟩
    rw [count_spanSingleton w hf, ← hx, ← ord, he, Finsupp.single_eq_of_ne (hxx' w), sub_zero,
      Finsupp.single_apply]
    simp only [eq_comm (a := x v), h1]
  have hfin : (Function.support fun w => e (x w)).Finite := by
    refine ((Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors
      (FractionalIdeal.spanSingleton R⁰ f))).union (Set.finite_singleton v)).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Set.mem_singleton_iff] at h
    rw [hcount, if_neg h.2, zero_add, mul_eq_zero, or_iff_right hl0] at h
    exact hw h.1
  let J : FractionalIdeal R⁰ K :=
    (Finsupp.ofSupportFinite _ hfin).prod (HeightOneSpectrum.asIdeal · ^ ·)
  have hJ : J ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 w.ne_bot)
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot
  refine ⟨J, f, hJ, hf, ?_⟩
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
      (mul_ne_zero hv (pow_ne_zero l hJ)),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 hf)]
  refine finprod_congr fun w => congrArg _ ?_
  rw [FractionalIdeal.count_mul K w hv (pow_ne_zero l hJ), FractionalIdeal.count_pow,
    FractionalIdeal.count_maximal, FractionalIdeal.count_finsuppProd, hcount]
  simp [eq_comm (a := v), Finsupp.ofSupportFinite_coe]

end Place

/-- **Ideal classes of an affine curve are `l`-th powers**, `l` invertible in the constants. -/
theorem exists_pow_eq_classGroup (k : Type*) {R : Type*} [Field k] [IsAlgClosed k] [CommRing R]
    [IsDedekindDomain R] [Algebra k R] [Algebra.FiniteType k R] {l : ℕ} (hl : (l : k) ≠ 0)
    (c : ClassGroup R) : ∃ e, e ^ l = c := by
  by_cases hR : IsField R
  · have := hR.isPrincipalIdealRing
    exact ⟨c, Subsingleton.elim _ _⟩
  let K := FractionRing R
  have : IsCurveField k K := CurveTorsor.isCurveField_of_isDedekindDomain K hR
  obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective c
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl (nonZeroDivisors.ne_zero hI)
  | h₂ I hu =>
    refine ⟨1, ?_⟩
    rw [one_pow, eq_comm, ClassGroup.mk0_eq_one_iff, Ideal.isUnit_iff.1 hu]
    exact top_isPrincipal
  | h₃ I P hI0 hP ih =>
    obtain ⟨e, he⟩ := ih (mem_nonZeroDivisors_of_ne_zero hI0)
    obtain ⟨J, f, hJ, hf, h⟩ := exists_mul_pow_eq_spanSingleton (k := k) (K := K) hl
      ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
    have hP0 : P ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero hP.ne_zero
    have h1 : FractionalIdeal.mk0 K ⟨P, hP0⟩ * Units.mk0 J hJ ^ l =
        toPrincipalIdeal R K (Units.mk0 f hf) := Units.ext (by simpa using h)
    have h2 : ClassGroup.mk K (toPrincipalIdeal R K (Units.mk0 f hf)) = 1 :=
      ClassGroup.mk_eq_one_iff.2 ⟨⟨f, by simp [FractionalIdeal.coe_spanSingleton]⟩⟩
    rw [← h1, map_mul, map_pow, ClassGroup.mk_mk0] at h2
    refine ⟨(ClassGroup.mk K (Units.mk0 J hJ))⁻¹ * e, ?_⟩
    rw [mul_pow, inv_pow, he, ← eq_inv_of_mul_eq_one_left h2, ← map_mul]
    rfl

end StatementNotions.CurveField.Divisible
