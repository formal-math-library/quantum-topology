import Canon.NumberTheory.ClassFieldTheory.Modulus
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section Helpers

variable (K) in
/-- The `v`-adic order `count K v` as a homomorphism on invertible fractional ideals.
Catalogue: nt-con-fractional-ideals-generated-away-from-a-finite-set-s-of-prim. -/
def countHom (v : HeightOneSpectrum (𝓞 K)) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (count K v (I : FractionalIdeal (𝓞 K)⁰ K))
  map_one' := by simp [count_one]
  map_mul' I J := by
    rw [Units.val_mul, count_mul K v I.ne_zero J.ne_zero, ofAdd_add]

/-- The prime `v` as an invertible fractional ideal.
Catalogue: nt-con-fractional-ideals-generated-away-from-a-finite-set-s-of-prim. -/
def primeUnit (v : HeightOneSpectrum (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

/-- The modulus `p^n` (no infinite part).
Catalogue: nt-def-modulus-2. -/
def primePowerModulus (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : Modulus K :=
  ⟨Finsupp.single v n, ∅, by simp⟩

/-- The modulus consisting of one real place `w`.
Catalogue: nt-def-modulus-2. -/
def realPlaceModulus (w : InfinitePlace K) (hw : w.IsReal) : Modulus K :=
  ⟨0, {w}, by simpa using hw⟩

namespace Modulus

omit [NumberField K] in
/-- The modulus `1` has no finite part. Catalogue: nt-def-modulus-2. -/
@[simp] theorem finite_one : (1 : Modulus K).finite = 0 := rfl

omit [NumberField K] in
/-- The modulus `1` has no infinite part. Catalogue: nt-def-modulus-2. -/
@[simp] theorem infinite_one : (1 : Modulus K).infinite = ∅ := rfl

/-- Membership in `K_{m,1}` unfolded.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
@[simp] theorem mem_unitsCongrOne {m : Modulus K} {a : Kˣ} : a ∈ m.unitsCongrOne ↔
    (∀ v, 0 < m.finite v →
      v.valuation K ((a : K) - 1) ≤ WithZero.exp (-(m.finite v : ℤ))) ∧
    ∀ w (hw : w.IsReal), w ∈ m.infinite → 0 < InfinitePlace.embedding_of_isReal hw (a : K) :=
  Iff.rfl

end Modulus

end Helpers

/-- A prime `p ∉ S` lies in `I^S`.
Catalogue: nt-con-fractional-ideals-generated-away-from-a-finite-set-s-of-prim. -/
theorem primeUnit_mem_idealsAwayFrom {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : primeUnit v ∈ idealsAwayFrom K S :=
  Subgroup.subset_closure ⟨v, hv, rfl⟩

/-- Every element of `I^S` has `ord_p = 0` at each `p ∈ S`.
Catalogue: nt-con-fractional-ideals-generated-away-from-a-finite-set-s-of-prim. -/
theorem count_eq_zero_of_mem_idealsAwayFrom {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hI : I ∈ idealsAwayFrom K S) : count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  have hle : idealsAwayFrom K S ≤ (countHom K v).ker := by
    rw [idealsAwayFrom, Subgroup.closure_le]
    rintro J ⟨w, hw, hJ⟩
    have hwv : w ≠ v := by rintro rfl; exact hw hv
    simp [countHom, hJ, count_maximal_coprime K v hwv]
  simpa [countHom] using hle hI

/-- Non-instance: a prime `p ∈ S` does not lie in `I^S`.
Catalogue: nt-con-fractional-ideals-generated-away-from-a-finite-set-s-of-prim. -/
theorem primeUnit_not_mem_idealsAwayFrom {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) : primeUnit v ∉ idealsAwayFrom K S := by
  intro h
  have := count_eq_zero_of_mem_idealsAwayFrom hv h
  rw [primeUnit, Units.val_mk0, count_self] at this
  exact one_ne_zero this

/-- An invertible fractional ideal with `ord_p = 0` at every `p ∈ S` lies in `I^S` (unique
factorisation). Catalogue: nt-con-fractional-ideals-generated-away-from-a-finite-set-s-of-prim. -/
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

/-- Degenerate case `S = ∅`: `I^∅` is the whole group of fractional ideals.
Catalogue: nt-con-fractional-ideals-generated-away-from-a-finite-set-s-of-prim. -/
theorem idealsAwayFrom_empty : idealsAwayFrom K ∅ = ⊤ :=
  eq_top_iff.mpr fun I _ => mem_idealsAwayFrom_of_count I fun _ hv => absurd hv (Set.notMem_empty _)

/-- A generator of a principal prime `p ∉ S` lies in `K^S`.
Catalogue: nt-def-elements-of-k-prime-to-s-and-the-map-to-i-s. -/
theorem mem_unitsAwayFrom_of_generator {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) (a : Kˣ)
    (ha : spanSingleton (𝓞 K)⁰ (a : K) = (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    a ∈ unitsAwayFrom K S := by
  rw [unitsAwayFrom, Subgroup.mem_comap]
  exact Subgroup.subset_closure ⟨v, hv, by rw [coe_toPrincipalIdeal, ha]⟩

/-- Non-instance: a generator of a principal prime `p ∈ S` is not in `K^S`.
Catalogue: nt-def-elements-of-k-prime-to-s-and-the-map-to-i-s. -/
theorem not_mem_unitsAwayFrom_of_generator {S : Set (HeightOneSpectrum (𝓞 K))}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) (a : Kˣ)
    (ha : spanSingleton (𝓞 K)⁰ (a : K) = (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    a ∉ unitsAwayFrom K S := by
  rw [unitsAwayFrom, Subgroup.mem_comap]
  intro h
  have := count_eq_zero_of_mem_idealsAwayFrom hv h
  rw [coe_toPrincipalIdeal, ha, count_self] at this
  exact one_ne_zero this

/-- For an integer `x` (as an element of `K^S`), `i(x)` is the integral ideal `x𝒪_K`.
Catalogue: nt-def-elements-of-k-prime-to-s-and-the-map-to-i-s. -/
theorem principalIdealAwayFrom_of_integral {S : Set (HeightOneSpectrum (𝓞 K))}
    (a : unitsAwayFrom K S) (x : 𝓞 K) (hx : ((a : Kˣ) : K) = x) :
    (((principalIdealAwayFrom K S a : idealsAwayFrom K S) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) =
      ((Ideal.span {x} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  have : ((principalIdealAwayFrom K S a : idealsAwayFrom K S) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      toPrincipalIdeal (𝓞 K) K a := rfl
  rw [this, coe_toPrincipalIdeal, coeIdeal_span_singleton, hx]

/-- `v(a) = exp(-ord_v(a))`, the bridge between the adic valuation and `count`.
Catalogue: nt-def-elements-of-k-prime-to-s-and-the-map-to-i-s. -/
theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum (𝓞 K)) {a : K} (ha : a ≠ 0) :
    v.valuation K a = WithZero.exp (-count K v (spanSingleton (𝓞 K)⁰ a)) := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hn : n ≠ 0 := by rintro rfl; simp at ha
  have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hnI : Ideal.span {n} ≠ 0 := by simpa [Ideal.span_singleton_eq_bot] using hn
  have hdI : Ideal.span {d} ≠ 0 := by simpa [Ideal.span_singleton_eq_bot] using hd'
  have hn0 : (Ideal.span {n} : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, coeIdeal_eq_zero]; exact hnI
  have hd0 : (Ideal.span {d} : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, coeIdeal_eq_zero]; exact hdI
  have hspan : spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K d) =
      (Ideal.span {n} : FractionalIdeal (𝓞 K)⁰ K) *
        (Ideal.span {d} : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [div_eq_mul_inv, ← spanSingleton_mul_spanSingleton, ← spanSingleton_inv,
      coeIdeal_span_singleton, coeIdeal_span_singleton]
  rw [hspan, count_mul K v hn0 (inv_ne_zero hd0), count_inv, count_coe K v hnI,
    count_coe K v hdI, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    v.intValuation_if_neg hn, v.intValuation_if_neg hd', ← WithZero.exp_sub]
  congr 1
  ring

/-- Milne's second form of `K^S`: `a ∈ K^S` iff `v(a) = 1` at every `p ∈ S`.
Catalogue: nt-def-elements-of-k-prime-to-s-and-the-map-to-i-s. -/
theorem mem_unitsAwayFrom_iff {S : Set (HeightOneSpectrum (𝓞 K))} {a : Kˣ} :
    a ∈ unitsAwayFrom K S ↔ ∀ v ∈ S, v.valuation K (a : K) = 1 := by
  have hv : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (a : K) = 1 ↔
      count K v (spanSingleton (𝓞 K)⁰ (a : K)) = 0 := fun v => by
    rw [valuation_eq_exp_neg_count v a.ne_zero, WithZero.exp_eq_one, neg_eq_zero]
  rw [unitsAwayFrom, Subgroup.mem_comap]
  constructor
  · intro h v hvS
    rw [hv, ← coe_toPrincipalIdeal]
    exact count_eq_zero_of_mem_idealsAwayFrom hvS h
  · intro h
    refine mem_idealsAwayFrom_of_count _ fun v hvS => ?_
    rw [coe_toPrincipalIdeal, ← hv]
    exact h v hvS

/-- Agreement with Mathlib: `K^S` is the group `Set.unit K Sᶜ` of `Sᶜ`-units, the `a ∈ K^×`
with `v(a) = 1` at every `v ∉ Sᶜ`, i.e. at every `v ∈ S`.
Catalogue: nt-def-elements-of-k-prime-to-s-and-the-map-to-i-s. -/
theorem unitsAwayFrom_eq_unit_compl (S : Set (HeightOneSpectrum (𝓞 K))) :
    unitsAwayFrom K S = (Sᶜ).unit K := by
  ext a
  rw [mem_unitsAwayFrom_iff]
  change _ ↔ ∀ v (_ : v ∉ Sᶜ), v.valuation K (a : K) = 1
  simp only [Set.notMem_compl_iff]

/-- Degenerate case `S = ∅`: `K^∅ = K^×`.
Catalogue: nt-def-elements-of-k-prime-to-s-and-the-map-to-i-s. -/
theorem unitsAwayFrom_empty : unitsAwayFrom K ∅ = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_unitsAwayFrom_iff.mpr fun _ hv => absurd hv (Set.notMem_empty _)

namespace Modulus

omit [NumberField K] in
/-- The finite part of the modulus `1` is the unit ideal. Catalogue: nt-def-modulus-2. -/
theorem finiteIdeal_one : (1 : Modulus K).finiteIdeal = ⊤ := by
  simp [finiteIdeal]

omit [NumberField K] in
/-- The finite part of `p^n` is `p^n`. Catalogue: nt-def-modulus-2. -/
theorem finiteIdeal_primePowerModulus (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (primePowerModulus v n).finiteIdeal = v.asIdeal ^ n := by
  show (Finsupp.single v n).prod (fun w k => w.asIdeal ^ k) = _
  exact Finsupp.prod_single_index (by simp)

omit [NumberField K] in
/-- The finite part `m_0` of a modulus is a nonzero ideal. Catalogue: nt-def-modulus-2. -/
theorem finiteIdeal_ne_bot (m : Modulus K) : m.finiteIdeal ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot, finiteIdeal, Finsupp.prod, Finset.prod_ne_zero_iff]
  intro v _
  exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)

omit [NumberField K] in
/-- Non-instance: no complex place divides a modulus. Catalogue: nt-def-modulus-2. -/
theorem not_isComplex_of_mem (m : Modulus K) (w : InfinitePlace K) (hw : w ∈ m.infinite) :
    ¬ w.IsComplex :=
  InfinitePlace.not_isComplex_iff_isReal.mpr (m.isReal_of_mem w hw)

omit [NumberField K] in
/-- `1` divides every modulus. Catalogue: nt-def-modulus-2. -/
theorem one_dvd' (m : Modulus K) : (1 : Modulus K) ∣ m :=
  ⟨fun _ => Nat.zero_le _, Finset.empty_subset _⟩

omit [NumberField K] in
/-- `p ∈ S(m)` iff `m(p) > 0`.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
theorem mem_finiteSupport_iff (m : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ m.finiteSupport ↔ 0 < m.finite v := by
  simp [finiteSupport, Nat.pos_iff_ne_zero]

/-- Degenerate case: `K_{1,1} = K^×`.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
theorem unitsCongrOne_one : (1 : Modulus K).unitsCongrOne = ⊤ :=
  eq_top_iff.mpr fun _ _ => ⟨fun v hv => by simp at hv, fun w _ h => by simp at h⟩

/-- `-1 ∉ K_{m,1}` as soon as a real place divides `m`.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
theorem neg_one_not_mem_unitsCongrOne (m : Modulus K) (w : InfinitePlace K)
    (hw : w ∈ m.infinite) : (-1 : Kˣ) ∉ m.unitsCongrOne := by
  intro h
  have := h.2 w (m.isReal_of_mem w hw) hw
  norm_num at this

/-- Elements of `K_{m,1}` are units at every finite `p ∣ m`: `v_p(a) = 1`.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
theorem valuation_eq_one_of_mem_unitsCongrOne {m : Modulus K} {a : Kˣ}
    (ha : a ∈ m.unitsCongrOne) {v : HeightOneSpectrum (𝓞 K)} (hv : 0 < m.finite v) :
    v.valuation K (a : K) = 1 := by
  have hε : WithZero.exp (-(m.finite v : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h := Valuation.map_add_eq_of_lt_left (v.valuation K) (x := 1) (y := (a : K) - 1)
    (by rw [map_one]; exact (ha.1 v hv).trans_lt hε)
  simpa using h

/-- Non-instance: an integer in a prime `p ∣ m` is not in `K_{m,1}`.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
theorem not_mem_unitsCongrOne_of_mem_prime {m : Modulus K} {v : HeightOneSpectrum (𝓞 K)}
    (hv : 0 < m.finite v) (x : 𝓞 K) (hx : x ∈ v.asIdeal) (a : Kˣ) (ha : (a : K) = x) :
    a ∉ m.unitsCongrOne := fun h =>
  absurd (valuation_eq_one_of_mem_unitsCongrOne h hv)
    (ne_of_lt (by rw [ha]; exact (v.valuation_lt_one_iff_mem (K := K) x).mpr hx))

/-- `i(K_{1,1})` is the group of all principal fractional ideals.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
theorem rayPrincipalIdeals_one :
    (1 : Modulus K).rayPrincipalIdeals = (toPrincipalIdeal (𝓞 K) K).range := by
  rw [rayPrincipalIdeals, unitsCongrOne_one, MonoidHom.range_eq_map]

/-- `i(K_{m,1}) ≤ I^{S(m)}`: Milne's map `i : K_{m,1} → I^{S(m)}`, `a ↦ (a)`, is well defined.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
theorem rayPrincipalIdeals_le_idealsAwayFrom (m : Modulus K) :
    m.rayPrincipalIdeals ≤ idealsAwayFrom K m.finiteSupport := by
  rintro _ ⟨a, ha, rfl⟩
  exact mem_unitsAwayFrom_iff.mpr fun v hv =>
    valuation_eq_one_of_mem_unitsCongrOne ha ((mem_finiteSupport_iff m v).mp hv)

/-- Non-instance: the principal ideal of an integer in a prime `p ∣ m` is not in `i(K_{m,1})`.
Catalogue: nt-def-the-congruence-subgroup-k-m-1-and-the-support-s-m. -/
theorem toPrincipalIdeal_not_mem_rayPrincipalIdeals {m : Modulus K}
    {v : HeightOneSpectrum (𝓞 K)} (hv : 0 < m.finite v) (x : 𝓞 K) (hx : x ∈ v.asIdeal)
    (b : Kˣ) (hb : (b : K) = x) : toPrincipalIdeal (𝓞 K) K b ∉ m.rayPrincipalIdeals := by
  intro h
  rw [rayPrincipalIdeals, Subgroup.mem_map] at h
  obtain ⟨a, ha, hab⟩ := h
  rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal, spanSingleton_eq_spanSingleton] at hab
  obtain ⟨z, hz⟩ := hab
  have hz1 : v.valuation K (((z : 𝓞 K)) : K) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := K)).mpr
      fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h z.isUnit)
  have hb1 : v.valuation K (b : K) = 1 := by
    rw [← hz, Units.smul_def, Algebra.smul_def, map_mul,
      valuation_eq_one_of_mem_unitsCongrOne ha hv, mul_one]
    exact hz1
  exact absurd hb1 (ne_of_lt (by rw [hb]; exact (v.valuation_lt_one_iff_mem (K := K) x).mpr hx))

/-- `I^{S(1)}` is the whole group of fractional ideals. Catalogue: nt-def-ray-class-group-2. -/
theorem idealsAwayFrom_finiteSupport_one :
    idealsAwayFrom K (1 : Modulus K).finiteSupport = ⊤ := by
  have : (1 : Modulus K).finiteSupport = ∅ := by simp [finiteSupport]
  rw [this, idealsAwayFrom_empty]

/-- Test (Milne, Example 1.8(a)): `C_1` is the ideal class group of `K`.
Catalogue: nt-def-ray-class-group-2. -/
theorem nonempty_rayClassGroup_one_mulEquiv :
    Nonempty ((1 : Modulus K).rayClassGroup ≃* ClassGroup (𝓞 K)) := by
  have htop := idealsAwayFrom_finiteSupport_one (K := K)
  refine ⟨(QuotientGroup.congr _ (toPrincipalIdeal (𝓞 K) K).range
    ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv) ?_).trans (ClassGroup.equiv K).symm⟩
  ext J
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, rayPrincipalIdeals_one] at hx
    exact hx
  · intro hJ
    refine ⟨⟨J, htop ▸ Subgroup.mem_top J⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, rayPrincipalIdeals_one]
    exact hJ

/-- Every ray class modulo `m` is represented by a fractional ideal with `ord_p = 0` at each finite
`p ∣ m`. Catalogue: nt-def-ray-class-group-2. -/
theorem exists_rep_count_eq_zero (m : Modulus K) (x : m.rayClassGroup) :
    ∃ I : idealsAwayFrom K m.finiteSupport, (QuotientGroup.mk I : m.rayClassGroup) = x ∧
      ∀ v ∈ m.finiteSupport,
        count K v ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
          0 := by
  obtain ⟨I, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨I, rfl, fun v hv => count_eq_zero_of_mem_idealsAwayFrom hv I.2⟩

/-- The kernel of `I^{S(m)} → C_m` is `i(K_{m,1})`. Catalogue: nt-def-ray-class-group-2. -/
theorem mk_eq_one_iff (m : Modulus K) (I : idealsAwayFrom K m.finiteSupport) :
    (QuotientGroup.mk I : m.rayClassGroup) = 1 ↔
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ m.rayPrincipalIdeals := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

/-- Modulo `1`, the congruence subgroups are the subgroups containing all principal ideals.
Catalogue: nt-def-congruence-subgroup-2. -/
theorem isCongruenceSubgroup_one_iff (H : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (1 : Modulus K).IsCongruenceSubgroup H ↔ (toPrincipalIdeal (𝓞 K) K).range ≤ H := by
  rw [IsCongruenceSubgroup, rayPrincipalIdeals_one, idealsAwayFrom_finiteSupport_one]
  simp

/-- Non-instance: if a finite prime divides `m`, the group of all fractional ideals is not a
congruence subgroup modulo `m`. Catalogue: nt-def-congruence-subgroup-2. -/
theorem not_isCongruenceSubgroup_top (m : Modulus K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ m.finiteSupport) : ¬ m.IsCongruenceSubgroup ⊤ :=
  fun h => primeUnit_not_mem_idealsAwayFrom hv (h.2 (Subgroup.mem_top _))

/-- Degenerate case: `N(1) = 1`. Catalogue: nt-con-norm-of-a-modulus-n-m. -/
theorem absNorm_one : (1 : Modulus K).absNorm = 1 := by
  simp [absNorm, finiteIdeal_one]

/-- `N(w) = 2` for a real place `w`. Catalogue: nt-con-norm-of-a-modulus-n-m. -/
theorem absNorm_realPlaceModulus (w : InfinitePlace K) (hw : w.IsReal) :
    (realPlaceModulus w hw).absNorm = 2 := by
  simp [absNorm, finiteIdeal, realPlaceModulus]

/-- `N(p^n) = N(p)^n`. Catalogue: nt-con-norm-of-a-modulus-n-m. -/
theorem absNorm_primePowerModulus (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (primePowerModulus v n).absNorm = Ideal.absNorm v.asIdeal ^ n := by
  rw [absNorm, finiteIdeal_primePowerModulus, map_pow]
  simp [primePowerModulus]

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]

/-- `i(K_{m,1}) ⊆ T(L/K, m)`. Catalogue: nt-def-takagi-group. -/
theorem rayPrincipalIdeals_le_takagiGroup (m : Modulus K) :
    m.rayPrincipalIdeals ≤ m.takagiGroup L :=
  le_sup_left

/-- The relative norm of a prime of `L` not over `S(m)` lies in `T(L/K, m)`.
Catalogue: nt-def-takagi-group. -/
theorem mem_takagiGroup_of_relNorm (m : Modulus K) (P : HeightOneSpectrum (𝓞 L))
    (hP : ∀ v ∈ m.finiteSupport, P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ v.asIdeal)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hI : (I : FractionalIdeal (𝓞 K)⁰ K) =
      (Ideal.relNorm (𝓞 K) P.asIdeal : Ideal (𝓞 K))) :
    I ∈ m.takagiGroup L :=
  (le_sup_right : _ ≤ m.takagiGroup L) (Subgroup.subset_closure ⟨P, hP, hI⟩)

/-- `T(L/K, m) ≤ I^{S(m)}`: the relative norm of a prime of `L` not over `S(m)` is a power of a
prime not in `S(m)`. Catalogue: nt-def-takagi-group. -/
theorem takagiGroup_le_idealsAwayFrom (m : Modulus K) :
    m.takagiGroup L ≤ idealsAwayFrom K m.finiteSupport := by
  rw [takagiGroup]
  refine sup_le (rayPrincipalIdeals_le_idealsAwayFrom m) ?_
  rw [Subgroup.closure_le]
  rintro x ⟨P, hP, hx⟩
  refine mem_idealsAwayFrom_of_count x fun v hv => ?_
  obtain ⟨y, hyP, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  let p : HeightOneSpectrum (𝓞 K) :=
    ⟨P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)), Ideal.IsPrime.comap _,
      Ideal.comap_ne_bot_of_integral_mem hy0 hyP (Algebra.IsIntegral.isIntegral y)⟩
  have : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have : p.asIdeal.IsMaximal := p.isMaximal
  have : P.asIdeal.IsMaximal := P.isMaximal
  rw [hx, Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal p.asIdeal, coeIdeal_pow, count_pow,
    count_maximal_coprime K v (fun h => hP v hv (h ▸ rfl)), mul_zero]

/-- Degenerate case `L = K` (the relative norm is the identity): `T(K/K, m) = I^{S(m)}`.
Catalogue: nt-def-takagi-group. -/
theorem takagiGroup_self (m : Modulus K) : m.takagiGroup K = idealsAwayFrom K m.finiteSupport := by
  refine le_antisymm (takagiGroup_le_idealsAwayFrom K m) ?_
  rw [idealsAwayFrom, Subgroup.closure_le]
  rintro x ⟨v, hv, hx⟩
  rw [takagiGroup]
  refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨v, fun u hu h => hv ?_, ?_⟩)
  · have : u = v := HeightOneSpectrum.ext (h.symm.trans rfl)
    exact this ▸ hu
  · rw [hx]
    have := Ideal.relNorm_algebraMap (𝓞 K) v.asIdeal
    rw [show algebraMap (𝓞 K) (𝓞 K) = RingHom.id _ from rfl, Ideal.map_id,
      Module.finrank_self, pow_one] at this
    exact congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (𝓞 K)⁰ K)) this.symm

/-- A class of `C_m` lies in `Nm(C_{L,m})` iff its representatives lie in `T(L/K, m)`.
Catalogue: nt-con-the-norm-group-nm-c-l-m. -/
theorem mk_mem_normGroup_iff (m : Modulus K) (I : idealsAwayFrom K m.finiteSupport) :
    (QuotientGroup.mk I : m.rayClassGroup) ∈ m.normGroup L ↔
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ m.takagiGroup L := by
  constructor
  · rintro ⟨J, hJ, hJI⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hJI
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hJ
    have := mul_mem hJ (rayPrincipalIdeals_le_takagiGroup L m hJI)
    simpa using this
  · intro h
    exact ⟨I, h, rfl⟩

/-- The class of the relative norm of a prime of `L` not over `S(m)` lies in `Nm(C_{L,m})`.
Catalogue: nt-con-the-norm-group-nm-c-l-m. -/
theorem mk_relNorm_mem_normGroup (m : Modulus K) (P : HeightOneSpectrum (𝓞 L))
    (hP : ∀ v ∈ m.finiteSupport, P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ v.asIdeal)
    (I : idealsAwayFrom K m.finiteSupport)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (Ideal.relNorm (𝓞 K) P.asIdeal : Ideal (𝓞 K))) :
    (QuotientGroup.mk I : m.rayClassGroup) ∈ m.normGroup L :=
  (mk_mem_normGroup_iff L m I).mpr (mem_takagiGroup_of_relNorm L m P hP _ hI)

/-- Degenerate case `L = K`: `Nm(C_{K,m}) = C_m`.
Catalogue: nt-con-the-norm-group-nm-c-l-m. -/
theorem normGroup_self (m : Modulus K) : m.normGroup K = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact (mk_mem_normGroup_iff K m x).mpr ((takagiGroup_self m).ge x.2)

end Modulus

namespace Modulus

/-- The finite prime `(5)` of `𝓞 ℚ`, transported from `(5) ⊆ ℤ` along `𝓞 ℚ ≃ ℤ`.
Catalogue: nt-def-modulus-2. -/
def primeFive_prepWitness : HeightOneSpectrum (𝓞 ℚ) where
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

end Modulus

namespace Modulus

/-- Witness: the modulus `m = 5·∞` of `ℚ` (Milne, Definition 1.3): `m(5) = 1`, `m(p) = 0` at the
other finite primes, and the real place `∞` divides `m`; its ray class group is `(ℤ/5ℤ)^×`.
Catalogue: nt-def-modulus-2. -/
def modFiveInf_prepWitness : Modulus ℚ where
  finite := Finsupp.single primeFive_prepWitness 1
  infinite := {Rat.infinitePlace}
  isReal_of_mem w hw := by
    rw [Finset.mem_singleton.mp hw]
    exact Rat.isReal_infinitePlace

/-- `5·∞` is not the trivial modulus: the real place divides it. Catalogue: nt-def-modulus-2. -/
theorem modFiveInf_prepWitness_ne_one : modFiveInf_prepWitness ≠ 1 := fun h => by
  have := congrArg Modulus.infinite h
  exact Finset.singleton_ne_empty _ this

/-- `5·∞` has exponent `1` at the finite prime `(5)`. Catalogue: nt-def-modulus-2. -/
theorem modFiveInf_prepWitness_finite_primeFive :
    modFiveInf_prepWitness.finite primeFive_prepWitness = 1 := by
  simp [modFiveInf_prepWitness]

/-- The finite part `m_0` of `5·∞` is the prime `(5)`. Catalogue: nt-def-modulus-2. -/
theorem finiteIdeal_modFiveInf_prepWitness :
    modFiveInf_prepWitness.finiteIdeal = primeFive_prepWitness.asIdeal := by
  show (Finsupp.single primeFive_prepWitness 1).prod (fun w k => w.asIdeal ^ k) = _
  rw [Finsupp.prod_single_index (by simp), pow_one]

end Modulus

end NumberField

end
