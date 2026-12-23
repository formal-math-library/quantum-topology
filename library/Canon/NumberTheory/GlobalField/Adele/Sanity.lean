import Canon.NumberTheory.GlobalField.Adele
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.RatFunc.AsPolynomial

open scoped Valued

namespace FunctionField

variable (k : Type*) [Field k]

/-- The field `k` over itself has no places: the trivial valuation is not a place. -/
theorem isEmpty_place_self : IsEmpty (Place k k) :=
  ⟨fun x => x.2.1 (ValuationSubring.ext _ _ fun c =>
    iff_of_true (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using x.2.2 c)
      (ValuationSubring.mem_top c))⟩

/-- The adele ring of `k` over itself is the zero ring (an empty restricted product). -/
theorem subsingleton_adeleRing_self : Subsingleton (AdeleRing k k) :=
  ⟨fun _ _ => Subtype.ext (funext fun x => ((isEmpty_place_self k).false x).elim)⟩

/-- The place at infinity of `k(t)`: the valuation subring of `RatFunc.inftyValuation`, the
rational functions `p / q` with `deg p ≤ deg q`. -/
noncomputable def inftyPlace [DecidableEq (RatFunc k)] : Place k (RatFunc k) := by
  refine ⟨(RatFunc.inftyValuation k).valuationSubring, fun h => ?_, fun c => ?_⟩
  · have hX := (Valuation.mem_valuationSubring_iff _ _).1 (h ▸ ValuationSubring.mem_top RatFunc.X)
    rw [RatFunc.inftyValuation.X] at hX
    exact absurd hX (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  · rw [Valuation.mem_valuationSubring_iff, RatFunc.algebraMap_eq_C]
    by_cases hc : c = 0
    · simp only [hc, map_zero, zero_le]
    · rw [RatFunc.inftyValuation.C k hc]

/-- The rational function field `k(t)` has a place: the place at infinity. -/
theorem nonempty_place_ratFunc : Nonempty (Place k (RatFunc k)) := by
  classical
  exact ⟨inftyPlace k⟩

variable {k} {F : Type*} [Field F] [Algebra k F]

/-- An element of `F` is integral in the completion `K_x` iff it lies in the valuation ring of
`x`: `O_x ∩ F = O_{X,x}`. -/
theorem Place.coe_mem_integers_iff (x : Place k F) (a : F) :
    (a : x.Completion) ∈ x.integers ↔ a ∈ x.1 := by
  change Valued.v (a : x.Completion) ≤ 1 ↔ _
  rw [Valued.valuedCompletion_apply]
  exact ValuationSubring.valuation_le_one_iff _ _

/-- The adele ring is a topological ring: the rings of integers `O_x` are open in `K_x`. -/
theorem isTopologicalRing_adeleRing : IsTopologicalRing (AdeleRing k F) :=
  inferInstance

/-- A uniformizer is never a unit of `O_x`. -/
theorem Place.IsUniformizer.not_isUnit {x : Place k F} {π : x.integers}
    (h : x.IsUniformizer π) : ¬ IsUnit π := fun hu =>
  (IsLocalRing.maximalIdeal.isMaximal _).ne_top (h.trans (Ideal.span_singleton_eq_top.2 hu))

/-- If `F/k` has a place, the integral adeles are a proper subring of the adeles. -/
theorem integralAdeles_ne_top [Nonempty (Place k F)] : integralAdeles k F ≠ ⊤ := by
  classical
  obtain ⟨x⟩ := ‹Nonempty (Place k F)›
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ x.1 := by
    by_contra! h
    exact x.2.1 (ValuationSubring.ext _ _ fun a => iff_of_true (h a) (ValuationSubring.mem_top a))
  let e : AdeleRing k F := ⟨Pi.single (M := fun y : Place k F => y.Completion) x (a : x.Completion),
    (Filter.eventually_cofinite_ne x).mono fun y hy => by
      rw [Pi.single_eq_of_ne hy]; exact zero_mem _⟩
  intro htop
  have he : e ∈ integralAdeles k F := htop ▸ Subring.mem_top e
  have hx : (a : x.Completion) ∈ x.integers := by
    simpa only [e, RestrictedProduct.mk_apply, Pi.single_eq_same] using he x
  exact ha ((x.coe_mem_integers_iff a).1 hx)

/-- With infinitely many places, the adeles are not the full product `∏_x K_x`: the family
`(a_x)` with `a_x ∈ F \ O_{X,x}` at every place is not integral almost everywhere. -/
theorem not_surjective_coe_adeleRing [Infinite (Place k F)] :
    ¬ Function.Surjective (fun a : AdeleRing k F => (a : ∀ x : Place k F, x.Completion)) := by
  have hg : ∀ x : Place k F, ∃ a : F, a ∉ x.1 := fun x => by
    by_contra! h
    exact x.2.1 (ValuationSubring.ext _ _ fun a => iff_of_true (h a) (ValuationSubring.mem_top a))
  choose g hg using hg
  intro hs
  obtain ⟨e, he⟩ := hs fun x => (g x : x.Completion)
  obtain ⟨x, hx⟩ := e.2.exists
  have hx' : (g x : x.Completion) ∈ x.integers := congrFun he x ▸ hx
  exact hg x ((x.coe_mem_integers_iff _).1 hx')

/-- The valuation of `K_x` restricts to that of the place on `F`. -/
theorem Place.valued_coe (x : Place k F) (r : F) :
    Valued.v (r : x.Completion) = x.valuation r := by
  rw [Valued.valuedCompletion_apply]
  rfl

/-- The embedding `F → K_x` commutes with subtraction. -/
theorem Place.coe_sub(x : Place k F) (r s : F) :
    ((r - s : F) : x.Completion) = (r : x.Completion) - s :=
  (congrArg _ (map_sub _ r s)).trans (UniformSpace.Completion.coe_sub _ _)

/-- An element of `F` of value `≤ 1` at `x` is integral in `K_x`. -/
theorem Place.mem_integers_coe{x : Place k F} {r : F} (hr : x.valuation r ≤ 1) :
    (r : x.Completion) ∈ x.integers :=
  (x.valued_coe r).trans_le hr

/-- Elements of the maximal ideal of `O_x` have value `< 1`. -/
theorem Place.valuation_lt_one_of_mem_maximalIdeal{x : Place k F} {a : x.integers}
    (ha : a ∈ IsLocalRing.maximalIdeal x.integers) : Valued.v (a : x.Completion) < 1 :=
  Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 ha

/-- Every value of `K_x` is a value of `F`. -/
theorem Place.exists_valuation_eq (x : Place k F) (a : x.Completion) :
    ∃ r : F, Valued.v a = x.valuation r := by
  obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v (K := WithVal x.valuation) a
  exact ⟨(WithVal.equiv _) r, hr⟩

/-- `F` is dense in `K_x`: every element of `K_x` is within `< 1` of an element of `F`. -/
theorem Place.exists_sub_lt_one (x : Place k F) (a : x.Completion) :
    ∃ r : F, Valued.v (a - r) < 1 := by
  have hs : {y : x.Completion | Valued.v (y - a) < 1} ∈ nhds a := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy => (Valuation.restrict_lt_one_iff _).1 hy⟩
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := UniformSpace.Completion.denseRange_coe.inter_nhds_nonempty hs
  refine ⟨(WithVal.equiv _) r, ?_⟩
  rw [← Valuation.map_neg, neg_sub]
  exact hr

/-- An element `p ∈ F` of least value `< 1` is a uniformizer at `x`. -/
theorem Place.isUniformizer_coe {x : Place k F} {p : F} (hp0 : p ≠ 0)
    (hp : x.valuation p < 1) (hmin : ∀ r : F, x.valuation r < 1 → x.valuation r ≤ x.valuation p) :
    x.IsUniformizer ⟨p, mem_integers_coe hp.le⟩ := by
  have hvp : Valued.v (p : x.Completion) = x.valuation p := x.valued_coe p
  have hvp0 : Valued.v (p : x.Completion) ≠ 0 := by
    rw [hvp]; exact (Valuation.ne_zero_iff _).2 hp0
  refine le_antisymm (fun a ha => ?_) ?_
  · obtain ⟨r, hr⟩ := x.exists_valuation_eq a
    have hva := valuation_lt_one_of_mem_maximalIdeal ha
    have hle : Valued.v (a : x.Completion) ≤ Valued.v (p : x.Completion) := by
      rw [hr, hvp]; exact hmin r (hr ▸ hva)
    refine Ideal.mem_span_singleton'.2
      ⟨⟨(a : x.Completion) / (p : x.Completion), ?_⟩, Subtype.ext ?_⟩
    · change Valued.v ((a : x.Completion) / (p : x.Completion)) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    · exact div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).1 hvp0)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 (hvp.trans_lt hp)

/-- The residue class in `k_x` of a constant `c ∈ k`. -/
noncomputable def Place.constResidue (x : Place k F) (c : k) : x.ResidueField :=
  IsLocalRing.residue _ ⟨_, (x.coe_mem_integers_iff (algebraMap k F c)).2 (x.2.2 c)⟩

/-- The constants `k` embed in every residue field `k_x`. -/
theorem Place.constResidue_injective (x : Place k F) : Function.Injective x.constResidue := by
  intro c d h
  by_contra hcd
  rw [← sub_eq_zero, Place.constResidue, Place.constResidue, ← map_sub,
    IsLocalRing.residue_eq_zero_iff] at h
  have hm := valuation_lt_one_of_mem_maximalIdeal h
  change Valued.v ((algebraMap k F c : x.Completion) - (algebraMap k F d : x.Completion)) < 1
    at hm
  rw [← x.coe_sub, x.valued_coe, ← map_sub] at hm
  set e := algebraMap k F (c - d)
  have he : e ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 hcd)
  have hinv : algebraMap k F (c - d)⁻¹ ∈ x.1 := x.2.2 _
  rw [map_inv₀, ← ValuationSubring.valuation_le_one_iff] at hinv
  have h1 := map_mul x.valuation e e⁻¹
  rw [mul_inv_cancel₀ he, map_one] at h1
  exact absurd (h1.trans_le (mul_le_of_le_one_right' hinv)) (not_le.2 hm)

section inftyPlace

variable (k) [DecidableEq (RatFunc k)]

/-- The valuation of the place at infinity is equivalent to `RatFunc.inftyValuation`. -/
theorem inftyPlace_valuation_isEquiv :
    (RatFunc.inftyValuation k).IsEquiv (inftyPlace k).valuation :=
  Valuation.isEquiv_valuation_valuationSubring _

/-- The image of `1/X` is a uniformizer at the place at infinity of `k(t)`. -/
theorem exists_isUniformizer_inftyPlace : ∃ π, (inftyPlace k).IsUniformizer π := by
  have h := inftyPlace_valuation_isEquiv k
  refine ⟨_, Place.isUniformizer_coe (p := 1 / RatFunc.X) (one_div_ne_zero RatFunc.X_ne_zero)
    (h.lt_one_iff_lt_one.1 ?_) fun r hr => h.le_iff_le.1 ?_⟩
  · rw [RatFunc.inftyValuation.X_inv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  · rw [RatFunc.inftyValuation.X_inv]
    have hr := h.lt_one_iff_lt_one.2 hr
    rcases eq_or_ne (RatFunc.inftyValuation k r) 0 with h0 | h0
    · rw [h0]; exact zero_le
    · rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hr
      rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; omega

/-- A rational function `r` with `deg r ≤ 0` is congruent to a constant modulo `deg < 0`. -/
theorem exists_inftyValuation_sub_C_lt_one {r : RatFunc k} (hr : RatFunc.inftyValuation k r ≤ 1) :
    ∃ c : k, RatFunc.inftyValuation k (r - RatFunc.C c) < 1 := by
  set n := r.denom.natDegree
  set c := r.num.coeff n
  have hd : r.denom ≠ 0 := r.denom_ne_zero
  have hd' : algebraMap (Polynomial k) (RatFunc k) r.denom ≠ 0 := by
    simpa only [ne_eq, FaithfulSMul.algebraMap_eq_zero_iff] using hd
  set p := r.num - Polynomial.C c * r.denom
  have hrp : r - RatFunc.C c = algebraMap _ (RatFunc k) p / algebraMap _ _ r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_sub, sub_div, map_mul, RatFunc.algebraMap_C, mul_div_assoc, div_self hd', mul_one]
  refine ⟨c, ?_⟩
  by_cases hp : p = 0
  · rw [hrp, hp, map_zero, zero_div, map_zero]; exact zero_lt_one
  have hnum : r.num.natDegree ≤ n := by
    by_cases h0 : r.num = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    rw [← RatFunc.num_div_denom r, map_div₀, RatFunc.inftyValuation_apply,
      RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ h0,
      RatFunc.inftyValuation.polynomial _ hd, ← WithZero.exp_sub, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at hr
    omega
  have hpn : p.natDegree < n := by
    rw [Polynomial.natDegree_lt_iff_degree_lt hp, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases (Nat.le_iff_lt_or_eq.1 hm) with hm | rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hnum.trans_lt hm),
        Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero, sub_zero]
    · rw [← Polynomial.leadingCoeff, r.monic_denom.leadingCoeff, mul_one, sub_self]
  rw [hrp, map_div₀, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ hp, RatFunc.inftyValuation.polynomial _ hd,
    ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

/-- The residue field at the place at infinity of `k(t)` consists of the constants. -/
theorem constResidue_inftyPlace_surjective :
    Function.Surjective (inftyPlace k).constResidue := by
  have h := inftyPlace_valuation_isEquiv k
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, hr⟩ := (inftyPlace k).exists_sub_lt_one a
  have hr1 : (inftyPlace k).valuation r ≤ 1 := by
    rw [← (inftyPlace k).valued_coe, ← sub_sub_cancel (a : (inftyPlace k).Completion) r]
    exact (Valuation.map_sub _ _ _).trans (max_le a.2 hr.le)
  obtain ⟨c, hc⟩ := exists_inftyValuation_sub_C_lt_one k (h.le_one_iff_le_one.2 hr1)
  refine ⟨c, ?_⟩
  rw [Place.constResidue, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  refine Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 ?_
  change Valued.v ((RatFunc.C c : (inftyPlace k).Completion) - a) < 1
  rw [← sub_sub_sub_cancel_left _ _ (r : (inftyPlace k).Completion), ← Place.coe_sub,
    Valuation.map_sub_swap]
  refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ (by rwa [Valuation.map_sub_swap]))
  rw [Place.valued_coe]
  exact h.lt_one_iff_lt_one.1 hc

/-- For finite `k`, the residue field at the place at infinity of `k(t)` has `q = |k|` elements:
`q_∞ = q ^ deg ∞` with `deg ∞ = 1`. -/
theorem residueCard_inftyPlace [Finite k] : (inftyPlace k).residueCard = Nat.card k :=
  (Nat.card_eq_of_bijective _
    ⟨(inftyPlace k).constResidue_injective, constResidue_inftyPlace_surjective k⟩).symm

end inftyPlace

section placeAt

open Polynomial IsDedekindDomain

variable (k)

/-- The prime `(t - c)` of `k[t]`. -/
noncomputable def primeAt (c : k) : HeightOneSpectrum k[X] :=
  ⟨Ideal.span {X - C c}, (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).2 (prime_X_sub_C c),
    by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact X_sub_C_ne_zero c⟩

/-- `t - d` has value `< 1` at the prime `(t - c)` iff `d = c`. -/
theorem primeAt_valuation_lt_one_iff(c d : k) :
    (primeAt k c).valuation (RatFunc k) (algebraMap k[X] _ (X - C d)) < 1 ↔ d = c := by
  rw [HeightOneSpectrum.valuation_lt_one_iff_mem]
  change _ ∈ Ideal.span _ ↔ _
  rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero,
    eq_comm]

/-- If `a ≠ 0` has value `< 1`, then `a⁻¹` does not have value `≤ 1`. -/
theorem not_valuation_inv_le_one{Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (RatFunc k) Γ) {a : RatFunc k} (ha0 : a ≠ 0) (ha : v a < 1) :
    ¬ v a⁻¹ ≤ 1 := fun h => by
  have h1 := map_mul v a a⁻¹
  rw [mul_inv_cancel₀ ha0, map_one] at h1
  exact absurd (h1.trans_le (mul_le_of_le_one_right' h)) (not_le.2 ha)

/-- The image of `t - c` in `k(t)` is nonzero. -/
theorem algebraMap_X_sub_C_ne_zero(c : k) : algebraMap k[X] (RatFunc k) (X - C c) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 (X_sub_C_ne_zero c)

/-- The place of `k(t)` at `t = c`. -/
noncomputable def placeAt (c : k) : Place k (RatFunc k) :=
  ⟨((primeAt k c).valuation (RatFunc k)).valuationSubring, fun h =>
    not_valuation_inv_le_one k _ (algebraMap_X_sub_C_ne_zero k c)
      ((primeAt_valuation_lt_one_iff k c c).2 rfl)
      ((Valuation.mem_valuationSubring_iff _ _).1 (h ▸ ValuationSubring.mem_top _)),
    fun d => by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
      exact HeightOneSpectrum.valuation_le_one _ _⟩

/-- Distinct constants give distinct places: `c ↦ (t = c)` is injective. -/
theorem placeAt_injective : Function.Injective (placeAt k) := by
  intro c d h
  by_contra hcd
  have hc := (primeAt_valuation_lt_one_iff k c c).2 rfl
  have hd : (primeAt k d).valuation (RatFunc k) (algebraMap k[X] _ (X - C c)) = 1 :=
    le_antisymm (HeightOneSpectrum.valuation_le_one _ _)
      (not_lt.1 fun h' => hcd ((primeAt_valuation_lt_one_iff k d c).1 h'))
  have hmem : (algebraMap k[X] (RatFunc k) (X - C c))⁻¹ ∈ (placeAt k d).1 :=
    (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, hd, inv_one])
  rw [← h] at hmem
  exact not_valuation_inv_le_one k _ (algebraMap_X_sub_C_ne_zero k c) hc
    ((Valuation.mem_valuationSubring_iff _ _).1 hmem)

/-- For infinite `k`, `k(t)` has infinitely many places (the places `t = c`, `c ∈ k`). -/
theorem infinite_place_ratFunc [Infinite k] : Infinite (Place k (RatFunc k)) :=
  Infinite.of_injective _ (placeAt_injective k)

/-- For infinite `k`, the adeles of `k(t)` are a proper part of `∏_x K_x`. -/
theorem not_surjective_coe_adeleRing_ratFunc [Infinite k] :
    ¬ Function.Surjective
      (fun a : AdeleRing k (RatFunc k) => (a : ∀ x : Place k (RatFunc k), x.Completion)) :=
  have := infinite_place_ratFunc k
  not_surjective_coe_adeleRing

end placeAt

end FunctionField
