import Canon.Other.Proofs.CharacterVariety.NewtonPolygon
import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The place of a side of a Newton polygon

For a side of slope `p / q` of the Newton polygon of `A(L, M)` some point of the curve `A = 0` at
infinity of the torus, that is some valuation on a function field of one of its components, makes
`L ^ q * M ^ p` a unit and `L` or `M` no unit. In the coordinates `t = L ^ q * M ^ p` and a
complementary monomial `s` the point is a root `t ≠ 0` of the edge polynomial on the line `s = 0`.
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

/-- A side has a slope `p / q`, the sign chosen so that all exponents lie on the non-negative
side of the line through it. -/
theorem exists_conormal {s : Set (ℤ × ℤ)} {a b : ℤ × ℤ} (h : IsNewtonSide s a b) :
    ∃ p q : ℤ, HasSlope a b p q ∧ ∀ e ∈ s, 0 ≤ q * (e.2 - a.2) - p * (e.1 - a.1) := by
  obtain ⟨ha, hb, hne, hexp⟩ := h
  have hgcd : 0 < Int.gcd (b.1 - a.1) (b.2 - a.2) := Nat.pos_of_ne_zero fun h0 => by
    rw [Int.gcd_eq_zero_iff] at h0
    exact hne (Prod.ext (by omega) (by omega))
  obtain ⟨g, q, p, hg, hgcd1, hq, hp⟩ := Int.exists_gcd_one' hgcd
  have hcop : IsCoprime p q := (Int.isCoprime_iff_gcd_eq_one.2 hgcd1).symm
  have hslope : HasSlope a b p q := ⟨hne, hcop, by rw [hp, hq]; ring⟩
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨l, hl⟩ := hexp ⟨_, left_mem_segment ℝ _ _⟩
  set D : ℤ × ℤ → ℤ := fun e => q * (e.2 - a.2) - p * (e.1 - a.1) with hD
  suffices hsign : (∀ e ∈ s, 0 ≤ D e) ∨ ∀ e ∈ s, D e ≤ 0 by
    rcases hsign with h | h
    · exact ⟨p, q, hslope, h⟩
    · refine ⟨-p, -q, ⟨hne, hcop.neg_neg, by rw [hp, hq]; ring⟩, fun e he => ?_⟩
      linarith [h e he]
  have hmem : ∀ e ∈ s, realPoint e ∈ newtonPolygon s := fun e he =>
    subset_convexHull ℝ _ ⟨e, he, rfl⟩
  -- the functional in coordinates
  set α := l (1, 0)
  set β := l (0, 1)
  have hlin : ∀ e : ℤ × ℤ, l (realPoint e) = e.1 * α + e.2 * β := by
    intro e
    have : realPoint e = (e.1 : ℝ) • ((1, 0) : ℝ × ℝ) + (e.2 : ℝ) • ((0, 1) : ℝ × ℝ) := by
      simp [realPoint]
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hA := hl.subset (left_mem_segment ℝ (realPoint a) (realPoint b))
  have hB := hl.subset (right_mem_segment ℝ (realPoint a) (realPoint b))
  have hle : ∀ e ∈ s, (e.1 - a.1 : ℝ) * α + (e.2 - a.2) * β ≤ 0 := fun e he => by
    have := hA.2 _ (hmem e he)
    rw [hlin, hlin] at this
    linarith
  have horth : (q : ℝ) * α + p * β = 0 := by
    have h1 := hA.2 _ (hmem b hb)
    have h2 := hB.2 _ (hmem a ha)
    rw [hlin, hlin] at h1 h2
    have hqR : (b.1 : ℝ) - a.1 = q * g := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hq
    have hpR : (b.2 : ℝ) - a.2 = p * g := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hp
    have : ((q : ℝ) * α + p * β) * g = 0 := by
      linear_combination (le_antisymm (by linarith) (by linarith) :
        ((b.1 : ℝ) - a.1) * α + (b.2 - a.2) * β = 0) - α * hqR - β * hpR
    exact (mul_eq_zero.1 this).resolve_right hgR.ne'
  obtain ⟨lam, hα, hβ⟩ : ∃ lam : ℝ, α = -(p * lam) ∧ β = q * lam := by
    rcases eq_or_ne q 0 with rfl | hq0
    · have hp0 : (p : ℝ) ≠ 0 := by
        simp only [isCoprime_zero_right, Int.isUnit_iff] at hcop
        rcases hcop with rfl | rfl <;> norm_num
      exact ⟨-α / p, by field_simp, by simpa [hp0] using horth⟩
    · have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      refine ⟨β / q, ?_, by field_simp⟩
      field_simp
      linarith
  have hDle : ∀ e ∈ s, lam * (D e : ℝ) ≤ 0 := fun e he => by
    have := hle e he
    rw [hα, hβ] at this
    simp only [hD]
    push_cast
    linarith
  rcases lt_trichotomy lam 0 with hlt | heq | hgt
  · exact Or.inl fun e he => by
      have : (0 : ℝ) ≤ (D e : ℝ) := nonneg_of_mul_nonpos_right (hDle e he) hlt
      exact_mod_cast this
  · refine Or.inl fun e he => le_of_eq ?_
    have hzero : ∀ x, l x = 0 := fun x => by
      have : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by simp
      rw [this, map_add, map_smul, map_smul]
      simp [α, β, hα, hβ, heq] at *
    have hseg : realPoint e ∈ segment ℝ (realPoint a) (realPoint b) :=
      hl.symm.subset ⟨hmem e he, fun y _ => by simp [hzero]⟩
    obtain ⟨u, v, -, -, huv, he'⟩ := hseg
    have h1 := congrArg Prod.fst he'
    have h2 := congrArg Prod.snd he'
    simp only [realPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h1 h2
    have hz : ((D e : ℤ) : ℝ) = 0 := by
      simp only [hD]
      push_cast
      have hqR : (b.1 : ℝ) - a.1 = q * g := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hq
      have hpR : (b.2 : ℝ) - a.2 = p * g := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hp
      linear_combination (-(q : ℝ)) * h2 + p * h1 + (v * q) * hpR - (v * p) * hqR +
        (q * a.2 - p * a.1 : ℝ) * huv
    exact_mod_cast hz.symm
  · exact Or.inr fun e he => by
      have : (D e : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right (hDle e he) hgt
      exact_mod_cast this

/-- A complex polynomial with two non-zero coefficients has a non-zero root. -/
theorem exists_root_ne_zero {P : ℂ[X]} {i j : ℕ} (hij : i ≠ j) (hi : P.coeff i ≠ 0)
    (hj : P.coeff j ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ P.eval c = 0 := by
  have hP : P ≠ 0 := fun h => hi (by simp [h])
  obtain ⟨Q, hQ, hdvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [C_0, sub_zero] at hQ hdvd
  have hdeg : Q.degree ≠ 0 := fun hd => by
    rw [hQ, eq_C_of_degree_eq_zero hd, coeff_mul_C, coeff_X_pow] at hi hj
    split_ifs at hi hj with h1 h2
    · exact hij (h1.trans h2.symm)
    all_goals simp at *
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Q hdeg
  refine ⟨c, fun h0 => hdvd ?_, by rw [hQ, eval_mul, hc, mul_zero]⟩
  simpa [h0] using dvd_iff_isRoot.2 hc

/-- A ring in a field with a homomorphism to another field has a valuation subring over it in
which the kernel of the homomorphism consists of non-units. -/
theorem exists_valuationSubring_centred {R K k : Type*} [CommRing R] [Field K] [Field k]
    (χ : R →+* K) (hχ : Function.Injective χ) (ev : R →+* k) :
    ∃ O : ValuationSubring K, (∀ z, χ z ∈ O) ∧ ∀ z, ev z = 0 → O.valuation (χ z) < 1 := by
  let e := RingEquiv.ofBijective χ.rangeRestrict
    ⟨fun x y hxy => hχ (congrArg Subtype.val hxy), χ.rangeRestrict_surjective⟩
  let M := (RingHom.ker ev).comap e.symm.toRingHom
  have := RingHom.ker_isPrime ev
  have hMp : M.IsPrime := Ideal.comap_isPrime e.symm.toRingHom (RingHom.ker ev)
  obtain ⟨O, hO, hMO⟩ := M.image_subset_nonunits_valuationSubring hMp.ne_top
  refine ⟨O, fun z => hO ⟨z, rfl⟩, fun z hz => O.mem_nonunits_iff.1 (hMO ⟨e z, ?_, rfl⟩)⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, RingHom.mem_ker]
  exact hz

/-- For a side with slope `p / q` of the Newton polygon of `A` there are a field with a valuation
subring containing the constants and non-zero elements `l`, `m` with `A(l, m) = 0`, `l ^ q * m ^ p`
a unit, and `l` or `m` no unit. -/
theorem exists_field_place_of_isNewtonSide {A : ℂ[X][X]} {a b : ℤ × ℤ}
    (h : IsNewtonSide (exponentSupport A) a b) :
    ∃ (p q : ℤ), HasSlope a b p q ∧
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (O : ValuationSubring K) (l m : K),
        (∀ c : ℂ, algebraMap ℂ K c ∈ O) ∧ l ≠ 0 ∧ m ≠ 0 ∧
          aevalAeval m l A = 0 ∧ O.valuation (l ^ q * m ^ p) = 1 ∧
          (O.valuation l ≠ 1 ∨ O.valuation m ≠ 1) := by
  classical
  obtain ⟨p, q, hslope, hnonneg⟩ := exists_conormal h
  refine ⟨p, q, hslope, ?_⟩
  obtain ⟨ha, hb, hab, -⟩ := h
  obtain ⟨u, v, huv⟩ := hslope.2.1
  -- new exponents: of `t = L ^ q * M ^ p` and of `s`
  set I : ℕ × ℕ → ℤ := fun e => v * e.1 + u * e.2 with hI
  set J : ℕ × ℕ → ℤ := fun e => q * e.2 - p * e.1 with hJ
  set S : Finset (ℕ × ℕ) := A.support.biUnion fun i => (A.coeff i).support.image fun j => (i, j)
  have hS : ∀ e, e ∈ S ↔ (A.coeff e.1).coeff e.2 ≠ 0 := fun e => by
    simp only [S, Finset.mem_biUnion, Finset.mem_image, mem_support_iff]
    constructor
    · rintro ⟨i, -, j, hj, rfl⟩
      exact hj
    · exact fun he => ⟨e.1, fun h0 => he (by simp [h0]), e.2, he, rfl⟩
  obtain ⟨ai, aj, rfl, hac⟩ := ha
  obtain ⟨bi, bj, rfl, hbc⟩ := hb
  have haS : (ai, aj) ∈ S := (hS _).2 hac
  have hbS : (bi, bj) ∈ S := (hS _).2 hbc
  obtain ⟨e₀, he₀, hmin⟩ := S.exists_min_image I ⟨_, haS⟩
  set i₀ := I e₀
  set d₀ := J (ai, aj) with hd₀
  have hJmin : ∀ e ∈ S, d₀ ≤ J e := fun e he => by
    have := hnonneg _ ⟨e.1, e.2, rfl, (hS e).1 he⟩
    simp only [hd₀, hJ]
    linarith
  have hJb : J (bi, bj) = d₀ := by
    have := hslope.2.2
    simp only [hd₀, hJ] at this ⊢
    linarith
  have hinj : ∀ e e', I e = I e' → J e = J e' → e = e' := fun e e' h1 h2 => by
    simp only [hI, hJ] at h1 h2
    have e1 : ((e.1 : ℤ) - e'.1) = 0 := by
      linear_combination q * h1 - u * h2 - ((e.1 : ℤ) - e'.1) * huv
    have e2 : ((e.2 : ℤ) - e'.2) = 0 := by
      linear_combination p * h1 + v * h2 - ((e.2 : ℤ) - e'.2) * huv
    exact Prod.ext (by omega) (by omega)
  -- the polynomial in the new coordinates, `s` the outer variable
  set B : ℂ[X][X] := ∑ e ∈ S, monomial (J e - d₀).toNat
    (monomial (I e - i₀).toNat ((A.coeff e.1).coeff e.2)) with hB
  have hcoeff : ∀ e ∈ S, J e = d₀ →
      (B.coeff 0).coeff (I e - i₀).toNat = (A.coeff e.1).coeff e.2 := fun e he hJe => by
    rw [hB, finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single e]
    · simp [hJe]
    · intro e' he' hne
      rw [coeff_monomial]
      split_ifs with h0
      · rw [coeff_monomial, if_neg]
        intro h1
        refine hne (hinj _ _ ?_ ?_)
        · have := hmin e he; have := hmin e' he'; omega
        · have := hJmin e' he'; omega
      · simp
    · exact fun hn => absurd he hn
  have hIab : (I (ai, aj) - i₀).toNat ≠ (I (bi, bj) - i₀).toNat := fun he => hab <| by
    have h1 := hinj (ai, aj) (bi, bj) (by have := hmin _ haS; have := hmin _ hbS; omega) hJb.symm
    simp only [Prod.mk.injEq] at h1
    rw [h1.1, h1.2]
  obtain ⟨t₀, ht₀, hroot⟩ := exists_root_ne_zero hIab
    (by rw [hcoeff _ haS rfl]; exact hac) (by rw [hcoeff _ hbS hJb]; exact hbc)
  have hB0 : B.coeff 0 ≠ 0 := fun h0 => hac (by rw [← hcoeff _ haS rfl, h0, coeff_zero])
  have hev : B.evalEval t₀ 0 = 0 := by
    rw [evalEval, C_0, ← coeff_zero_eq_eval_zero]
    exact hroot
  obtain ⟨g, hg, hgB, hg0⟩ := exists_irreducible_factor
    (fun h0 => hB0 (by simp [h0])) hev
  have hgp : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg.prime
  let K := FractionRing (ℂ[X][X] ⧸ Ideal.span {g})
  let ψ : ℂ[X][X] →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ (ℂ[X][X] ⧸ Ideal.span {g}) K).comp
    (Ideal.Quotient.mkₐ ℂ (Ideal.span {g}))
  have hψ : ∀ z, ψ z = 0 ↔ g ∣ z := fun z => by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (ℂ[X][X] ⧸ Ideal.span {g}) K)
  set s : K := ψ X
  set t : K := ψ (C X)
  have hs : s ≠ 0 := fun h0 => by
    have hXg : (X : ℂ[X][X]) ∣ g :=
      (hg.associated_of_dvd irreducible_X ((hψ _).1 h0)).symm.dvd
    exact hB0 (X_dvd_iff.1 (hXg.trans hgB))
  have ht : t ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := (hψ _).1 h0
    have := congrArg (evalEval t₀ 0) hc
    rw [evalEval_mul, hg0, zero_mul, evalEval_C, eval_X] at this
    exact ht₀ this
  -- a valuation centred at the root
  let ev : ℂ[X][X] ⧸ Ideal.span {g} →+* ℂ := Ideal.Quotient.lift _ (evalEvalRingHom t₀ 0)
    fun z hz => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hz
      rw [coe_evalEvalRingHom, evalEval_mul, hg0, zero_mul]
  obtain ⟨O, hOq, hltq⟩ := exists_valuationSubring_centred (R := ℂ[X][X] ⧸ Ideal.span {g}) (k := ℂ)
    (IsScalarTower.toAlgHom ℂ (ℂ[X][X] ⧸ Ideal.span {g}) K).toRingHom
    (IsFractionRing.injective (ℂ[X][X] ⧸ Ideal.span {g}) K) ev
  have hOψ : ∀ z, ψ z ∈ O := fun z => hOq (Ideal.Quotient.mk _ z)
  have hlt : ∀ z, z.evalEval t₀ 0 = 0 → O.valuation (ψ z) < 1 := fun z hz =>
    hltq (Ideal.Quotient.mk _ z) hz
  have hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O := fun c => by
    rw [← ψ.commutes c]
    exact hOψ _
  have hconst : ∀ c : ℂ, c ≠ 0 → O.valuation (algebraMap ℂ K c) = 1 := fun c hc => by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hC c)) ?_
    by_contra! hc1
    have h2 : O.valuation (algebraMap ℂ K c) * O.valuation (algebraMap ℂ K c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    exact (h2 ▸ mul_lt_one_of_lt_of_le hc1 ((O.valuation_le_one_iff _).2 (hC c⁻¹))).false
  have hvt : O.valuation t = 1 := by
    have h1 : O.valuation (ψ (C (X - C t₀))) < 1 := hlt _ (by simp [evalEval_C])
    have h2 : t = algebraMap ℂ K t₀ + ψ (C (X - C t₀)) := by
      rw [← ψ.commutes t₀, ← map_add]
      rw [Polynomial.algebraMap_apply, map_sub, Polynomial.algebraMap_apply,
          Algebra.algebraMap_self,
        RingHom.id_apply]
      ring_nf
      rfl
    rw [h2, Valuation.map_add_eq_of_lt_left _ (by rwa [hconst t₀ ht₀]), hconst t₀ ht₀]
  have hvs : O.valuation s < 1 := hlt _ (by simp [evalEval])
  -- the old coordinates
  refine ⟨K, inferInstance, inferInstance, O, t ^ v * s ^ (-p), t ^ u * s ^ q, hC,
    mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs),
    mul_ne_zero (zpow_ne_zero _ ht) (zpow_ne_zero _ hs), ?_, ?_, ?_⟩
  · have hmon : ∀ e : ℕ × ℕ, (t ^ v * s ^ (-p)) ^ e.1 * (t ^ u * s ^ q) ^ e.2 =
        t ^ I e * s ^ J e := fun e => by
      rw [mul_pow, mul_pow, ← zpow_natCast, ← zpow_natCast (s ^ (-p)), ← zpow_natCast (t ^ u),
        ← zpow_natCast (s ^ q), ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
        ← zpow_add₀ ht, ← zpow_add₀ hs]
      simp only [hI, hJ]
      ring_nf
    have hA : A = ∑ e ∈ S, monomial e.1 (monomial e.2 ((A.coeff e.1).coeff e.2)) := by
      refine Polynomial.ext fun i => Polynomial.ext fun j => ?_
      rw [finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single (i, j)]
      · simp
      · intro e _ hne
        rw [coeff_monomial]
        split_ifs with h1
        · rw [coeff_monomial, if_neg fun h2 => hne (Prod.ext h1 h2)]
        · simp
      · exact fun hn => by simpa [hS] using hn
    have hzero : ψ B = 0 := (hψ B).2 hgB
    have hmono : ∀ (i j : ℕ) (c : ℂ), ψ (monomial j (monomial i c)) =
        algebraMap ℂ K c * t ^ i * s ^ j := fun i j c => by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul,
        map_mul, map_pow, map_pow, ← ψ.commutes c, Polynomial.algebraMap_apply,
        Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hB, map_sum] at hzero
    simp only [hmono] at hzero
    rw [hA, map_sum]
    have : ∀ e ∈ S, aevalAeval (t ^ u * s ^ q) (t ^ v * s ^ (-p))
          (monomial e.1 (monomial e.2 ((A.coeff e.1).coeff e.2))) =
        t ^ i₀ * s ^ d₀ * (algebraMap ℂ K ((A.coeff e.1).coeff e.2) *
          t ^ (I e - i₀).toNat * s ^ (J e - d₀).toNat) := fun e he => by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_monomial,
        mul_assoc, mul_comm (_ ^ e.2), hmon,
        ← zpow_natCast t, ← zpow_natCast s, Int.toNat_of_nonneg (sub_nonneg.2 (hmin e he)),
        Int.toNat_of_nonneg (sub_nonneg.2 (hJmin e he)),
        show t ^ I e = t ^ i₀ * t ^ (I e - i₀) by rw [← zpow_add₀ ht, add_sub_cancel],
        show s ^ J e = s ^ d₀ * s ^ (J e - d₀) by rw [← zpow_add₀ hs, add_sub_cancel]]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hzero, mul_zero]
  · simp only [map_mul, map_zpow₀, hvt, one_zpow, one_mul]
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ (by simp [hs]), show -p * q + q * p = 0 by ring,
      zpow_zero]
  · by_contra! hcon
    simp only [map_mul, map_zpow₀, hvt, one_zpow, one_mul] at hcon
    have hpow : ∀ k : ℤ, O.valuation s ^ k = 1 → k = 0 := fun k hk =>
      (zpow_eq_one_iff_right₀ zero_le hvs.ne).1 hk
    have h1 := hpow _ hcon.1
    have h2 := hpow _ hcon.2
    have := hslope.2.1
    rw [show p = 0 by omega, h2] at this
    exact not_isCoprime_zero_zero this

end Canon.CharacterVariety
