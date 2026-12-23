import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Riley
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# The function field of the Riley curve of a twist knot

The curve is parametrised by the trace `r` of `w`, with `s = r + 1 / G` and
`z = (r - 2) B / D`, where `G = B D`. So `ℂ(r)` has degree `rileyDegree n` over `ℂ(s)`. Since
`s - 2`, `s + 2` and `s ^ 2 - 4` are not squares in `ℂ(r)`, a root `m` of
`X ^ 4 - s X ^ 2 + 1` has degree `4` over it. Hence any two functions `m` and `l` of which `z`
is a rational function satisfy no polynomial relation of degree below `rileyDegree n` in `l`.
-/

noncomputable section

open Polynomial
open scoped IntermediateField

namespace Canon.CharacterVariety.TwistKnot

/-- An integer polynomial with a unit as leading coefficient that is coprime to its derivative
modulo `2` has no double root in a field of characteristic zero. -/
theorem eval₂_derivative_ne_zero {K : Type*} [Field K] [CharZero K] {p : ℤ[X]}
    (hu : IsUnit p.leadingCoeff)
    (hco : IsCoprime (p.map (Int.castRingHom (ZMod 2)))
      (derivative (p.map (Int.castRingHom (ZMod 2))))) {a : K}
    (ha : aeval a p = 0) : aeval a (derivative p) ≠ 0 := by
  intro ha'
  have hint : IsIntegral ℤ a := by
    refine ⟨C (↑hu.unit⁻¹ : ℤ) * p, ?_, ?_⟩
    swap
    · rw [← aeval_def, map_mul, ha, mul_zero]
    rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hu.val_inv_mul
  have hm := minpoly.monic hint
  have hdvd : ∀ q : ℤ[X], aeval a q = 0 →
      (minpoly ℤ a).map (Int.castRingHom (ZMod 2)) ∣ q.map (Int.castRingHom (ZMod 2)) :=
    fun q hq => Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd hint hq)
  have hunit := hco.isUnit_of_dvd' (hdvd p ha)
    ((derivative_map p (Int.castRingHom (ZMod 2))).symm ▸ hdvd _ ha')
  have hdeg := natDegree_eq_zero_of_isUnit hunit
  rw [hm.natDegree_map] at hdeg
  exact (minpoly.natDegree_pos hint).ne' hdeg

/-- A monic quartic `X ^ 4 - s X ^ 2 + 1` is irreducible unless `s - 2`, `s + 2` or `s ^ 2 - 4`
is a square. -/
theorem irreducible_quartic {K : Type*} [Field K] {s : K} (h1 : ¬IsSquare (s - 2))
    (h2 : ¬IsSquare (s + 2)) (h3 : ¬IsSquare (s ^ 2 - 4)) :
    Irreducible (X ^ 4 - C s * X ^ 2 + 1 : K[X]) := by
  have hdeg : (X ^ 4 - C s * X ^ 2 + 1 : K[X]).natDegree = 4 := by compute_degree!
  have hmon : (X ^ 4 - C s * X ^ 2 + 1 : K[X]).Monic := by monicity!
  refine (hmon.irreducible_iff_lt_natDegree_lt fun h => ?_).2 fun g hg hgd hdvd => ?_
  · simp [h] at hdeg
  rw [hdeg, Finset.mem_Ioc] at hgd
  obtain hg1 | hg2 : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  · obtain ⟨c, rfl⟩ : ∃ c, g = X + C c := ⟨_, hg.eq_X_add_C hg1⟩
    have := (dvd_iff_isRoot (a := -c)).1 (by simpa using hdvd)
    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at this
    exact h3 ⟨2 * c ^ 2 - s, by linear_combination -4 * this⟩
  · obtain ⟨a, b, rfl⟩ : ∃ a b, g = X ^ 2 + C a * X + C b := by
      refine ⟨g.coeff 1, g.coeff 0, ?_⟩
      conv_lhs => rw [hg.as_sum, hg2]
      simp [Finset.sum_range_succ]
      ring
    set q : K[X] := X ^ 2 - C a * X + C (a ^ 2 - b - s) with hq
    set r₁ : K := -a ^ 3 + 2 * a * b + s * a
    set r₀ : K := -a ^ 2 * b + b ^ 2 + s * b + 1
    have e : X ^ 4 - C s * X ^ 2 + 1 = (X ^ 2 + C a * X + C b) * q + (C r₁ * X + C r₀) := by
      simp only [hq, r₁, r₀, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
      ring
    have hz : C r₁ * X + C r₀ = (0 : K[X]) := by
      refine eq_zero_of_dvd_of_natDegree_lt (p := X ^ 2 + C a * X + C b) ?_ ?_
      · rw [e] at hdvd
        exact (dvd_add_right (dvd_mul_right _ _)).1 hdvd
      · rw [hg2]
        exact (natDegree_linear_le).trans_lt one_lt_two
    have h0 : r₀ = 0 := by simpa using congrArg (coeff · 0) hz
    have h1' : r₁ = 0 := by simpa using congrArg (coeff · 1) hz
    rcases eq_or_ne a 0 with ha | ha
    · exact h3 ⟨2 * b + s, by simp only [r₀, ha] at h0; linear_combination -4 * h0⟩
    have hs : a ^ 2 = 2 * b + s := mul_left_cancel₀ ha (by
      simp only [r₁] at h1'; linear_combination -h1')
    have hb : (b - 1) * (b + 1) = 0 := by
      simp only [r₀] at h0; linear_combination -b * hs - h0
    rcases mul_eq_zero.1 hb with hb | hb
    · exact h2 ⟨a, by linear_combination -hs - 2 * hb⟩
    · exact h1 ⟨a, by linear_combination -hs - 2 * hb⟩

/-- A quotient of two polynomials with odd difference of degrees is not a square. -/
theorem not_isSquare_div {a b : ℂ[X]} (hb : b ≠ 0) (h : a.natDegree = b.natDegree + 1) :
    ¬IsSquare (algebraMap ℂ[X] (RatFunc ℂ) a / algebraMap ℂ[X] (RatFunc ℂ) b) := by
  rintro ⟨x, hx⟩
  have ha : a ≠ 0 := fun ha => by simp [ha] at h
  have hx0 : x ≠ 0 := fun hx0 => by
    simp [hx0, RatFunc.algebraMap_ne_zero ha, RatFunc.algebraMap_ne_zero hb] at hx
  have e := congrArg RatFunc.intDegree hx
  rw [div_eq_mul_inv, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero ha)
    (inv_ne_zero (RatFunc.algebraMap_ne_zero hb)), RatFunc.intDegree_inv,
    RatFunc.intDegree_mul hx0 hx0, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
    h] at e
  omega

/-- The degrees of numerator and denominator of a quotient of coprime polynomials. -/
theorem natDegree_num_denom {a b : ℂ[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hco : IsCoprime a b) :
    let f := algebraMap ℂ[X] (RatFunc ℂ) a / algebraMap ℂ[X] (RatFunc ℂ) b
    f.num.natDegree = a.natDegree ∧ f.denom.natDegree = b.natDegree := by
  intro f
  have e : f.num * b = a * f.denom := by
    refine RatFunc.algebraMap_injective ℂ ?_
    rw [map_mul, map_mul]
    have h := f.num_div_denom
    rwa [div_eq_div_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero hb)] at h
  have h1 : b ∣ f.denom := hco.symm.dvd_of_dvd_mul_left ⟨f.num, by rw [← e, mul_comm]⟩
  have h2 : f.denom ∣ b :=
    (RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left ⟨a, by rw [e, mul_comm]⟩
  have hd := le_antisymm (natDegree_le_of_dvd h2 hb) (natDegree_le_of_dvd h1 f.denom_ne_zero)
  have hn : f.num ≠ 0 := fun hn => by
    simp [hn, ha, f.denom_ne_zero] at e
  have := congrArg natDegree e
  rw [natDegree_mul hn hb, natDegree_mul ha f.denom_ne_zero] at this
  exact ⟨by omega, hd⟩

/-- The parameter `s` of the rational curve over `ℂ`: what the proof needs from `G = B D`. -/
theorem parameter_properties {G : ℤ[X]} (hu : IsUnit G.leadingCoeff)
    (hco : IsCoprime ((1 + (X - 2) * G).map (Int.castRingHom (ZMod 2)))
      (derivative ((1 + (X - 2) * G).map (Int.castRingHom (ZMod 2))))) :
    let g := algebraMap ℂ[X] (RatFunc ℂ) (G.map (Int.castRingHom ℂ))
    let s := RatFunc.X + g⁻¹
    ¬IsSquare (s - 2) ∧ ¬IsSquare (s + 2) ∧ ¬IsSquare (s ^ 2 - 4) ∧
      Module.finrank ℂ⟮s⟯ (RatFunc ℂ) = G.natDegree + 1 ∧ Transcendental ℂ s := by
  intro g s
  set H := G.map (Int.castRingHom ℂ) with hH
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hG : G ≠ 0 := fun h => by simp [h] at hu
  have hH0 : H ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hG
  have hHd : H.natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hg : g ≠ 0 := RatFunc.algebraMap_ne_zero hH0
  -- the numerators of `s + c`
  have hnum : ∀ c : ℂ, (1 + (X + C c) * H).natDegree = H.natDegree + 1 ∧
      s + algebraMap ℂ (RatFunc ℂ) c =
        algebraMap ℂ[X] (RatFunc ℂ) (1 + (X + C c) * H) / g := by
    intro c
    have hd : ((X + C c) * H).natDegree = H.natDegree + 1 := by
      rw [natDegree_mul (X_add_C_ne_zero _) hH0, natDegree_X_add_C, add_comm]
    refine ⟨by rw [← C_1, natDegree_C_add, hd], ?_⟩
    have e : algebraMap ℂ (RatFunc ℂ) c = algebraMap ℂ[X] (RatFunc ℂ) (C c) :=
      IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) c
    rw [map_add, map_one, map_mul, map_add, RatFunc.algebraMap_X, ← e]
    change RatFunc.X + g⁻¹ + _ = (1 + (_ + _) * g) / g
    field_simp
    ring
  obtain ⟨hm, hms⟩ := hnum (-2)
  obtain ⟨hp, hps⟩ := hnum 2
  obtain ⟨h0, h0s⟩ := hnum 0
  rw [map_neg, map_ofNat, ← sub_eq_add_neg, C_neg, ← sub_eq_add_neg] at hms
  rw [C_neg, ← sub_eq_add_neg] at hm
  rw [map_ofNat] at hps
  rw [map_zero, add_zero, C_0, add_zero] at h0s
  rw [C_0, add_zero] at h0
  have hsq : ¬IsSquare (s ^ 2 - 4) := by
    rintro ⟨x, hx⟩
    set P := (1 + (X - C 2) * H) * (1 + (X + C 2) * H) with hP
    have hxP : (x * g) ^ 2 = algebraMap ℂ[X] (RatFunc ℂ) P := by
      rw [mul_pow, sq x, ← hx, show s ^ 2 - 4 = (s - 2) * (s + 2) by ring, hms, hps, hP,
        map_mul]
      field_simp
    obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (IsIntegral.of_pow two_pos (hxP ▸ isIntegral_algebraMap : IsIntegral ℂ[X] ((x * g) ^ 2)))
    rw [← hQ, ← map_pow] at hxP
    have hPQ := RatFunc.algebraMap_injective ℂ hxP
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (1 + (X - C 2) * H) (by
      rw [degree_eq_natDegree (fun h => by simp [h] at hm), hm]
      exact mod_cast (Nat.succ_ne_zero H.natDegree))
    rw [IsRoot.def] at ha
    have hQa : Q.eval a = 0 := by
      have h := congrArg (eval a) hPQ
      rw [eval_pow, hP, eval_mul, ha, zero_mul] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 h
    have hp0 : (1 + (X + C 2) * H).eval a ≠ 0 := by
      intro hb
      simp only [eval_add, eval_one, eval_mul, eval_sub, eval_X, eval_C] at ha hb
      have hH4 : H.eval a = 0 := by linear_combination (hb - ha) / 4
      simp [hH4] at ha
    have hd := congrArg (fun q => eval a (derivative q)) hPQ
    rw [hP, derivative_mul, derivative_sq, eval_add, eval_mul (p := derivative _), eval_mul,
      eval_mul, eval_mul, ha, hQa, zero_mul, add_zero, mul_zero, zero_mul] at hd
    have hderiv : (derivative (1 + (X - C 2) * H)).eval a = 0 :=
      (mul_eq_zero.1 hd.symm).resolve_right hp0
    have e : (1 + (X - 2) * G).map (Int.castRingHom ℂ) = 1 + (X - C 2) * H := by
      rw [hH, map_ofNat, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_sub, map_X, Polynomial.map_ofNat]
    refine eval₂_derivative_ne_zero ?_ hco (a := a) ?_ ?_
    · have hd' : ((X - 2) * G : ℤ[X]).natDegree ≠ 0 := by
        rw [show (2 : ℤ[X]) = C 2 from rfl, natDegree_mul (X_sub_C_ne_zero _) hG,
          natDegree_X_sub_C]
        omega
      rw [leadingCoeff_add_of_degree_lt (by
        rw [degree_one, degree_eq_natDegree (fun h => hd' (by simp [h]))]
        exact_mod_cast Nat.pos_of_ne_zero hd'),
        show (2 : ℤ[X]) = C 2 from rfl, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
      exact hu
    · rw [← eval_map_algebraMap, algebraMap_int_eq, e, ha]
    · rw [← eval_map_algebraMap, algebraMap_int_eq, ← derivative_map, e, hderiv]
  refine ⟨hms ▸ not_isSquare_div hH0 hm, hps ▸ not_isSquare_div hH0 hp, hsq, ?_⟩
  have h00 : 1 + X * H ≠ (0 : ℂ[X]) := fun h => by simp [h] at h0
  obtain ⟨hn, hd⟩ := natDegree_num_denom h00 hH0 ⟨1, -X, by ring⟩
  rw [← h0s] at hn hd
  refine ⟨by rw [RatFunc.finrank_eq_max_natDegree, hn, hd, h0, hHd]; omega,
    RatFunc.transcendental_of_ne_C _ ?_⟩
  rintro ⟨c, hc⟩
  rw [hc, RatFunc.num_C, natDegree_C] at hn
  omega

/-- A field generated over `ℂ(r)` by `μ`, of degree `4 d` over `ℂ(μ ^ 2 + μ ^ (-2))`, has no
relation between `μ` and a further element `ν` of degree below `d` in `ν`, if `ν` and `μ`
generate `r`. -/
theorem le_natDegree_of_relation {E : Type} [Field E] [Algebra ℂ E] [Algebra (RatFunc ℂ) E]
    [IsScalarTower ℂ (RatFunc ℂ) E] {s z : RatFunc ℂ} {μ ν : E} {d : ℕ} (hd : 0 < d)
    (hsμ : algebraMap (RatFunc ℂ) E s = μ ^ 2 + μ⁻¹ ^ 2) (htr : Transcendental ℂ μ)
    (hr : 2 + z * (z + s - 2) = RatFunc.X)
    (hgen : ∀ x : E, ∃ p : (RatFunc ℂ)[X], aeval μ p = x)
    (hdeg : Module.finrank ℂ⟮s⟯ E = d * 4)
    (hz : algebraMap (RatFunc ℂ) E z ∈ IntermediateField.adjoin ℂ {μ, ν})
    {f : ℂ[X][X]} (hf0 : f ≠ 0) (hf : f.eval₂ (aeval μ).toRingHom ν = 0) :
    d ≤ f.natDegree := by
  have hfd : FiniteDimensional ℂ⟮s⟯ E := Module.finite_of_finrank_pos (by omega)
  set F : IntermediateField ℂ⟮s⟯ E := ℂ⟮s⟯⟮μ⟯ with hF'
  have hμ0 : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hF : Module.finrank ℂ⟮s⟯ F ≤ 4 := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite _ μ)]
    set q : ℂ⟮s⟯[X] :=
      X ^ 4 - C ⟨s, IntermediateField.mem_adjoin_simple_self ℂ s⟩ * X ^ 2 + 1 with hq'
    have hq : q.natDegree = 4 := by simp only [hq']; compute_degree!
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ μ
      (p := q) (fun h => by simp [h] at hq) ?_)).trans hq.le
    simp only [hq', map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C]
    rw [show algebraMap ℂ⟮s⟯ E ⟨s, _⟩ = algebraMap (RatFunc ℂ) E s from rfl, hsμ]
    field_simp
    ring
  set G : IntermediateField F E := F⟮ν⟯ with hG'
  -- `ℂ(μ, ν)` is everything
  let L : Subfield E := G.toSubfield
  have hμL : μ ∈ L := G.algebraMap_mem ⟨μ, IntermediateField.mem_adjoin_simple_self _ μ⟩
  have hcL : ∀ c : ℂ, algebraMap ℂ E c ∈ L := fun c => by
    have h := G.algebraMap_mem (algebraMap ℂ⟮s⟯ F (algebraMap ℂ ℂ⟮s⟯ c))
    rw [← IsScalarTower.algebraMap_apply ℂ⟮s⟯ F E] at h
    rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) E]
    exact h
  have hzL : algebraMap (RatFunc ℂ) E z ∈ L := by
    refine IntermediateField.adjoin_induction (s := {μ, ν}) ℂ (p := fun x _ => x ∈ L) ?_ hcL
      (fun _ _ _ _ => add_mem) (fun _ _ => inv_mem) (fun _ _ _ _ => mul_mem) hz
    rintro x (rfl | rfl)
    · exact hμL
    · exact IntermediateField.mem_adjoin_simple_self F x
  have hrL : algebraMap (RatFunc ℂ) E RatFunc.X ∈ L := by
    rw [← hr, map_add, map_mul, map_sub, map_add, map_ofNat, hsμ]
    have h2 : (2 : E) ∈ L := ofNat_mem L 2
    exact add_mem h2 (mul_mem hzL (sub_mem (add_mem hzL
      (add_mem (pow_mem hμL 2) (pow_mem (inv_mem hμL) 2))) h2))
  have hR : ∀ a : RatFunc ℂ, algebraMap (RatFunc ℂ) E a ∈ L := fun a => by
    have hp : ∀ p : ℂ[X],
        algebraMap (RatFunc ℂ) E (algebraMap ℂ[X] (RatFunc ℂ) p) ∈ L := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | monomial j c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ),
          ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) E]
        exact mul_mem (hcL c) (pow_mem hrL j)
    rw [← RatFunc.num_div_denom a, map_div₀]
    exact div_mem (hp _) (hp _)
  have htop : G = ⊤ := by
    refine eq_top_iff.2 fun x _ => show x ∈ L from ?_
    obtain ⟨p, rfl⟩ := hgen x
    rw [aeval_eq_sum_range]
    exact sum_mem fun j _ => by
      rw [Algebra.smul_def]
      exact mul_mem (hR _) (pow_mem hμL j)
  -- the relation bounds the degree over `ℂ(s, μ)`
  let μF : F := ⟨μ, IntermediateField.mem_adjoin_simple_self _ μ⟩
  let φ : ℂ[X] →+* F :=
    eval₂RingHom ((algebraMap ℂ⟮s⟯ F).comp (algebraMap ℂ ℂ⟮s⟯)) μF
  have hφ : (algebraMap F E).comp φ = (aeval (R := ℂ) μ).toRingHom := by
    refine Polynomial.ringHom_ext' (RingHom.ext fun c => ?_) (by simp [φ, μF])
    simp only [φ, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    rw [← IsScalarTower.algebraMap_apply ℂ⟮s⟯ F E,
      IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) E]
    rfl
  have hinj : Function.Injective φ := by
    refine Function.Injective.of_comp (f := algebraMap F E) ?_
    rw [← RingHom.coe_comp, hφ]
    exact transcendental_iff_injective.1 htr
  have hG : Module.finrank F E ≤ f.natDegree := by
    rw [← IntermediateField.finrank_top', ← htop,
      IntermediateField.adjoin.finrank (IsIntegral.of_finite F ν)]
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F ν
      (p := f.map φ) ?_ ?_)).trans natDegree_map_le
    · exact (Polynomial.map_ne_zero_iff hinj).2 hf0
    · rw [aeval_def, eval₂_map, hφ]
      exact hf
  have key := Module.finrank_mul_finrank ℂ⟮s⟯ F E
  rw [hdeg] at key
  have := Nat.mul_le_mul hF hG
  omega

/-- The function field of the Riley curve: in it `μ` is transcendental, `(μ, θ)` is on the curve,
and a polynomial relation between `μ` and an element `ν` with `θ ∈ ℂ(μ, ν)` has degree at least
`rileyDegree n` in `ν`. -/
theorem exists_generic_point {n : ℤ} (hn : n ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (μ θ : E),
      Transcendental ℂ μ ∧ riley n (μ ^ 2 + μ⁻¹ ^ 2) θ = 0 ∧
      ∀ ν : E, θ ∈ IntermediateField.adjoin ℂ {μ, ν} → ∀ f : ℂ[X][X], f ≠ 0 →
        f.eval₂ (aeval μ).toRingHom ν = 0 → rileyDegree n ≤ f.natDegree := by
  obtain ⟨hGd, hGu⟩ := natDegree_factor_mul hn
  obtain ⟨hm, hp, hsq, hfr, hstr⟩ :=
    parameter_properties hGu (isCoprime_radicand_derivative_mod_two n)
  set h : ℤ[X] →+* RatFunc ℂ :=
    (algebraMap ℂ[X] (RatFunc ℂ)).comp (mapRingHom (Int.castRingHom ℂ))
  set s : RatFunc ℂ :=
    RatFunc.X + (algebraMap ℂ[X] (RatFunc ℂ)
      ((traceFactor n * offFactor n).map (Int.castRingHom ℂ)))⁻¹ with hs
  -- the point of the curve with parameter `RatFunc.X`
  have hh : ∀ p : ℤ[X], eval₂ (Int.castRingHom _) RatFunc.X p = h p := fun p => by
    have e : eval₂RingHom (Int.castRingHom (RatFunc ℂ)) RatFunc.X = h :=
      Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [h])
    exact RingHom.congr_fun e p
  have hX : h X = RatFunc.X := by simp [h]
  have h0 : h (traceFactor n) ≠ 0 ∧ h (offFactor n) ≠ 0 := by
    have : traceFactor n * offFactor n ≠ 0 := fun h => by simp [h] at hGu
    have hinj : Function.Injective h :=
      (RatFunc.algebraMap_injective ℂ).comp (map_injective _ Int.cast_injective)
    exact ⟨(map_ne_zero_iff _ hinj).2 (left_ne_zero_of_mul this),
      (map_ne_zero_iff _ hinj).2 (right_ne_zero_of_mul this)⟩
  have hs' : s = RatFunc.X + (h (traceFactor n) * h (offFactor n))⁻¹ := by
    simp [hs, h, Polynomial.map_mul]
  set z : RatFunc ℂ := (RatFunc.X - 2) * h (traceFactor n) / h (offFactor n) with hz
  have hD : h (offFactor n) ^ 2 =
      1 + (RatFunc.X - 2) * h (traceFactor n) * (h (traceFactor n) + h (offFactor n)) := by
    simpa [hX, map_ofNat] using congrArg h (offFactor_sq n)
  have hu : z + s - 2 = h (offFactor n) / h (traceFactor n) := by
    obtain ⟨hB0, hD0⟩ := h0
    rw [hz, hs']
    field_simp
    linear_combination -hD
  have hzu : 2 + z * (z + s - 2) = RatFunc.X := by
    obtain ⟨hB0, hD0⟩ := h0
    rw [hu, hz]
    field_simp
    ring
  have hφ : riley n s z = 0 := by
    rw [riley_eq, hzu, hh, hh, hu, mul_div_cancel₀ _ h0.1, sub_self]
  -- the field
  have hirr := irreducible_quartic hm hp hsq
  have := Fact.mk hirr
  let E := AdjoinRoot (X ^ 4 - C s * X ^ 2 + 1 : (RatFunc ℂ)[X])
  set μ : E := AdjoinRoot.root _ with hμdef
  have hrel : μ ^ 4 - algebraMap (RatFunc ℂ) E s * μ ^ 2 + 1 = 0 := by
    have := AdjoinRoot.eval₂_root (X ^ 4 - C s * X ^ 2 + 1 : (RatFunc ℂ)[X])
    simpa [eval₂_add, eval₂_sub, E, AdjoinRoot.algebraMap_eq] using this
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hrel
  have hsμ : algebraMap (RatFunc ℂ) E s = μ ^ 2 + μ⁻¹ ^ 2 := by
    have hμ4 : μ ^ 2 * μ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hμ0, one_pow]
    linear_combination -μ⁻¹ ^ 2 * hrel + (μ ^ 2 - algebraMap (RatFunc ℂ) E s) * hμ4
  have htr : Transcendental ℂ μ := fun halg => by
    refine hstr ((isAlgebraic_algebraMap_iff (algebraMap (RatFunc ℂ) E).injective).1 ?_)
    rw [hsμ]
    exact (halg.pow 2).add (halg.inv.pow 2)
  refine ⟨E, inferInstance, inferInstance, μ, algebraMap (RatFunc ℂ) E z, htr,
    by rw [← hsμ, ← map_riley, hφ, map_zero], fun ν hθ f hf0 hf => ?_⟩
  refine le_natDegree_of_relation (by omega) hsμ htr hzu (fun x => ?_) ?_ hθ hf0 hf
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨p, AdjoinRoot.aeval_eq p⟩
  rw [← Module.finrank_mul_finrank ℂ⟮s⟯ (RatFunc ℂ) E, hfr, hGd,
    (AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  congr 1
  compute_degree!

end Canon.CharacterVariety.TwistKnot

end
