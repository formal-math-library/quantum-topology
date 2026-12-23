import Canon.NumberTheory.EllipticCurve.LFunction
import Canon.Lemmas.ComplementaryLemmas.ZetaFunction.ProjectiveLine
import Canon.Lemmas.ComplementaryLemmas.ZetaFunction.RationalValue
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.RingTheory.PowerSeries.Derivative

open CategoryTheory Limits IsDedekindDomain NumberField
open scoped Real TensorProduct

namespace PowerSeries

/-- If `P(0) = 1` and `(Σ N_{n+1} tⁿ) P + P' = 0`, then `exp(Σ Nₙ tⁿ/n) · P = 1`. -/
theorem exp_subst_mul_eq_one (N : ℕ → ℚ) (P : PowerSeries ℚ) (hP : constantCoeff P = 1)
    (h : (mk fun n ↦ N (n + 1)) * P + d⁄dX ℚ P = 0) :
    (exp ℚ).subst (mk fun n ↦ N n / n) * P = 1 := by
  show zetaOfCounts N * P = 1
  have hL : constantCoeff (mk fun n ↦ N n / n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  have hs : HasSubst (mk fun n ↦ N n / n) := HasSubst.of_constantCoeff_zero' hL
  have hdL : d⁄dX ℚ (mk fun n ↦ N n / n) = mk fun n ↦ N (n + 1) := by
    ext n; rw [coeff_derivative, coeff_mk, coeff_mk]; push_cast; field_simp
  have hF0 : constantCoeff (zetaOfCounts N) = 1 := by
    have h1 : exp ℚ = (exp ℚ - 1) + C 1 := by rw [map_one]; ring
    have h2 : constantCoeff (exp ℚ - 1) = 0 := by simp
    show MvPowerSeries.constantCoeff ((exp ℚ).subst (mk fun n ↦ N n / n)) = 1
    rw [h1, subst_add hs, map_add, constantCoeff_subst_eq_zero hL _ h2, subst_C]; simp
  have hD : d⁄dX ℚ (zetaOfCounts N * P) = 0 := by
    have hF : d⁄dX ℚ (zetaOfCounts N) = zetaOfCounts N * mk fun n ↦ N (n + 1) := by
      rw [zetaOfCounts, derivative_subst hs, derivative_exp, hdL]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hF]
    linear_combination zetaOfCounts N * h
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, hF0, hP, coeff_zero_eq_constantCoeff_apply,
      map_one, one_mul]
  · have := congrArg (coeff n) hD
    rw [coeff_derivative, map_zero] at this
    rw [coeff_one, if_neg n.succ_ne_zero]
    exact (mul_eq_zero.mp this).resolve_right (by positivity)

/-- Test (`C = ℙ¹`, `Nₙ = qⁿ + 1`): `Z(ℙ¹, t) = 1/((1 - t)(1 - qt))`.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
theorem zetaOfCounts_projectiveLine (q : ℚ) :
    zetaOfCounts (fun n ↦ q ^ n + 1) * ((1 - X) * (1 - C q * X)) = 1 := by
  rw [zetaOfCounts]
  apply exp_subst_mul_eq_one
  · simp
  · have hP : (1 - X) * (1 - C q * X) = (1 - C (1 + q) * X + C q * X ^ 2 : PowerSeries ℚ) := by
      rw [map_add, map_one]; ring
    rw [hP, mul_comm]
    ext n
    rw [map_add, coeff_derivative]
    rcases n with _ | _ | n <;>
      simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_X, coeff_X_pow, coeff_C_mul,
        coeff_succ_X_mul] <;> ring

/-- The power series `Σ tⁿ` is `1/(1 - t)`. -/
theorem mk_one_mul_one_sub_X : (mk fun _ ↦ (1 : ℚ)) * (1 - X) = 1 := by
  rw [mul_comm]; ext n; rcases n with _ | n <;> simp [sub_mul, coeff_succ_X_mul]

end PowerSeries

namespace ComplementaryLemmas.PowerSeries

open Polynomial
open scoped RatFunc LaurentSeries

/-- The expansion of a quotient of polynomials. -/
theorem coe_div_eq {Z : PowerSeries ℚ} {P Q : ℚ[X]} (hQ : Q ≠ 0) (h : Z * Q = P) :
    algebraMap (RatFunc ℚ) ℚ⸨X⸩
      (algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q) = Z := by
  have hQ' : algebraMap ℚ[X] ℚ⸨X⸩ Q ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ[X] ℚ⸨X⸩)).mpr hQ
  rw [RatFunc.algebraMap_apply_div, div_eq_iff hQ']
  exact (congrArg (fun z : PowerSeries ℚ ↦ (z : ℚ⸨X⸩)) h).symm.trans (PowerSeries.coe_mul _ _)

/-- The rational function of a quotient of polynomials. -/
theorem toRatFunc_eq_div {Z : PowerSeries ℚ} {P Q : ℚ[X]} (hQ : Q ≠ 0) (h : Z * Q = P) :
    toRatFunc Z = algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q := by
  rw [toRatFunc, ← coe_div_eq hQ h, (algebraMap (RatFunc ℚ) ℚ⸨X⸩).injective.extend_apply, id]

/-- The value of a quotient of polynomials, where the denominator does not vanish. -/
theorem eval_toRatFunc {Z : PowerSeries ℚ} {P Q : ℚ[X]} (h : Z * Q = P) {t : ℂ}
    (ht : aeval t Q ≠ 0) :
    (toRatFunc Z).eval (algebraMap ℚ ℂ) t = aeval t P / aeval t Q := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at ht
  have hf := toRatFunc_eq_div hQ h
  have hd : aeval t (toRatFunc Z).denom ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc⟩ := hf ▸ RatFunc.denom_div_dvd P Q
    exact ht (by rw [hc, map_mul, h0, zero_mul])
  rw [RatFunc.eval, ← aeval_def, ← aeval_def, div_eq_div_iff hd ht, ← map_mul, ← map_mul]
  exact congrArg _ ((RatFunc.num_mul_eq_mul_denom_iff hQ).mpr hf)

/-- The value of the rational function is the sum of the series where that converges absolutely. -/
theorem eval_toRatFunc_eq_tsum {Z : PowerSeries ℚ} {P Q : ℚ[X]} (hQ : Q ≠ 0) (h : Z * Q = P)
    {t : ℂ} (ht : Summable fun n ↦ ‖(Z.coeff n : ℂ) * t ^ n‖) :
    (toRatFunc Z).eval (algebraMap ℚ ℂ) t = ∑' n, (Z.coeff n : ℂ) * t ^ n :=
  ZetaFunction.eval_eq_tsum (φ := algebraMap ℚ ℂ) (toRatFunc_eq_div hQ h ▸ coe_div_eq hQ h) ht

/-- At a pole the value is `0`, so for coprime polynomials no point is excepted. -/
theorem eval_toRatFunc_of_isCoprime {Z : PowerSeries ℚ} {P Q : ℚ[X]} (h : Z * Q = P)
    (hc : IsCoprime P Q) (hQ : Q ≠ 0) (t : ℂ) :
    (toRatFunc Z).eval (algebraMap ℚ ℂ) t = aeval t P / aeval t Q := by
  by_cases ht : aeval t Q = 0
  · have hf := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr (toRatFunc_eq_div hQ h)
    obtain ⟨a, b, hab⟩ := hc
    have h1 := congrArg (aeval t) hab
    have h2 := congrArg (aeval t) hf
    rw [map_add, map_mul, map_mul, ht, mul_zero, add_zero, map_one] at h1
    rw [map_mul, map_mul, ht, mul_zero] at h2
    rw [ht, div_zero]
    exact RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero
      ((mul_eq_zero.mp h2.symm).resolve_left (right_ne_zero_of_mul_eq_one h1))
  · exact eval_toRatFunc h ht

end ComplementaryLemmas.PowerSeries

namespace AlgebraicGeometry

open PowerSeries

variable {k : Type} [Field k] [Finite k]

/-- Degenerate case: the point `Spec k` has exactly one `𝔽_{qⁿ}`-point for every `n ≥ 1`.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
theorem finiteFieldPointCount_point (n : ℕ) :
    finiteFieldPointCount (Over.mk (𝟙 (Spec (.of k)))) (n + 1) = 1 := by
  simp only [finiteFieldPointCount, Nat.add_one_ne_zero, ↓reduceDIte]
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ Over.mkIdTerminal.hom_ext a b⟩, ⟨Over.mkIdTerminal.from _⟩⟩

/-- Degenerate case (the point `Spec 𝔽_q`, `Nₙ = 1`): `Z(Spec 𝔽_q, t) = 1/(1 - t)`.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
theorem zetaSeries_point : zetaSeries (Over.mk (𝟙 (Spec (.of k)))) * (1 - X) = 1 := by
  rw [zetaSeries, zetaOfCounts]
  apply exp_subst_mul_eq_one
  · simp
  · have : (mk fun n ↦ ((finiteFieldPointCount (Over.mk (𝟙 (Spec (.of k)))) (n + 1) : ℕ) : ℚ)) =
        mk fun _ ↦ 1 := by
      ext n; rw [coeff_mk, coeff_mk, finiteFieldPointCount_point, Nat.cast_one]
    rw [this, mk_one_mul_one_sub_X]; simp

/-- Degenerate case (the empty `𝔽_q`-scheme, all `Nₙ = 0`): `Z(∅, t) = 1`.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
theorem zetaSeries_empty : zetaSeries (Over.mk (initial.to (Spec (.of k)))) = 1 := by
  have h0 : ∀ n, finiteFieldPointCount (Over.mk (initial.to (Spec (.of k)))) n = 0 := by
    intro n
    rcases n with _ | n
    · simp [finiteFieldPointCount]
    · simp only [finiteFieldPointCount, Nat.add_one_ne_zero, ↓reduceDIte]
      have hE : IsEmpty (Over.mk (initial.to (Spec (.of k)))).left := initial_isEmpty
      refine @Nat.card_of_isEmpty _ ⟨fun φ ↦ ?_⟩
      exact hE.false (φ.left.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _))
  rw [zetaSeries, zetaOfCounts]
  have := exp_subst_mul_eq_one (fun n ↦ (finiteFieldPointCount
    (Over.mk (initial.to (Spec (.of k)))) n : ℚ)) 1 (by simp) (by ext; simp [h0])
  rwa [mul_one] at this

/-- `k`-morphisms `Spec B → Spec A` over `Spec k` are the `k`-algebra maps `A → B`. -/
noncomputable def overSpecHomEquiv (A B : Type) [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ≃ (A →ₐ[k] B) where
  toFun u :=
    { (Spec.preimage u.left).hom with
      commutes' := fun r ↦ by
        have h : CommRingCat.ofHom (algebraMap k A) ≫ Spec.preimage u.left =
            CommRingCat.ofHom (algebraMap k B) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]
          exact Over.w u
        exact congrArg (fun f ↦ f.hom r) h }
  invFun φ := Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    dsimp
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact φ.commutes r)
  left_inv u := by
    ext1
    exact Spec.map_preimage u.left
  right_inv φ := by
    ext a
    simp

/-- Dependence on `n`: `Spec 𝔽_{q²}` has no `𝔽_q`-point (`N₁ = 0`).
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
theorem finiteFieldPointCount_specExtensionTwo_one :
    haveI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    finiteFieldPointCount (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap k (FiniteField.Extension k (ringChar k) 2))))) 1 = 0 := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  simp only [finiteFieldPointCount, one_ne_zero, ↓reduceDIte]
  rw [Nat.card_congr (overSpecHomEquiv _ _)]
  refine @Nat.card_of_isEmpty _ ⟨fun φ ↦ ?_⟩
  have h := Nat.card_le_card_of_injective φ φ.toRingHom.injective
  rw [FiniteField.natCard_extension, FiniteField.natCard_extension, pow_one] at h
  have h1 : 1 < Nat.card k := Finite.one_lt_card
  have : Nat.card k < Nat.card k ^ 2 := by nlinarith
  omega

/-- Dependence on `n`: `Spec 𝔽_{q²}` has two `𝔽_{q²}`-points (`N₂ = 2`, the two `k`-embeddings
`𝔽_{q²} → 𝔽_{q²}`).
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
theorem finiteFieldPointCount_specExtensionTwo_two :
    haveI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    finiteFieldPointCount (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap k (FiniteField.Extension k (ringChar k) 2))))) 2 = 2 := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  simp only [finiteFieldPointCount, OfNat.ofNat_ne_zero, ↓reduceDIte]
  rw [Nat.card_congr (overSpecHomEquiv _ _), FiniteField.natCard_algHom_of_finrank_dvd
    (by rw [FiniteField.finrank_extension]), FiniteField.finrank_extension]

/-- `ζ(C, s)` is the value at `t = q^{-s}` of the quotient of polynomials `Z(C, t)`: for a complete
nonsingular curve, `∏ (1 - αᵢ q^{-s}) / ((1 - q^{-s})(1 - q^{1-s}))`.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
theorem zetaFunction_eq_div {C : Over (Spec (.of k))} {P Q : Polynomial ℚ}
    (h : zetaSeries C * Q = P) {s : ℂ} (hs : Polynomial.aeval ((Nat.card k : ℂ) ^ (-s)) Q ≠ 0) :
    zetaFunction C s = Polynomial.aeval ((Nat.card k : ℂ) ^ (-s)) P /
      Polynomial.aeval ((Nat.card k : ℂ) ^ (-s)) Q :=
  ComplementaryLemmas.PowerSeries.eval_toRatFunc h hs

/-- Where the series `Σ cₙ q^{-ns}` converges absolutely, `ζ(C, s)` is its sum.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
theorem zetaFunction_eq_tsum {C : Over (Spec (.of k))} {P Q : Polynomial ℚ} (hQ : Q ≠ 0)
    (h : zetaSeries C * Q = P) {s : ℂ}
    (hs : Summable fun n ↦ ‖((zetaSeries C).coeff n : ℂ) * ((Nat.card k : ℂ) ^ (-s)) ^ n‖) :
    zetaFunction C s = ∑' n, ((zetaSeries C).coeff n : ℂ) * ((Nat.card k : ℂ) ^ (-s)) ^ n :=
  ComplementaryLemmas.PowerSeries.eval_toRatFunc_eq_tsum hQ h hs

/-- Characterisation in its easiest instance: `ζ(Spec 𝔽_q, s) = (1 - q^{-s})⁻¹` on the whole plane,
the poles apart.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
theorem zetaFunction_point (s : ℂ) :
    zetaFunction (Over.mk (𝟙 (Spec (.of k)))) s = (1 - (Nat.card k : ℂ) ^ (-s))⁻¹ := by
  have h : zetaSeries (Over.mk (𝟙 (Spec (.of k)))) * ((1 - .X : Polynomial ℚ) : PowerSeries ℚ) =
      ((1 : Polynomial ℚ) : PowerSeries ℚ) := by
    simpa using zetaSeries_point
  have hX : (1 - .X : Polynomial ℚ) ≠ 0 := fun h ↦ by simpa using congrArg (Polynomial.coeff · 0) h
  rw [zetaFunction, ComplementaryLemmas.PowerSeries.eval_toRatFunc_of_isCoprime h isCoprime_one_left hX]
  simp

/-- Degenerate case: `ζ(∅, s) = 1` for every `s`.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
theorem zetaFunction_empty (s : ℂ) : zetaFunction (Over.mk (initial.to (Spec (.of k)))) s = 1 := by
  have h : zetaSeries (Over.mk (initial.to (Spec (.of k)))) * ((1 : Polynomial ℚ) : PowerSeries ℚ) =
      ((1 : Polynomial ℚ) : PowerSeries ℚ) := by
    simpa using zetaSeries_empty
  rw [zetaFunction_eq_div h (by simp)]
  simp

/-- `Z(ℙ¹, t) = 1/((1 - t)(1 - qt))`.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field. -/
theorem zetaSeries_projectiveLine :
    zetaSeries (projectiveLine k) * ((1 - .X) * (1 - .C (Nat.card k : ℚ) * .X)) = 1 := by
  rw [ComplementaryLemmas.ZetaFunction.zetaSeries_projectiveLine, PowerSeries.zetaOfCounts_projectiveLine]

/-- `ζ(ℙ¹, s) = 1/((1 - q^{-s})(1 - q^{1-s}))` on the whole plane, the poles apart.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
theorem zetaFunction_projectiveLine (s : ℂ) : zetaFunction (projectiveLine k) s =
    ((1 - (Nat.card k : ℂ) ^ (-s)) * (1 - (Nat.card k : ℂ) ^ (1 - s)))⁻¹ := by
  have hq : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h : zetaSeries (projectiveLine k) *
      (((1 - .X) * (1 - .C (Nat.card k : ℚ) * .X) : Polynomial ℚ) : PowerSeries ℚ) =
        ((1 : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
    exact zetaSeries_projectiveLine
  have hQ : ((1 - .X) * (1 - .C (Nat.card k : ℚ) * .X) : Polynomial ℚ) ≠ 0 := fun h ↦ by
    simpa using congrArg (Polynomial.eval 0) h
  rw [zetaFunction, ComplementaryLemmas.PowerSeries.eval_toRatFunc_of_isCoprime h isCoprime_one_left hQ,
    sub_eq_add_neg 1 s, Complex.cpow_add _ _ hq, Complex.cpow_one]
  simp

/-- The functional equation of the projective line: `ζ(ℙ¹, 1 - s) = q^{1-2s} ζ(ℙ¹, s)`.
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
theorem zetaFunction_projectiveLine_one_sub (s : ℂ) : zetaFunction (projectiveLine k) (1 - s) =
    (Nat.card k : ℂ) ^ (1 - 2 * s) * zetaFunction (projectiveLine k) s := by
  have hq : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 : (Nat.card k : ℂ) ^ (-s) * (Nat.card k : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ hq, neg_add_cancel, Complex.cpow_zero]
  have h2 : (Nat.card k : ℂ) ^ (1 - s) * (Nat.card k : ℂ) ^ (-(1 - s)) = 1 := by
    rw [← Complex.cpow_add _ _ hq, add_neg_cancel, Complex.cpow_zero]
  have h3 : (Nat.card k : ℂ) ^ (1 - 2 * s) =
      (Nat.card k : ℂ) ^ (1 - s) * (Nat.card k : ℂ) ^ (-s) := by
    rw [← Complex.cpow_add _ _ hq]
    ring_nf
  rw [zetaFunction_projectiveLine, zetaFunction_projectiveLine, h3, sub_sub_cancel]
  set a := (Nat.card k : ℂ) ^ (-s)
  set b := (Nat.card k : ℂ) ^ (1 - s)
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : b ≠ 0 := left_ne_zero_of_mul_eq_one h2
  rw [eq_inv_of_mul_eq_one_right h1, eq_inv_of_mul_eq_one_right h2, ← inv_inj, inv_inv, mul_inv,
    inv_inv]
  field_simp
  ring

universe u

/-- Degenerate case: the point `Spec K` has good reduction over every `R` (model `Spec R`).
Catalogue: nt-def-good-reduction-bad-reduction. -/
theorem hasGoodReductionOver_point (R K : Type u) [CommRing R] [CommRing K] [Algebra R K] :
    HasGoodReductionOver R (Over.mk (𝟙 (Spec (.of K)))) := by
  have : IsIso (pullback.snd (𝟙 (Spec (.of R))) (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :=
    inferInstance
  refine ⟨Over.mk (𝟙 _), by dsimp; infer_instance, by
    dsimp; infer_instance,
    ⟨Over.isoMk (asIso (pullback.snd (𝟙 (Spec (.of R))) _)) ?_⟩⟩
  simp

/-- Non-instance: the affine line `𝔸¹_K` has good reduction over no `R` (it is not proper).
Catalogue: nt-def-good-reduction-bad-reduction. -/
theorem not_hasGoodReductionOver_affineLine (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    ¬ HasGoodReductionOver R
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))) := by
  rintro ⟨𝒞, -, hp, ⟨e⟩⟩
  have : IsProper 𝒞.hom := hp
  have : IsIso e.inv.left := ((Over.forget _).mapIso e.symm).isIso_hom
  have : IsProper e.inv.left := inferInstance
  have h2 :
      IsProper (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))).hom := by
    rw [← Over.w e.inv]; dsimp; infer_instance
  have h3 : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨h2, inferInstance⟩
  rw [IsFinite.SpecMap_iff] at h3
  exact Polynomial.not_finite (R := K) (RingHom.finite_algebraMap.mp h3)

/-- The dual numbers `K[ε]` are not formally smooth over a field `K`: the identity of
`K[ε] = (K[t]/(t³))/(t²)` does not lift to `K[t]/(t³)`, since `t + b t²` never squares to `0`. -/
theorem not_formallySmooth_dualNumber (K : Type*) [Field K] :
    ¬ Algebra.FormallySmooth K (DualNumber K) := by
  intro hK
  set J : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ 3}
  set x : Polynomial K ⧸ J := Ideal.Quotient.mk J Polynomial.X
  have hx3 : x ^ 3 = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  set I : Ideal (Polynomial K ⧸ J) := Ideal.span {x ^ 2}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hx3, zero_mul]
    simp⟩
  have he : (Ideal.Quotient.mk I x) * (Ideal.Quotient.mk I x) = 0 := by
    rw [← map_mul, ← sq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let g : DualNumber K →ₐ[K] (Polynomial K ⧸ J) ⧸ I :=
    DualNumber.lift ⟨(Algebra.ofId _ _, Ideal.Quotient.mk I x), he,
      fun _ ↦ Commute.all (S := (Polynomial K ⧸ J) ⧸ I) _ _⟩
  set y := Algebra.FormallySmooth.lift I hI g DualNumber.eps
  have hy : y * y = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hmk : Ideal.Quotient.mk I y = Ideal.Quotient.mk I x := by
    rw [Algebra.FormallySmooth.mk_lift]; exact DualNumber.lift_apply_eps _
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hmk)
  have hy' : y = x + b * x ^ 2 := by rw [hb]; ring
  have hx2 : x ^ 2 = 0 := by
    have : y * y = x ^ 2 + x ^ 3 * (2 * b + b ^ 2 * x) := by rw [hy']; ring
    rwa [hx3, zero_mul, add_zero, hy, eq_comm] at this
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff] at hx2
  simpa using hx2 2 (by norm_num)

/-- Non-instance in which smoothness decides: the dual numbers `Spec K[ε]` over a field `K` are
finite, hence proper, over `K`, but not smooth, so `Spec K[ε]` has no good reduction over `K`.
Catalogue: nt-def-good-reduction-bad-reduction. -/
theorem not_hasGoodReductionOver_dualNumber (K : Type u) [Field K] :
    ¬ HasGoodReductionOver K
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))) := by
  rintro ⟨𝒞, hs, -, ⟨e⟩⟩
  have : Smooth 𝒞.hom := hs
  have : IsIso e.inv.left := ((Over.forget _).mapIso e.symm).isIso_hom
  have h2 :
      Smooth (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))).hom := by
    rw [← Over.w e.inv]; dsimp; infer_instance
  have h3 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) := h2
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap] at h3
  exact not_formallySmooth_dualNumber K h3.formallySmooth

namespace HasseWeilFactors

variable {C : Over (Spec (.of ℚ))} (F : HasseWeilFactors C)

/-- At a good prime `p`, the local factor `ζ_p(C, s)` is the zeta function of the reduction `C(p)`
(away from its poles).
Catalogue: nt-def-zeta-function-of-a-curve-over-a-finite-field-s-variable-form. -/
theorem localZeta_eq_zetaFunction (p : Nat.Primes) [Fact (p : ℕ).Prime]
    (h : HasGoodReductionAt C p) {s : ℂ} (h0 : (p : ℂ) ^ (-s) ≠ 1) (h1 : (p : ℂ) ^ (1 - s) ≠ 1) :
    F.localZeta p s = zetaFunction (reductionAt C p h) s := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have hQ : Polynomial.aeval ((Nat.card (ZMod p) : ℂ) ^ (-s))
      ((1 - .X) * (1 - .C (p : ℚ) * .X) : Polynomial ℚ) =
        (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (1 - s)) := by
    rw [sub_eq_add_neg 1 s, Complex.cpow_add _ _ hp, Complex.cpow_one, Nat.card_zmod]
    simp
  have hF : zetaSeries (reductionAt C p h) *
      (((1 - .X) * (1 - .C (p : ℚ) * .X) : Polynomial ℚ) : PowerSeries ℚ) =
        (((F.numerator p).map (algebraMap ℤ ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
    exact (F.good p h).symm
  rw [zetaFunction_eq_div hF (hQ ▸ mul_ne_zero (sub_ne_zero.mpr h0.symm) (sub_ne_zero.mpr h1.symm)),
    hQ, Polynomial.aeval_map_algebraMap, Nat.card_zmod, localZeta]

/-- Local case (numerator `1 - pT` of the point `Spec ℚ`): `ζ_p(s) = (1 - p^{-s})⁻¹`.
Catalogue: nt-con-zeta-function-of-a-curve-over-a-number-field. -/
theorem localZeta_of_numerator_point (p : Nat.Primes) (s : ℂ)
    (hp : F.numerator p = 1 - Polynomial.C (p : ℤ) * Polynomial.X)
    (hs : 1 - (p : ℂ) ^ (1 - s) ≠ 0) : F.localZeta p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have : (Polynomial.aeval ((p : ℂ) ^ (-s))) (F.numerator p) = 1 - (p : ℂ) ^ (1 - s) := by
    rw [hp, sub_eq_add_neg (1 : ℂ) s, Complex.cpow_add _ _ hp0, Complex.cpow_one]; simp
  rw [localZeta, this, div_mul_cancel_right₀ hs]

/-- If every numerator is `1 - pT` (the point `Spec ℚ`), `ζ(C, s)` is Riemann's `ζ(s)`.
Catalogue: nt-con-zeta-function-of-a-curve-over-a-number-field. -/
theorem zeta_of_numerator_point (hp : ∀ p : Nat.Primes,
    F.numerator p = 1 - Polynomial.C (p : ℤ) * Polynomial.X) (s : ℂ) (hs : 1 < s.re) :
    F.zeta s = riemannZeta s := by
  rw [← riemannZeta_eulerProduct_tprod hs, zeta]
  congr 1; funext p
  refine F.localZeta_of_numerator_point p s (hp p) fun h ↦ ?_
  have h1 : ‖(p : ℂ) ^ (1 - s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by simp; linarith)
  rw [← sub_eq_zero.mp h, norm_one] at h1
  exact lt_irrefl _ h1

/-- Degenerate case (all numerators `1`, genus `0`): `L(C, s) = 1`.
Catalogue: nt-con-l-function-of-a-curve-over-a-number-field. -/
theorem lFunction_of_numerator_one (hp : ∀ p, F.numerator p = 1) (s : ℂ) : F.lFunction s = 1 := by
  simp [lFunction, hp]

/-- A single non-trivial numerator `1 - aT` at `p₀`: `L(C, s) = (1 - a p₀^{-s})⁻¹`.
Catalogue: nt-con-l-function-of-a-curve-over-a-number-field. -/
theorem lFunction_of_single (p₀ : Nat.Primes) (a : ℤ)
    (h₀ : F.numerator p₀ = 1 - Polynomial.C a * Polynomial.X)
    (hp : ∀ p ≠ p₀, F.numerator p = 1) (s : ℂ) :
    F.lFunction s = (1 - a * (p₀ : ℂ) ^ (-s))⁻¹ := by
  rw [lFunction, tprod_eq_mulSingle p₀ fun p hp' ↦ by simp [hp p hp'], h₀]; simp

end HasseWeilFactors

/-- Non-instance: the affine line `𝔸¹_ℚ` has good reduction at no prime `p` (its base change to
`ℚ_p` is `Spec (ℚ[X] ⊗ ℚ_p)`, which is not finite, hence not proper, over `ℚ_p`).
Catalogue: nt-def-good-reduction-bad-reduction. -/
theorem not_hasGoodReductionAt_affineLine (p : ℕ) [Fact p.Prime] :
    ¬ HasGoodReductionAt
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))))) p := by
  rintro ⟨𝒞, -, hp, ⟨e⟩⟩
  have : IsProper 𝒞.hom := hp
  have : IsIso e.inv.left := ((Over.forget _).mapIso e.symm).isIso_hom
  have h2 : IsProper (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ_[p])))) := by
    have := Over.w e.inv
    dsimp at this
    rw [← this]; infer_instance
  rw [← pullbackSpecIso_hom_snd] at h2
  have h3 : IsProper (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := Polynomial ℚ) (B := ℚ_[p])).toRingHom)) :=
    (MorphismProperty.cancel_left_of_respectsIso @IsProper _ _).mp h2
  have h4 := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨h3, inferInstance⟩
  rw [IsFinite.SpecMap_iff] at h4
  have h5 : (algebraMap ℚ_[p] (ℚ_[p] ⊗[ℚ] Polynomial ℚ)).Finite := by
    have : algebraMap ℚ_[p] (ℚ_[p] ⊗[ℚ] Polynomial ℚ) =
        (Algebra.TensorProduct.comm ℚ (Polynomial ℚ) ℚ_[p]).toRingEquiv.toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := ℚ) (A := Polynomial ℚ)).toRingHom := by
      ext x; simp
    rw [this]
    exact (RingHom.Finite.of_surjective _
      (Algebra.TensorProduct.comm ℚ (Polynomial ℚ) ℚ_[p]).surjective).comp h4
  rw [RingHom.finite_algebraMap] at h5
  exact Polynomial.not_finite (R := ℚ_[p])
    (Module.Finite.equiv (polyEquivTensor' ℚ ℚ_[p]).symm.toLinearEquiv)

/-- Degenerate case: `Spec ℚ` has good reduction at every prime `p` (model `Spec ℤ_p`).
Catalogue: nt-def-good-reduction-bad-reduction. -/
theorem hasGoodReductionAt_point (p : ℕ) [Fact p.Prime] :
    HasGoodReductionAt (Over.mk (𝟙 (Spec (.of ℚ)))) p := by
  refine ⟨Over.mk (𝟙 _), by dsimp; infer_instance, by dsimp; infer_instance, ⟨?_⟩⟩
  exact (Over.mkIdTerminal.isTerminalObj (Over.pullback _)).uniqueUpToIso
    (Over.mkIdTerminal.isTerminalObj (Over.pullback _))

section ReductionPoint

variable (p : ℕ) [Fact p.Prime]

/-- Every proper `ℤ_p`-scheme with a `ℚ_p`-point has a section extending it. -/
theorem exists_section_padicInt (X : Scheme) (pr : X ⟶ Spec (.of ℤ_[p])) [IsProper pr]
    (i : Spec (.of ℚ_[p]) ⟶ X)
    (hi : i ≫ pr = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))) :
    ∃ σ : Spec (.of ℤ_[p]) ⟶ X, σ ≫ pr = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])) ≫ σ = i := by
  have hE : ValuativeCriterion.Existence pr := by
    have : UniversallyClosed pr := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at this
    exact this.1
  obtain ⟨⟨l, h1, h2⟩⟩ := hE ⟨ℤ_[p], ℚ_[p], i, 𝟙 _, ⟨by simpa using hi⟩⟩
  exact ⟨l, h2, h1⟩

/-- A section of a separated morphism is a closed immersion. -/
theorem isClosedImmersion_of_section_of_isSeparated {X Y : Scheme} (pr : X ⟶ Y) [IsSeparated pr]
    (σ : Y ⟶ X)
    (h : σ ≫ pr = 𝟙 Y) : IsClosedImmersion σ := by
  have : IsIso (σ ≫ pr) := by rw [h]; infer_instance
  rw [← pullback.lift_snd (𝟙 Y) σ (Category.id_comp (σ ≫ pr))]
  infer_instance

/-- A section of a flat separated `ℤ_p`-scheme whose generic fibre is a single point is
surjective. -/
theorem surjective_section_padicInt (X : Scheme) (pr : X ⟶ Spec (.of ℤ_[p])) [Flat pr]
    [IsSeparated pr]
    [Subsingleton
      (pullback (C := Scheme) pr (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))))]
    (σ : Spec (.of ℤ_[p]) ⟶ X) (hσ : σ ≫ pr = 𝟙 _) : Function.Surjective σ.base := by
  intro z
  set fQ := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
  let q : Spec (.of ℚ_[p]) := default
  have hη : fQ.base q ⤳ pr.base z := by
    refine (PrimeSpectrum.le_iff_specializes (R := ℤ_[p]) (fQ.base q) (pr.base z)).mp ?_
    show Ideal.comap (algebraMap ℤ_[p] ℚ_[p]) q.asIdeal ≤ _
    rw [@Ideal.eq_bot_of_prime _ _ q.asIdeal q.isPrime, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective ℤ_[p] ℚ_[p])]
    exact bot_le
  obtain ⟨z', hz'z, hz'⟩ := Flat.generalizingMap pr hη
  have hσpr : pr.base (σ.base (fQ.base q)) = fQ.base q := by
    rw [← Scheme.Hom.comp_apply, hσ]; rfl
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' q hz'
  obtain ⟨w', hw', -⟩ := Scheme.Pullback.exists_preimage_pullback _ q hσpr
  have hz' : z' = σ.base (fQ.base q) := by rw [← hw, ← hw', Subsingleton.elim w w']
  have := isClosedImmersion_of_section_of_isSeparated pr σ hσ
  exact hz'z.mem_closed σ.isClosedEmbedding.isClosed_range (hz' ▸ ⟨_, rfl⟩)

/-- Under the hypotheses of `surjective_section_padicInt`, every morphism from the spectrum
of a field factors through the section. -/
theorem eq_comp_section_padicInt (X : Scheme) (pr : X ⟶ Spec (.of ℤ_[p])) [Flat pr] [IsSeparated pr]
    [Subsingleton
      (pullback (C := Scheme) pr (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))))]
    (σ : Spec (.of ℤ_[p]) ⟶ X) (hσ : σ ≫ pr = 𝟙 _) (F : Type) [Field F] (a : Spec (.of F) ⟶ X) :
    a = (a ≫ pr) ≫ σ := by
  have := isClosedImmersion_of_section_of_isSeparated pr σ hσ
  have : Surjective σ := ⟨surjective_section_padicInt p X pr σ hσ⟩
  have : IsIso (pullback.snd σ a) := isIso_of_isClosedImmersion_of_surjective _
  have ha : a = (inv (pullback.snd σ a) ≫ pullback.fst σ a) ≫ σ := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  conv_rhs => rw [ha]
  rw [Category.assoc _ σ pr, hσ, Category.comp_id, ← ha]

/-- A smooth proper `ℤ_p`-model `𝒞` of the point `Spec ℚ_p` has exactly one `F`-point over
`𝔽_p` on its special fibre, for every field `F` over `𝔽_p`. -/
theorem natCard_hom_reduction_of_model_point (𝒞 : Over (Spec (.of ℤ_[p]))) [Smooth 𝒞.hom]
    [IsProper 𝒞.hom]
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])))).obj 𝒞 ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ_[p])))).obj
        (Over.mk (𝟙 (Spec (.of ℚ)))))
    (F : Type) [Field F] [Algebra (ZMod p) F] :
    Nat.card (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) F))) ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p))))).obj 𝒞) = 1 := by
  set fQ := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
  set gQ := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ_[p]))
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  have : Subsingleton (pullback (C := Scheme) 𝒞.hom fQ) :=
    (e.hom.left ≫ pullback.snd (𝟙 (Spec (.of ℚ))) gQ).homeomorph.injective.subsingleton
  let i : Spec (.of ℚ_[p]) ⟶ 𝒞.left :=
    pullback.lift gQ (𝟙 _) (by simp) ≫ e.inv.left ≫ pullback.fst 𝒞.hom fQ
  have hi : i ≫ 𝒞.hom = fQ := by
    have hw := Over.w e.inv
    dsimp at hw
    simp only [i, Category.assoc, pullback.condition, reassoc_of% hw]
    erw [pullback.lift_snd_assoc, Category.id_comp]
  obtain ⟨σ, hσ, -⟩ := exists_section_padicInt p 𝒞.left 𝒞.hom i hi
  rw [← Nat.card_congr ((Over.mapPullbackAdj _).homEquiv _ _)]
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun u v ↦ ?_⟩, ⟨Over.homMk (Over.hom _ ≫ σ) ?_⟩⟩
  · ext1
    rw [eq_comp_section_padicInt p 𝒞.left 𝒞.hom σ hσ F u.left,
      eq_comp_section_padicInt p 𝒞.left 𝒞.hom σ hσ F v.left, Over.w u, Over.w v]
  · simp [hσ]

end ReductionPoint

/-- The reduction of the point: the special fibre `reductionAt (Spec ℚ) p` of the chosen smooth
proper `ℤ_p`-model has exactly one `𝔽_{pⁿ}`-point for every `n ≥ 1`.
Catalogue: nt-def-good-reduction-bad-reduction. -/
theorem finiteFieldPointCount_reductionAt_point (p : ℕ) [Fact p.Prime]
    (h : HasGoodReductionAt (Over.mk (𝟙 (Spec (.of ℚ)))) p) (n : ℕ) :
    finiteFieldPointCount (reductionAt (Over.mk (𝟙 (Spec (.of ℚ)))) p h) (n + 1) = 1 := by
  obtain ⟨hsm, hpr, ⟨e⟩⟩ := h.choose_spec
  simp only [finiteFieldPointCount, Nat.add_one_ne_zero, ↓reduceDIte]
  exact natCard_hom_reduction_of_model_point p h.choose e _

/-- Degenerate witness: the affine line `𝔸¹_ℚ` with every numerator `1`. It is not a complete curve
and has no good prime, so the law `good` holds vacuously; this shows only that the fields are
jointly satisfiable.
Catalogue: nt-con-zeta-function-of-a-curve-over-a-number-field. -/
noncomputable def hasseWeilFactorsAffineLine :
    HasseWeilFactors (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))))) where
  numerator _ := 1
  coeff_zero _ := Polynomial.coeff_one_zero
  good p h := absurd h (@not_hasGoodReductionAt_affineLine p ⟨p.2⟩)

end AlgebraicGeometry

namespace WeierstrassCurve

section Conductor

variable {K : Type*} [Field K] [NumberField K] {W : WeierstrassCurve K}

/-- Characterisation: at places of residue characteristic `≠ 2, 3` the exponent is determined.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
theorem ConductorExponent.toFun_eq_of_tame (f f' : W.ConductorExponent)
    (v : HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (h3 : (3 : 𝓞 K) ∉ v.asIdeal) :
    f.toFun v = f'.toFun v := by
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (v.adicCompletionIntegers K) (W := W.minimalAt v) with h | h | h
  · rw [f.good v h, f'.good v h]
  · rw [f.multiplicative v h, f'.multiplicative v h]
  · rw [f.additive_tame v h h2 h3, f'.additive_tame v h h2 h3]

/-- Degenerate case: good reduction everywhere gives conductor `(1)`.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
theorem ConductorExponent.conductor_eq_one (f : W.ConductorExponent)
    (h : ∀ v, (W.minimalAt v).HasGoodReduction (v.adicCompletionIntegers K)) : f.conductor = 1 := by
  simp only [ConductorExponent.conductor, fun v ↦ f.good v (h v), pow_zero, finprod_one]

/-- Semistable case: multiplicative at `v₀` and good elsewhere gives conductor `𝔭_{v₀}`.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
theorem ConductorExponent.conductor_eq_of_multiplicative (f : W.ConductorExponent)
    (v₀ : HeightOneSpectrum (𝓞 K))
    (h₀ : (W.minimalAt v₀).HasMultiplicativeReduction (v₀.adicCompletionIntegers K))
    (h : ∀ v ≠ v₀, (W.minimalAt v).HasGoodReduction (v.adicCompletionIntegers K)) :
    f.conductor = v₀.asIdeal := by
  rw [ConductorExponent.conductor,
    finprod_eq_single _ v₀ fun v hv ↦ by rw [f.good v (h v hv), pow_zero],
    f.multiplicative v₀ h₀, pow_one]

end Conductor

section ConductorWitness

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- The exponents read off the reduction type of the minimal model at `v` (`0` good, `1`
multiplicative, `2` additive; the reduction types are exclusive and exhaustive). This is the
conductor exponent at every place except wild additive ones, where `2` is only the lower bound.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
noncomputable def ConductorExponent.ofReductionType (W : WeierstrassCurve K) :
    W.ConductorExponent where
  toFun v :=
    if (W.minimalAt v).HasGoodReduction (v.adicCompletionIntegers K) then 0
    else if (W.minimalAt v).HasMultiplicativeReduction (v.adicCompletionIntegers K) then 1 else 2
  good _ h := if_pos h
  multiplicative _ h := by rw [if_neg h.not_hasGoodReduction, if_pos h]
  additive _ h := by rw [if_neg h.not_hasGoodReduction, if_neg h.not_hasMultiplicativeReduction]
  additive_tame _ h _ _ := by
    rw [if_neg h.not_hasGoodReduction, if_neg h.not_hasMultiplicativeReduction]

end ConductorWitness

/-- The elliptic curve `y² + y = x³ - x` over `ℚ` (Cremona `37a1`: semistable, conductor
`37`).
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
def curve37a1 : WeierstrassCurve ℚ := ⟨0, 0, 1, -1, 0⟩

/-- `37a1` is non-singular, with discriminant `Δ = 37`.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
theorem curve37a1_Δ : curve37a1.Δ = 37 := by
  simp [curve37a1, Δ, b₂, b₄, b₆, b₈]; norm_num

/-- The conductor exponents of the elliptic curve `37a1 : y² + y = x³ - x` over `ℚ`.

The curve is semistable (it has no additive place), so the fields `good` and `multiplicative`
determine every `f_v`. This is its conductor-exponent family: `f_37 = 1` and all others are `0`.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
noncomputable def conductorExponent37a1 : curve37a1.ConductorExponent :=
  ConductorExponent.ofReductionType curve37a1

/-- The source's own example, Zagier §4.4 p. 44: the curve `Y² - Y = X³ - X²` over `ℚ`
("the simplest elliptic curve", of conductor `11`, in its minimal model; Cremona `11a3`).
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
def zagierCurve : WeierstrassCurve ℚ := ⟨0, -1, -1, 0, 0⟩

/-- Zagier's curve is non-singular, with discriminant `Δ = -11`.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
theorem zagierCurve_Δ : zagierCurve.Δ = -11 := by
  simp [zagierCurve, Δ, b₂, b₄, b₆, b₈]; norm_num

/-- Zagier's curve has `c₄ = 16`, a unit at `11`, so its reduction at `11` is
multiplicative.
Catalogue: nt-def-conductor-of-an-elliptic-curve. -/
theorem zagierCurve_c₄ : zagierCurve.c₄ = 16 := by
  simp [zagierCurve, c₄, b₂, b₄]; norm_num

/-- Agreement with the source's normalisation: `(2π)^s Λ(E, s) = Γ(s) L(E, s)`.
Catalogue: nt-con-completed-l-function-of-an-elliptic-curve. -/
theorem completedLSeries_normalisation (W : WeierstrassCurve ℚ) (s : ℂ) :
    (2 * (π : ℂ)) ^ s * W.completedLSeries s = Complex.Gamma s * W.LSeries s := by
  have h : (2 * (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  show (2 * (π : ℂ)) ^ s * ((2 * (π : ℂ)) ^ (-s) * Complex.Gamma s *
      LSeries (fun n ↦ (W.LFunction n : ℂ)) s) =
    Complex.Gamma s * LSeries (fun n ↦ (W.LFunction n : ℂ)) s
  rw [← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ h, add_neg_cancel, Complex.cpow_zero,
    one_mul]

/-- The value at `s = 1` (`Γ(1) = 1`): `Λ(E, 1) = L(E, 1)/(2π)`.
Catalogue: nt-con-completed-l-function-of-an-elliptic-curve. -/
theorem completedLSeries_one (W : WeierstrassCurve ℚ) :
    W.completedLSeries 1 = W.LSeries 1 / (2 * π) := by
  show (2 * (π : ℂ)) ^ (-1 : ℂ) * Complex.Gamma 1 * LSeries (fun n ↦ (W.LFunction n : ℂ)) 1 =
    LSeries (fun n ↦ (W.LFunction n : ℂ)) 1 / (2 * π)
  rw [Complex.cpow_neg_one, Complex.Gamma_one, mul_one, inv_mul_eq_div]

/-- Degenerate case: the twist by the trivial character mod `1` is `L(E, s)`.
Catalogue: nt-con-twisted-l-function-of-an-elliptic-curve. -/
theorem twistedLSeries_mod_one (W : WeierstrassCurve ℚ) (s : ℂ) :
    W.twistedLSeries (1 : DirichletCharacter ℂ 1) s = W.LSeries s := by
  show LSeries _ s = LSeries (fun n ↦ (W.LFunction n : ℂ)) s
  congr 1; funext n
  rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]

/-- The principal character mod `2` kills the even coefficients: `L_ψ = Σ_{n odd} cₙ n^{-s}`.
Catalogue: nt-con-twisted-l-function-of-an-elliptic-curve. -/
theorem twistedLSeries_mod_two (W : WeierstrassCurve ℚ) (s : ℂ) :
    W.twistedLSeries (1 : DirichletCharacter ℂ 2) s =
      LSeries (fun n ↦ if Even n then 0 else (W.LFunction n : ℂ)) s := by
  show LSeries _ s = _
  congr 1; funext n
  have hu : IsUnit (n : ZMod 2) ↔ Odd n := (ZMod.isUnit_iff_coprime n 2).trans Nat.coprime_two_right
  rcases Nat.even_or_odd n with h | h
  · rw [if_pos h, MulChar.map_nonunit _ (fun hn ↦ (Nat.not_odd_iff_even.mpr h) (hu.mp hn)),
      mul_zero]
  · rw [if_neg (Nat.not_even_iff_odd.mpr h), MulChar.one_apply (hu.mpr h), mul_one]

/-- The completed twist by the trivial character mod `1` is `Λ(E, s)`: `(1/2π)^s = (2π)^{-s}`.
Catalogue: nt-con-twisted-l-function-of-an-elliptic-curve. -/
theorem completedTwistedLSeries_mod_one (W : WeierstrassCurve ℚ) (s : ℂ) :
    W.completedTwistedLSeries (1 : DirichletCharacter ℂ 1) s = W.completedLSeries s := by
  have harg : (2 * (π : ℂ)).arg ≠ π := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  have hL : W.twistedLSeries 1 s = LSeries (fun n ↦ (W.LFunction n : ℂ)) s :=
    twistedLSeries_mod_one W s
  show ((1 : ℕ) / (2 * (π : ℂ))) ^ s * Complex.Gamma s * W.twistedLSeries 1 s =
    (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * LSeries (fun n ↦ (W.LFunction n : ℂ)) s
  rw [hL, Nat.cast_one, one_div, Complex.inv_cpow _ _ harg, Complex.cpow_neg]

end WeierstrassCurve
