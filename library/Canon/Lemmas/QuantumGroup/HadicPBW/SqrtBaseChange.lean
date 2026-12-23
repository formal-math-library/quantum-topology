/-
Extension of scalars of the h-adic quantized enveloping algebra along the substitution of the
square of the variable.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChange
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# `U_h(𝔤)` over `k⟦√h⟧`

Let `σ : k⟦X⟧ → k⟦X⟧` be the ring homomorphism that substitutes `X ^ 2` for `X`.  It carries
the parameter `q = e^{t₀ h}` of `U_h(𝔤)` to `e^{t h}` for `t = X σ(t₀)`.  Accordingly the member
`UhB k C (X * σ t₀)` of the family of `h`-adic quantum groups is the completed extension of
scalars of `UhB k C t₀` along `σ`: there is a `σ`-semilinear ring homomorphism `Θ` from the
second to the first that preserves the generators, and every `σ`-semilinear ring homomorphism
from `UhB k C t₀` to a complete `k⟦X⟧`-algebra factors uniquely through `Θ`.  For `t₀ = 1/2` this
is the algebra `U_√h` of Habiro and Lê, the variable `X` being `√h`.

## Main definitions

* `QuantumGroup.UhB.sqrtHom k`: the homomorphism `σ`.

## Main statements

* `Hadic.isAdicComplete_compHom_sq`: a complete algebra stays complete when the scalars act
  through a homomorphism that carries the generator of the ideal to the square of the
  generator.
* `QuantumGroup.UhB.sqrtHom_q`, `QuantumGroup.UhB.sqrtHom_cartanSeries`: the behaviour of `q` and
  of the series of the relations under `σ`.
* `QuantumGroup.UhB.coeff_two_exp_subst`: the quadratic coefficient of `e^a` for a series `a`
  divisible by `X ^ 2`, which gives that of the generators `K_i` over `k⟦√h⟧`.
* `QuantumGroup.UhB.exists_algHom_of_sqrtSemilinear`,
  `QuantumGroup.UhB.exists_ringHom_sqrtSemilinear`,
  `QuantumGroup.UhB.ringHom_ext_of_sqrtSemilinear`: base change of representations along `σ`, the
  semilinear lift, and its uniqueness.
* `QuantumGroup.UhB.exists_ringHom_sqrtSemilinear_universal`: the universal property.
-/

open PowerSeries

namespace Hadic

section CompHom

variable {R₀ R : Type*} [CommRing R₀] [CommRing R] (σ : R₀ →+* R) (h₀ : R₀) (h : R)
  {B : Type*} [Ring B] [Algebra R B]

/-- If `σ` carries `h₀` to the square of `h`, an `R`-algebra that is complete for the ideal
`(h)` is complete for the ideal `(h₀)` when `R₀` acts on it through `σ`. -/
theorem isAdicComplete_compHom_sq (hσ : σ h₀ = h ^ 2) [IsAdicComplete (Ideal.span {h}) B] :
    @IsAdicComplete R₀ _ (Ideal.span {h₀}) B _ (Algebra.compHom B σ).toModule := by
  let : Algebra R₀ B := Algebra.compHom B σ
  have hpow : ∀ (n : ℕ) (y : B), h₀ ^ n • y = h ^ (2 * n) • y := by
    intro n y
    change σ (h₀ ^ n) • y = _
    rw [map_pow, hσ, ← pow_mul]
  have h1 : IsHausdorff (Ideal.span {h₀}) B :=
    (isHausdorff_span_iff h₀).2 fun x hx =>
      (isHausdorff_span_iff h).1 inferInstance x fun n => by
        obtain ⟨y, hy⟩ := hx n
        refine ⟨h ^ n • y, ?_⟩
        rw [hy, hpow, smul_smul, ← pow_add, two_mul]
  have h2 : IsPrecomplete (Ideal.span {h₀}) B :=
    (isPrecomplete_span_iff h₀).2 fun b => by
      obtain ⟨L, hL⟩ := (isPrecomplete_span_iff h).1 inferInstance
        fun j => if Even j then b (j / 2) else 0
      refine ⟨L, fun n => ?_⟩
      obtain ⟨y, hy⟩ := hL (2 * n)
      refine ⟨y, ?_⟩
      have e : ∀ m : ℕ, ∑ j ∈ Finset.range (2 * m),
          h ^ j • (if Even j then b (j / 2) else 0) = ∑ i ∈ Finset.range m, h₀ ^ i • b i := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have e1 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
          have e2 : ¬ Even (2 * m + 1) := by
            rw [Nat.not_even_iff_odd]
            exact odd_two_mul_add_one m
          have e3 : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by norm_num)
          rw [e1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
            if_pos (even_two_mul m), if_neg e2, smul_zero, add_zero, e3, hpow]
      rw [hpow, ← e n]
      exact hy
  exact { h1, h2 with }

end CompHom

end Hadic

namespace QuantumGroup

namespace UhB

/-! ### The homomorphism of scalars -/

section Series

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (f : k₀ →+* k)

/-- The ring homomorphism `k₀⟦X⟧ → k⟦X⟧` that applies `f` to the coefficients and substitutes
`X ^ 2` for `X`. -/
noncomputable def sqrtHom : k₀⟦X⟧ →+* k⟦X⟧ :=
  (expand 2 two_ne_zero : k⟦X⟧ →ₐ[k] k⟦X⟧).toRingHom.comp (PowerSeries.map f)

theorem sqrtHom_apply (p : k₀⟦X⟧) :
    sqrtHom f p = (PowerSeries.map f p).subst (X ^ 2 : k⟦X⟧) := by
  rw [sqrtHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_apply]

theorem coeff_sqrtHom (n : ℕ) (p : k₀⟦X⟧) :
    coeff n (sqrtHom f p) = if 2 ∣ n then f (coeff (n / 2) p) else 0 := by
  rw [sqrtHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_expand,
    coeff_map]

@[simp]
theorem sqrtHom_X : sqrtHom f (X : k₀⟦X⟧) = X ^ 2 := by
  rw [sqrtHom, RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_X]

@[simp]
theorem sqrtHom_C (c : k₀) : sqrtHom f (C c) = C (f c) := by
  rw [sqrtHom, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C]

theorem constantCoeff_sqrtHom (p : k₀⟦X⟧) :
    constantCoeff (sqrtHom f p) = f (constantCoeff p) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sqrtHom, if_pos (dvd_zero 2), Nat.zero_div,
    coeff_zero_eq_constantCoeff_apply]

/-- The homomorphism of scalars commutes with the inclusion of the scalar series in the series
over the polynomial ring. -/
theorem sqrtHom_map_C (p : k₀⟦X⟧) :
    sqrtHom (Polynomial.mapRingHom f) (PowerSeries.map Polynomial.C p) =
      PowerSeries.map Polynomial.C (sqrtHom f p) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_sqrtHom, coeff_map, coeff_map, coeff_sqrtHom]
  split_ifs
  · rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
  · rw [map_zero]

/-- The homomorphism of scalars commutes with substitution: the outer series has `f` applied to
its coefficients. -/
theorem sqrtHom_subst (P : k₀⟦X⟧) {p : k₀⟦X⟧} (hp : constantCoeff p = 0) :
    sqrtHom f (P.subst p) = (PowerSeries.map f P).subst (sqrtHom f p) := by
  have hs : HasSubst p := HasSubst.of_constantCoeff_zero' hp
  have hs' : HasSubst (PowerSeries.map f p) := HasSubst.of_constantCoeff_zero' (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hp,
      map_zero])
  have h1 : PowerSeries.map f (P.subst p) =
      (PowerSeries.map f P).subst (PowerSeries.map f p) := map_subst hs P
  rw [sqrtHom_apply, sqrtHom_apply, h1]
  exact subst_comp_subst_apply hs' (HasSubst.X_pow two_ne_zero) _

/-- The image of the inverse of a series with constant coefficient `1`. -/
theorem sqrtHom_invOfUnit {u : k₀⟦X⟧} (hu : constantCoeff u = 1) :
    sqrtHom f (invOfUnit u 1) = invOfUnit (sqrtHom f u) 1 := by
  have hu' : constantCoeff (sqrtHom f u) = 1 := by rw [constantCoeff_sqrtHom, hu, map_one]
  have h1 : u * invOfUnit u 1 = 1 := mul_invOfUnit u 1 (by rw [hu, Units.val_one])
  have h2 : sqrtHom f u * sqrtHom f (invOfUnit u 1) = 1 := by
    rw [← map_mul, h1, map_one]
  have h3 : sqrtHom f u * invOfUnit (sqrtHom f u) 1 = 1 :=
    mul_invOfUnit _ 1 (by rw [hu', Units.val_one])
  calc sqrtHom f (invOfUnit u 1)
      = sqrtHom f (invOfUnit u 1) * (sqrtHom f u * invOfUnit (sqrtHom f u) 1) := by
        rw [h3, mul_one]
    _ = sqrtHom f u * sqrtHom f (invOfUnit u 1) * invOfUnit (sqrtHom f u) 1 := by
        ring
    _ = invOfUnit (sqrtHom f u) 1 := by rw [h2, one_mul]

/-- The exponent `X · T · s₀` goes to the exponent `X · T · s` for `s = X σ(s₀)`. -/
theorem sqrtHom_cartanArg (s₀ : k₀⟦X⟧) :
    sqrtHom (Polynomial.mapRingHom f) (cartanArg k₀ s₀) = cartanArg k (X * sqrtHom f s₀) := by
  rw [cartanArg, cartanArg, map_mul, map_mul, sqrtHom_X, sqrtHom_C, sqrtHom_map_C,
    Polynomial.coe_mapRingHom, Polynomial.map_X, map_mul (PowerSeries.map Polynomial.C), map_X]
  ring

variable [Algebra ℚ k₀] [Algebra ℚ k]

/-- The homomorphism of scalars carries `q = e^{t₀ h}` to `e^{t h}` for `t = X σ(t₀)`. -/
theorem sqrtHom_q (t₀ : k₀⟦X⟧) :
    sqrtHom f (q k₀ t₀ : k₀⟦X⟧) = (q k (X * sqrtHom f t₀) : k⟦X⟧) := by
  rw [q_val, q_val, sqrtHom_subst f _ (by simp), map_exp, map_mul, sqrtHom_X]
  congr 1
  ring

/-- The homomorphism of scalars carries the unit `q = e^{t₀ h}` to the unit `e^{t h}` for
`t = X σ(t₀)`. -/
theorem units_map_sqrtHom_q (t₀ : k₀⟦X⟧) :
    Units.map (sqrtHom f : k₀⟦X⟧ →* k⟦X⟧) (q k₀ t₀) = q k (X * sqrtHom f t₀) :=
  Units.ext (sqrtHom_q f t₀)

/-- The series `sinh(X T s₀) / sinh(X s₀)` goes to `sinh(X T s) / sinh(X s)` for
`s = X σ(s₀)`. -/
theorem sqrtHom_cartanSeries (s₀ : k₀⟦X⟧) :
    sqrtHom (Polynomial.mapRingHom f) (cartanSeries k₀ s₀) =
      cartanSeries k (X * sqrtHom f s₀) := by
  have h1 : sqrtHom f ((sinhc k₀).subst (X * s₀)) =
      (sinhc k).subst (X * (X * sqrtHom f s₀)) := by
    rw [sqrtHom_subst f _ (by simp), map_sinhc, map_mul, sqrtHom_X]
    congr 1
    ring
  rw [cartanSeries, cartanSeries, map_mul, map_mul, sqrtHom_C, Polynomial.coe_mapRingHom,
    Polynomial.map_X, sqrtHom_subst _ _ (constantCoeff_cartanArg k₀ s₀), map_sinhc,
    sqrtHom_cartanArg, sqrtHom_map_C,
    sqrtHom_invOfUnit f (constantCoeff_sinhc_subst (by simp)), h1]

end Series

/-! ### Semilinear homomorphisms between complete algebras -/

section Evaluation

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (f : k₀ →+* k)
  {B₀ : Type*} [Ring B₀] [Algebra k₀⟦X⟧ B₀] [IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B₀]
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- A complete `k⟦X⟧`-algebra is separated for the ideal generated by `X ^ 2`. -/
theorem isHausdorff_span_X_sq : IsHausdorff (Ideal.span {(X ^ 2 : k⟦X⟧)}) B :=
  (Hadic.isHausdorff_span_iff (X ^ 2 : k⟦X⟧)).2 fun x hx =>
    (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance x fun n => by
      obtain ⟨y, hy⟩ := hx n
      refine ⟨(X : k⟦X⟧) ^ n • y, ?_⟩
      rw [hy, smul_smul, ← pow_mul, ← pow_add, two_mul]

/-- A ring homomorphism between complete algebras that is semilinear over the homomorphism of
scalars commutes with the evaluation of series with polynomial coefficients. -/
theorem map_cartanEval_of_sqrtSemilinear (Ψ : B₀ →+* B)
    (hΨ : ∀ (r : k₀⟦X⟧) (b : B₀), Ψ (r • b) = sqrtHom f r • Ψ b) (b : B₀)
    (P : (Polynomial k₀)⟦X⟧) :
    Ψ (cartanEval k₀ b P) = cartanEval k (Ψ b) (sqrtHom (Polynomial.mapRingHom f) P) := by
  have hHaus : IsHausdorff (Ideal.span {(X ^ 2 : k⟦X⟧)}) B := isHausdorff_span_X_sq
  have hpoly : Ψ.comp (polyHom k₀ b) = (polyHom k (Ψ b)).comp (Polynomial.mapRingHom f) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have h1 := hΨ (C c) 1
      rw [map_one, sqrtHom_C] at h1
      rw [RingHom.comp_apply, RingHom.comp_apply, polyHom_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C, polyHom_C, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      exact h1
    · rw [RingHom.comp_apply, RingHom.comp_apply, polyHom_X, Polynomial.coe_mapRingHom,
        Polynomial.map_X, polyHom_X]
  have key : Ψ.comp (cartanEval k₀ b) =
      (cartanEval k (Ψ b)).comp (sqrtHom (Polynomial.mapRingHom f)) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X ^ 2 : k⟦X⟧) _ _ ?_ ?_ fun p => ?_
    · have h1 := hΨ X 1
      rw [map_one, sqrtHom_X] at h1
      rw [RingHom.comp_apply, cartanEval, Hadic.seriesEval_X]
      exact h1
    · rw [RingHom.comp_apply, sqrtHom_X, map_pow, cartanEval, Hadic.seriesEval_X, smul_pow,
        one_pow]
    · rw [RingHom.comp_apply, RingHom.comp_apply, cartanEval, Hadic.seriesEval_C, sqrtHom_C,
        cartanEval, Hadic.seriesEval_C]
      exact DFunLike.congr_fun hpoly p
  exact DFunLike.congr_fun key P

end Evaluation

/-! ### Base change of representations and the semilinear homomorphism -/

section BaseChange

variable {I : Type*} {k₀ k : Type*} [CommRing k₀] [CommRing k] [Algebra ℚ k₀] [Algebra ℚ k]
  (f : k₀ →+* k) (C : CartanDatum I) (t₀ : k₀⟦X⟧)
  {B₀ : Type*} [Ring B₀] [Algebra k₀⟦X⟧ B₀] [IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B₀]
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

omit [Algebra ℚ k₀] [Algebra ℚ k] in
/-- The parameter `t = X σ(t₀)` is compatible with multiples. -/
theorem X_mul_sqrtHom_nsmul (d : ℕ) :
    (X : k⟦X⟧) * sqrtHom f (d • t₀) = d • ((X : k⟦X⟧) * sqrtHom f t₀) := by
  rw [map_nsmul, mul_smul_comm]

/-- **Base change of representations along `X ↦ X ^ 2`.**  A representation `φ₀` of `U_h(𝔤)`
over `k₀` at the parameter `t₀` in a complete algebra `B₀`, followed by a ring homomorphism
`Ψ : B₀ → B` to a complete `k⟦X⟧`-algebra that is semilinear over the homomorphism of scalars
`σ`, gives a representation of `U_h(𝔤)` over `k` at the parameter `X σ(t₀)` with the images of
the generators. -/
theorem exists_algHom_of_sqrtSemilinear (φ₀ : UhB k₀ C t₀ →ₐ[k₀⟦X⟧] B₀) (Ψ : B₀ →+* B)
    (hΨ : ∀ (r : k₀⟦X⟧) (b : B₀), Ψ (r • b) = sqrtHom f r • Ψ b) :
    ∃ φ : UhB k C (X * sqrtHom f t₀) →ₐ[k⟦X⟧] B,
      (∀ i, φ (E k C _ i) = Ψ (φ₀ (E k₀ C t₀ i))) ∧ (∀ i, φ (F k C _ i) = Ψ (φ₀ (F k₀ C t₀ i))) ∧
        ∀ i, φ (H k C _ i) = Ψ (φ₀ (H k₀ C t₀ i)) := by
  refine ⟨lift k C _ (fun i => Ψ (φ₀ (E k₀ C t₀ i))) (fun i => Ψ (φ₀ (F k₀ C t₀ i)))
    (fun i => Ψ (φ₀ (H k₀ C t₀ i))) (preEval_eq_zero_of_relations _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_),
    fun i => lift_E _ _ _ _ i, fun i => lift_F _ _ _ _ i, fun i => lift_H _ _ _ _ i⟩
  · intro i j
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, H_mul_H]
  · intro i j
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub, H_mul_E_sub,
      map_zsmul, map_zsmul]
  · intro i j
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub, H_mul_F_sub,
      map_neg, map_neg, map_zsmul, map_zsmul]
  · intro i
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub, E_mul_F_sub,
      map_cartan, map_cartanEval_of_sqrtSemilinear f Ψ hΨ, sqrtHom_cartanSeries,
      X_mul_sqrtHom_nsmul]
  · intro i j hij
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, E_mul_F_of_ne k₀ C t₀ hij]
  · intro i j hij
    have h := congrArg (fun x => Ψ (φ₀ x)) (qSerre_E k₀ C t₀ hij)
    simp only [map_zero] at h
    rw [map_qSerre φ₀, map_qSerre_of_semilinear (sqrtHom f) Ψ hΨ, map_pow,
      units_map_sqrtHom_q] at h
    exact h
  · intro i j hij
    have h := congrArg (fun x => Ψ (φ₀ x)) (qSerre_F k₀ C t₀ hij)
    simp only [map_zero] at h
    rw [map_qSerre φ₀, map_qSerre_of_semilinear (sqrtHom f) Ψ hΨ, map_pow,
      units_map_sqrtHom_q] at h
    exact h

/-- **The semilinear lift along `X ↦ X ^ 2`.**  Every representation `φ` of `U_h(𝔤)` over `k` at
the parameter `X σ(t₀)` in a complete algebra `B` gives a ring homomorphism from `U_h(𝔤)` over
`k₀` at the parameter `t₀` to `B` that is semilinear over the homomorphism of scalars `σ` and
has the same values on the generators. -/
theorem exists_ringHom_sqrtSemilinear (φ : UhB k C (X * sqrtHom f t₀) →ₐ[k⟦X⟧] B) :
    ∃ Ψ : UhB k₀ C t₀ →+* B, (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ (r • u) = sqrtHom f r • Ψ u) ∧
      (∀ i, Ψ (E k₀ C t₀ i) = φ (E k C _ i)) ∧ (∀ i, Ψ (F k₀ C t₀ i) = φ (F k C _ i)) ∧
        ∀ i, Ψ (H k₀ C t₀ i) = φ (H k C _ i) := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (sqrtHom f)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B :=
    Hadic.isAdicComplete_compHom_sq (sqrtHom f) X X (sqrtHom_X f)
  have hid : ∀ (r : k₀⟦X⟧) (b : B), (RingHom.id B) (r • b) = sqrtHom f r • (RingHom.id B) b :=
    fun _ _ => rfl
  have hrel : ∀ r ∈ relators k₀ t₀ C, preEval k₀ (fun i => φ (E k C _ i))
      (fun i => φ (F k C _ i)) (fun i => φ (H k C _ i)) r = 0 := by
    refine preEval_eq_zero_of_relations _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j
      rw [← map_mul, ← map_mul, H_mul_H]
    · intro i j
      rw [← map_mul, ← map_mul, ← map_sub, H_mul_E_sub, map_zsmul]
    · intro i j
      rw [← map_mul, ← map_mul, ← map_sub, H_mul_F_sub, map_neg, map_zsmul]
    · intro i
      have h1 := map_cartanEval_of_sqrtSemilinear f (RingHom.id B) hid (φ (H k C _ i))
        (cartanSeries k₀ (C.d i • t₀))
      rw [RingHom.id_apply, RingHom.id_apply] at h1
      rw [h1, sqrtHom_cartanSeries, X_mul_sqrtHom_nsmul, ← map_cartan, ← E_mul_F_sub,
        map_sub, map_mul, map_mul]
    · intro i j hij
      rw [← map_mul, ← map_mul, E_mul_F_of_ne k C _ hij]
    · intro i j hij
      have h2 := map_qSerre_of_semilinear (sqrtHom f) (RingHom.id B) hid
        (q k₀ t₀ ^ C.d i) (C.serreExp i j) (φ (E k C _ i)) (φ (E k C _ j))
      rw [RingHom.id_apply, RingHom.id_apply, RingHom.id_apply] at h2
      rw [h2, map_pow, units_map_sqrtHom_q, ← map_qSerre φ, qSerre_E k C _ hij, map_zero]
    · intro i j hij
      have h2 := map_qSerre_of_semilinear (sqrtHom f) (RingHom.id B) hid
        (q k₀ t₀ ^ C.d i) (C.serreExp i j) (φ (F k C _ i)) (φ (F k C _ j))
      rw [RingHom.id_apply, RingHom.id_apply, RingHom.id_apply] at h2
      rw [h2, map_pow, units_map_sqrtHom_q, ← map_qSerre φ, qSerre_F k C _ hij, map_zero]
  refine ⟨(lift k₀ C t₀ _ _ _ hrel : UhB k₀ C t₀ →ₐ[k₀⟦X⟧] B).toRingHom, fun r u => ?_,
    fun i => lift_E _ _ _ hrel i, fun i => lift_F _ _ _ hrel i, fun i => lift_H _ _ _ hrel i⟩
  exact map_smul (lift k₀ C t₀ _ _ _ hrel) r u

omit [Algebra ℚ k] in
/-- Two ring homomorphisms from `U_h(𝔤)` over `k₀` to a complete `k⟦X⟧`-algebra that are
semilinear over the homomorphism of scalars and agree on the generators are equal. -/
theorem ringHom_ext_of_sqrtSemilinear {Ψ₁ Ψ₂ : UhB k₀ C t₀ →+* B}
    (h₁ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ₁ (r • u) = sqrtHom f r • Ψ₁ u)
    (h₂ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ₂ (r • u) = sqrtHom f r • Ψ₂ u)
    (hE : ∀ i, Ψ₁ (E k₀ C t₀ i) = Ψ₂ (E k₀ C t₀ i))
    (hF : ∀ i, Ψ₁ (F k₀ C t₀ i) = Ψ₂ (F k₀ C t₀ i))
    (hH : ∀ i, Ψ₁ (H k₀ C t₀ i) = Ψ₂ (H k₀ C t₀ i)) : Ψ₁ = Ψ₂ := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (sqrtHom f)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B :=
    Hadic.isAdicComplete_compHom_sq (sqrtHom f) X X (sqrtHom_X f)
  have hcomm : ∀ (Ψ : UhB k₀ C t₀ →+* B),
      (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ (r • u) = sqrtHom f r • Ψ u) →
      ∀ r : k₀⟦X⟧, Ψ (algebraMap k₀⟦X⟧ (UhB k₀ C t₀) r) = algebraMap k₀⟦X⟧ B r := by
    intro Ψ hΨ r
    have h := hΨ r 1
    rw [map_one] at h
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact h
  let Ψ₁' : UhB k₀ C t₀ →ₐ[k₀⟦X⟧] B := { Ψ₁ with commutes' := hcomm Ψ₁ h₁ }
  let Ψ₂' : UhB k₀ C t₀ →ₐ[k₀⟦X⟧] B := { Ψ₂ with commutes' := hcomm Ψ₂ h₂ }
  have key : Ψ₁' = Ψ₂' := hom_ext hE hF hH
  exact RingHom.ext fun u => DFunLike.congr_fun key u

/-- **`U_h(𝔤)` at the parameter `X σ(t₀)` is the completed extension of scalars along `σ`.**
There is a ring homomorphism `Θ` from `U_h(𝔤)` over `k₀` at the parameter `t₀` to `U_h(𝔤)` over
`k` at the parameter `X σ(t₀)` that is semilinear over the homomorphism of scalars `σ` and
preserves the generators, and every ring homomorphism from `U_h(𝔤)` over `k₀` to a complete
`k⟦X⟧`-algebra that is semilinear over `σ` factors through `Θ` by exactly one homomorphism of
`k⟦X⟧`-algebras. -/
theorem exists_ringHom_sqrtSemilinear_universal :
    ∃ Θ : UhB k₀ C t₀ →+* UhB k C (X * sqrtHom f t₀),
      (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ (r • u) = sqrtHom f r • Θ u) ∧
      (∀ i, Θ (E k₀ C t₀ i) = E k C _ i) ∧ (∀ i, Θ (F k₀ C t₀ i) = F k C _ i) ∧
      (∀ i, Θ (H k₀ C t₀ i) = H k C _ i) ∧
      ∀ {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
        (Ψ : UhB k₀ C t₀ →+* B),
        (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ (r • u) = sqrtHom f r • Ψ u) →
        ∃! φ : UhB k C (X * sqrtHom f t₀) →ₐ[k⟦X⟧] B, ∀ u, φ (Θ u) = Ψ u := by
  obtain ⟨Θ, hΘ, hE, hF, hH⟩ := exists_ringHom_sqrtSemilinear f C t₀
    (AlgHom.id k⟦X⟧ (UhB k C (X * sqrtHom f t₀)))
  simp only [AlgHom.coe_id, id_eq] at hE hF hH
  refine ⟨Θ, hΘ, hE, hF, hH, ?_⟩
  intro B _ _ _ Ψ hΨ
  obtain ⟨φ, hφE, hφF, hφH⟩ := exists_algHom_of_sqrtSemilinear f C t₀
    (AlgHom.id k₀⟦X⟧ (UhB k₀ C t₀)) Ψ hΨ
  simp only [AlgHom.coe_id, id_eq] at hφE hφF hφH
  have hcomp : (φ : UhB k C (X * sqrtHom f t₀) →+* B).comp Θ = Ψ :=
    ringHom_ext_of_sqrtSemilinear f C t₀
      (fun r u => by rw [RingHom.comp_apply, hΘ, RingHom.coe_coe, map_smul]; rfl) hΨ
      (fun i => by rw [RingHom.comp_apply, hE, RingHom.coe_coe, hφE])
      (fun i => by rw [RingHom.comp_apply, hF, RingHom.coe_coe, hφF])
      (fun i => by rw [RingHom.comp_apply, hH, RingHom.coe_coe, hφH])
  refine ⟨φ, fun u => DFunLike.congr_fun hcomp u, fun φ' hφ' => ?_⟩
  refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [← hE, hφ', ← DFunLike.congr_fun hcomp]
    rfl
  · rw [← hF, hφ', ← DFunLike.congr_fun hcomp]
    rfl
  · rw [← hH, hφ', ← DFunLike.congr_fun hcomp]
    rfl

end BaseChange

/-! ### The expansion of power series -/

section Expand

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t₀ : k⟦X⟧)

omit [Algebra ℚ k] in
/-- Without a change of coefficients the homomorphism of scalars is the expansion
`p(X) ↦ p(X ^ 2)` of power series. -/
theorem sqrtHom_id :
    sqrtHom (RingHom.id k) = (expand 2 two_ne_zero : k⟦X⟧ →ₐ[k] k⟦X⟧).toRingHom :=
  RingHom.ext fun r => by
    rw [sqrtHom, RingHom.comp_apply, PowerSeries.map_id]
    rfl

/-- **`U_h(𝔤)` over `k⟦√h⟧`.**  Let `σ` be the expansion `p(X) ↦ p(X ^ 2)` of `k⟦X⟧` and
`t = X σ(t₀)`.  There is a ring homomorphism `Θ` from `U_h(𝔤)` at the parameter `t₀` to
`U_h(𝔤)` at the parameter `t` that is semilinear over `σ` and preserves the generators, and
every ring homomorphism from `U_h(𝔤)` at `t₀` to a complete `k⟦X⟧`-algebra that is semilinear
over `σ` factors through `Θ` by exactly one homomorphism of `k⟦X⟧`-algebras: the algebra at the
parameter `t` is the completed extension of scalars along `σ` of the algebra at `t₀`. -/
theorem exists_ringHom_expand_universal {t : k⟦X⟧} (ht : X * expand 2 two_ne_zero t₀ = t) :
    ∃ Θ : UhB k C t₀ →+* UhB k C t,
      (∀ (r : k⟦X⟧) (u : UhB k C t₀), Θ (r • u) = expand 2 two_ne_zero r • Θ u) ∧
      (∀ i, Θ (E k C t₀ i) = E k C t i) ∧ (∀ i, Θ (F k C t₀ i) = F k C t i) ∧
      (∀ i, Θ (H k C t₀ i) = H k C t i) ∧
      ∀ {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
        (Ψ : UhB k C t₀ →+* B),
        (∀ (r : k⟦X⟧) (u : UhB k C t₀), Ψ (r • u) = expand 2 two_ne_zero r • Ψ u) →
        ∃! φ : UhB k C t →ₐ[k⟦X⟧] B, ∀ u, φ (Θ u) = Ψ u := by
  subst ht
  have key := exists_ringHom_sqrtSemilinear_universal (RingHom.id k) C t₀
  rw [sqrtHom_id] at key
  exact key

end Expand

/-! ### The quadratic coefficient of an exponential -/

section Coeff

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The quadratic coefficient of `e^a` is the quadratic coefficient of `a`, for a power series
`a` divisible by `X ^ 2`. -/
theorem coeff_two_exp_subst {a : k⟦X⟧} (ha : (X : k⟦X⟧) ^ 2 ∣ a) :
    coeff 2 ((exp k).subst a) = coeff 2 a := by
  obtain ⟨b, hb⟩ := ha
  have h0 : constantCoeff a = 0 := by simp [hb]
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' h0
  obtain ⟨u, hu⟩ := exists_exp_eq_one_add_X_add k
  have h2 : a ^ 2 = X ^ 3 * (X * b ^ 2) := by
    rw [hb]
    ring
  have e2 : (exp k).subst a = 1 + a + X ^ 3 * (X * b ^ 2 * u.subst a) := by
    rw [hu, ← coe_substAlgHom hs, map_add, map_add, map_one, map_mul, map_pow, substAlgHom_X, h2]
    ring
  rw [e2, map_add, map_add, coeff_X_pow_mul', if_neg (by norm_num), add_zero, coeff_one,
    if_neg (by norm_num), zero_add]

end Coeff

end UhB

end QuantumGroup
