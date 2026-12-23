/-
Base change of the h-adic quantized enveloping algebra.
-/
import Canon.Lemmas.Hadic.Semilinear
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.QuantumGroup.UhLift

/-!
# Base change of `U_h(𝔤)`

Let `f : k₀ → k` be a homomorphism of commutative `ℚ`-algebras and `a` a unit of `k`.  The ring
homomorphism `σ : k₀⟦X⟧ → k⟦X⟧` that applies `f` to the coefficients and substitutes `a X` for
`X` carries the parameter `q = e^{t₀ h}` of `U_h(𝔤)` over `k₀` to the parameter `e^{t h}` over
`k`, for `t = a σ(t₀)`.  Accordingly there is a `σ`-semilinear ring homomorphism
`Θ : U_h(𝔤)_{k₀, t₀} → U_h(𝔤)_{k, t}` that preserves the generators, and every representation of
the first algebra in a complete algebra gives one of the second along a `σ`-semilinear map.

## Main definitions

* `QuantumGroup.UhB.scalarHom f a`: the homomorphism `σ`.

## Main statements

* `QuantumGroup.UhB.scalarHom_q`, `QuantumGroup.UhB.scalarHom_cartanSeries`: the behaviour of `q`
  and of the series of the relations under `σ`.
* `QuantumGroup.UhB.map_cartanEval_of_semilinear`, `QuantumGroup.map_pbwDividedE_of_semilinear`:
  semilinear ring homomorphisms commute with the evaluation of series and with the ordered
  monomials in the root vectors.
* `QuantumGroup.UhB.exists_ringHom_semilinear`, `QuantumGroup.UhB.exists_ringHom_semilinear_of_eq`:
  the homomorphism `Θ`.
* `QuantumGroup.UhB.map_K_of_semilinear`: it preserves the elements `K_i`.
* `QuantumGroup.UhB.exists_algHom_of_semilinear`: base change of representations.
-/

open PowerSeries

namespace QuantumGroup

/-! ### Semilinear ring homomorphisms and root vectors -/

section Semilinear

variable {I : Type*} [DecidableEq I] {R₀ R : Type*} [CommRing R₀] [CommRing R] (σ : R₀ →+* R)
  {B₀ B : Type*} [Ring B₀] [Algebra R₀ B₀] [Ring B] [Algebra R B]

omit [DecidableEq I] in
/-- A ring homomorphism that is semilinear over a homomorphism `σ` of the rings of scalars
carries quantum Serre elements to quantum Serre elements at the image of the parameter. -/
theorem map_qSerre_of_semilinear (Ψ : B₀ →+* B) (hΨ : ∀ (r : R₀) (b : B₀), Ψ (r • b) = σ r • Ψ b)
    (v : R₀ˣ) (n : ℕ) (x y : B₀) :
    Ψ (qSerre R₀ v n x y) = qSerre R (Units.map (σ : R₀ →* R) v) n (Ψ x) (Ψ y) := by
  unfold qSerre
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hΨ, map_mul, map_pow, map_neg, map_one, map_qBinomial, map_mul, map_mul, map_pow, map_pow]

/-- A ring homomorphism that is semilinear over a homomorphism `σ` of the rings of scalars
carries the root vectors `E_γ` of four families to those of their images, at the image of the
parameter; the quantum factorials are assumed to be units. -/
theorem map_rootVectorE_of_semilinear (Ψ : B₀ →+* B)
    (hΨ : ∀ (r : R₀) (b : B₀), Ψ (r • b) = σ r • Ψ b) (v : R₀ˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (e f g ginv : I → B₀)
    (w : List I) (r : Fin w.length) :
    Ψ (rootVectorE v C e f g ginv w r) =
      rootVectorE (Units.map (σ : R₀ →* R) v) C (fun i => Ψ (e i)) (fun i => Ψ (f i))
        (fun i => Ψ (g i)) (fun i => Ψ (ginv i)) w r := by
  let : Algebra R₀ R := σ.toAlgebra
  let : Algebra R₀ B := Algebra.compHom B σ
  have : IsScalarTower R₀ R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Ψ' : B₀ →ₐ[R₀] B :=
    { Ψ with
      commutes' := fun r => by
        have h := hΨ r 1
        rw [map_one] at h
        change Ψ (algebraMap R₀ B₀ r) = algebraMap R₀ B r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact h }
  have h1 := map_rootVectorE Ψ' v C e f g ginv w r
  have h2 := rootVectorE_baseChange (k := R₀) (k' := R) v C hv (fun i => Ψ (e i))
    (fun i => Ψ (f i)) (fun i => Ψ (g i)) (fun i => Ψ (ginv i)) w r
  exact h1.trans h2.symm

/-- A ring homomorphism that is semilinear over a homomorphism `σ` of the rings of scalars
carries the root vectors `F_γ` of four families to those of their images, at the image of the
parameter; the quantum factorials are assumed to be units. -/
theorem map_rootVectorF_of_semilinear (Ψ : B₀ →+* B)
    (hΨ : ∀ (r : R₀) (b : B₀), Ψ (r • b) = σ r • Ψ b) (v : R₀ˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (e f g ginv : I → B₀)
    (w : List I) (r : Fin w.length) :
    Ψ (rootVectorF v C e f g ginv w r) =
      rootVectorF (Units.map (σ : R₀ →* R) v) C (fun i => Ψ (e i)) (fun i => Ψ (f i))
        (fun i => Ψ (g i)) (fun i => Ψ (ginv i)) w r := by
  let : Algebra R₀ R := σ.toAlgebra
  let : Algebra R₀ B := Algebra.compHom B σ
  have : IsScalarTower R₀ R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Ψ' : B₀ →ₐ[R₀] B :=
    { Ψ with
      commutes' := fun r => by
        have h := hΨ r 1
        rw [map_one] at h
        change Ψ (algebraMap R₀ B₀ r) = algebraMap R₀ B r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact h }
  have h1 := map_rootVectorF Ψ' v C e f g ginv w r
  have h2 := rootVectorF_baseChange (k := R₀) (k' := R) v C hv (fun i => Ψ (e i))
    (fun i => Ψ (f i)) (fun i => Ψ (g i)) (fun i => Ψ (ginv i)) w r
  exact h1.trans h2.symm

/-- A ring homomorphism that is semilinear over a homomorphism `σ` of the rings of scalars
carries the ordered monomials in the divided powers of the root vectors `E_γ` to those of the
images of the four families, at the image of the parameter; the quantum factorials are assumed
to be units. -/
theorem map_pbwDividedE_of_semilinear (Ψ : B₀ →+* B)
    (hΨ : ∀ (r : R₀) (b : B₀), Ψ (r • b) = σ r • Ψ b) (v : R₀ˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (e f g ginv : I → B₀)
    (w : List I) (n : Fin w.length → ℕ) :
    Ψ (pbwDividedE v C e f g ginv w n) =
      pbwDividedE (Units.map (σ : R₀ →* R) v) C (fun i => Ψ (e i)) (fun i => Ψ (f i))
        (fun i => Ψ (g i)) (fun i => Ψ (ginv i)) w n := by
  let : Algebra R₀ R := σ.toAlgebra
  let : Algebra R₀ B := Algebra.compHom B σ
  have : IsScalarTower R₀ R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Ψ' : B₀ →ₐ[R₀] B :=
    { Ψ with
      commutes' := fun r => by
        have h := hΨ r 1
        rw [map_one] at h
        change Ψ (algebraMap R₀ B₀ r) = algebraMap R₀ B r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact h }
  have h1 := map_pbwDividedE Ψ' v C e f g ginv w n
  have h2 := pbwDividedE_baseChange (k := R₀) (k' := R) v C hv (fun i => Ψ (e i))
    (fun i => Ψ (f i)) (fun i => Ψ (g i)) (fun i => Ψ (ginv i)) w n
  exact h1.trans h2.symm

/-- A ring homomorphism that is semilinear over a homomorphism `σ` of the rings of scalars
carries the ordered monomials in the divided powers of the root vectors `F_γ` to those of the
images of the four families, at the image of the parameter; the quantum factorials are assumed
to be units. -/
theorem map_pbwDividedF_of_semilinear (Ψ : B₀ →+* B)
    (hΨ : ∀ (r : R₀) (b : B₀), Ψ (r • b) = σ r • Ψ b) (v : R₀ˣ) (C : CartanDatum I)
    (hv : ∀ (i : I) (n : ℕ), IsUnit (qFactorial (v ^ C.d i) n)) (e f g ginv : I → B₀)
    (w : List I) (n : Fin w.length → ℕ) :
    Ψ (pbwDividedF v C e f g ginv w n) =
      pbwDividedF (Units.map (σ : R₀ →* R) v) C (fun i => Ψ (e i)) (fun i => Ψ (f i))
        (fun i => Ψ (g i)) (fun i => Ψ (ginv i)) w n := by
  let : Algebra R₀ R := σ.toAlgebra
  let : Algebra R₀ B := Algebra.compHom B σ
  have : IsScalarTower R₀ R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Ψ' : B₀ →ₐ[R₀] B :=
    { Ψ with
      commutes' := fun r => by
        have h := hΨ r 1
        rw [map_one] at h
        change Ψ (algebraMap R₀ B₀ r) = algebraMap R₀ B r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact h }
  have h1 := map_pbwDividedF Ψ' v C e f g ginv w n
  have h2 := pbwDividedF_baseChange (k := R₀) (k' := R) v C hv (fun i => Ψ (e i))
    (fun i => Ψ (f i)) (fun i => Ψ (g i)) (fun i => Ψ (ginv i)) w n
  exact h1.trans h2.symm

end Semilinear

namespace UhB

/-! ### The homomorphism of scalars -/

section Series

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (f : k₀ →+* k) (a : k)

/-- The ring homomorphism `k₀⟦X⟧ → k⟦X⟧` that applies `f` to the coefficients and substitutes
`a X` for `X`. -/
noncomputable def scalarHom : k₀⟦X⟧ →+* k⟦X⟧ :=
  (rescale a).comp (PowerSeries.map f)

theorem coeff_scalarHom (n : ℕ) (p : k₀⟦X⟧) :
    coeff n (scalarHom f a p) = a ^ n * f (coeff n p) := by
  rw [scalarHom, RingHom.comp_apply, coeff_rescale, coeff_map]

@[simp]
theorem scalarHom_X : scalarHom f a (X : k₀⟦X⟧) = C a * X := by
  rw [scalarHom, RingHom.comp_apply, map_X, rescale_X]

@[simp]
theorem scalarHom_C (c : k₀) : scalarHom f a (C c) = C (f c) := by
  ext n
  rw [coeff_scalarHom, coeff_C, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [map_zero, mul_zero]

/-- The homomorphism of scalars commutes with the inclusion of the scalar series in the series
over the polynomial ring. -/
theorem scalarHom_map_C (p : k₀⟦X⟧) :
    scalarHom (Polynomial.mapRingHom f) (Polynomial.C a) (PowerSeries.map Polynomial.C p) =
      PowerSeries.map Polynomial.C (scalarHom f a p) := by
  ext n
  rw [coeff_scalarHom, coeff_map, coeff_map, coeff_scalarHom, Polynomial.coe_mapRingHom,
    Polynomial.map_C, ← Polynomial.C_pow, ← Polynomial.C_mul]

/-- The homomorphism of scalars commutes with substitution: the outer series has `f` applied to
its coefficients. -/
theorem scalarHom_subst (P : k₀⟦X⟧) {p : k₀⟦X⟧} (hp : constantCoeff p = 0) :
    scalarHom f a (P.subst p) = (PowerSeries.map f P).subst (scalarHom f a p) := by
  have hs : HasSubst p := HasSubst.of_constantCoeff_zero' hp
  have hs' : HasSubst (PowerSeries.map f p) := HasSubst.of_constantCoeff_zero' (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hp,
      map_zero])
  have h1 : PowerSeries.map f (P.subst p) =
      (PowerSeries.map f P).subst (PowerSeries.map f p) := map_subst hs P
  rw [scalarHom, RingHom.comp_apply, RingHom.comp_apply, h1, rescale_eq_subst, rescale_eq_subst]
  exact subst_comp_subst_apply hs' (HasSubst.smul_X' a) _

/-- The image of the inverse of a series with constant coefficient `1`. -/
theorem scalarHom_invOfUnit {u : k₀⟦X⟧} (hu : constantCoeff u = 1) :
    scalarHom f a (invOfUnit u 1) = invOfUnit (scalarHom f a u) 1 := by
  have hu' : constantCoeff (scalarHom f a u) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_scalarHom, coeff_zero_eq_constantCoeff_apply,
      hu, map_one, pow_zero, one_mul]
  have h1 : u * invOfUnit u 1 = 1 := mul_invOfUnit u 1 (by rw [hu, Units.val_one])
  have h2 : scalarHom f a u * scalarHom f a (invOfUnit u 1) = 1 := by
    rw [← map_mul, h1, map_one]
  have h3 : scalarHom f a u * invOfUnit (scalarHom f a u) 1 = 1 :=
    mul_invOfUnit _ 1 (by rw [hu', Units.val_one])
  calc scalarHom f a (invOfUnit u 1)
      = scalarHom f a (invOfUnit u 1) * (scalarHom f a u * invOfUnit (scalarHom f a u) 1) := by
        rw [h3, mul_one]
    _ = scalarHom f a u * scalarHom f a (invOfUnit u 1) * invOfUnit (scalarHom f a u) 1 := by
        ring
    _ = invOfUnit (scalarHom f a u) 1 := by rw [h2, one_mul]

/-- The exponent `X · T · s₀` goes to the exponent `X · T · s` for `s = a σ(s₀)`. -/
theorem scalarHom_cartanArg (s₀ : k₀⟦X⟧) :
    scalarHom (Polynomial.mapRingHom f) (Polynomial.C a) (cartanArg k₀ s₀) =
      cartanArg k (C a * scalarHom f a s₀) := by
  rw [cartanArg, cartanArg, map_mul, map_mul, scalarHom_X, scalarHom_C, scalarHom_map_C,
    Polynomial.coe_mapRingHom, Polynomial.map_X, map_mul (PowerSeries.map Polynomial.C),
    PowerSeries.map_C]
  ring

variable [Algebra ℚ k₀] [Algebra ℚ k]

/-- The homomorphism of scalars carries `q = e^{t₀ h}` to `e^{t h}` for `t = a σ(t₀)`. -/
theorem scalarHom_q (t₀ : k₀⟦X⟧) :
    scalarHom f a (q k₀ t₀ : k₀⟦X⟧) = (q k (C a * scalarHom f a t₀) : k⟦X⟧) := by
  rw [q_val, q_val, scalarHom_subst f a _ (by simp), map_exp, map_mul, scalarHom_X]
  congr 1
  ring

/-- The homomorphism of scalars carries the unit `q = e^{t₀ h}` to the unit `e^{t h}` for
`t = a σ(t₀)`. -/
theorem units_map_scalarHom_q (t₀ : k₀⟦X⟧) :
    Units.map (scalarHom f a : k₀⟦X⟧ →* k⟦X⟧) (q k₀ t₀) = q k (C a * scalarHom f a t₀) :=
  Units.ext (scalarHom_q f a t₀)

/-- The series `e^{X T s₀}` goes to `e^{X T s}` for `s = a σ(s₀)`. -/
theorem scalarHom_exp_subst_cartanArg (s₀ : k₀⟦X⟧) :
    scalarHom (Polynomial.mapRingHom f) (Polynomial.C a)
        ((exp (Polynomial k₀)).subst (cartanArg k₀ s₀)) =
      (exp (Polynomial k)).subst (cartanArg k (C a * scalarHom f a s₀)) := by
  rw [scalarHom_subst _ _ _ (constantCoeff_cartanArg k₀ s₀), map_exp, scalarHom_cartanArg]

/-- The series `e^{-X T s₀}` goes to `e^{-X T s}` for `s = a σ(s₀)`. -/
theorem scalarHom_exp_subst_neg_cartanArg (s₀ : k₀⟦X⟧) :
    scalarHom (Polynomial.mapRingHom f) (Polynomial.C a)
        ((exp (Polynomial k₀)).subst (-cartanArg k₀ s₀)) =
      (exp (Polynomial k)).subst (-cartanArg k (C a * scalarHom f a s₀)) := by
  rw [scalarHom_subst _ _ _ (by rw [map_neg, constantCoeff_cartanArg, neg_zero]), map_exp,
    map_neg, scalarHom_cartanArg]

/-- The series `sinh(X T s₀) / sinh(X s₀)` goes to `sinh(X T s) / sinh(X s)` for
`s = a σ(s₀)`. -/
theorem scalarHom_cartanSeries (s₀ : k₀⟦X⟧) :
    scalarHom (Polynomial.mapRingHom f) (Polynomial.C a) (cartanSeries k₀ s₀) =
      cartanSeries k (C a * scalarHom f a s₀) := by
  have h1 : scalarHom f a ((sinhc k₀).subst (X * s₀)) =
      (sinhc k).subst (X * (C a * scalarHom f a s₀)) := by
    rw [scalarHom_subst f a _ (by simp), map_sinhc, map_mul, scalarHom_X]
    congr 1
    ring
  rw [cartanSeries, cartanSeries, map_mul, map_mul, scalarHom_C, Polynomial.coe_mapRingHom,
    Polynomial.map_X, scalarHom_subst _ _ _ (constantCoeff_cartanArg k₀ s₀), map_sinhc,
    scalarHom_cartanArg, scalarHom_map_C,
    scalarHom_invOfUnit f a (constantCoeff_sinhc_subst (by simp)), h1]

end Series

/-! ### Semilinear homomorphisms between complete algebras -/

section Evaluation

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (f : k₀ →+* k) {a : k} (ha : IsUnit a)
  {B₀ : Type*} [Ring B₀] [Algebra k₀⟦X⟧ B₀] [IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B₀]
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

include ha in
/-- A complete `k⟦X⟧`-algebra is separated for the ideal generated by a unit multiple of `X`. -/
theorem isHausdorff_span_C_mul_X : IsHausdorff (Ideal.span {(C a * X : k⟦X⟧)}) B := by
  have h : Ideal.span {(C a * X : k⟦X⟧)} = Ideal.span {(X : k⟦X⟧)} :=
    Ideal.span_singleton_mul_left_unit (ha.map C) X
  rw [h]
  infer_instance

include ha in
/-- A ring homomorphism between complete algebras that is semilinear over the homomorphism of
scalars commutes with the evaluation of series with polynomial coefficients. -/
theorem map_cartanEval_of_semilinear (Ψ : B₀ →+* B)
    (hΨ : ∀ (r : k₀⟦X⟧) (b : B₀), Ψ (r • b) = scalarHom f a r • Ψ b) (b : B₀)
    (P : (Polynomial k₀)⟦X⟧) :
    Ψ (cartanEval k₀ b P) =
      cartanEval k (Ψ b) (scalarHom (Polynomial.mapRingHom f) (Polynomial.C a) P) := by
  have hHaus : IsHausdorff (Ideal.span {(C a * X : k⟦X⟧)}) B := isHausdorff_span_C_mul_X ha
  have hpoly : Ψ.comp (polyHom k₀ b) = (polyHom k (Ψ b)).comp (Polynomial.mapRingHom f) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have h1 := hΨ (C c) 1
      rw [map_one, scalarHom_C] at h1
      rw [RingHom.comp_apply, RingHom.comp_apply, polyHom_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C, polyHom_C, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      exact h1
    · rw [RingHom.comp_apply, RingHom.comp_apply, polyHom_X, Polynomial.coe_mapRingHom,
        Polynomial.map_X, polyHom_X]
  have key : Ψ.comp (cartanEval k₀ b) =
      (cartanEval k (Ψ b)).comp (scalarHom (Polynomial.mapRingHom f) (Polynomial.C a)) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (C a * X : k⟦X⟧) _ _ ?_ ?_ fun p => ?_
    · have h1 := hΨ X 1
      rw [map_one, scalarHom_X] at h1
      rw [RingHom.comp_apply, cartanEval, Hadic.seriesEval_X]
      exact h1
    · rw [RingHom.comp_apply, scalarHom_X, map_mul, cartanEval, Hadic.seriesEval_C,
        Hadic.seriesEval_X, polyHom_C, ← Algebra.smul_def, smul_smul]
    · rw [RingHom.comp_apply, RingHom.comp_apply, cartanEval, Hadic.seriesEval_C, scalarHom_C,
        cartanEval, Hadic.seriesEval_C]
      exact DFunLike.congr_fun hpoly p
  exact DFunLike.congr_fun key P

end Evaluation

/-! ### Base change of representations and the semilinear homomorphism -/

section BaseChange

variable {I : Type*} {k₀ k : Type*} [CommRing k₀] [CommRing k] [Algebra ℚ k₀] [Algebra ℚ k]
  (f : k₀ →+* k) {a : k} (ha : IsUnit a) (C : CartanDatum I) (t₀ : k₀⟦X⟧)
  {B₀ : Type*} [Ring B₀] [Algebra k₀⟦X⟧ B₀] [IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B₀]
  {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

omit [Algebra ℚ k₀] [Algebra ℚ k] in
/-- The parameter `t = a σ(t₀)` is compatible with multiples. -/
theorem C_mul_scalarHom_nsmul (d : ℕ) :
    PowerSeries.C a * scalarHom f a (d • t₀) = d • (PowerSeries.C a * scalarHom f a t₀) := by
  rw [map_nsmul, mul_smul_comm]

include ha in
/-- **Base change of representations.**  A representation `φ₀` of `U_h(𝔤)` over `k₀` at the
parameter `t₀` in a complete algebra `B₀`, followed by a ring homomorphism `Ψ : B₀ → B` to a
complete `k⟦X⟧`-algebra that is semilinear over the homomorphism of scalars `σ`, gives a
representation of `U_h(𝔤)` over `k` at the parameter `a σ(t₀)` with the images of the
generators. -/
theorem exists_algHom_of_semilinear (φ₀ : UhB k₀ C t₀ →ₐ[k₀⟦X⟧] B₀) (Ψ : B₀ →+* B)
    (hΨ : ∀ (r : k₀⟦X⟧) (b : B₀), Ψ (r • b) = scalarHom f a r • Ψ b) :
    ∃ φ : UhB k C (PowerSeries.C a * scalarHom f a t₀) →ₐ[k⟦X⟧] B,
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
      map_cartan, map_cartanEval_of_semilinear f ha Ψ hΨ, scalarHom_cartanSeries,
      C_mul_scalarHom_nsmul]
  · intro i j hij
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, E_mul_F_of_ne k₀ C t₀ hij]
  · intro i j hij
    have h := congrArg (fun x => Ψ (φ₀ x)) (qSerre_E k₀ C t₀ hij)
    simp only [map_zero] at h
    rw [map_qSerre φ₀, map_qSerre_of_semilinear (scalarHom f a) Ψ hΨ, map_pow,
      units_map_scalarHom_q] at h
    exact h
  · intro i j hij
    have h := congrArg (fun x => Ψ (φ₀ x)) (qSerre_F k₀ C t₀ hij)
    simp only [map_zero] at h
    rw [map_qSerre φ₀, map_qSerre_of_semilinear (scalarHom f a) Ψ hΨ, map_pow,
      units_map_scalarHom_q] at h
    exact h

include ha in
/-- **The semilinear lift.**  Every representation `φ` of `U_h(𝔤)` over `k` at the parameter
`a σ(t₀)` in a complete algebra `B` gives a ring homomorphism from `U_h(𝔤)` over `k₀` at the
parameter `t₀` to `B` that is semilinear over the homomorphism of scalars `σ` and has the same
values on the generators. -/
theorem exists_ringHom_semilinear
    (φ : UhB k C (PowerSeries.C a * scalarHom f a t₀) →ₐ[k⟦X⟧] B) :
    ∃ Ψ : UhB k₀ C t₀ →+* B, (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ (r • u) = scalarHom f a r • Ψ u) ∧
      (∀ i, Ψ (E k₀ C t₀ i) = φ (E k C _ i)) ∧ (∀ i, Ψ (F k₀ C t₀ i) = φ (F k C _ i)) ∧
        ∀ i, Ψ (H k₀ C t₀ i) = φ (H k C _ i) := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B :=
    Hadic.isAdicComplete_compHom (scalarHom f a) X X (ha.map PowerSeries.C).unit (scalarHom_X f a)
  have hid : ∀ (r : k₀⟦X⟧) (b : B), (RingHom.id B) (r • b) = scalarHom f a r • (RingHom.id B) b :=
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
      have h1 := map_cartanEval_of_semilinear f ha (RingHom.id B) hid (φ (H k C _ i))
        (cartanSeries k₀ (C.d i • t₀))
      rw [RingHom.id_apply, RingHom.id_apply] at h1
      rw [h1, scalarHom_cartanSeries, C_mul_scalarHom_nsmul, ← map_cartan, ← E_mul_F_sub,
        map_sub, map_mul, map_mul]
    · intro i j hij
      rw [← map_mul, ← map_mul, E_mul_F_of_ne k C _ hij]
    · intro i j hij
      have h2 := map_qSerre_of_semilinear (scalarHom f a) (RingHom.id B) hid
        (q k₀ t₀ ^ C.d i) (C.serreExp i j) (φ (E k C _ i)) (φ (E k C _ j))
      rw [RingHom.id_apply, RingHom.id_apply, RingHom.id_apply] at h2
      rw [h2, map_pow, units_map_scalarHom_q, ← map_qSerre φ, qSerre_E k C _ hij, map_zero]
    · intro i j hij
      have h2 := map_qSerre_of_semilinear (scalarHom f a) (RingHom.id B) hid
        (q k₀ t₀ ^ C.d i) (C.serreExp i j) (φ (F k C _ i)) (φ (F k C _ j))
      rw [RingHom.id_apply, RingHom.id_apply, RingHom.id_apply] at h2
      rw [h2, map_pow, units_map_scalarHom_q, ← map_qSerre φ, qSerre_F k C _ hij, map_zero]
  refine ⟨(lift k₀ C t₀ _ _ _ hrel : UhB k₀ C t₀ →ₐ[k₀⟦X⟧] B).toRingHom, fun r u => ?_,
    fun i => lift_E _ _ _ hrel i, fun i => lift_F _ _ _ hrel i, fun i => lift_H _ _ _ hrel i⟩
  exact map_smul (lift k₀ C t₀ _ _ _ hrel) r u

omit [Algebra ℚ k] in
include ha in
/-- Two ring homomorphisms from `U_h(𝔤)` over `k₀` to a complete `k⟦X⟧`-algebra that are
semilinear over the homomorphism of scalars and agree on the generators are equal. -/
theorem ringHom_ext_of_semilinear {Ψ₁ Ψ₂ : UhB k₀ C t₀ →+* B}
    (h₁ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ₁ (r • u) = scalarHom f a r • Ψ₁ u)
    (h₂ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ₂ (r • u) = scalarHom f a r • Ψ₂ u)
    (hE : ∀ i, Ψ₁ (E k₀ C t₀ i) = Ψ₂ (E k₀ C t₀ i))
    (hF : ∀ i, Ψ₁ (F k₀ C t₀ i) = Ψ₂ (F k₀ C t₀ i))
    (hH : ∀ i, Ψ₁ (H k₀ C t₀ i) = Ψ₂ (H k₀ C t₀ i)) : Ψ₁ = Ψ₂ := by
  let : Algebra k₀⟦X⟧ B := Algebra.compHom B (scalarHom f a)
  have : IsAdicComplete (Ideal.span {(X : k₀⟦X⟧)}) B :=
    Hadic.isAdicComplete_compHom (scalarHom f a) X X (ha.map PowerSeries.C).unit (scalarHom_X f a)
  have hcomm : ∀ (Ψ : UhB k₀ C t₀ →+* B),
      (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Ψ (r • u) = scalarHom f a r • Ψ u) →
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

include ha in
/-- **The semilinear homomorphism `Θ`.**  For `t = a σ(t₀)` there is a ring homomorphism from
`U_h(𝔤)` over `k₀` at the parameter `t₀` to `U_h(𝔤)` over `k` at the parameter `t` that is
semilinear over the homomorphism of scalars `σ` and preserves the generators. -/
theorem exists_ringHom_semilinear_of_eq {t : k⟦X⟧}
    (ht : PowerSeries.C a * scalarHom f a t₀ = t) :
    ∃ Θ : UhB k₀ C t₀ →+* UhB k C t,
      (∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ (r • u) = scalarHom f a r • Θ u) ∧
      (∀ i, Θ (E k₀ C t₀ i) = E k C t i) ∧ (∀ i, Θ (F k₀ C t₀ i) = F k C t i) ∧
        ∀ i, Θ (H k₀ C t₀ i) = H k C t i := by
  subst ht
  exact exists_ringHom_semilinear f ha C t₀
    (AlgHom.id k⟦X⟧ (UhB k C (PowerSeries.C a * scalarHom f a t₀)))

include ha in
/-- A ring homomorphism `Θ` from `U_h(𝔤)` over `k₀` to `U_h(𝔤)` over `k` at the parameter
`t = a σ(t₀)` that is semilinear over the homomorphism of scalars and preserves the `H_i`
preserves the `K_i`. -/
theorem map_K_of_semilinear {t : k⟦X⟧} (ht : PowerSeries.C a * scalarHom f a t₀ = t)
    (Θ : UhB k₀ C t₀ →+* UhB k C t)
    (hΘ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ (r • u) = scalarHom f a r • Θ u)
    (hH : ∀ i, Θ (H k₀ C t₀ i) = H k C t i) (i : I) :
    Θ (K k₀ C t₀ i : UhB k₀ C t₀) = (K k C t i : UhB k C t) := by
  subst ht
  rw [K_eq_cartanEval, map_cartanEval_of_semilinear f ha Θ hΘ, hH,
    scalarHom_exp_subst_cartanArg, C_mul_scalarHom_nsmul, ← K_eq_cartanEval]

include ha in
/-- A ring homomorphism `Θ` from `U_h(𝔤)` over `k₀` to `U_h(𝔤)` over `k` at the parameter
`t = a σ(t₀)` that is semilinear over the homomorphism of scalars and preserves the `H_i`
preserves the `K_i⁻¹`. -/
theorem map_K_inv_of_semilinear {t : k⟦X⟧} (ht : PowerSeries.C a * scalarHom f a t₀ = t)
    (Θ : UhB k₀ C t₀ →+* UhB k C t)
    (hΘ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ (r • u) = scalarHom f a r • Θ u)
    (hH : ∀ i, Θ (H k₀ C t₀ i) = H k C t i) (i : I) :
    Θ (((K k₀ C t₀ i)⁻¹ : (UhB k₀ C t₀)ˣ) : UhB k₀ C t₀) =
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  subst ht
  rw [K_inv_eq_cartanEval, map_cartanEval_of_semilinear f ha Θ hΘ, hH,
    scalarHom_exp_subst_neg_cartanArg, C_mul_scalarHom_nsmul, ← K_inv_eq_cartanEval]

end BaseChange

end UhB

end QuantumGroup
