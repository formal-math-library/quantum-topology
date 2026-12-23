/-
The rational expansion of the Verma-type state sum at a power series value of `t`.
-/
import Canon.Lemmas.Burau.Laurent
import Canon.Lemmas.MelvinMorton.IntegralExpansion
import Canon.Lemmas.MelvinMorton.Rational
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The rational expansion of the state sum at a power series value of `t`

Rozansky's rationality theorem `MelvinMorton.exists_coeff_stateSum_mul_det_pow_sub_mem`, made
integral and evaluated at power series.  For a word `w` of crossings whose permutation is a
full cycle there are Laurent polynomials `R n` with integer coefficients such that for every
unit `τ` of `ℤ⟦X⟧` with constant coefficient `1` the normalised partial state sums at `t = τ`,
`Q = 1 + X` converge, in the `X`-adic topology, to
`∑ n, X ^ n * R n (τ) / D (τ) ^ (2 * n + 1)`, where `D = det (1 - cutMatrix T w o)`.

* `MelvinMorton.exists_coeff_normalisedStateSum_mul_det_pow_sub_mem`: rationality for the
  normalised state sum.
* `MelvinMorton.exists_laurent_rat_sub_mem`: the case of the Laurent polynomials with rational
  coefficients, `t = T`; the field is their field of fractions.
* `MelvinMorton.exists_laurent_int_sub_mem`: the numerators have integer coefficients, because
  the state sum has and the integral Laurent polynomials are closed for the `(T - 1)`-adic
  topology.
* `MelvinMorton.evalSeries`: the evaluation `ℤ[T;T⁻¹]⟦X⟧ → ℤ⟦X⟧` of the coefficients at
  `T = τ`.
* `MelvinMorton.eq_T_of_forall_coeff_zero_mul_det_sub_mem`: the classical limit: the first
  numerator is the monomial `T ^ (-k)` of the normalisation.
* `MelvinMorton.exists_forall_X_pow_dvd_normalisedStateSum_sub`: the expansion at `t = τ`.

The file begins with the integrality lemma for Laurent polynomials that the proof uses.

Lemma-level file: no notion of the library is defined here.
-/

section LaurentIntegrality

/-!
## Integrality of Laurent polynomials by approximation at `T = 1`

The Laurent polynomials with integer coefficients are closed, inside the Laurent polynomials
with rational coefficients, for the `(T - 1)`-adic topology.  The coefficientwise cast
`ℤ[T;T⁻¹] → ℚ[T;T⁻¹]` is `AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)`.

* `LaurentPolynomial.mem_span_T_sub_one_pow_of_mapRingHom_mem`: divisibility by `(T - 1) ^ D`
  descends from the rational to the integral Laurent polynomials.
* `LaurentPolynomial.exists_mapRingHom_eq_of_forall_sub_mem`: a Laurent polynomial with
  rational coefficients that is congruent to integral ones modulo every power of `T - 1` is
  integral.  The proof expands at `T = 1 + X`: the expansion has integer coefficients, and for
  a polynomial the expansion is the Taylor shift, which is invertible over the integers.

-/

namespace LaurentPolynomial

/-- The coefficientwise cast commutes with the inclusion of the polynomials in the Laurent
polynomials. -/
theorem mapRingHom_intCast_toLaurent (F : Polynomial ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (Polynomial.toLaurent F) =
      Polynomial.toLaurent (F.map (Int.castRingHom ℚ)) := by
  have h : ((AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℚ).comp Polynomial.toLaurent) =
      (Polynomial.toLaurent (R := ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.toLaurent_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C]
      exact AddMonoidAlgebra.mapRingHom_single _ _ _
    · simp only [RingHom.comp_apply, Polynomial.toLaurent_X, Polynomial.coe_mapRingHom,
        Polynomial.map_X]
      exact (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)
  exact RingHom.congr_fun h F

/-- The coefficientwise cast sends `T n` to `T n`. -/
theorem mapRingHom_intCast_T (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (T n : LaurentPolynomial ℤ) = T n :=
  (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)

/-- A Laurent polynomial with integer coefficients that is divisible by `(T - 1) ^ D` over the
rationals is divisible by `(T - 1) ^ D` over the integers. -/
theorem mem_span_T_sub_one_pow_of_mapRingHom_mem (f : LaurentPolynomial ℤ) (D : ℕ)
    (h : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f
      ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℚ)} ^ D) :
    f ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)} ^ D := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  obtain ⟨g, hg⟩ := h
  obtain ⟨a, F, hF⟩ := exists_T_pow f
  obtain ⟨b, G, hG⟩ := exists_T_pow g
  have e1 : (Polynomial.X ^ b * F.map (Int.castRingHom ℚ) : Polynomial ℚ) =
      (Polynomial.X - Polynomial.C 1) ^ D * (Polynomial.X ^ a * G) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_sub, Polynomial.toLaurent_X,
      Polynomial.toLaurent_C, ← mapRingHom_intCast_toLaurent, hF, hG, map_mul, hg,
      mapRingHom_intCast_T, map_one, T_pow, T_pow, mul_one, mul_one]
    ring
  have e2 : ((Polynomial.X - Polynomial.C 1) ^ D : Polynomial ℤ).map (Int.castRingHom ℚ) ∣
      (Polynomial.X ^ b * F).map (Int.castRingHom ℚ) := by
    refine ⟨Polynomial.X ^ a * G, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, e1, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eq_intCast, Int.cast_one]
  obtain ⟨H, hH⟩ := (Polynomial.map_dvd_map _ Int.cast_injective
    ((Polynomial.monic_X_sub_C (1 : ℤ)).pow D)).1 e2
  have e3 := congrArg Polynomial.toLaurent hH
  rw [map_mul, map_mul, map_pow, map_pow, map_sub, Polynomial.toLaurent_X,
    Polynomial.toLaurent_C, hF, map_one, T_pow, mul_one] at e3
  refine ⟨Polynomial.toLaurent H * T (-(b + a : ℤ)), ?_⟩
  rw [← mul_assoc, ← e3, mul_comm (T (b : ℤ)), mul_assoc, mul_assoc, ← T_add, ← T_add]
  simp

/-- The expansion at `T = 1 + X` of a Laurent polynomial with integer coefficients, computed
over the rationals, is the image of its expansion over the integers. -/
theorem eval₂_mapRingHom_intCast (u : (PowerSeries ℤ)ˣ) (v : (PowerSeries ℚ)ˣ)
    (huv : PowerSeries.map (Int.castRingHom ℚ) (u : PowerSeries ℤ) = v)
    (f : LaurentPolynomial ℤ) :
    eval₂ (PowerSeries.C : ℚ →+* PowerSeries ℚ) v
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f) =
      PowerSeries.map (Int.castRingHom ℚ) (eval₂ (PowerSeries.C : ℤ →+* PowerSeries ℤ) u f) := by
  have huv' : Units.map ((PowerSeries.map (Int.castRingHom ℚ) :
      PowerSeries ℤ →+* PowerSeries ℚ) : PowerSeries ℤ →* PowerSeries ℚ) u = v := Units.ext huv
  have h : (eval₂ (PowerSeries.C : ℚ →+* PowerSeries ℚ) v).comp
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)) =
      (PowerSeries.map (Int.castRingHom ℚ)).comp
        (eval₂ (PowerSeries.C : ℤ →+* PowerSeries ℤ) u) := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun m => ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single]
      change eval₂ _ v (C _) = PowerSeries.map _ (eval₂ _ u (C r))
      rw [eval₂_C, eval₂_C, PowerSeries.map_C]
    · rw [RingHom.comp_apply, RingHom.comp_apply]
      change eval₂ _ v (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (T m)) =
        PowerSeries.map _ (eval₂ _ u (T m))
      rw [mapRingHom_intCast_T, eval₂_T, eval₂_T, ← huv']
      have hz : ∀ w : (PowerSeries ℤ)ˣ, PowerSeries.map (Int.castRingHom ℚ) (w : PowerSeries ℤ)
          = ((Units.map ((PowerSeries.map (Int.castRingHom ℚ) :
            PowerSeries ℤ →+* PowerSeries ℚ) : PowerSeries ℤ →* PowerSeries ℚ) w :
              (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := fun w => rfl
      rw [hz, map_zpow]
  exact RingHom.congr_fun h f

/-- A Laurent polynomial with rational coefficients that is congruent, modulo every power of
`T - 1`, to a Laurent polynomial with integer coefficients has integer coefficients. -/
theorem exists_mapRingHom_eq_of_forall_sub_mem (p : LaurentPolynomial ℚ)
    (h : ∀ D : ℕ, ∃ f : LaurentPolynomial ℤ,
      p - AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f
        ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℚ)} ^ D) :
    ∃ r : LaurentPolynomial ℤ, AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r = p := by
  -- the units `1 + X`
  have hu : IsUnit (1 + PowerSeries.X : PowerSeries ℤ) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  have hv : IsUnit (1 + PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  have huv : PowerSeries.map (Int.castRingHom ℚ) (hu.unit : PowerSeries ℤ) = hv.unit := by
    rw [IsUnit.unit_spec, IsUnit.unit_spec, map_add, map_one, PowerSeries.map_X]
  set ε := eval₂ (PowerSeries.C : ℚ →+* PowerSeries ℚ) hv.unit with hε
  -- the expansion of `p` at `T = 1 + X` has integer coefficients
  choose f hf using h
  have hdvd : ∀ D : ℕ, (PowerSeries.X : PowerSeries ℚ) ^ D ∣ ε p - PowerSeries.map
      (Int.castRingHom ℚ) (eval₂ (PowerSeries.C : ℤ →+* PowerSeries ℤ) hu.unit (f D)) := by
    intro D
    have h1 := hf D
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have h2 := congrArg ε hc
    rw [map_sub, map_mul, map_pow, map_sub, map_one, hε, eval₂_mapRingHom_intCast _ _ huv,
      eval₂_T, zpow_one, IsUnit.unit_spec, add_sub_cancel_left] at h2
    rw [hε, h2]
    exact Dvd.intro _ rfl
  have hcoe : ε p = PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk fun k =>
      PowerSeries.coeff k (eval₂ (PowerSeries.C : ℤ →+* PowerSeries ℤ) hu.unit (f (k + 1)))) := by
    ext k
    have h1 := (PowerSeries.X_pow_dvd_iff.1 (hdvd (k + 1))) k (Nat.lt_succ_self k)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  -- pass to a polynomial
  obtain ⟨a, P, hP⟩ := exists_T_pow p
  have hP1 : ((Polynomial.taylor 1 P : Polynomial ℚ) : PowerSeries ℚ) =
      ε (Polynomial.toLaurent P) := by
    rw [hε, eval₂_toLaurent, Polynomial.taylor_apply, Polynomial.comp,
      ← Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.hom_eval₂, IsUnit.unit_spec]
    congr 1
    · ext x
      simp
    · simp [add_comm]
  have hlift : Polynomial.taylor 1 P ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [← Polynomial.coeff_coe, hP1, hP, map_mul, hcoe, hε, eval₂_T]
    have hz : ∀ w : (PowerSeries ℤ)ˣ, PowerSeries.map (Int.castRingHom ℚ) (w : PowerSeries ℤ)
        = ((Units.map ((PowerSeries.map (Int.castRingHom ℚ) :
          PowerSeries ℤ →+* PowerSeries ℚ) : PowerSeries ℤ →* PowerSeries ℚ) w :
            (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := fun w => rfl
    have huv' : hv.unit = Units.map ((PowerSeries.map (Int.castRingHom ℚ) :
        PowerSeries ℤ →+* PowerSeries ℚ) : PowerSeries ℤ →* PowerSeries ℚ) hu.unit :=
      (Units.ext huv).symm
    rw [huv', ← map_zpow, ← hz, ← map_mul, PowerSeries.coeff_map]
    exact ⟨_, rfl⟩
  rw [Polynomial.mem_lifts] at hlift
  obtain ⟨P₁, hP₁⟩ := hlift
  refine ⟨Polynomial.toLaurent (Polynomial.taylor (-1) P₁) * T (-(a : ℤ)), ?_⟩
  have hP2 : (Polynomial.taylor (-1) P₁).map (Int.castRingHom ℚ) = P := by
    rw [Polynomial.map_taylor, hP₁, Polynomial.taylor_taylor]
    simp
  rw [map_mul, mapRingHom_intCast_toLaurent, hP2, hP, mapRingHom_intCast_T, mul_assoc, ← T_add]
  simp

end LaurentPolynomial

end LaurentIntegrality

section Expansion

/-! ## The expansion of the state sum -/

namespace MelvinMorton

universe u v

open LaurentPolynomial

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

section Normalised

variable {A : Type v} [CommRing A] [Algebra ℚ A]

/-- **Rationality for the normalised state sum.**  Under the hypotheses of
`exists_coeff_stateSum_mul_det_pow_sub_mem`, the coefficient of `(Q - 1) ^ n` in the normalised
partial state sums, times the power `2 * n + 1` of `det (1 - cutMatrix t w o)`, tends to an
element of the ring of coefficients in the `(t - 1)`-adic topology. -/
theorem exists_coeff_normalisedStateSum_mul_det_pow_sub_mem {K : Type*} [Field K] [Algebra ℚ K]
    (ρ : A →+* K) (hρ : Function.Injective ρ) (t : Aˣ) (ht : ρ t ≠ 1) (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (n : ℕ) :
    ∃ r : A, ∀ D M : ℕ, (D + (2 * n + 1)) * Fintype.card ι + 1 ≤ M →
      PowerSeries.coeff n (normalisedStateSum (tSer t) (qSer A) w o M) *
          Matrix.det (1 - cutMatrix t w o) ^ (2 * n + 1) - r
        ∈ Ideal.span {(t : A) - 1} ^ D := by
  choose r hr using fun j => exists_coeff_stateSum_mul_det_pow_sub_mem ρ hρ t ht w hw o j
  set D₀ := Matrix.det (1 - cutMatrix t w o) with hD₀
  set U : PowerSeries A := (((qSer A * (tSer t)⁻¹) ^
    (((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2) : (PowerSeries A)ˣ) : PowerSeries A) with hU
  refine ⟨∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 U * D₀ ^ (2 * p.1) * r p.2,
    fun D M hM => ?_⟩
  have key : PowerSeries.coeff n (normalisedStateSum (tSer t) (qSer A) w o M) * D₀ ^ (2 * n + 1)
        - ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 U * D₀ ^ (2 * p.1) * r p.2
      = ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 U * D₀ ^ (2 * p.1) *
          (PowerSeries.coeff p.2 (stateSum (tSer t) (qSer A) w o M) * D₀ ^ (2 * p.2 + 1)
            - r p.2) := by
    rw [normalisedStateSum, ← hU, PowerSeries.coeff_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [show 2 * n + 1 = 2 * p.1 + (2 * p.2 + 1) by omega, pow_add]
    ring
  rw [key]
  refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (hr p.2 D M ?_)
  rw [Finset.mem_antidiagonal] at hp
  have h1 : (D + (2 * p.2 + 1)) * Fintype.card ι ≤ (D + (2 * n + 1)) * Fintype.card ι :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end Normalised

/-! ### Laurent polynomials with rational coefficients -/

/-- The variable `T` as a unit of the ring of Laurent polynomials with rational
coefficients. -/
noncomputable def tRat : (LaurentPolynomial ℚ)ˣ := (isUnit_T (R := ℚ) 1).unit

/-- The unit `tRat` is the variable `T`. -/
theorem tRat_val : (tRat : LaurentPolynomial ℚ) = T 1 := rfl

/-- **Rationality over the Laurent polynomials with rational coefficients.**  For a word whose
permutation is a full cycle, the coefficient of `(Q - 1) ^ n` in the normalised partial state
sums at `t = T`, `Q = 1 + X`, times the power `2 * n + 1` of `det (1 - cutMatrix T w o)`, tends
to a Laurent polynomial in the `(T - 1)`-adic topology. -/
theorem exists_laurent_rat_sub_mem (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (n : ℕ) :
    ∃ r : LaurentPolynomial ℚ, ∀ D M : ℕ, (D + (2 * n + 1)) * Fintype.card ι + 1 ≤ M →
      PowerSeries.coeff n (normalisedStateSum (tSer tRat) (qSer (LaurentPolynomial ℚ)) w o M) *
          Matrix.det (1 - cutMatrix tRat w o) ^ (2 * n + 1) - r
        ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℚ)} ^ D := by
  have hinj : Function.Injective
      (algebraMap (LaurentPolynomial ℚ) (FractionRing (LaurentPolynomial ℚ))) :=
    IsFractionRing.injective _ _
  refine exists_coeff_normalisedStateSum_mul_det_pow_sub_mem
    (algebraMap (LaurentPolynomial ℚ) (FractionRing (LaurentPolynomial ℚ))) hinj tRat ?_ w hw o n
  intro h
  rw [← map_one (algebraMap (LaurentPolynomial ℚ) (FractionRing (LaurentPolynomial ℚ)))] at h
  have h1 : (T 1 : LaurentPolynomial ℚ) = T 0 := by
    rw [T_zero]
    exact hinj h
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [degree_T, degree_T] at h2
  exact absurd h2 (by decide)

/-! ### Base change along ring homomorphisms -/

section Map

variable {A : Type*} [CommRing A] {S : Type*} [CommRing S]

omit [Fintype ι] in
/-- The matrix of a crossing at `Q = 1` under a ring homomorphism. -/
theorem Crossing.map_matrix (f : A →+* S) (t : Aˣ) (c : Crossing ι) :
    (c.matrix t).map f = c.matrix (Units.map (f : A →* S) t) := by
  have h : ∀ u : Aˣ, f (u : A) = ((Units.map (f : A →* S) u : Sˣ) : S) := fun u => rfl
  rw [Crossing.matrix, Crossing.matrix]
  split_ifs
  · rw [elemMatrix_map, map_sub, map_one, h]
  · rw [elemMatrix_map, map_sub, map_one, h, map_inv]

/-- The matrix of a word at `Q = 1` under a ring homomorphism. -/
theorem map_wordMatrix (f : A →+* S) (t : Aˣ) (w : List (Crossing ι)) :
    (wordMatrix t w).map f = wordMatrix (Units.map (f : A →* S) t) w := by
  induction w with
  | nil => simp [wordMatrix]
  | cons c w ih => rw [wordMatrix, wordMatrix, Matrix.map_mul, ih, Crossing.map_matrix]

/-- The determinant `det (1 - cutMatrix t w o)` under a ring homomorphism. -/
theorem map_det_one_sub_cutMatrix (f : A →+* S) (t : Aˣ) (w : List (Crossing ι)) (o : ι) :
    f (Matrix.det (1 - cutMatrix t w o)) =
      Matrix.det (1 - cutMatrix (Units.map (f : A →* S) t) w o) := by
  have hd : (Matrix.diagonal fun i => if i = o then (0 : A) else 1).map f
      = Matrix.diagonal fun i => if i = o then 0 else 1 := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    split_ifs
    · rw [map_zero]
    · rw [map_one]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), cutMatrix, Matrix.map_mul, hd, map_wordMatrix,
    cutMatrix]

end Map

/-! ### Integrality -/

/-- The coefficientwise cast sends the variable `T` of the integral Laurent polynomials to the
variable `T` of the rational ones. -/
theorem map_tUnit :
    Units.map ((AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℚ) : LaurentPolynomial ℤ →* LaurentPolynomial ℚ)
      Burau.tUnit = tRat := by
  ext1
  rw [Units.coe_map, tRat_val, Burau.tUnit_val]
  exact mapRingHom_intCast_T 1

/-- **Rationality over the Laurent polynomials with integer coefficients.**  For a word whose
permutation is a full cycle there are Laurent polynomials `R n` with integer coefficients such
that the coefficient of `(Q - 1) ^ n` in the normalised partial state sums at `t = T`,
`Q = 1 + X`, times the power `2 * n + 1` of `det (1 - cutMatrix T w o)`, tends to `R n` in the
`(T - 1)`-adic topology. -/
theorem exists_laurent_int_sub_mem (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) :
    ∃ R : ℕ → LaurentPolynomial ℤ, ∀ n D M : ℕ, (D + (2 * n + 1)) * Fintype.card ι + 1 ≤ M →
      PowerSeries.coeff n
          (normalisedStateSum (tSer Burau.tUnit) (qSer (LaurentPolynomial ℤ)) w o M) *
          Matrix.det (1 - cutMatrix Burau.tUnit w o) ^ (2 * n + 1) - R n
        ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)} ^ D := by
  set φ : LaurentPolynomial ℤ →+* LaurentPolynomial ℚ :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  choose r hr using fun n => exists_laurent_rat_sub_mem w hw o n
  -- the integral quantities and their images
  have hmap : ∀ n M : ℕ,
      φ (PowerSeries.coeff n
          (normalisedStateSum (tSer Burau.tUnit) (qSer (LaurentPolynomial ℤ)) w o M) *
          Matrix.det (1 - cutMatrix Burau.tUnit w o) ^ (2 * n + 1))
      = PowerSeries.coeff n
          (normalisedStateSum (tSer tRat) (qSer (LaurentPolynomial ℚ)) w o M) *
          Matrix.det (1 - cutMatrix tRat w o) ^ (2 * n + 1) := by
    intro n M
    rw [map_mul, map_pow, map_det_one_sub_cutMatrix, map_tUnit, ← PowerSeries.coeff_map,
      map_normalisedStateSum, map_tSer, map_qSer, map_tUnit]
  have hex : ∀ n, ∃ R : LaurentPolynomial ℤ, φ R = r n := by
    intro n
    refine exists_mapRingHom_eq_of_forall_sub_mem (r n) fun D => ⟨PowerSeries.coeff n
      (normalisedStateSum (tSer Burau.tUnit) (qSer (LaurentPolynomial ℤ)) w o
        ((D + (2 * n + 1)) * Fintype.card ι + 1)) *
      Matrix.det (1 - cutMatrix Burau.tUnit w o) ^ (2 * n + 1), ?_⟩
    have h := hr n D ((D + (2 * n + 1)) * Fintype.card ι + 1) le_rfl
    rw [← hmap] at h
    have h2 := neg_mem h
    rwa [neg_sub] at h2
  choose R hR using hex
  refine ⟨R, fun n D M hM => mem_span_T_sub_one_pow_of_mapRingHom_mem _ D ?_⟩
  rw [map_sub, hmap, hR]
  exact hr n D M hM

/-! ### Evaluation of the coefficients at a power series -/

/-- The diagonal homomorphism `ℤ⟦Y⟧⟦X⟧ → ℤ⟦X⟧`: a series `∑ n, gₙ * X ^ n` whose coefficients
`gₙ` are power series in `X` is sent to its sum in the `X`-adic topology. -/
noncomputable def diagonalHom : PowerSeries (PowerSeries ℤ) →+* PowerSeries ℤ where
  toFun G := PowerSeries.mk fun k =>
    ∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.2 (PowerSeries.coeff p.1 G)
  map_one' := by
    ext k
    rw [PowerSeries.coeff_mk]
    rcases k with _ | k
    · simp
    · rw [Finset.sum_eq_zero]
      · simp
      · rintro ⟨i, j⟩ h
        simp only [Finset.mem_antidiagonal] at h
        by_cases hi : i = 0
        · subst hi
          have hj : j = k + 1 := by omega
          subst hj
          simp
        · simp [PowerSeries.coeff_one, hi]
  map_mul' F G := by
    ext k
    rw [PowerSeries.coeff_mk, sum_antidiagonal_coeff_coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := by
    ext k
    simp
  map_add' F G := by
    ext k
    simp [Finset.sum_add_distrib]

/-- The evaluation at `T = τ`, for a unit `τ` of `ℤ⟦X⟧`, of a power series in `X` whose
coefficients are Laurent polynomials in `T`: the series `∑ n, gₙ(T) * X ^ n` is sent to
`∑ n, gₙ(τ) * X ^ n`. -/
noncomputable def evalSeries (τ : (PowerSeries ℤ)ˣ) :
    PowerSeries (LaurentPolynomial ℤ) →+* PowerSeries ℤ :=
  diagonalHom.comp (PowerSeries.map (LaurentPolynomial.eval₂ PowerSeries.C τ))

/-- The coefficients of `evalSeries τ G`. -/
theorem coeff_evalSeries (τ : (PowerSeries ℤ)ˣ) (G : PowerSeries (LaurentPolynomial ℤ))
    (k : ℕ) :
    PowerSeries.coeff k (evalSeries τ G) = ∑ p ∈ Finset.antidiagonal k,
      PowerSeries.coeff p.2
        (LaurentPolynomial.eval₂ PowerSeries.C τ (PowerSeries.coeff p.1 G)) := by
  simp [evalSeries, diagonalHom]

/-- On a constant series, `evalSeries τ` is the evaluation at `T = τ`. -/
theorem evalSeries_C (τ : (PowerSeries ℤ)ˣ) (a : LaurentPolynomial ℤ) :
    evalSeries τ (PowerSeries.C a) = LaurentPolynomial.eval₂ PowerSeries.C τ a := by
  ext k
  rw [coeff_evalSeries, Finset.sum_eq_single (0, k)]
  · simp
  · rintro ⟨i, j⟩ h hne
    simp only [Finset.mem_antidiagonal] at h
    have hi : i ≠ 0 := by
      rintro rfl
      apply hne
      have : j = k := by omega
      subst this
      rfl
    simp [PowerSeries.coeff_C, hi]
  · simp

/-- `evalSeries τ` fixes the variable `X`. -/
theorem evalSeries_X (τ : (PowerSeries ℤ)ˣ) : evalSeries τ PowerSeries.X = PowerSeries.X := by
  ext k
  rw [coeff_evalSeries]
  simp only [PowerSeries.coeff_X]
  by_cases hk : k = 1
  · subst hk
    rw [Finset.sum_eq_single (1, 0)]
    · simp
    · rintro ⟨i, j⟩ h hne
      simp only [Finset.mem_antidiagonal] at h
      have hi : i ≠ 1 := by
        rintro rfl
        apply hne
        have : j = 0 := by omega
        subst this
        rfl
      simp [hi]
    · simp
  · rw [if_neg hk, Finset.sum_eq_zero]
    rintro ⟨i, j⟩ h
    simp only [Finset.mem_antidiagonal] at h
    by_cases hi : i = 1
    · subst hi
      have hj : j ≠ 0 := by omega
      simp [PowerSeries.coeff_one, hj]
    · simp [hi]

/-- `evalSeries τ G` is the sum of the series `∑ n, gₙ(τ) * X ^ n` in the `X`-adic topology. -/
theorem X_pow_dvd_evalSeries_sub (τ : (PowerSeries ℤ)ˣ) (G : PowerSeries (LaurentPolynomial ℤ))
    (E : ℕ) :
    (PowerSeries.X : PowerSeries ℤ) ^ E ∣ evalSeries τ G - ∑ n ∈ Finset.range E,
      PowerSeries.X ^ n * LaurentPolynomial.eval₂ PowerSeries.C τ (PowerSeries.coeff n G) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_evalSeries, map_sum, sub_eq_zero,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff j
      (LaurentPolynomial.eval₂ PowerSeries.C τ (PowerSeries.coeff i G)))]
  simp only [PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- The `(T - 1)`-adic topology of the Laurent polynomials with integer coefficients is
separated: a Laurent polynomial in all powers of the ideal `(T - 1)` vanishes. -/
theorem eq_zero_of_forall_mem_span_T_sub_one_pow (f : LaurentPolynomial ℤ)
    (h : ∀ D : ℕ, f ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)} ^ D) : f = 0 := by
  apply expandAtOne_injective
  rw [map_zero]
  ext n
  have hn := h (n + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn
  obtain ⟨c, hc⟩ := hn
  rw [hc, map_mul, map_pow, map_sub, map_one, expandAtOne_T_one, add_sub_cancel_left,
    PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]

/-- **The classical limit of the numerators.**  If the constant coefficients of the normalised
partial state sums at `t = T`, `Q = 1 + X`, times `det (1 - cutMatrix T w o)`, tend to a
Laurent polynomial `r` in the `(T - 1)`-adic topology, then `r` is the monomial `T ^ (-k)` with
`k = (m - 1 - e) / 2` the exponent of the normalisation: at `Q = 1` the state sum inverts the
determinant. -/
theorem eq_T_of_forall_coeff_zero_mul_det_sub_mem (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) (r : LaurentPolynomial ℤ)
    (hr : ∀ D M : ℕ, (D + 1) * Fintype.card ι + 1 ≤ M →
      PowerSeries.coeff 0
          (normalisedStateSum (tSer Burau.tUnit) (qSer (LaurentPolynomial ℤ)) w o M) *
          Matrix.det (1 - cutMatrix Burau.tUnit w o) - r
        ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)} ^ D) :
    r = T (-(((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2)) := by
  set k := ((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2 with hk
  have hz : ∀ j : ℤ, ((Burau.tUnit ^ j : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      T j := by
    intro j
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, Burau.tUnit_val, ← T_add]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih, Burau.tUnit_inv_val, ← T_add]
      rfl
  have h0 : ∀ M : ℕ, PowerSeries.coeff 0
      (normalisedStateSum (tSer Burau.tUnit) (qSer (LaurentPolynomial ℤ)) w o M) =
      T (-k) * stateSum Burau.tUnit 1 w o M := by
    intro M
    have ht : Units.map ((PowerSeries.constantCoeff :
        PowerSeries (LaurentPolynomial ℤ) →+* LaurentPolynomial ℤ) :
        PowerSeries (LaurentPolynomial ℤ) →* LaurentPolynomial ℤ) (tSer Burau.tUnit) =
        Burau.tUnit := by
      ext1
      rw [Units.coe_map]
      change PowerSeries.constantCoeff (PowerSeries.C (T 1)) = _
      rw [PowerSeries.constantCoeff_C]
      rfl
    have hq : Units.map ((PowerSeries.constantCoeff :
        PowerSeries (LaurentPolynomial ℤ) →+* LaurentPolynomial ℤ) :
        PowerSeries (LaurentPolynomial ℤ) →* LaurentPolynomial ℤ)
        (qSer (LaurentPolynomial ℤ)) = 1 := by
      ext1
      rw [Units.coe_map, val_qSer]
      simp
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_normalisedStateSum, ht, hq,
      normalisedStateSum, one_mul, inv_zpow', hz]
  have haug : augIdeal Burau.tUnit (1 : (LaurentPolynomial ℤ)ˣ) =
      Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)} := by
    rw [augIdeal, Units.val_one, sub_self, Burau.tUnit_val]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.subset_span rfl
      · exact zero_mem _
    · exact Ideal.span_mono fun x hx => Or.inl hx
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_span_T_sub_one_pow _ fun D => ?_)
  have h1 := hr D ((D + 1) * Fintype.card ι + 1) le_rfl
  have h2 := stateSum_one_mul_det_sub_one_mem Burau.tUnit w hw o D
    ((D + 1) * Fintype.card ι + 1) (by
      have := Nat.mul_le_mul_right (Fintype.card ι) (Nat.le_add_right D 1)
      omega)
  rw [haug] at h2
  rw [h0] at h1
  have e : r - T (-k) =
      T (-k) * (stateSum Burau.tUnit 1 w o ((D + 1) * Fintype.card ι + 1) *
        Matrix.det (1 - cutMatrix Burau.tUnit w o) - 1) -
      (T (-k) * stateSum Burau.tUnit 1 w o ((D + 1) * Fintype.card ι + 1) *
        Matrix.det (1 - cutMatrix Burau.tUnit w o) - r) := by
    ring
  rw [e]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) h1

/-- Numerators to which the coefficients of the normalised partial state sums, times the powers
of `det (1 - cutMatrix T w o)`, converge in the `(T - 1)`-adic topology give the values of the
normalised state sums at every `t = τ` with constant coefficient `1`. -/
theorem exists_forall_X_pow_dvd_of_forall_sub_mem (w : List (Crossing ι)) (o : ι)
    (R : ℕ → LaurentPolynomial ℤ)
    (hR : ∀ n D M : ℕ, (D + (2 * n + 1)) * Fintype.card ι + 1 ≤ M →
      PowerSeries.coeff n
          (normalisedStateSum (tSer Burau.tUnit) (qSer (LaurentPolynomial ℤ)) w o M) *
          Matrix.det (1 - cutMatrix Burau.tUnit w o) ^ (2 * n + 1) - R n
        ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)} ^ D)
    (τ : (PowerSeries ℤ)ˣ) (hτ : PowerSeries.constantCoeff (τ : PowerSeries ℤ) = 1)
    (V : PowerSeries ℤ)
    (hV : V * LaurentPolynomial.eval₂ PowerSeries.C τ
      (Matrix.det (1 - cutMatrix Burau.tUnit w o)) = 1) (E : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      (PowerSeries.X : PowerSeries ℤ) ^ E ∣ normalisedStateSum τ onePlusX w o M -
        ∑ n ∈ Finset.range E, PowerSeries.X ^ n *
          (LaurentPolynomial.eval₂ PowerSeries.C τ (R n) * V ^ (2 * n + 1)) := by
  refine ⟨(E + (2 * E + 1)) * Fintype.card ι + 1, fun M hM => ?_⟩
  set G := normalisedStateSum (tSer Burau.tUnit) (qSer (LaurentPolynomial ℤ)) w o M with hG
  have ht : Units.map ((evalSeries τ : PowerSeries (LaurentPolynomial ℤ) →+* PowerSeries ℤ) :
      PowerSeries (LaurentPolynomial ℤ) →* PowerSeries ℤ) (tSer Burau.tUnit) = τ := by
    ext1
    rw [Units.coe_map]
    change evalSeries τ (PowerSeries.C (T 1)) = _
    rw [evalSeries_C, LaurentPolynomial.eval₂_T, zpow_one]
  have hq : Units.map ((evalSeries τ : PowerSeries (LaurentPolynomial ℤ) →+* PowerSeries ℤ) :
      PowerSeries (LaurentPolynomial ℤ) →* PowerSeries ℤ) (qSer (LaurentPolynomial ℤ))
      = onePlusX := by
    ext1
    rw [Units.coe_map, val_qSer]
    change evalSeries τ (1 + PowerSeries.X) = _
    rw [map_add, map_one, evalSeries_X, coe_onePlusX]
  have h1 : evalSeries τ G = normalisedStateSum τ onePlusX w o M := by
    rw [hG, map_normalisedStateSum, ht, hq]
  have h2 := X_pow_dvd_evalSeries_sub τ G E
  have hX : (PowerSeries.X : PowerSeries ℤ) ∣ (τ : PowerSeries ℤ) - 1 := by
    rw [PowerSeries.X_dvd_iff, map_sub, hτ, map_one, sub_self]
  have h3 : ∀ n ∈ Finset.range E, (PowerSeries.X : PowerSeries ℤ) ^ E ∣
      LaurentPolynomial.eval₂ PowerSeries.C τ (PowerSeries.coeff n G) -
        LaurentPolynomial.eval₂ PowerSeries.C τ (R n) * V ^ (2 * n + 1) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hb : (E + (2 * n + 1)) * Fintype.card ι + 1 ≤ M := by
      have : (E + (2 * n + 1)) * Fintype.card ι ≤ (E + (2 * E + 1)) * Fintype.card ι :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hmem := hR n E M hb
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hev := congrArg (LaurentPolynomial.eval₂ PowerSeries.C τ) hc
    rw [map_sub, map_mul, map_pow, map_mul, map_pow, map_sub, map_one,
      LaurentPolynomial.eval₂_T, zpow_one] at hev
    have hkey : LaurentPolynomial.eval₂ PowerSeries.C τ (PowerSeries.coeff n G) -
        LaurentPolynomial.eval₂ PowerSeries.C τ (R n) * V ^ (2 * n + 1)
        = V ^ (2 * n + 1) * (((τ : PowerSeries ℤ) - 1) ^ E *
          LaurentPolynomial.eval₂ PowerSeries.C τ c) := by
      rw [← hev, mul_sub, mul_comm (V ^ (2 * n + 1)) (_ * _), mul_assoc, ← mul_pow,
        mul_comm _ V, hV, one_pow, mul_one, mul_comm (V ^ (2 * n + 1))]
    rw [hkey]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hX E) _) _
  have hsum : normalisedStateSum τ onePlusX w o M - ∑ n ∈ Finset.range E, PowerSeries.X ^ n *
        (LaurentPolynomial.eval₂ PowerSeries.C τ (R n) * V ^ (2 * n + 1))
      = (evalSeries τ G - ∑ n ∈ Finset.range E, PowerSeries.X ^ n *
          LaurentPolynomial.eval₂ PowerSeries.C τ (PowerSeries.coeff n G))
        + ∑ n ∈ Finset.range E, PowerSeries.X ^ n *
          (LaurentPolynomial.eval₂ PowerSeries.C τ (PowerSeries.coeff n G) -
            LaurentPolynomial.eval₂ PowerSeries.C τ (R n) * V ^ (2 * n + 1)) := by
    rw [h1, sub_add, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsum]
  exact dvd_add h2 (Finset.dvd_sum fun n hn => Dvd.dvd.mul_left (h3 n hn) _)

/-- **The rational expansion of the state sum.**  For a word whose permutation is a full cycle
there are Laurent polynomials `R n` with integer coefficients such that, for every unit `τ` of
`ℤ⟦X⟧` with constant coefficient `1`, the normalised partial state sums at `t = τ`, `Q = 1 + X`
converge in the `X`-adic topology to `∑ n, X ^ n * R n (τ) / D (τ) ^ (2 * n + 1)`, where
`D = det (1 - cutMatrix T w o)`; the inverse of `D (τ)` is given as `V`.  The first numerator
`R 0` is the monomial `T ^ (-k)`, `k = (m - 1 - e) / 2`, of the normalisation. -/
theorem exists_forall_X_pow_dvd_normalisedStateSum_sub (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) :
    ∃ R : ℕ → LaurentPolynomial ℤ,
      R 0 = T (-(((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2)) ∧
      ∀ τ : (PowerSeries ℤ)ˣ,
      PowerSeries.constantCoeff (τ : PowerSeries ℤ) = 1 →
      ∀ V : PowerSeries ℤ, V * LaurentPolynomial.eval₂ PowerSeries.C τ
          (Matrix.det (1 - cutMatrix Burau.tUnit w o)) = 1 →
      ∀ E : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        (PowerSeries.X : PowerSeries ℤ) ^ E ∣ normalisedStateSum τ onePlusX w o M -
          ∑ n ∈ Finset.range E, PowerSeries.X ^ n *
            (LaurentPolynomial.eval₂ PowerSeries.C τ (R n) * V ^ (2 * n + 1)) := by
  obtain ⟨R, hR⟩ := exists_laurent_int_sub_mem w hw o
  have hR0 : R 0 = T (-(((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2)) := by
    refine eq_T_of_forall_coeff_zero_mul_det_sub_mem w hw o (R 0) fun D M hM => ?_
    have h := hR 0 D M hM
    rwa [show 2 * 0 + 1 = 1 from rfl, pow_one] at h
  exact ⟨R, hR0, fun τ hτ V hV E =>
    exists_forall_X_pow_dvd_of_forall_sub_mem w o R hR τ hτ V hV E⟩

end MelvinMorton

end Expansion
